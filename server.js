// 跨年不打烊：遊戲伺服器
// 環境變數（都可以不填）：
//   PARTY_CODE  派對密碼，填了之後要有密碼才能註冊帳號
//   ADMINS      管理員帳號的名字，用逗號隔開，預設 Jayvan。登入就自動有權限
//   HOST_KEY    備用的管理員密碼，給其他人臨時當管理員用
//   MAX_PLAYERS 人數上限，預設 160
//   DATA_DIR    帳號存檔的資料夾（Railway 掛了 Volume 就不用填）
//   SUPABASE_URL、SUPABASE_SECRET_KEY  改把帳號存在 Supabase（先跑 supabase.sql）
//   TURN_KEY_ID、TURN_KEY_API_TOKEN  Cloudflare TURN 金鑰，讓行動網路的人也能語音
const http = require('http'), fs = require('fs'), path = require('path'), zlib = require('zlib');
const { WebSocketServer } = require('ws');
const { World } = require('./world.js');
const { Accounts, Bad } = require('./accounts.js');
const env = process.env, PORT = env.PORT || 3000;

const code = (env.PARTY_CODE || '').trim(), acc = new Accounts({ code });
const page = fs.readFileSync(path.join(__dirname, 'index.html'), 'utf8'), ver = require('crypto').createHash('sha1').update(page).digest('hex').slice(0, 10);
const world = new World({ ver, auth: acc, hostKey: (env.HOST_KEY || '').trim(), admins: (env.ADMINS || 'Jayvan').split(/[,，]/).map(s => s.normalize('NFKC').trim().toLowerCase()).filter(Boolean), max: +env.MAX_PLAYERS || 160 });
const html = page.replace('/*NEEDPW*/', `const VER="${ver}";` + (code ? 'const NEEDPW=true;' : ''));
const raw = Buffer.from(html), gz = zlib.gzipSync(raw, { level: 9 }), br = zlib.brotliCompressSync(raw), tag = '"' + require('crypto').createHash('sha1').update(raw).digest('hex').slice(0, 16) + '"';

// ---------- 麥塊聊天互通 ----------
// 附加包用 POST /mc 連進來。這裡只存密碼的雜湊，真正的密碼在附加包裡
const MC = { hash: Buffer.from(env.MC_HASH || '9e50a2d7e606ff432bddc645312f4fb427f2cf7973098f6de585b92aa230c015', 'hex'), boot: Date.now().toString(36), i: 0, q: [], wait: new Set(), at: 0, on: 0, n: 0, t: 0 };
world.o.relay = (k, n, m) => { MC.q.push([++MC.i, k, n, m]); if (MC.q.length > 40) MC.q.shift(); for (const f of [...MC.wait]) f(); };
async function mc(q, r) {
  const out = (s, o) => { if (r.writableEnded || r.destroyed) return; r.writeHead(s, { 'content-type': 'application/json; charset=utf-8', 'cache-control': 'no-store' }); r.end(JSON.stringify(o)); };
  try {
    const h = require('crypto').createHash('sha256').update(String(q.headers.authorization || '').replace(/^Bearer /, '')).digest();
    if (q.method !== 'POST' || MC.hash.length !== 32 || !require('crypto').timingSafeEqual(h, MC.hash)) return out(403, { err: '不行' });
    let b = ''; q.setEncoding('utf8'); for await (const x of q) { b += x; if (b.length > 8000) return out(413, {}); }
    let d; try { d = JSON.parse(b); } catch (e) { d = null; } if (!d || typeof d !== 'object') return out(400, {});
    const now = Date.now(); if (now - MC.at > 6e5) console.log('麥塊聊天連上了'); MC.at = now;
    if (Array.isArray(d.m)) { if (now - MC.t > 1e4) { MC.t = now; MC.n = 0; } for (const x of d.m.slice(0, 8)) if (Array.isArray(x) && ++MC.n <= 25) world.mcSay(x[0], x[1]); return out(200, {}); }
    MC.on = Math.min(999, d.on | 0); const from = d.boot === MC.boot ? d.since | 0 : d.boot ? 0 : MC.i;
    const send = () => { clearTimeout(t); MC.wait.delete(send); out(200, { b: MC.boot, i: MC.i, m: MC.q.filter(x => x[0] > from).map(x => x.slice(1)) }); };
    let t = setTimeout(send, 20000); r.on('close', () => { clearTimeout(t); MC.wait.delete(send); });
    if (MC.i > from || !d.boot) return send(); if (MC.wait.size > 4) return send(); MC.wait.add(send);
  } catch (e) { console.error('mc', e.message); out(500, {}); }
}
// ---------- 帳號 API ----------
const API = { register: (d, ip) => acc.register(d, ip), login: (d, ip) => acc.login(d, ip), me: d => acc.me(d), logout: d => acc.logout(d), password: d => acc.password(d) };
const ipOf = q => String(q.headers['x-real-ip'] || q.headers['cf-connecting-ip'] || String(q.headers['x-forwarded-for'] || '').split(',')[0] || q.socket.remoteAddress).trim().slice(0, 60);
async function api(k, q, r) {
  const out = (s, o) => { r.writeHead(s, { 'content-type': 'application/json; charset=utf-8', 'cache-control': 'no-store' }); r.end(JSON.stringify(o)); };
  try {
    if (q.method !== 'POST' || !/^application\/json/.test(q.headers['content-type'] || '')) return out(405, { err: '不支援' });
    if (!acc.ready) return out(503, { err: '伺服器剛開，等幾秒再試' });
    let b = ''; for await (const x of q) { b += x; if (b.length > 4000) return out(413, { err: '資料太長' }); }
    let d; try { d = JSON.parse(b); } catch (e) { d = null; } if (!d || typeof d !== 'object') return out(400, { err: '資料格式不對' });
    if (d.look) d.look = world.look(d.look); out(200, await API[k](d, ipOf(q)));
  } catch (e) { if (e instanceof Bad) return out(e.status, { err: e.message, k: e.k }); console.error('api', k, e.message); out(503, { err: '伺服器忙線中，等一下再試' }); }
}
const server = http.createServer((q, r) => {
  const u = (q.url || '/').split('?')[0]; if (u.startsWith('/api/') && Object.hasOwn(API, u.slice(5))) return void api(u.slice(5), q, r);
  if (u === '/mc') return void mc(q, r);
  if (u === '/health') { r.writeHead(200, { 'content-type': 'application/json' }); return r.end(JSON.stringify({ ok: acc.ready ? 1 : 0, store: acc.st.kind, accounts: acc.m.size, players: [...world.ps.values()].filter(p => p.c).length, mc: Date.now() - MC.at < 45000 ? MC.on : -1, mb: Math.round(process.memoryUsage().rss / 1048576) })); }
  if (u !== '/' && u !== '/index.html') { r.writeHead(404); return r.end('not found'); }
  if (q.headers['if-none-match'] === tag) { r.writeHead(304); return r.end(); }
  const ae = String(q.headers['accept-encoding'] || ''), h = { 'content-type': 'text/html; charset=utf-8', etag: tag, 'cache-control': 'no-cache', vary: 'Accept-Encoding', 'permissions-policy': 'microphone=(self)' };
  if (ae.includes('br')) { r.writeHead(200, { ...h, 'content-encoding': 'br' }); r.end(br); } else if (ae.includes('gzip')) { r.writeHead(200, { ...h, 'content-encoding': 'gzip' }); r.end(gz); } else { r.writeHead(200, h); r.end(raw); }
});

const wss = new WebSocketServer({ server, path: '/ws', maxPayload: 16384, perMessageDeflate: false });
wss.on('connection', ws => {
  const c = world.connect(m => { if (ws.readyState === 1 && ws.bufferedAmount < 262144) ws.send(m); });
  c.close = () => ws.close(); ws.alive = true; let n = 0, t = Date.now();
  ws.on('message', (d, bin) => { ws.alive = true; const now = Date.now(); if (now - t > 1000) { t = now; n = 0; } if (++n > 80) return; try { world.recv(c, bin ? new Uint8Array(d) : d.toString()); } catch (e) { console.error('recv', e); } });
  ws.on('pong', () => { ws.alive = true; }); ws.on('close', () => { try { world.drop(c); } catch (e) { console.error('drop', e); } }); ws.on('error', () => { });
});
setInterval(() => { try { world.tick(); } catch (e) { console.error('tick', e); } }, 125);
setInterval(() => { for (const ws of wss.clients) { if (!ws.alive) { ws.terminate(); continue; } ws.alive = false; ws.ping(); } }, 25000);

// 語音中繼：有設定 Cloudflare TURN 金鑰時，每 3 小時換一次臨時帳密
async function turn() {
  if (!env.TURN_KEY_ID || !env.TURN_KEY_API_TOKEN) return;
  try { const r = await fetch(`https://rtc.live.cloudflare.com/v1/turn/keys/${env.TURN_KEY_ID}/credentials/generate-ice-servers`, { method: 'POST', headers: { authorization: `Bearer ${env.TURN_KEY_API_TOKEN}`, 'content-type': 'application/json' }, body: JSON.stringify({ ttl: 43200 }) }); if (!r.ok) throw new Error('HTTP ' + r.status); world.o.ice = (await r.json()).iceServers; console.log('語音中繼已就緒'); }
  catch (e) { console.error('語音中繼設定失敗：', e.message); setTimeout(turn, 60000); }
}
turn(); setInterval(turn, 3 * 36e5);
// 帳號讀不到就不開門，避免用空資料蓋掉舊帳號
(async () => {
  for (let i = 0; ; i++) { try { const n = await acc.init(); console.log(`帳號 ${n} 個，存在 ${acc.st.kind === 'file' ? acc.st.dir : 'Supabase'}`); break; } catch (e) { console.error('讀不到帳號資料：', e.message); if (i >= 5) process.exit(1); await new Promise(r => setTimeout(r, 3000)); } }
  if (!acc.safe) console.warn('注意：沒有設定 Volume 或 Supabase，重新部署後帳號會不見');
  server.listen(PORT, () => console.log(`跨年不打烊 開門了：http://localhost:${PORT}`));
})();
// 平台要關機前先存檔
let bye = false; for (const s of ['SIGTERM', 'SIGINT']) process.on(s, async () => { if (bye) return; bye = true; for (const w of wss.clients) w.close(1012); try { await acc.flush(); console.log('已存檔'); } catch (e) { console.error('關機存檔失敗', e.message); } process.exit(0); });
