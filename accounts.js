// 帳號系統：註冊、登入、登入憑證、存檔
// 資料平常放在記憶體，有變動就寫回去。存放的地方二選一：
//   1. 硬碟檔案：DATA_DIR（在 Railway 掛 Volume 會自動用 Volume 的路徑）
//   2. Supabase：有填 SUPABASE_URL 和 SUPABASE_SECRET_KEY 就用這個
const fs = require('fs'), path = require('path'), crypto = require('crypto');
const env = process.env, DAY = 864e5;
const sha = s => crypto.createHash('sha256').update(s).digest('hex');
const SC = { N: 32768, r: 8, p: 1, maxmem: 64 * 1024 * 1024 };

// 密碼只存加鹽雜湊。一次最多算兩個，大家同時登入時遊戲才不會卡
let busy = 0; const line = [];
const kdf = (pw, salt) => new Promise((ok, no) => { const run = () => { busy++; crypto.scrypt(pw, salt, 32, SC, (e, k) => { busy--; e ? no(e) : ok(k); if (line.length) line.shift()(); }); }; busy < 2 ? run() : line.push(run); });
const hashPw = async pw => { const s = crypto.randomBytes(16); return s.toString('hex') + ':' + (await kdf(pw, s)).toString('hex'); };
const checkPw = async (pw, h) => { const [s, k] = String(h).split(':'), a = await kdf(pw, Buffer.from(s, 'hex')), b = Buffer.from(k, 'hex'); return a.length === b.length && crypto.timingSafeEqual(a, b); };

class FileStore {
  constructor(dir) { this.dir = dir; this.f = path.join(dir, 'accounts.json'); this.kind = 'file'; }
  async load() { fs.mkdirSync(this.dir, { recursive: true }); if (!fs.existsSync(this.f)) return []; return JSON.parse(fs.readFileSync(this.f, 'utf8')); } // 檔案壞掉就讓它報錯，不要當成空的蓋過去
  async save(_, all) { const t = this.f + '.tmp', h = await fs.promises.open(t, 'w', 0o600); try { await h.writeFile(JSON.stringify(all)); await h.sync(); } finally { await h.close(); } await fs.promises.rename(t, this.f); }
}
class SupaStore {
  constructor(url, key) { this.u = url.replace(/\/+$/, '') + '/rest/v1/nye_accounts'; this.kind = 'supabase'; this.h = { apikey: key, 'content-type': 'application/json' }; if (key.startsWith('eyJ')) this.h.authorization = 'Bearer ' + key; }
  async rq(q, o = {}) { const r = await fetch(this.u + q, { ...o, headers: { ...this.h, ...o.headers }, signal: AbortSignal.timeout(12000) }); if (!r.ok) throw new Error(`Supabase ${r.status} ${(await r.text()).slice(0, 200)}`); return r; }
  async load() { const out = []; for (let i = 0; ; i += 500) { const a = await (await this.rq(`?select=id,data&order=id&limit=500&offset=${i}`)).json(); out.push(...a.map(x => x.data)); if (a.length < 500) return out; } }
  async save(rows) { for (let i = 0; i < rows.length; i += 200) await this.rq('?on_conflict=id', { method: 'POST', headers: { prefer: 'resolution=merge-duplicates,return=minimal' }, body: JSON.stringify(rows.slice(i, i + 200).map(a => ({ id: a.id, name_key: a.key, data: a }))) }); }
}

class Accounts {
  constructor(o = {}) {
    this.o = o; this.m = new Map(); this.byName = new Map(); this.sess = new Map(); this.dirty = new Set(); this.fail = new Map(); this.ready = false; this.saving = Promise.resolve();
    const dir = env.DATA_DIR || env.RAILWAY_VOLUME_MOUNT_PATH; this.safe = !!(dir || (env.SUPABASE_URL && env.SUPABASE_SECRET_KEY));
    this.st = o.store || (env.SUPABASE_URL && env.SUPABASE_SECRET_KEY ? new SupaStore(env.SUPABASE_URL.trim(), env.SUPABASE_SECRET_KEY.trim()) : new FileStore(dir || path.join(__dirname, 'data')));
  }
  async init() { for (const a of await this.st.load()) { this.m.set(a.id, a); this.byName.set(a.key, a); for (const [h] of a.sess || []) this.sess.set(h, a); } this.ready = true; this.tm = setInterval(() => this.flush().catch(e => console.error('存檔失敗，稍後再試：', e.message)), 5000); return this.m.size; }
  touch(a) { this.dirty.add(a.id); }
  flush() { return this.saving = this.saving.catch(() => { }).then(async () => { if (!this.dirty.size) return; const ids = [...this.dirty]; this.dirty.clear(); try { await this.st.save(ids.map(i => this.m.get(i)).filter(Boolean), [...this.m.values()]); } catch (e) { ids.forEach(i => this.dirty.add(i)); throw e; } }); }
  // ---- 防止有人一直猜密碼 ----
  hot(k, max) { const f = this.fail.get(k), n = Date.now(); if (f && n > f.t) { this.fail.delete(k); return false; } return !!f && f.n >= max; }
  miss(k) { const f = this.fail.get(k); if (this.fail.size > 5000) this.fail.clear(); if (f && Date.now() < f.t) f.n++; else this.fail.set(k, { n: 1, t: Date.now() + 5 * 6e4 }); }
  // ---- 檢查 ----
  name(s) { s = typeof s === 'string' ? s.normalize('NFKC').trim() : ''; const n = [...s].length; if (n < 2 || s.length > 8) throw new Bad('名字要 2 到 8 個字'); if (!/^[\p{L}\p{N}\p{M}_\-.]+$/u.test(s)) throw new Bad('名字只能用文字、數字和 _ - .'); return s; }
  pass(s) { if (typeof s !== 'string' || s.length < 6) throw new Bad('密碼至少 6 個字'); if (s.length > 72) throw new Bad('密碼太長了'); return s; }
  open(a) { const t = crypto.randomBytes(32).toString('base64url'), n = Date.now(); a.sess = (a.sess || []).filter(x => x[1] > n); while (a.sess.length >= 5) this.sess.delete(a.sess.shift()[0]); const h = sha(t); a.sess.push([h, n + 30 * DAY]); this.sess.set(h, a); this.touch(a); return t; }
  who(t) { if (typeof t !== 'string' || !t || t.length > 100) return null; const h = sha(t), a = this.sess.get(h); if (!a) return null; const s = a.sess.find(x => x[0] === h); if (!s || s[1] < Date.now()) { this.sess.delete(h); return null; } return a; }
  pub(a) { return { name: a.name, chips: a.chips, look: a.look }; }
  kill(a, keep) { for (const [h] of a.sess || []) if (h !== keep) this.sess.delete(h); a.sess = (a.sess || []).filter(x => x[0] === keep); this.touch(a); }
  // ---- 動作 ----
  async register(d, ip) {
    if (this.o.code && String(d.code || '').trim() !== this.o.code) { if (this.hot('c' + ip, 300)) throw new Bad('試太多次了，5 分鐘後再來', 429); this.miss('c' + ip); throw new Bad('派對密碼不對，跟主揪確認一下', 403, 'code'); }
    const name = this.name(d.name), key = name.toLowerCase(), pw = this.pass(d.pw); if (this.byName.has(key)) throw new Bad('這個名字有人用了，換一個', 409); if (this.m.size >= 5000) throw new Bad('帳號數量滿了', 503);
    const a = { id: crypto.randomUUID(), name, key, pw: '', chips: this.o.chips || 3000, look: d.look || null, at: Date.now(), ban: 0, sess: [] }; this.byName.set(key, a); // 先佔名字，避免兩個人同時註冊同一個
    let t; try { a.pw = await hashPw(pw); this.m.set(a.id, a); t = this.open(a); await this.flush(); } catch (e) { this.kill(a); this.byName.delete(key); this.m.delete(a.id); this.dirty.delete(a.id); throw e; } return { token: t, ...this.pub(a) };
  }
  async login(d, ip) {
    const key = String(d.name || '').normalize('NFKC').trim().toLowerCase().slice(0, 40), pw = String(d.pw || '').slice(0, 100); if (this.hot('n' + key, 10) || this.hot('i' + ip, 200)) throw new Bad('錯太多次了，5 分鐘後再試', 429);
    const a = this.byName.get(key), ok = await checkPw(pw, a && a.pw || DUMMY); if (!a || !a.pw || !ok) { this.miss('n' + key); this.miss('i' + ip); throw new Bad('名字或密碼不對', 401); }
    this.fail.delete('n' + key); return { token: this.open(a), ...this.pub(a) };
  }
  me(d) { const a = this.who(d.token); if (!a) throw new Bad('請重新登入', 401); return this.pub(a); }
  logout(d) { const a = this.who(d.token); if (a) { const h = sha(d.token); this.sess.delete(h); a.sess = a.sess.filter(x => x[0] !== h); this.touch(a); } return {}; }
  async password(d) { const a = this.who(d.token); if (!a) throw new Bad('請重新登入', 401); if (this.hot('p' + a.id, 10)) throw new Bad('錯太多次了，5 分鐘後再試', 429); const n = this.pass(d.next); if (!await checkPw(String(d.pw || ''), a.pw)) { this.miss('p' + a.id); throw new Bad('目前的密碼不對', 403); } a.pw = await hashPw(n); this.kill(a, sha(d.token)); await this.flush(); return {}; }
  // 主持人幫忘記密碼的人重設：給一組臨時密碼，舊的登入全部失效
  async reset(name) { const a = this.byName.get(String(name || '').normalize('NFKC').trim().toLowerCase()); if (!a) return null; const t = Array.from({ length: 8 }, () => 'abcdefghjkmnpqrstuvwxyz23456789'[crypto.randomInt(31)]).join(''); a.pw = await hashPw(t); this.kill(a); this.fail.delete('n' + a.key); await this.flush(); return { name: a.name, pw: t }; }
}
class Bad extends Error { constructor(m, s = 400, k) { super(m); this.status = s; this.k = k; } }
const DUMMY = '00'.repeat(16) + ':' + '00'.repeat(32); // 沒這個帳號也照算一次，看不出名字存不存在
module.exports = { Accounts, FileStore, SupaStore, Bad };
