// =====================================================================
// 牌桌遊戲規則（伺服器和瀏覽器試玩版共用同一份）
// 每個遊戲都有：start 開局、view 給某個座位看的畫面、act 出招、auto 逾時代打、bot 電腦玩家
// t = 牌桌。t.g = 這一局的狀態。t.ask(座位陣列, 毫秒) = 等這些座位出招。
// =====================================================================
const rnd = n => Math.floor(Math.random() * n);
const shuffle = a => { for (let i = a.length - 1; i > 0; i--) { const j = rnd(i + 1); [a[i], a[j]] = [a[j], a[i]]; } return a; };
const rmOne = (a, v) => { const i = a.indexOf(v); if (i < 0) return false; a.splice(i, 1); return true; };
const sum = a => a.reduce((x, y) => x + y, 0);
const num = (a, b) => a - b;
const G = {};

// ---------------------------------------------------------------------
// 撲克牌共用：id = 點數*4 + 花色；點數 0=3 … 7=10 8=J 9=Q 10=K 11=A 12=2；花色 0♣ 1♦ 2♥ 3♠；52 = 鬼牌
// ---------------------------------------------------------------------
const R = c => c >> 2, S = c => c & 3;
const FACE = ['3', '4', '5', '6', '7', '8', '9', '10', 'J', 'Q', 'K', 'A', '2'];
const SUIT = ['♣', '♦', '♥', '♠'];
const cname = c => c === 52 ? '鬼牌' : SUIT[S(c)] + FACE[R(c)];
const pipOf = c => { const r = R(c); return r === 11 ? 1 : r === 12 ? 2 : r + 3; }; // A=1 … K=13
const deck52 = () => shuffle(Array.from({ length: 52 }, (_, i) => i));

// =====================================================================
// 台灣 16 張麻將
// 牌：0-8 萬 9-17 筒 18-26 條 27-30 東南西北 31-33 中發白 34-37 春夏秋冬 38-41 梅蘭竹菊
// =====================================================================
const MJ_NAMES = [...['一', '二', '三', '四', '五', '六', '七', '八', '九'].map(x => x + '萬'), ...['一', '二', '三', '四', '五', '六', '七', '八', '九'].map(x => x + '筒'), ...['一', '二', '三', '四', '五', '六', '七', '八', '九'].map(x => x + '條'), '東', '南', '西', '北', '中', '發', '白', '春', '夏', '秋', '冬', '梅', '蘭', '竹', '菊'];
const WIND = ['東', '南', '西', '北'];
const cnt34 = h => { const c = new Array(34).fill(0); for (const k of h) c[k]++; return c; };
function mjSets(c, n) { // 剩下的牌能不能剛好拆成 n 組
  let i = 0; while (i < 34 && !c[i]) i++;
  if (i === 34) return n === 0; if (n <= 0) return false;
  if (c[i] >= 3) { c[i] -= 3; const ok = mjSets(c, n - 1); c[i] += 3; if (ok) return true; }
  if (i < 27 && i % 9 < 7 && c[i + 1] && c[i + 2]) { c[i]--; c[i + 1]--; c[i + 2]--; const ok = mjSets(c, n - 1); c[i]++; c[i + 1]++; c[i + 2]++; if (ok) return true; }
  return false;
}
function mjWin(c, n) {
  for (let i = 0; i < 34; i++) if (c[i] >= 2) { c[i] -= 2; const ok = mjSets(c, n); c[i] += 2; if (ok) return true; }
  return false;
}
function mjWaits(h, n) { // 聽哪些牌
  const c = cnt34(h), out = [];
  for (let k = 0; k < 34; k++) {
    if (c[k] >= 4) continue;
    if (!c[k]) { const p = k % 9; if (k >= 27) continue; if (!((p > 0 && c[k - 1]) || (p > 1 && c[k - 2]) || (p < 8 && c[k + 1]) || (p < 7 && c[k + 2]))) continue; }
    c[k]++; if (mjWin(c, n)) out.push(k); c[k]--;
  }
  return out;
}
function mjSplits(c, n) { // 所有拆法
  const out = [];
  const go = (sets, pair) => {
    let i = 0; while (i < 34 && !c[i]) i++;
    if (i === 34) { if (sets.length === n) out.push({ pair, sets: sets.slice() }); return; }
    if (sets.length >= n) return;
    if (c[i] >= 3) { c[i] -= 3; sets.push({ t: 'p', k: i }); go(sets, pair); sets.pop(); c[i] += 3; }
    if (i < 27 && i % 9 < 7 && c[i + 1] && c[i + 2]) { c[i]--; c[i + 1]--; c[i + 2]--; sets.push({ t: 'c', k: i }); go(sets, pair); sets.pop(); c[i]++; c[i + 1]++; c[i + 2]++; }
  };
  for (let i = 0; i < 34; i++) if (c[i] >= 2) { c[i] -= 2; go([], i); c[i] += 2; }
  return out;
}
// 向聽數（電腦玩家用）：每門花色先算好並記住結果
const _sm = new Map();
function suitBest(a, honor) {
  const key = (honor ? 'z' : 's') + a.join(''); const hit = _sm.get(key); if (hit) return hit;
  const res = [new Array(6).fill(-1), new Array(6).fill(-1)], c = a.slice(), N = c.length;
  const go = (i, p, m, t) => {
    while (i < N && !c[i]) i++;
    if (i >= N) { if (m <= 5 && t > res[p][m]) res[p][m] = t; return; }
    if (c[i] >= 3 && m < 5) { c[i] -= 3; go(i, p, m + 1, t); c[i] += 3; }
    if (c[i] >= 2) { c[i] -= 2; if (!p) go(i, 1, m, t); if (t < 5) go(i, p, m, t + 1); c[i] += 2; }
    if (!honor) {
      if (i < N - 2 && c[i + 1] && c[i + 2] && m < 5) { c[i]--; c[i + 1]--; c[i + 2]--; go(i, p, m + 1, t); c[i]++; c[i + 1]++; c[i + 2]++; }
      if (i < N - 1 && c[i + 1] && t < 5) { c[i]--; c[i + 1]--; go(i, p, m, t + 1); c[i]++; c[i + 1]++; }
      if (i < N - 2 && c[i + 2] && t < 5) { c[i]--; c[i + 2]--; go(i, p, m, t + 1); c[i]++; c[i + 2]++; }
    }
    const k = c[i]; c[i] = 0; go(i + 1, p, m, t); c[i] = k;
  };
  go(0, 0, 0, 0); if (_sm.size > 40000) _sm.clear(); _sm.set(key, res); return res;
}
function mjShanten(c, need) {
  let st = [new Array(6).fill(-1), new Array(6).fill(-1)]; st[0][0] = 0;
  for (const part of [suitBest(c.slice(0, 9)), suitBest(c.slice(9, 18)), suitBest(c.slice(18, 27)), suitBest(c.slice(27, 34), true)]) {
    const nx = [new Array(6).fill(-1), new Array(6).fill(-1)];
    for (let p = 0; p < 2; p++) for (let m = 0; m < 6; m++) if (st[p][m] >= 0) for (let q = 0; p + q < 2; q++) for (let k = 0; m + k < 6; k++) if (part[q][k] >= 0) nx[p + q][m + k] = Math.max(nx[p + q][m + k], st[p][m] + part[q][k]);
    st = nx;
  }
  let best = 99;
  for (let p = 0; p < 2; p++) for (let m = 0; m < 6; m++) if (st[p][m] >= 0) { const M = Math.min(m, need), T = Math.min(st[p][m] + (m - M), need - M); best = Math.min(best, 2 * (need - M) - T - p); }
  return best;
}
const tileUse = (c, k) => { let v = c[k] * 4; if (k < 27) { const p = k % 9; if (p > 0) v += c[k - 1] ? 3 : 0; if (p < 8) v += c[k + 1] ? 3 : 0; if (p > 1) v += c[k - 2] ? 1.5 : 0; if (p < 7) v += c[k + 2] ? 1.5 : 0; v += 1 - Math.abs(p - 4) * .2; } else v -= .5; return v; };

function mjTai(g, s, o) { // o = {k 胡的牌, zimo, rob, kan, last}
  const conc = g.h[s].slice(); if (!o.zimo) conc.push(o.k);
  const c = cnt34(conc), melds = g.m[s], need = 5 - melds.length;
  const pos = (s - g.dealer + 4) % 4, fl = g.f[s];
  const open = melds.filter(m => m.t !== 'akan').length, base = [];
  const pre = g.h[s].slice(); if (o.zimo) rmOne(pre, o.k);
  const waits = mjWaits(pre, need);
  let sky = 0;
  if (o.first) { if (s === g.dealer) { base.push(['天胡', 24]); sky = 1; } else { base.push(['地胡', 16]); sky = 1; } }
  if (!sky) { if (!open && o.zimo) base.push(['門清一摸三', 3]); else { if (!open) base.push(['門清', 1]); if (o.zimo) base.push(['自摸', 1]); } }
  if (o.kan && o.zimo) base.push(['槓上開花', 1]);
  if (o.rob) base.push(['搶槓', 1]);
  if (o.last) base.push(o.zimo ? ['海底撈月', 1] : ['河底撈魚', 1]);
  for (const off of [34, 38]) { const has = fl.filter(k => k >= off && k < off + 4); if (has.length === 4) base.push(['花槓', 2]); else if (has.includes(off + pos)) base.push(['正花 ' + MJ_NAMES[off + pos], 1]); }
  if (melds.length === 5 && open === 5 && !o.zimo) base.push(['全求人', 2]);
  else if (waits.length === 1) base.push(['獨聽', 1]);
  const all = conc.concat(...melds.map(m => m.t === 'chi' ? [m.k, m.k + 1, m.k + 2] : [m.k, m.k, m.k]));
  const suits = new Set(all.filter(k => k < 27).map(k => Math.floor(k / 9))), hon = all.some(k => k >= 27);
  if (!suits.size) base.push(['字一色', 16]); else if (suits.size === 1) base.push(hon ? ['湊一色', 4] : ['清一色', 8]);
  let best = null;
  for (const sp of mjSplits(c, need)) {
    const tai = base.slice(), sets = sp.sets.map(x => ({ ...x, conc: true }));
    if (!o.zimo) { const inOther = sp.pair === o.k || sets.some(x => x.t === 'c' && o.k >= x.k && o.k <= x.k + 2); if (!inOther) { const w = sets.find(x => x.t === 'p' && x.k === o.k); if (w) w.conc = false; } }
    for (const m of melds) sets.push({ t: m.t === 'chi' ? 'c' : 'p', k: m.k, conc: m.t === 'akan' });
    const P = sets.filter(x => x.t === 'p'), has = k => P.some(x => x.k === k);
    const an = P.filter(x => x.conc).length; if (an === 5) tai.push(['五暗刻', 8]); else if (an === 4) tai.push(['四暗刻', 5]); else if (an === 3) tai.push(['三暗刻', 2]);
    if (P.length === 5) tai.push(['碰碰胡', 4]);
    const dr = [31, 32, 33].filter(has).length, wi = [27, 28, 29, 30].filter(has).length;
    if (dr === 3) tai.push(['大三元', 8]); else if (dr === 2 && sp.pair >= 31) tai.push(['小三元', 4]); else for (const k of [31, 32, 33]) if (has(k)) tai.push([['紅中', '青發', '白板'][k - 31], 1]);
    if (wi === 4) tai.push(['大四喜', 16]); else if (wi === 3 && sp.pair >= 27 && sp.pair <= 30) tai.push(['小四喜', 8]); else { if (has(27 + g.wind)) tai.push([WIND[g.wind] + '風圈', 1]); if (has(27 + pos)) tai.push([WIND[pos] + '風位', 1]); }
    if (!P.length && !hon && !fl.length && !o.zimo && waits.length > 1) tai.push(['平胡', 2]);
    const n = sum(tai.map(x => x[1])); if (!best || n > best.n) best = { n, tai };
  }
  return best || { n: sum(base.map(x => x[1])), tai: base };
}

G.mj = {
  name: '台灣麻將', min: 4, max: 4, fill: 4, secs: 25, BASE: 50, TAI: 20,
  start(t) {
    const m = t.m || (t.m = { dealer: rnd(4), wind: 0, lian: 0, cnt: 0 });
    const wall = []; for (let k = 0; k < 34; k++) wall.push(k, k, k, k); for (let k = 34; k < 42; k++) wall.push(k); shuffle(wall);
    const g = t.g = { wall, dealer: m.dealer, wind: m.wind, lian: m.lian, h: [[], [], [], []], m: [[], [], [], []], f: [[], [], [], []], d: [[], [], [], []], turn: m.dealer, stage: 'turn', draw: -1, last: null, n: 0, kan: false, claims: {}, resp: {} };
    for (let r = 0; r < 4; r++) for (let i = 0; i < 4; i++) { const s = (g.dealer + i) % 4; g.h[s].push(...wall.splice(0, 4)); }
    for (let i = 0; i < 4; i++) { const s = (g.dealer + i) % 4; let again = true; while (again) { again = false; for (let j = 0; j < g.h[s].length; j++) if (g.h[s][j] >= 34) { g.f[s].push(g.h[s][j]); g.h[s][j] = wall.pop(); again = true; } } g.h[s].sort(num); }
    t.log(`${WIND[g.wind]}風圈，${t.nm(g.dealer)} 做莊${g.lian ? `（連 ${g.lian}）` : ''}`);
    this.turn(t, g.dealer, false);
  },
  take(g, s, back) { for (;;) { if (g.wall.length <= 16) return -1; const k = back ? g.wall.pop() : g.wall.shift(); if (k < 34) return k; g.f[s].push(k); back = true; } },
  turn(t, s, back) {
    const g = t.g, k = this.take(g, s, back); g.turn = s; g.stage = 'turn'; g.kan = back;
    if (k < 0) { t.log('流局，莊家連莊'); t.fx('draw'); t.m.lian++; return t.finish([], { t: '流局', x: '牌摸完了，沒有人胡牌' }); }
    g.h[s].push(k); g.draw = k; this.opts(t, s, true); t.ask([s], this.secs * 1000);
  },
  opts(t, s, drew) {
    const g = t.g, c = cnt34(g.h[s]), o = { hu: false, kan: [] };
    if (drew) { o.hu = mjWin(c, 5 - g.m[s].length); if (g.wall.length > 16) { for (let k = 0; k < 34; k++) if (c[k] === 4) o.kan.push(k); for (const m of g.m[s]) if (m.t === 'pon' && c[m.k]) o.kan.push(m.k); } }
    g.o = o;
  },
  hu(t, s, o) {
    const g = t.g, r = mjTai(g, s, o), dl = g.lian, res = [0, 0, 0, 0];
    const pay = (from) => { let n = r.n; if (s === g.dealer || from === g.dealer) n += 1 + 2 * dl; const v = this.BASE + this.TAI * n; res[from] -= v; res[s] += v; };
    if (o.zimo) { for (let i = 0; i < 4; i++) if (i !== s) pay(i); } else { pay(o.from); g.h[s].push(o.k); }
    const tai = r.tai.slice(); if (s === g.dealer || o.from === g.dealer || o.zimo) { if (s === g.dealer || o.from === g.dealer) { tai.push(['莊家', 1]); if (dl) tai.push([`連${dl}拉${dl}`, 2 * dl]); } }
    const n = sum(tai.map(x => x[1]));
    t.fx(o.zimo ? 'zimo' : 'hu', { s }); t.log(`${t.nm(s)} ${o.zimo ? '自摸' : '胡了 ' + t.nm(o.from) + ' 的'}${MJ_NAMES[o.k]}，${n} 台`);
    if (s === g.dealer) t.m.lian++; else { t.m.lian = 0; t.m.dealer = (g.dealer + 1) % 4; t.m.cnt++; if (t.m.cnt % 4 === 0) t.m.wind = (t.m.wind + 1) % 4; }
    g.show = true; g.win = { s, k: o.k, z: o.zimo ? 1 : 0 };
    t.finish(res.map((d, i) => ({ s: i, d })), { t: `${t.nm(s)} ${o.zimo ? '自摸' : '胡牌'}`, x: `${n} 台（底 ${this.BASE}，每台 ${this.TAI}）`, tai, w: s });
  },
  next(t, s) { this.turn(t, (s + 1) % 4, false); },
  discard(t, s, k) {
    const g = t.g; rmOne(g.h[s], k); g.h[s].sort(num); g.d[s].push(k); g.last = { s, k }; g.draw = -1; g.n++; t.fx('tile', { s });
    const cl = {}; let any = false;
    for (let i = 1; i < 4; i++) {
      const q = (s + i) % 4, c = cnt34(g.h[q]), o = {}; const have = c[k];
      c[k]++; if (mjWin(c, 5 - g.m[q].length)) o.hu = 1; c[k]--;
      if (have >= 2) o.pon = 1; if (have >= 3 && g.wall.length > 16) o.kan = 1;
      if (i === 1 && k < 27) { const p = k % 9, ch = []; if (p > 1 && c[k - 2] && c[k - 1]) ch.push(k - 2); if (p > 0 && p < 8 && c[k - 1] && c[k + 1]) ch.push(k - 1); if (p < 7 && c[k + 1] && c[k + 2]) ch.push(k); if (ch.length) o.chi = ch; }
      if (Object.keys(o).length) { cl[q] = o; any = true; }
    }
    if (!any) return this.next(t, s);
    g.stage = 'claim'; g.claims = cl; g.resp = {}; g.rob = null; t.ask(Object.keys(cl).map(Number), 10000);
  },
  resolve(t) {
    const g = t.g, from = g.last.s, dist = q => (q - from + 4) % 4, rank = (q, a) => a === 'hu' ? 100 - dist(q) : a === 'pon' || a === 'kan' ? 50 : a === 'chi' ? 10 : 0;
    let best = null; for (const q in g.resp) { const v = rank(+q, g.resp[q].a); if (v && (!best || v > best.v)) best = { q: +q, v, r: g.resp[q] }; }
    for (const q in g.claims) if (!(q in g.resp)) { const o = g.claims[q], v = o.hu ? rank(+q, 'hu') : o.pon || o.kan ? 50 : 10; if (!best || v > best.v) return; }
    t.unask();
    if (!best) { if (g.rob) { const { s, k } = g.rob; g.rob = null; return this.doBkan(t, s, k); } return this.next(t, from); }
    const { q, r } = best, k = g.last.k;
    if (r.a === 'hu') { const rob = !!g.rob; if (rob) { rmOne(g.h[g.rob.s], k); } else g.d[from].pop(); return this.hu(t, q, { k, from, rob, last: g.wall.length <= 16 }); }
    g.d[from].pop();
    if (r.a === 'chi') { for (let i = 0; i < 3; i++) if (r.k + i !== k) rmOne(g.h[q], r.k + i); g.m[q].push({ t: 'chi', k: r.k, c: k }); t.log(`${t.nm(q)} 吃 ${MJ_NAMES[k]}`); }
    else { const n = r.a === 'kan' ? 3 : 2; for (let i = 0; i < n; i++) rmOne(g.h[q], k); g.m[q].push({ t: r.a, k, from }); t.log(`${t.nm(q)} ${r.a === 'kan' ? '槓' : '碰'} ${MJ_NAMES[k]}`); }
    t.fx(r.a, { s: q }); g.claims = {}; g.n += 10;
    if (r.a === 'kan') return this.turn(t, q, true);
    g.turn = q; g.stage = 'turn'; g.draw = -1; g.kan = false; this.opts(t, q, false); t.ask([q], this.secs * 1000);
  },
  doBkan(t, s, k) { const g = t.g; rmOne(g.h[s], k); const m = g.m[s].find(x => x.t === 'pon' && x.k === k); if (m) m.t = 'bkan'; g.h[s].sort(num); g.n += 10; this.turn(t, s, true); },
  act(t, s, a) {
    const g = t.g;
    if (g.stage === 'claim') {
      const o = g.claims[s]; if (!o || s in g.resp) return false;
      if (a.a !== 'pass' && !o[a.a]) return false; if (a.a === 'chi' && !o.chi.includes(a.k)) return false;
      g.resp[s] = { a: a.a, k: a.k }; t.answered(s); this.resolve(t); return true;
    }
    if (s !== g.turn) return false;
    if (a.a === 'hu') { if (!g.o.hu) return false; t.unask(); this.hu(t, s, { k: g.draw, zimo: true, kan: g.kan, first: g.n < 4 && !g.d[s].length && !g.m[s].length && g.n < 10 && !g.m.some(m => m.length), last: g.wall.length <= 16 }); return true; }
    if (a.a === 'kan') {
      if (!g.o.kan.includes(a.k)) return false; t.unask(); const c = g.h[s].filter(x => x === a.k).length; t.fx('kan', { s });
      if (c === 4) { for (let i = 0; i < 4; i++) rmOne(g.h[s], a.k); g.h[s].sort(num); g.m[s].push({ t: 'akan', k: a.k }); g.n += 10; t.log(`${t.nm(s)} 暗槓`); this.turn(t, s, true); return true; }
      t.log(`${t.nm(s)} 加槓 ${MJ_NAMES[a.k]}`); const cl = {};
      for (let i = 1; i < 4; i++) { const q = (s + i) % 4, cc = cnt34(g.h[q]); cc[a.k]++; if (mjWin(cc, 5 - g.m[q].length)) cl[q] = { hu: 1 }; }
      if (Object.keys(cl).length) { g.stage = 'claim'; g.claims = cl; g.resp = {}; g.rob = { s, k: a.k }; g.last = { s, k: a.k }; t.ask(Object.keys(cl).map(Number), 10000); return true; }
      this.doBkan(t, s, a.k); return true;
    }
    if (a.a === 'd') { if (!g.h[s].includes(a.k)) return false; t.unask(); this.discard(t, s, a.k); return true; }
    return false;
  },
  auto(t, s) { const g = t.g; if (g.stage === 'claim') return { a: 'pass' }; return { a: 'd', k: g.draw >= 0 ? g.draw : g.h[s][g.h[s].length - 1] }; },
  bot(t, s) {
    const g = t.g, need = 5 - g.m[s].length;
    if (g.stage === 'claim') {
      const o = g.claims[s], k = g.last.k; if (o.hu) return { a: 'hu' };
      const c = cnt34(g.h[s]), now = mjShanten(c, need), cand = [];
      const after = (rm) => { for (const x of rm) c[x]--; let b = 99; for (let i = 0; i < 34; i++) if (c[i]) { c[i]--; b = Math.min(b, mjShanten(c, need - 1)); c[i]++; } for (const x of rm) c[x]++; return b; };
      if (o.pon) cand.push([after([k, k]) - (k >= 27 ? .5 : 0), { a: 'pon' }]);
      if (o.chi) for (const st of o.chi) cand.push([after([st, st + 1, st + 2].filter(x => x !== k)), { a: 'chi', k: st }]);
      cand.sort((a, b) => a[0] - b[0]); if (cand.length && cand[0][0] < now && (now <= 3 || Math.random() < .5)) return cand[0][1];
      return { a: 'pass' };
    }
    if (g.o.hu) return { a: 'hu' }; if (g.o.kan.length) return { a: 'kan', k: g.o.kan[0] };
    const c = cnt34(g.h[s]); let best = null;
    for (const k of new Set(g.h[s])) { c[k]--; const v = mjShanten(c, need) * 100; c[k]++; const w = v + tileUse(c, k); if (!best || w < best.w) best = { w, k }; }
    return { a: 'd', k: best.k };
  },
  view(t, s) {
    const g = t.g, v = { dealer: g.dealer, wind: g.wind, lian: g.lian, left: Math.max(0, g.wall.length - 16), stage: g.stage, trn: g.turn, last: g.last && g.stage === 'claim' ? g.last : g.last && g.d[g.last.s].length && g.d[g.last.s][g.d[g.last.s].length - 1] === g.last.k ? g.last : null, m: g.m.map(a => a.map(x => x.t === 'akan' && !g.show ? { t: 'akan', k: -1 } : x)), f: g.f, d: g.d, hn: g.h.map(h => h.length) };
    if (g.m[s]) v.m[s] = g.m[s];
    if (g.show) { v.show = g.h; v.win = g.win; }
    if (s >= 0) { const h = g.h[s].slice(); if (g.turn === s && g.draw >= 0 && !g.show) { rmOne(h, g.draw); v.dr = g.draw; } v.h = h.sort(num); if (t.pend[s]) { if (g.stage === 'claim') v.cl = g.claims[s]; else { v.o = g.o; } } }
    return v;
  }
};

// =====================================================================
// UNO：id = 顏色*13 + 值（0-9、10 禁止、11 迴轉、12 +2），52 萬用、53 萬用 +4
// =====================================================================
const uVal = k => k >= 52 ? k : k % 13, uCol = k => k >= 52 ? 4 : Math.floor(k / 13), UCOL = ['紅', '黃', '綠', '藍'];
const uPts = k => k >= 52 ? 50 : uVal(k) >= 10 ? 20 : uVal(k);
G.uno = {
  name: 'UNO', min: 2, max: 8, fill: 4, secs: 18,
  start(t) {
    const d = []; for (let c = 0; c < 4; c++) { d.push(c * 13); for (let v = 1; v < 13; v++) d.push(c * 13 + v, c * 13 + v); } d.push(52, 52, 52, 52, 53, 53, 53, 53); shuffle(d);
    const g = t.g = { deck: d, pile: [], h: {}, in: t.ins.slice(), dir: 1, stack: 0, drew: -1, uno: null };
    for (const s of g.in) g.h[s] = d.splice(0, 7);
    let i = d.findIndex(k => k < 52 && uVal(k) < 10); g.pile.push(d.splice(i, 1)[0]); g.col = uCol(g.pile[0]);
    g.i = rnd(g.in.length); this.turn(t);
  },
  top: g => g.pile[g.pile.length - 1],
  can(g, k) { const top = this.top(g); if (g.stack) return k === 53 || (uVal(k) === 12 && k < 52 && uVal(top) === 12); return k >= 52 || uCol(k) === g.col || (top < 52 && uVal(k) === uVal(top)); },
  give(g, s, n) { for (let i = 0; i < n; i++) { if (!g.deck.length) { const top = g.pile.pop(); g.deck = shuffle(g.pile); g.pile = [top]; } if (g.deck.length) g.h[s].push(g.deck.pop()); } },
  turn(t) { const g = t.g; g.drew = -1; t.ask([g.in[g.i]], this.secs * 1000); },
  step(g, n = 1) { const N = g.in.length; g.i = ((g.i + g.dir * n) % N + N) % N; },
  act(t, s, a) {
    const g = t.g;
    if (a.a === 'uno') { if (g.uno && g.uno.s === s) { g.uno = null; t.fx('uno', { s }); t.log(`${t.nm(s)} 喊了 UNO！`); return true; } if (g.h[s] && g.h[s].length === 2 && g.in[g.i] === s && !g.pre) { g.pre = s; t.fx('uno', { s }); t.log(`${t.nm(s)} 喊了 UNO！`); return true; } return false; }
    if (a.a === 'catch') { if (!g.uno || g.uno.s === s || !g.in.includes(s) || t.now() - g.uno.at < 700) return false; const q = g.uno.s; g.uno = null; this.give(g, q, 2); t.fx('catch', { s: q }); t.log(`${t.nm(s)} 抓到 ${t.nm(q)} 沒喊 UNO，罰抽 2 張`); return true; }
    if (g.in[g.i] !== s) return false;
    if (a.a === 'p') {
      if (!g.h[s].includes(a.k) || !this.can(g, a.k) || (g.drew >= 0 && a.k !== g.drew)) return false; if (a.k >= 52 && !(a.c >= 0 && a.c < 4)) return false;
      t.unask(); if (g.uno) g.uno = null; rmOne(g.h[s], a.k); g.pile.push(a.k); g.col = a.k >= 52 ? a.c : uCol(a.k); t.fx('card', { s });
      const v = uVal(a.k); let n = 1;
      if (v === 10) { n = 2; t.fx('skip'); } else if (v === 11) { g.dir = -g.dir; if (g.in.length === 2) n = 2; t.fx('rev'); } else if (v === 12 && a.k < 52) { g.stack += 2; } else if (a.k === 53) g.stack += 4;
      if (!g.h[s].length) return this.end(t, s), true;
      if (g.h[s].length === 1) { if (g.pre === s) g.pre = null; else { g.uno = { s, at: t.now(), call: t.now() + 500 + rnd(2600), hit: t.now() + 3500 + rnd(3000) }; } }
      g.pre = null; this.step(g, n); this.turn(t); return true;
    }
    if (a.a === 'dr') {
      if (g.drew >= 0) return false; t.unask(); g.pre = null; if (g.uno) g.uno = null;
      if (g.stack) { this.give(g, s, g.stack); t.log(`${t.nm(s)} 抽了 ${g.stack} 張`); t.fx('pen', { s, n: g.stack }); g.stack = 0; this.step(g); this.turn(t); return true; }
      this.give(g, s, 1); t.fx('draw1', { s }); const k = g.h[s][g.h[s].length - 1]; if (this.can(g, k)) { g.drew = k; t.ask([s], 12000); } else { this.step(g); this.turn(t); } return true;
    }
    if (a.a === 'ps') { if (g.drew < 0) return false; t.unask(); this.step(g); this.turn(t); return true; }
    return false;
  },
  tick(t, now) { // 電腦喊 UNO、電腦抓人
    const g = t.g; if (!g.uno) return; const s = g.uno.s;
    if (t.isBot(s) && now > g.uno.call) this.act(t, s, { a: 'uno' }), t.push();
    else if (!t.isBot(s) && now > g.uno.hit) { const b = g.in.filter(x => x !== s && t.isBot(x)); if (b.length && Math.random() < .6) { this.act(t, b[rnd(b.length)], { a: 'catch' }); t.push(); } else g.uno.hit = 1e15; }
  },
  end(t, s) { const g = t.g; let tot = 0; const res = []; for (const q of g.in) if (q !== s) { const p = sum(g.h[q].map(uPts)) * 2; tot += p; res.push({ s: q, d: -p, n: `剩 ${g.h[q].length} 張` }); } res.unshift({ s, d: tot, n: '出完了' }); g.show = true; t.log(`${t.nm(s)} 出完了！`); t.finish(res, { t: `${t.nm(s)} 贏了`, x: '數字牌算點數、功能牌 20、萬用牌 50，籌碼是點數的兩倍', w: s }); },
  auto(t, s) { const g = t.g; return g.drew >= 0 ? { a: 'ps' } : { a: 'dr' }; },
  bot(t, s) {
    const g = t.g; if (g.drew >= 0) return this.mk(g, s, g.drew);
    const ok = g.h[s].filter(k => this.can(g, k)); if (!ok.length) return { a: 'dr' };
    ok.sort((a, b) => (a >= 52) - (b >= 52) || uPts(b) - uPts(a)); return this.mk(g, s, ok[0]);
  },
  mk(g, s, k) { const n = [0, 0, 0, 0]; for (const x of g.h[s]) if (x < 52) n[uCol(x)]++; return { a: 'p', k, c: k >= 52 ? n.indexOf(Math.max(...n)) : undefined }; },
  view(t, s) {
    const g = t.g, v = { in: g.in, n: g.in.map(q => g.h[q].length), top: this.top(g), col: g.col, dir: g.dir, stack: g.stack, deck: g.deck.length, uno: g.uno ? g.uno.s : -1, trn: g.in[g.i] };
    if (g.show) v.show = g.h; if (g.h[s]) { v.h = g.h[s].slice().sort(num); if (g.in[g.i] === s && !g.show) { v.ok = [...new Set(g.h[s].filter(k => g.drew >= 0 ? k === g.drew : this.can(g, k)))]; v.drew = g.drew; } v.pre = g.pre === s ? 1 : 0; } return v;
  }
};

// =====================================================================
// 大老二（台灣玩法：♠>♥>♦>♣，鐵支和同花順可以壓任何牌型）
// =====================================================================
function b2combo(cs) {
  const c = cs.slice().sort(num), n = c.length; if (n === 1) return { n: 1, k: 0, p: c[0], t: '單張' };
  if (n === 2) return R(c[0]) === R(c[1]) ? { n: 2, k: 0, p: c[1], t: '一對' } : null; if (n !== 5) return null;
  const m = {}; for (const x of c) (m[R(x)] = m[R(x)] || []).push(x); const gs = Object.values(m).sort((a, b) => b.length - a.length);
  if (gs[0].length === 4) return { n: 5, k: 3, p: R(gs[0][0]) * 4, t: '鐵支' }; if (gs[0].length === 3 && gs[1].length === 2) return { n: 5, k: 2, p: R(gs[0][0]) * 4, t: '葫蘆' };
  if (gs.length !== 5) return null; const v = c.map(x => pipOf(x)).sort(num); let st = 0;
  if (v[4] - v[0] === 4) st = v[0]; else if (v[0] === 1 && v[1] === 10 && v[4] === 13) st = 10; if (!st) return null;
  const hi = st === 10 ? 1 : st === 2 ? 2 : st + 4, hc = c.find(x => pipOf(x) === hi), p = (st === 2 ? 20 : st === 1 ? 0 : st) * 4 + S(hc);
  const fl = c.every(x => S(x) === S(c[0])); return { n: 5, k: fl ? 4 : 1, p, t: fl ? '同花順' : '順子' };
}
const b2beats = (a, b) => { if (!a) return false; if (!b) return true; if (a.n === 5 && a.k >= 3 && !(b.n === 5 && b.k >= 3)) return true; if (a.n !== b.n) return false; if (a.n < 5) return a.p > b.p; if (a.k === b.k) return a.p > b.p; return a.k >= 3 && a.k > b.k; };
function b2all(h, prev) { // 所有合法出法，由小到大
  const out = [], by = {}; for (const c of h.slice().sort(num)) (by[R(c)] = by[R(c)] || []).push(c);
  const add = cs => { const k = b2combo(cs); if (k && b2beats(k, prev)) out.push({ cs, k }); };
  if (!prev || prev.n === 1) for (const c of h) add([c]);
  if (!prev || prev.n === 2) for (const r in by) for (let i = 0; i < by[r].length; i++) for (let j = i + 1; j < by[r].length; j++) add([by[r][i], by[r][j]]);
  if (h.length >= 5) {
    const pip = {}; for (const c of h) (pip[pipOf(c)] = pip[pipOf(c)] || []).push(c);
    for (let st = 1; st <= 10; st++) { const need = [0, 1, 2, 3, 4].map(i => pip[st + i === 14 ? 1 : st + i]); if (need.some(x => !x)) continue; const hi = st === 2 ? 0 : 4; for (const last of need[hi]) add(need.map((x, i) => i === hi ? last : x.slice().sort(num)[0])); for (let s = 0; s < 4; s++) { const f = need.map(x => x.find(c => S(c) === s)); if (f.every(x => x !== undefined)) add(f); } }
    for (const r in by) { if (by[r].length >= 3) for (const q in by) if (q !== r && by[q].length >= 2) add([...by[r].slice(0, 3), ...by[q].slice(0, 2)]); if (by[r].length === 4) { const o = h.filter(c => R(c) !== +r).sort(num)[0]; if (o !== undefined) add([...by[r], o]); } }
  }
  return out.sort((a, b) => (a.k.k >= 3) - (b.k.k >= 3) || a.k.k - b.k.k || a.k.p - b.k.p);
}
G.big2 = {
  name: '大老二', min: 4, max: 4, fill: 4, secs: 25,
  start(t) { const d = deck52(), g = t.g = { in: t.ins.slice(), h: {}, prev: null, by: -1, pass: 0, pl: {}, first: true }; g.in.forEach((s, i) => { g.h[s] = d.slice(i * 13, i * 13 + 13).sort(num); }); g.i = g.in.findIndex(s => g.h[s].includes(0)); t.log(`${t.nm(g.in[g.i])} 有梅花 3，先出`); t.ask([g.in[g.i]], this.secs * 1000); },
  next(t) { const g = t.g; g.i = (g.i + 1) % g.in.length; const s = g.in[g.i]; if (s === g.by) { g.prev = null; g.pl = {}; g.by = -1; } else delete g.pl[s]; t.ask([s], this.secs * 1000); },
  act(t, s, a) {
    const g = t.g; if (g.in[g.i] !== s) return false;
    if (a.a === 'ps') { if (!g.prev) return false; t.unask(); g.pl[s] = 'pass'; t.fx('pass', { s }); this.next(t); return true; }
    if (a.a !== 'p' || !Array.isArray(a.c) || new Set(a.c).size !== a.c.length || !a.c.every(c => g.h[s].includes(c))) return false;
    const k = b2combo(a.c); if (!k || !b2beats(k, g.prev) || (g.first && !a.c.includes(0))) return false;
    t.unask(); g.first = false; a.c.forEach(c => rmOne(g.h[s], c)); g.prev = k; g.by = s; g.pl[s] = a.c.slice().sort(num); t.fx(k.k >= 3 ? 'boom' : 'card', { s }); if (k.k >= 3) t.log(`${t.nm(s)} 出了${k.t}！`);
    if (!g.h[s].length) {
      const res = []; let tot = 0; for (const q of g.in) if (q !== s) { const n = g.h[q].length, tw = g.h[q].filter(c => R(c) === 12).length; let p = n * 10; if (n >= 10) p *= 2; p *= 2 ** tw; tot += p; res.push({ s: q, d: -p, n: `剩 ${n} 張${n >= 10 ? '，加倍' : ''}${tw ? `，${tw} 張老二` : ''}` }); }
      res.unshift({ s, d: tot, n: '出完了' }); g.show = true; t.log(`${t.nm(s)} 出完了！`); t.finish(res, { t: `${t.nm(s)} 贏了`, x: '剩一張賠 10，剩 10 張以上加倍，每張老二再加倍', w: s }); return true;
    }
    if (g.h[s].length === 1) t.log(`${t.nm(s)} 剩最後一張！`); this.next(t); return true;
  },
  auto(t, s) { const g = t.g; if (g.prev) return { a: 'ps' }; return this.bot(t, s); },
  bot(t, s) {
    const g = t.g; let L = b2all(g.h[s], g.prev); if (g.first) L = L.filter(x => x.cs.includes(0)); if (!L.length) return { a: 'ps' };
    const danger = g.in.some(q => q !== s && g.h[q].length <= 3), h = g.h[s];
    if (!g.prev) { const five = L.filter(x => x.k.n === 5 && x.k.k < 3), two = L.filter(x => x.k.n === 2 && x.k.p < 44), one = L.filter(x => x.k.n === 1); if (five.length) return { a: 'p', c: five[0].cs }; if (two.length && (Math.random() < .7 || danger)) return { a: 'p', c: two[0].cs }; if (danger && one.length) return { a: 'p', c: one[one.length - 1].cs }; return { a: 'p', c: L[0].cs }; }
    const cheap = L.filter(x => { if (x.k.k >= 3) return danger || h.length <= 7; if (x.k.n === 1) { const mates = h.filter(c => R(c) === R(x.cs[0])).length; if (mates > 1 && !danger && R(x.cs[0]) < 11) return false; } if (R(x.cs[0]) === 12 && h.length > 6 && !danger) return Math.random() < .25; return true; });
    if (!cheap.length) return { a: 'ps' }; return { a: 'p', c: (danger && g.prev.n === 1 ? cheap[cheap.length - 1] : cheap[0]).cs };
  },
  view(t, s) { const g = t.g, v = { in: g.in, n: g.in.map(q => g.h[q].length), pl: g.pl, prev: g.prev, by: g.by, first: g.first ? 1 : 0, trn: g.in[g.i] }; if (g.show) v.show = g.h; if (g.h[s]) v.h = g.h[s]; return v; }
};

// =====================================================================
// 德州撲克（盲注 10/20，每局最多帶 2000）
// =====================================================================
const hv = c => R(c) === 12 ? 2 : R(c) + 3;
function eval5(c) {
  const v = c.map(hv).sort((a, b) => b - a), fl = c.every(x => S(x) === S(c[0])), m = {}; for (const x of v) m[x] = (m[x] || 0) + 1;
  const g = Object.entries(m).map(([k, n]) => [n, +k]).sort((a, b) => b[0] - a[0] || b[1] - a[1]); let st = 0;
  if (g.length === 5) { if (v[0] - v[4] === 4) st = v[0]; else if (v[0] === 14 && v[1] === 5) st = 5; }
  let cat, k; if (st && fl) { cat = 8; k = [st]; } else if (g[0][0] === 4) { cat = 7; k = g.map(x => x[1]); } else if (g[0][0] === 3 && g[1][0] === 2) { cat = 6; k = g.map(x => x[1]); } else if (fl) { cat = 5; k = v; } else if (st) { cat = 4; k = [st]; } else if (g[0][0] === 3) { cat = 3; k = g.map(x => x[1]); } else if (g[0][0] === 2 && g[1][0] === 2) { cat = 2; k = g.map(x => x[1]); } else if (g[0][0] === 2) { cat = 1; k = g.map(x => x[1]); } else { cat = 0; k = v; }
  let p = cat; for (let i = 0; i < 5; i++) p = p * 15 + (k[i] || 0); return p;
}
const HN = ['高牌', '一對', '兩對', '三條', '順子', '同花', '葫蘆', '四條', '同花順'], catOf = p => Math.floor(p / 15 ** 5);
function evalBest(cs) { let best = 0, pick = cs; const n = cs.length; if (n < 5) return { p: 0, pick }; const go = (i, a) => { if (a.length === 5) { const p = eval5(a); if (p > best) { best = p; pick = a.slice(); } return; } if (n - i < 5 - a.length) return; for (let j = i; j < n; j++) { a.push(cs[j]); go(j + 1, a); a.pop(); } }; go(0, []); return { p: best, pick }; }
G.holdem = {
  name: '德州撲克', min: 2, max: 8, fill: 5, secs: 25,
  start(t) {
    const d = deck52(), g = t.g = { in: t.ins.slice(), deck: d, bd: [], h: {}, bet: {}, tot: {}, st: {}, fold: {}, cur: 20, minR: 20, street: 0, said: {} };
    for (const s of g.in) { g.st[s] = Math.min(2000, Math.max(40, t.chips(s))); g.h[s] = [d.pop(), d.pop()]; g.bet[s] = 0; g.tot[s] = 0; }
    t.m = t.m || { btn: -1 }; const n = g.in.length; t.m.btn = (t.m.btn + 1) % n; g.btn = t.m.btn; const sb = n === 2 ? g.btn : (g.btn + 1) % n, bb = (sb + 1) % n; this.put(g, g.in[sb], 10); this.put(g, g.in[bb], 20); g.said[g.in[sb]] = '小盲 10'; g.said[g.in[bb]] = '大盲 20';
    g.q = []; for (let i = 1; i <= n; i++) g.q.push(g.in[(bb + i) % n]); this.nextAct(t);
  },
  put(g, s, n) { n = Math.min(n, g.st[s]); g.st[s] -= n; g.bet[s] += n; g.tot[s] += n; return n; },
  live: g => g.in.filter(s => !g.fold[s]),
  nextAct(t) {
    const g = t.g, L = this.live(g); if (L.length === 1) return this.end(t);
    while (g.q.length) { const s = g.q[0]; if (g.fold[s] || !g.st[s]) { g.q.shift(); continue; } const others = L.filter(x => x !== s && g.st[x] > 0); if (!others.length && g.bet[s] >= g.cur) { g.q.shift(); continue; } g.turn = s; t.ask([s], this.secs * 1000); return; }
    for (const s of g.in) g.bet[s] = 0; g.cur = 0; g.minR = 20; g.turn = -1; if (g.street === 3) return this.end(t);
    g.street++; g.deck.pop(); g.bd.push(...(g.street === 1 ? [g.deck.pop(), g.deck.pop(), g.deck.pop()] : [g.deck.pop()])); g.said = {}; t.fx('deal');
    const n = g.in.length; g.q = []; for (let i = 1; i <= n; i++) g.q.push(g.in[(g.btn + i) % n]); const can = L.filter(s => g.st[s] > 0); if (can.length < 2) { g.q = []; t.push(); return t.later(1300, () => this.nextAct(t)); } this.nextAct(t);
  },
  act(t, s, a) {
    const g = t.g; if (g.turn !== s) return false; const need = g.cur - g.bet[s];
    if (a.a === 'f') { t.unask(); g.fold[s] = 1; g.said[s] = '蓋牌'; t.fx('pass', { s }); }
    else if (a.a === 'c') { t.unask(); const n = this.put(g, s, need); g.said[s] = need <= 0 ? '過牌' : g.st[s] ? `跟 ${n}` : '全下'; t.fx(need > 0 ? 'chip' : 'pass', { s }); }
    else if (a.a === 'r') { let to = Math.floor(a.n); if (!(to > g.cur)) return false; const max = g.bet[s] + g.st[s]; if (to > max) to = max; if (to < g.cur + g.minR && to !== max) return false; t.unask(); const up = to - g.cur; this.put(g, s, to - g.bet[s]); if (up >= g.minR) g.minR = up; g.cur = Math.max(g.cur, to); g.said[s] = g.st[s] ? `加到 ${to}` : '全下！'; t.fx(g.st[s] ? 'chip' : 'boom', { s }); const i = g.in.indexOf(s), n = g.in.length; g.q = [s]; for (let j = 1; j < n; j++) g.q.push(g.in[(i + j) % n]); }
    else return false;
    g.q.shift(); this.nextAct(t); return true;
  },
  end(t) {
    const g = t.g, L = this.live(g), win = {}; let title, note = {}; g.turn = -1;
    if (L.length === 1) { const pot = sum(Object.values(g.tot)); win[L[0]] = pot; title = `${t.nm(L[0])} 收下底池`; note[L[0]] = '其他人都蓋牌'; }
    else {
      g.show = {}; const sc = {}; for (const s of L) { const e = evalBest([...g.h[s], ...g.bd]); sc[s] = e.p; g.show[s] = 1; note[s] = HN[catOf(e.p)]; if (!g.pick || e.p > g.pick.p) g.pick = { p: e.p, c: e.pick }; }
      const lv = [...new Set(g.in.map(s => g.tot[s]))].filter(x => x > 0).sort(num); let prev = 0;
      for (const l of lv) { const pot = sum(g.in.map(s => Math.max(0, Math.min(g.tot[s], l) - prev))), el = L.filter(s => g.tot[s] >= l); if (el.length) { const mx = Math.max(...el.map(s => sc[s])), ws = el.filter(s => sc[s] === mx); ws.forEach((s, i) => { win[s] = (win[s] || 0) + Math.floor(pot / ws.length) + (i < pot % ws.length ? 1 : 0); }); } else { const last = g.in.filter(s => g.tot[s] >= l); for (const s of last) win[s] = (win[s] || 0) + (l - prev); } prev = l; }
      const mx = Math.max(...L.map(s => sc[s])), ws = L.filter(s => sc[s] === mx); title = `${ws.map(s => t.nm(s)).join('、')} 以${HN[catOf(mx)]}獲勝`;
    }
    t.log(title); t.finish(g.in.map(s => ({ s, d: (win[s] || 0) - g.tot[s], n: note[s] || (g.fold[s] ? '蓋牌' : '') })).sort((a, b) => b.d - a.d), { t: title, x: '盲注 10 / 20' });
  },
  auto(t, s) { const g = t.g; return g.cur > g.bet[s] ? { a: 'f' } : { a: 'c' }; },
  bot(t, s) {
    const g = t.g, need = g.cur - g.bet[s], pot = sum(Object.values(g.tot)), [a, b] = g.h[s].map(hv).sort((x, y) => y - x); let q;
    if (!g.bd.length) { q = a === b ? .5 + a / 28 : (a + b) / 40 + (S(g.h[s][0]) === S(g.h[s][1]) ? .06 : 0) + (a - b < 3 ? .05 : 0); }
    else { const e = evalBest([...g.h[s], ...g.bd]), bdc = g.bd.length >= 5 ? catOf(evalBest(g.bd).p) : 0, c = catOf(e.p); q = [.18, .48, .72, .82, .9, .93, .97, 1, 1][c] - (bdc >= c ? .3 : 0); if (c === 1 && Math.max(...g.bd.map(hv)) > a) q -= .1; }
    q += Math.random() * .16 - .08; const odds = need / (pot + need || 1);
    if (need <= 0) { if (q > .66 && Math.random() < .7) return { a: 'r', n: g.cur + Math.max(g.minR, Math.floor(pot * (.4 + Math.random() * .4) / 10) * 10) }; return { a: 'c' }; }
    if (q > .85 && Math.random() < .6) return { a: 'r', n: g.cur + Math.max(g.minR, Math.floor(pot * .7 / 10) * 10) };
    return q > odds + .22 || need <= 20 && q > .3 ? { a: 'c' } : { a: 'f' };
  },
  view(t, s) { const g = t.g, v = { in: g.in, bd: g.bd, st: g.in.map(q => g.st[q]), bet: g.in.map(q => g.bet[q]), fold: g.in.map(q => g.fold[q] ? 1 : 0), said: g.said, btn: g.in[g.btn], pot: sum(Object.values(g.tot)), trn: g.turn, hs: {} }; if (g.show) { for (const q in g.show) v.hs[q] = g.h[q]; v.pick = g.pick && g.pick.c; } if (g.h[s]) { v.h = g.h[s]; if (g.bd.length) v.hn = HN[catOf(evalBest([...g.h[s], ...g.bd]).p)]; if (g.turn === s) v.o = { need: Math.min(g.st[s], g.cur - g.bet[s]), min: Math.min(g.cur + g.minR, g.bet[s] + g.st[s]), max: g.bet[s] + g.st[s], cur: g.cur }; } return v; }
};

// =====================================================================
// 21 點（和莊家對賭）
// =====================================================================
const bjv = h => { let n = 0, a = 0; for (const c of h) { const p = pipOf(c); n += p > 10 ? 10 : p === 1 ? 11 : p; if (p === 1) a++; } while (n > 21 && a) { n -= 10; a--; } return n; };
const bjsoft = h => { let n = 0; for (const c of h) { const p = pipOf(c); n += p > 10 ? 10 : p; } return h.some(c => pipOf(c) === 1) && n + 10 <= 21; };
G.bj = {
  name: '21 點', min: 1, max: 6, fill: 1, secs: 18,
  start(t) { const g = t.g = { in: t.ins.slice(), deck: shuffle([...deck52(), ...deck52(), ...deck52()]), h: {}, bet: {}, st: {}, dh: [], stage: 'bet', turn: -1 }; t.ask(g.in, 15000); },
  act(t, s, a) {
    const g = t.g;
    if (g.stage === 'bet') { if (a.a !== 'bet' || g.bet[s] || !g.in.includes(s) || ![20, 50, 100, 200, 500].includes(a.n)) return false; g.bet[s] = a.n; t.answered(s); t.fx('chip', { s }); if (g.in.every(q => g.bet[q])) { t.unask(); g.stage = 'play'; for (let i = 0; i < 2; i++) { for (const q of g.in) (g.h[q] = g.h[q] || []).push(g.deck.pop()); g.dh.push(g.deck.pop()); } t.fx('deal'); g.i = -1; this.next(t); } return true; }
    if (g.turn !== s) return false; const h = g.h[s];
    if (a.a === 'st') { t.unask(); g.st[s] = '停牌'; this.next(t); return true; }
    if (a.a === 'hit' || (a.a === 'dbl' && h.length === 2)) { t.unask(); h.push(g.deck.pop()); t.fx('card', { s }); if (a.a === 'dbl') { g.bet[s] *= 2; g.st[s] = '雙倍'; } const v = bjv(h); if (v > 21) { g.st[s] = '爆了'; t.fx('bust', { s }); this.next(t); } else if (h.length >= 5) { g.st[s] = '過五關'; this.next(t); } else if (v === 21 || a.a === 'dbl') { this.next(t); } else t.ask([s], this.secs * 1000); return true; }
    return false;
  },
  next(t) { const g = t.g; for (g.i++; g.i < g.in.length; g.i++) { const s = g.in[g.i]; if (bjv(g.h[s]) === 21 && g.h[s].length === 2) { g.st[s] = '黑傑克'; continue; } g.turn = s; t.ask([s], this.secs * 1000); return; } g.turn = -1; g.open = true; t.push(); t.later(900, () => this.dealer(t)); },
  dealer(t) { const g = t.g; const alive = g.in.some(s => !['爆了', '過五關', '黑傑克'].includes(g.st[s])); if (alive && bjv(g.dh) < 17) { g.dh.push(g.deck.pop()); t.fx('card'); t.push(); return t.later(900, () => this.dealer(t)); } this.end(t); },
  end(t) {
    const g = t.g, d = bjv(g.dh), dbj = d === 21 && g.dh.length === 2; const res = g.in.map(s => { const v = bjv(g.h[s]), b = g.bet[s], st = g.st[s]; let x, n; if (st === '爆了') { x = -b; n = `${v} 點爆了`; } else if (st === '黑傑克') { x = dbj ? 0 : Math.floor(b * 1.5); n = dbj ? '和局' : '黑傑克，賠 1.5 倍'; } else if (st === '過五關') { x = b * 2; n = '過五關，賠 2 倍'; } else if (dbj) { x = -b; n = `${v} 點`; } else if (d > 21 || v > d) { x = b; n = `${v} 點贏`; } else if (v === d) { x = 0; n = `${v} 點和局`; } else { x = -b; n = `${v} 點輸`; } return { s, d: x, n }; });
    t.finish(res, { t: d > 21 ? '莊家爆了！' : dbj ? '莊家黑傑克' : `莊家 ${d} 點`, x: '' });
  },
  auto(t, s) { return t.g.stage === 'bet' ? { a: 'bet', n: 20 } : { a: 'st' }; },
  bot(t, s) { const g = t.g; if (g.stage === 'bet') return { a: 'bet', n: [20, 50, 100][rnd(3)] }; const v = bjv(g.h[s]), u = Math.min(10, pipOf(g.dh[0])); if (g.h[s].length === 2 && (v === 11 || v === 10) && u < 10 && u > 1) return { a: 'dbl' }; if (bjsoft(g.h[s])) return { a: v < 18 ? 'hit' : 'st' }; return { a: v < 12 || (v < 17 && (u >= 7 || u === 1)) ? 'hit' : 'st' }; },
  view(t, s) { const g = t.g; return { in: g.in, stage: g.stage, hs: g.h, vs: Object.fromEntries(g.in.filter(q => g.h[q]).map(q => [q, bjv(g.h[q])])), bet: g.bet, st: g.st, dh: g.open ? g.dh : g.dh.length ? [g.dh[0], -1] : [], dv: g.open ? bjv(g.dh) : g.dh.length ? bjv([g.dh[0]]) : 0, trn: g.turn, h: g.h[s], me: g.in.includes(s) ? 1 : 0 }; }
};

// =====================================================================
// 撿紅點
// =====================================================================
const redPts = (c, n) => { const p = pipOf(c), s = S(c); if (s === 1 || s === 2) return p === 1 ? 20 : p >= 9 ? 10 : p; if (p === 1 && s === 3 && n >= 3) return 30; if (p === 1 && s === 0 && n >= 4) return 40; return 0; };
const redFit = (a, b) => { const p = pipOf(a), q = pipOf(b); return p < 10 && q < 10 ? p + q === 10 : p >= 10 && p === q; };
G.red = {
  name: '撿紅點', min: 2, max: 4, fill: 4, secs: 20,
  start(t) { const d = deck52(), g = t.g = { in: t.ins.slice(), h: {}, got: {}, tb: d.splice(0, 4), deck: d, i: 0 }; const n = { 2: 12, 3: 8, 4: 6 }[g.in.length]; for (const s of g.in) { g.h[s] = d.splice(0, n).sort(num); g.got[s] = []; } t.m = t.m || { i: -1 }; t.m.i++; g.i = t.m.i % g.in.length; t.ask([g.in[g.i]], this.secs * 1000); },
  best(g, c) { const n = g.in.length; return g.tb.filter(x => redFit(x, c)).sort((a, b) => redPts(b, n) - redPts(a, n))[0]; },
  act(t, s, a) {
    const g = t.g; if (a.a !== 'p' || g.in[g.i] !== s || !g.h[s].includes(a.k)) return false; const fit = g.tb.filter(x => redFit(x, a.k)); let tk = a.t; if (fit.length) { if (!fit.includes(tk)) tk = this.best(g, a.k); } else tk = undefined;
    t.unask(); rmOne(g.h[s], a.k); const ev = { s, k: a.k, t: tk === undefined ? -1 : tk }; if (tk !== undefined) { rmOne(g.tb, tk); g.got[s].push(a.k, tk); } else g.tb.push(a.k);
    if (g.deck.length) { const f = g.deck.pop(), u = this.best(g, f); ev.f = f; ev.u = u === undefined ? -1 : u; if (u !== undefined) { rmOne(g.tb, u); g.got[s].push(f, u); } else g.tb.push(f); }
    g.ev = ev; t.fx('card', { s }); g.i = (g.i + 1) % g.in.length;
    if (g.in.every(q => !g.h[q].length)) { const n = g.in.length, base = { 2: 105, 3: 80, 4: 70 }[n], p = {}; for (const q of g.in) p[q] = sum(g.got[q].map(c => redPts(c, n))); const left = sum(g.tb.map(c => redPts(c, n))); const res = g.in.map(q => ({ s: q, p: p[q], n: `${p[q]} 分` })).sort((x, y) => y.p - x.p); const avg = sum(res.map(r => r.p)) / n; res.forEach(r => { r.d = Math.round((r.p - avg) * 3); }); const w = res[0].s; t.log(`${t.nm(w)} 撿到最多分`); t.finish(res, { t: `${t.nm(w)} 以 ${res[0].p} 分獲勝`, x: `跟平均分數差 1 分算 3 籌碼${left ? `，桌上剩 ${left} 分沒人撿` : ''}`, w }); return true; }
    t.ask([g.in[g.i]], this.secs * 1000); return true;
  },
  auto(t, s) { return this.bot(t, s); },
  bot(t, s) { const g = t.g, n = g.in.length; let b = null; for (const k of g.h[s]) { const x = this.best(g, k), v = x !== undefined ? 5 + redPts(k, n) + redPts(x, n) : -redPts(k, n); if (!b || v > b.v) b = { v, k, t: x }; } return { a: 'p', k: b.k, t: b.t }; },
  view(t, s) { const g = t.g, n = g.in.length, v = { in: g.in, n: g.in.map(q => g.h[q].length), tb: g.tb, deck: g.deck.length, pt: g.in.map(q => sum(g.got[q].map(c => redPts(c, n)))), gn: g.in.map(q => g.got[q].length), ev: g.ev, trn: g.in[g.i] }; if (g.h[s]) v.h = g.h[s]; return v; }
};

// =====================================================================
// 排七
// =====================================================================
G.seven = {
  name: '排七', min: 4, max: 4, fill: 4, secs: 20,
  start(t) { const d = deck52(), g = t.g = { in: t.ins.slice(), h: {}, row: [null, null, null, null], cov: {}, last: null }; g.in.forEach((s, i) => { g.h[s] = d.slice(i * 13, i * 13 + 13).sort((a, b) => S(b) - S(a) || pipOf(a) - pipOf(b)); g.cov[s] = []; }); g.i = g.in.findIndex(s => g.h[s].includes(4 * 4 + 3)); g.first = true; t.log(`${t.nm(g.in[g.i])} 有黑桃 7，先出`); t.ask([g.in[g.i]], this.secs * 1000); },
  can(g, c) { const p = pipOf(c), r = g.row[S(c)]; if (g.first) return c === 19; if (p === 7) return true; return !!r && (p === r[0] - 1 || p === r[1] + 1); },
  act(t, s, a) {
    const g = t.g; if (g.in[g.i] !== s || !g.h[s].includes(a.k)) return false; const any = g.h[s].some(c => this.can(g, c));
    if (a.a === 'p') { if (!this.can(g, a.k)) return false; t.unask(); rmOne(g.h[s], a.k); const p = pipOf(a.k), r = g.row[S(a.k)]; if (!r) g.row[S(a.k)] = [7, 7]; else if (p < r[0]) r[0] = p; else r[1] = p; g.first = false; g.last = { s, k: a.k }; t.fx('card', { s }); }
    else if (a.a === 'cv') { if (any) return false; t.unask(); rmOne(g.h[s], a.k); g.cov[s].push(a.k); g.last = { s, k: -1 }; t.fx('pass', { s }); } else return false;
    g.i = (g.i + 1) % g.in.length;
    if (g.in.every(q => !g.h[q].length)) { const p = {}; for (const q of g.in) p[q] = sum(g.cov[q].map(pipOf)); const avg = sum(Object.values(p)) / 4, res = g.in.map(q => ({ s: q, p: p[q], d: Math.round((avg - p[q]) * 5), n: g.cov[q].length ? `蓋了 ${g.cov[q].length} 張，${p[q]} 點` : '一張都沒蓋' })).sort((x, y) => x.p - y.p); g.show = true; t.log(`${t.nm(res[0].s)} 蓋最少`); t.finish(res, { t: `${t.nm(res[0].s)} 贏了`, x: '蓋牌點數越少越好，跟平均差 1 點算 5 籌碼', w: res[0].s }); return true; }
    t.ask([g.in[g.i]], this.secs * 1000); return true;
  },
  auto(t, s) { return this.bot(t, s); },
  bot(t, s) { const g = t.g, h = g.h[s], ok = h.filter(c => this.can(g, c)); if (!ok.length) return { a: 'cv', k: h.slice().sort((a, b) => pipOf(a) - pipOf(b))[0] }; const v = c => { const p = pipOf(c), same = h.filter(x => S(x) === S(c) && x !== c); return (p === 7 ? same.length * 2 : 0) + same.filter(x => p < 7 ? pipOf(x) < p : p > 7 ? pipOf(x) > p : true).length * 3 + Math.abs(p - 7); }; return { a: 'p', k: ok.sort((a, b) => v(b) - v(a))[0] }; },
  view(t, s) { const g = t.g, v = { in: g.in, n: g.in.map(q => g.h[q].length), row: g.row, cv: g.in.map(q => g.cov[q].length), last: g.last, trn: g.in[g.i] }; if (g.show) v.show = g.cov; if (g.h[s]) { v.h = g.h[s]; v.my = g.cov[s]; if (g.in[g.i] === s && !g.show) v.ok = g.h[s].filter(c => this.can(g, c)); } return v; }
};

// =====================================================================
// 抽鬼牌
// =====================================================================
G.old = {
  name: '抽鬼牌', min: 2, max: 6, fill: 4, secs: 15,
  pairOff(h) { const by = {}; for (const c of h) if (c < 52) (by[R(c)] = by[R(c)] || []).push(c); const rm = []; for (const r in by) { const n = by[r].length >> 1; rm.push(...by[r].slice(0, n * 2)); } for (const c of rm) rmOne(h, c); return rm; },
  start(t) { const d = shuffle([...Array.from({ length: 52 }, (_, i) => i), 52]), g = t.g = { in: t.ins.slice(), h: {}, out: [], pile: 0 }; d.forEach((c, i) => { const s = g.in[i % g.in.length]; (g.h[s] = g.h[s] || []).push(c); }); for (const s of g.in) { g.pile += this.pairOff(g.h[s]).length; shuffle(g.h[s]); } g.i = rnd(g.in.length); this.chk(t); if (t.phase !== 'end') this.go(t); },
  alive: g => g.in.filter(s => g.h[s].length),
  chk(t) { const g = t.g; for (const s of g.in) if (!g.h[s].length && !g.out.includes(s)) { g.out.push(s); t.log(`${t.nm(s)} 脫手了，第 ${g.out.length} 名`); t.fx('safe', { s }); } if (this.alive(g).length <= 1) { const L = this.alive(g)[0], n = g.in.length, res = g.out.map((s, i) => ({ s, d: i === 0 ? 100 : i === 1 && n > 3 ? 50 : 0, n: `第 ${i + 1} 名` })); res.push({ s: L, d: -sum(res.map(r => r.d)), n: '鬼牌在手上' }); g.show = true; t.log(`鬼牌留在 ${t.nm(L)} 手上！`); t.fx('ghost', { s: L }); t.finish(res, { t: `${t.nm(L)} 抽到鬼牌`, x: '第一個脫手的人贏最多' }); } },
  next: (g, i) => { const n = g.in.length; for (let k = 1; k <= n; k++) { const j = (i + k) % n; if (g.h[g.in[j]].length) return j; } return i; },
  go(t) { const g = t.g; if (!g.h[g.in[g.i]].length) g.i = this.next(g, g.i); g.from = g.in[this.next(g, g.i)]; t.ask([g.in[g.i]], this.secs * 1000); },
  act(t, s, a) {
    const g = t.g; if (a.a !== 'dr' || g.in[g.i] !== s) return false; const src = g.h[g.from], j = a.i | 0; if (j < 0 || j >= src.length) return false; t.unask(); const c = src.splice(j, 1)[0]; g.h[s].push(c); const rm = this.pairOff(g.h[s]); g.pile += rm.length; g.ev = { s, from: g.from, c: rm.length ? rm : null }; g.got = { s, c, m: rm.length ? 1 : 0 }; shuffle(g.h[s]); t.fx(rm.length ? 'pair' : 'card', { s }); if (c === 52) t.fx('boo', { to: s });
    this.chk(t); if (t.phase === 'end') return true; g.i = this.next(g, g.i); this.go(t); return true;
  },
  auto(t, s) { return this.bot(t, s); },
  bot(t) { return { a: 'dr', i: rnd(t.g.h[t.g.from].length) }; },
  view(t, s) { const g = t.g, v = { in: g.in, n: g.in.map(q => g.h[q].length), out: g.out, from: g.from, pile: g.pile, ev: g.ev, trn: g.in[g.i] }; if (g.show) v.show = g.h; if (g.h[s]) { v.h = g.h[s].slice().sort(num); if (g.got && (g.got.s === s)) v.got = g.got; } return v; }
};

const Rules = { G, MJ_NAMES, FACE, SUIT, cname, pipOf, R, S, cnt34, mjWin, mjWaits, mjShanten, mjTai, b2combo, b2beats, b2all, eval5, evalBest, HN, catOf, bjv, uVal, uCol, UCOL, redPts, redFit, num, rnd };
// =====================================================================
// 桌遊區的規則：狼人殺、大富翁、誰是臥底、你畫我猜、吹牛骰子、暗棋、五子棋
// 多了幾個可選的函式：
//   hear(t, a, b) 座位 a 聽不聽得到座位 b（a = -1 是觀戰的人）；沒寫就是同桌都聽得到
//   modes 可以選語音局或文字局（t.text 為真是文字局）；may(t, s) 文字局裡座位 s 現在能不能打字
//   until(t) 這個階段的截止時間；secret(t) 為真時不公開誰還沒出手；said(t, s, 文字) 有人在桌上打字
// =====================================================================
const pick1 = a => a[rnd(a.length)];
const topOf = (list) => { const n = {}; for (const x of list) if (x >= 0) n[x] = (n[x] || 0) + 1; const m = Math.max(0, ...Object.values(n)); return m ? Object.keys(n).filter(k => n[k] === m).map(Number) : []; };

// =====================================================================
// 狼人殺（6 到 12 人）
// =====================================================================
const WR = { w: '狼人', v: '平民', s: '預言家', i: '女巫', h: '獵人', g: '守衛' };
const WSET = { 6: 'wwvvsi', 7: 'wwvvvsi', 8: 'wwvvvsih', 9: 'wwwvvvsih', 10: 'wwwvvvvsih', 11: 'wwwwvvvvsih', 12: 'wwwwvvvvsihg' };
G.ww = {
  name: '狼人殺', min: 6, max: 12, fill: 8, modes: 1,
  may(t, s) { const g = t.g, st = g.stg; if (g.sp === s && /^(talk|lw)/.test(st)) return true; if (g.dead[s]) return true; if (st[0] === 'v' || st === 'dawn') return true; return st.startsWith('n1') && g.r[s] === 'w'; },
  rec(g, s, m) { g.rec.push([g.day, g.in.indexOf(s) + 1, m]); if (g.rec.length > 90) g.rec.shift(); },
  start(t) { const g = t.g = { in: t.ins.slice(), r: {}, dead: {}, day: 0, stg: 'role', seen: {}, save: 1, poi: 1, lastG: -1, vote: {}, say: {}, hist: [], claim: [], rec: [] }; const rs = shuffle([...WSET[g.in.length]]); g.in.forEach((s, i) => { g.r[s] = rs[i]; g.seen[s] = {}; }); t.log(`這局有 ${g.in.length} 人，${rs.filter(x => x === 'w').length} 隻狼`); g.until = t.now() + 9000; t.hush(); t.push(); t.later(9000, () => this.night(t)); },
  alive: g => g.in.filter(s => !g.dead[s]),
  who(g, r) { return this.alive(g).filter(s => g.r[s] === r); },
  no: (g, s) => g.in.indexOf(s) + 1,
  night(t) {
    const g = t.g; g.day++; g.stg = 'n1'; g.act = {}; g.vote = {}; g.say = {}; g.sp = -1; g.shot = null; t.fx('night'); t.log(`第 ${g.day} 夜，天黑請閉眼`); t.hush();
    const S_ = [...this.who(g, 'w'), ...this.who(g, 's'), ...this.who(g, 'g')], n = t.now(); g.until = n + 28000; g.minE = n + 8000 + rnd(2500); t.ask(S_, 28000); for (const s of S_) t.pend[s].at = n + 2500 + rnd(3500);
  },
  n1done(t) { const g = t.g; if (Object.keys(t.pend).length) return; const w = Math.max(200, g.minE - t.now()); g.stg = 'n1x'; t.later(w, () => this.witch(t)); },
  witch(t) {
    const g = t.g, ks = topOf(this.who(g, 'w').map(s => g.act[s] === undefined ? -1 : g.act[s])); g.kill = ks.length ? pick1(ks) : -1; g.stg = 'n2'; g.saved = false; g.pois = -1; const w = this.who(g, 'i')[0]; t.hush();
    if (w !== undefined && (g.save || g.poi)) { g.until = t.now() + 18000; t.ask([w], 18000); t.pend[w].at = t.now() + 3000 + rnd(2500); } else { const d = 4500 + rnd(4500); g.until = t.now() + d; t.push(); t.later(d, () => this.dawn(t)); }
  },
  dawn(t) {
    const g = t.g, D = []; const gu = this.who(g, 'g')[0], gd = gu === undefined ? -1 : g.act[gu] === undefined ? -1 : g.act[gu]; g.lastG = gd;
    if (g.kill >= 0 && (gd === g.kill) === g.saved) D.push(g.kill); if (g.pois >= 0 && !D.includes(g.pois)) D.push(g.pois);
    for (const s of D) g.dead[s] = 'n' + g.day; g.last = D.sort((a, b) => a - b); g.stg = 'dawn'; g.until = t.now() + 6000; t.hush(); t.fx('dawn'); const m = D.length ? `昨晚 ${D.map(s => `${this.no(g, s)} 號 ${t.nm(s)}`).join('、')} 出局了` : '昨晚是平安夜'; t.log(m); g.hist.push(m); t.push();
    const h = D.find(s => g.r[s] === 'h' && s !== g.pois); t.later(6000, () => h !== undefined ? this.hunt(t, h, () => this.day(t)) : this.day(t));
  },
  hunt(t, s, nx) { const g = t.g; g.stg = 'hunt'; g.sp = s; g.nx = nx; g.until = t.now() + 18000; t.hush(); t.log(`${this.no(g, s)} 號是獵人，可以開槍帶走一個人`); t.ask([s], 18000); t.pend[s].at = t.now() + 3000; },
  over(t) {
    const g = t.g, W = this.who(g, 'w').length, A = this.alive(g), good = A.length - W, gods = A.filter(s => 'sihg'.includes(g.r[s])).length, vil = A.filter(s => g.r[s] === 'v').length; let win = null;
    if (!W) win = 'g'; else if (g.in.length >= 9 ? (!gods || !vil || W > good) : W > good || (W === good && !(g.poi && this.who(g, 'i').length))) win = 'w'; if (!win) return false;
    g.show = true; g.win = win; g.stg = 'end'; t.hush(); t.log(win === 'g' ? '狼人全部出局，好人獲勝' : '狼人獲勝'); t.finish(g.in.map(s => { const me = (g.r[s] === 'w') === (win === 'w'); return { s, d: me ? 100 : -50, n: WR[g.r[s]] + (g.dead[s] ? '・出局' : '・存活') }; }).sort((a, b) => b.d - a.d), { t: win === 'g' ? '好人陣營獲勝' : '狼人陣營獲勝', x: g.in.length >= 9 ? '狼人要殺光平民，或殺光有技能的好人' : '狼人數量追上好人就獲勝' }); return true;
  },
  day(t) { if (this.over(t)) return; const g = t.g, A = this.alive(g), f = g.last && g.last.length ? g.last[0] : pick1(A); g.stg = 'talk'; g.say = {}; const i = g.in.indexOf(f), o = []; for (let k = 1; k <= g.in.length; k++) { const s = g.in[(i + k) % g.in.length]; if (!g.dead[s]) o.push(s); } g.q = o; this.talk(t); },
  talk(t) { const g = t.g; if (!g.q.length) return this.votes(t, null); g.sp = g.q.shift(); const T = t.text ? 70000 : 45000; g.until = t.now() + T; g.bs = 0; t.hush(); t.fx('turn', { s: g.sp }); t.ask([g.sp], T); },
  votes(t, tie) { const g = t.g; g.stg = 'vote'; g.sp = -1; g.tie = tie; g.vote = {}; g.open = false; g.until = t.now() + 22000; t.hush(); t.log(tie ? '平票，只能從平票的人裡面再投一次' : '開始投票'); const A = this.alive(g), n = t.now(); t.ask(A, 22000); for (const s of A) t.pend[s].at = n + 2500 + rnd(6000); },
  tally(t) {
    const g = t.g; if (Object.keys(t.pend).length) return; g.open = true; const m = topOf(Object.values(g.vote)); g.stg = 'voted'; g.until = t.now() + 5000; t.push(); t.fx('vote');
    if (m.length === 1) { const x = m[0]; t.log(`${this.no(g, x)} 號 ${t.nm(x)} 被投出去了`); g.hist.push(`第 ${g.day} 天投出 ${this.no(g, x)} 號`); t.later(5000, () => { g.dead[x] = 'd' + g.day; g.stg = 'lw'; g.sp = x; g.bs = 0; g.say = {}; const T = t.text ? 35000 : 20000; g.until = t.now() + T; t.hush(); t.log(`請 ${this.no(g, x)} 號說遺言`); t.ask([x], T); }); }
    else if (m.length > 1 && !g.tie) t.later(4000, () => this.votes(t, m)); else { t.log('沒有人出局'); g.hist.push(`第 ${g.day} 天沒有人被投出`); t.later(4000, () => { if (!this.over(t)) this.night(t); }); }
  },
  act(t, s, a) {
    const g = t.g, r = g.r[s], ok = x => Number.isInteger(x) && g.in.includes(x) && !g.dead[x], x = a.x;
    if (g.stg === 'n1') {
      if (a.a !== 'x' || (!ok(x) && x !== -1)) return false; if (r === 'w') { g.act[s] = x; } else if (r === 's') { if (x >= 0) { if (x === s) return false; g.act[s] = x; g.seen[s][x] = g.r[x] === 'w' ? 1 : 0; } } else if (r === 'g') { if (x >= 0 && x === g.lastG) return false; g.act[s] = x; } else return false; t.answered(s); this.n1done(t); return true;
    }
    if (g.stg === 'n2') { if (a.a === 'save') { if (!g.save || g.kill < 0 || (g.kill === s && g.day > 1)) return false; g.save = 0; g.saved = true; } else if (a.a === 'poi') { if (!g.poi || !ok(x) || x === s) return false; g.poi = 0; g.pois = x; } else if (a.a !== 'no') return false; t.unask(); g.stg = 'n2x'; t.later(900, () => this.dawn(t)); return true; }
    if (g.stg === 'hunt') { if (a.a !== 'x' || (!ok(x) && x !== -1)) return false; t.unask(); g.stg = 'shot'; g.shot = x; if (x >= 0) { g.dead[x] = 'h'; t.fx('boom', { s }); t.log(`獵人帶走了 ${this.no(g, x)} 號 ${t.nm(x)}`); } else t.log('獵人沒有開槍'); g.until = t.now() + 3500; t.later(3500, g.nx); return true; }
    if (g.stg === 'talk') { if (a.a !== 'ok') return false; t.unask(); g.stg = 'talkx'; t.later(500, () => { g.stg = 'talk'; this.talk(t); }); return true; }
    if (g.stg === 'lw') { if (a.a !== 'ok') return false; t.unask(); const nx = () => { if (!this.over(t)) this.night(t); }; g.stg = 'lwx'; t.later(500, () => g.r[s] === 'h' ? this.hunt(t, s, nx) : nx()); return true; }
    if (g.stg === 'vote') { if (a.a !== 'x' || (x !== -1 && (!ok(x) || (g.tie && !g.tie.includes(x))))) return false; g.vote[s] = x; t.answered(s); this.tally(t); return true; }
    return false;
  },
  auto(t) { const g = t.g; return g.stg === 'n2' ? { a: 'no' } : g.stg === 'talk' || g.stg === 'lw' ? { a: 'ok' } : { a: 'x', x: -1 }; },
  bot(t, s) {
    const g = t.g, r = g.r[s], A = this.alive(g), oth = A.filter(x => x !== s), good = oth.filter(x => g.r[x] !== 'w'), n = t.now();
    if (g.stg === 'n1') { if (r === 'w') { const W = this.who(g, 'w'), hu = W.filter(x => !t.isBot(x)), hp = hu.map(x => g.act[x]).filter(x => x !== undefined); if (hp.length) return { a: 'x', x: hp[0] }; if (hu.some(x => t.pend[x]) && t.pend[s] && t.pend[s].until - n > 2500) return null; const mate = W.map(x => g.act[x]).find(x => x >= 0); if (mate !== undefined) return { a: 'x', x: mate }; const cl = g.claim.filter(c => !g.dead[c.by] && g.r[c.by] !== 'w').map(c => c.by); return { a: 'x', x: cl.length && Math.random() < .8 ? cl[0] : pick1(good) }; } if (r === 's') { const un = oth.filter(x => g.seen[s][x] === undefined); return { a: 'x', x: un.length ? pick1(un) : -1 }; } const p = A.filter(x => x !== g.lastG); return { a: 'x', x: p.length ? pick1(p) : -1 }; }
    if (g.stg === 'n2') { if (g.save && g.kill >= 0 && (g.kill !== s || g.day === 1) && Math.random() < .75) return { a: 'save' }; const bad = g.claim.filter(c => c.bad && !g.dead[c.x] && !g.dead[c.by]).map(c => c.x).filter(x => x !== s); if (g.poi && bad.length) return { a: 'poi', x: bad[0] }; return { a: 'no' }; }
    if (g.stg === 'talk' || g.stg === 'lw') { if (!g.bs) { g.bs = 1; g.say[s] = this.line(t, s); this.rec(g, s, g.say[s]); if (t.pend[s]) t.pend[s].at = n + 3400; t.push(); return null; } return { a: 'ok' }; }
    const cand = (g.tie || oth).filter(x => x !== s && !g.dead[x]), bad = g.claim.filter(c => c.bad && cand.includes(c.x)); if (!cand.length) return { a: 'x', x: -1 };
    if (r === 's') { const k = cand.filter(x => g.seen[s][x] === 1); if (k.length) return { a: 'x', x: k[0] }; } if (r === 'w') { const c = g.claim.find(c => c.bad && g.r[c.by] !== 'w' && cand.includes(c.by)); if (c && Math.random() < .6) return { a: 'x', x: c.by }; const gd = cand.filter(x => g.r[x] !== 'w'); return { a: 'x', x: gd.length ? pick1(gd) : pick1(cand) }; }
    const f = bad.filter(c => c.x !== s && c.by !== s), tr = f.filter(c => g.r[c.by] === 's'), gut = cand.filter(x => g.r[x] === 'w'); if (tr.length && Math.random() < .72) return { a: 'x', x: tr[0].x }; if (gut.length && Math.random() < (g.in.length >= 9 ? .42 : .3)) return { a: 'x', x: gut[0] }; if (f.length && Math.random() < .5) return { a: 'x', x: f[f.length - 1].x }; const v = Object.values(g.vote).filter(x => x >= 0 && x !== s && cand.includes(x)); if (g.stg === 'vote' && v.length && Math.random() < .5) return { a: 'x', x: pick1(v) }; return { a: 'x', x: g.stg === 'hunt' || Math.random() < .85 ? pick1(cand) : -1 };
  },
  line(t, s) {
    const g = t.g, r = g.r[s], N = x => `${this.no(g, x)} 號`, A = this.alive(g).filter(x => x !== s); if (g.stg === 'lw') return pick1(['我是好人，你們會後悔的', '好吧，剩下靠你們了', `我覺得要小心 ${N(pick1(A))}`]);
    if (r === 's') { const ks = Object.keys(g.seen[s]).map(Number), b = ks.find(x => g.seen[s][x] && !g.dead[x]), l = ks[ks.length - 1]; if (b !== undefined) { g.claim.push({ by: s, x: b, bad: 1 }); return `我是預言家，${N(b)} 是狼人，今天投他`; } if (l !== undefined && (g.day > 1 || Math.random() < .5)) { g.claim.push({ by: s, x: l, bad: 0 }); return `我是預言家，昨晚查 ${N(l)}，是好人`; } }
    if (r === 'w' && Math.random() < .25 && !g.claim.some(c => c.by === s)) { const x = A.filter(q => g.r[q] !== 'w'); if (x.length) { const y = pick1(x); g.claim.push({ by: s, x: y, bad: 1 }); return `我才是預言家，${N(y)} 是狼人`; } }
    const c = g.claim.filter(c => c.bad && !g.dead[c.x] && c.x !== s).pop(); if (c && Math.random() < .5) return pick1([`我相信 ${N(c.by)}，投 ${N(c.x)}`, `${N(c.x)} 聽起來怪怪的`]); if (g.claim.some(c => c.bad && c.x === s)) return '他亂講，我是好人'; const y = N(pick1(A)); return pick1(['我是平民，沒什麼資訊', `${y} 剛剛講話很小聲`, `我懷疑 ${y}`, `${y} 應該是好人`, '先聽後面的人怎麼說', '我這輪跟票', '昨晚我睡得很好，過']);
  },
  hear(t, a, b) { const g = t.g, dA = a >= 0 && g.dead[a], dB = g.dead[b], st = g.stg; if (st === 'end' || g.show) return true; if (dA) return true; if (st === 'role') return true; if (st[0] === 'n') return a >= 0 && !dB && g.r[a] === 'w' && g.r[b] === 'w'; if (st === 'talk' || st === 'talkx' || st === 'lw' || st === 'lwx' || st === 'hunt') return b === g.sp; return !dB; },
  until: t => t.g.until, secret: t => t.g.stg[0] === 'n' || t.g.stg === 'vote',
  said(t, s, m) { const g = t.g; if (g.sp === s && /^(talk|lw)/.test(g.stg)) { g.say[s] = ((g.say[s] ? g.say[s] + '　' : '') + m).slice(-220); this.rec(g, s, m); t.push(); } },
  view(t, s) {
    const g = t.g, me = g.r[s], d = g.dead, god = g.show || (me && d[s]), v = { in: g.in, stg: g.stg.replace('x', ''), day: g.day, dead: g.in.map(q => d[q] ? 1 : 0), sp: g.sp, last: g.last, hist: g.hist, tie: g.tie || null, say: g.stg === 'talk' || g.stg === 'lw' || g.stg === 'talkx' || g.stg === 'lwx' ? g.say : {}, cnt: [...WSET[g.in.length]].join(''), vn: Object.keys(g.vote).length, al: this.alive(g).length, shot: g.shot };
    if (t.text) v.rec = g.rec.slice(-40); if (g.open) v.vote = g.vote; if (god) v.rs = g.r; if (!me) return v; v.r = me; v.my = g.act && g.act[s] !== undefined ? g.act[s] : g.vote[s]; if (me === 'w') { v.mate = g.in.filter(q => g.r[q] === 'w'); if (g.stg[0] === 'n') v.wp = Object.fromEntries(v.mate.filter(q => g.act[q] !== undefined).map(q => [q, g.act[q]])); } if (me === 's') v.seen = g.seen[s]; if (me === 'g') v.lg = g.lastG;
    if (me === 'i') { v.med = [g.save, g.poi]; if (g.stg === 'n2' && !d[s] && g.save) v.kill = g.kill; } return v;
  }
};

// =====================================================================
// 環島大富翁（2 到 6 人，28 格）
// =====================================================================
const MGC = ['#7fb8f0', '#ffb45e', '#8fd47e', '#ffd84a', '#ff8a8a', '#b79af0'];
const MB = [['起點'], ['基隆', 0, 60], ['淡水', 0, 60], ['?'], ['台北', 0, 120], ['高鐵', 'r'], ['桃園', 1, 100], ['新竹', 1, 120], ['溫泉'], ['苗栗', 1, 100], ['台中', 2, 160], ['?'], ['彰化', 2, 140], ['南投', 2, 140], ['塞車'], ['雲林', 3, 160], ['嘉義', 3, 180], ['繳稅'], ['台南', 3, 200], ['台鐵', 'r'], ['高雄', 4, 240], ['屏東', 4, 200], ['夜市'], ['墾丁', 4, 240], ['台東', 5, 260], ['?'], ['花蓮', 5, 280], ['宜蘭', 5, 280]];
const MGRP = [0, 1, 2, 3, 4, 5].map(c => MB.map((b, i) => b[1] === c ? i : -1).filter(i => i >= 0)), MSTN = [5, 19];
const MCARD = [['發票中獎', { m: 200 }], ['機車被拖吊', { m: -100 }], ['生日到了，每個人送你 40', { a: 40 }], ['請大家喝珍奶，每人 30', { a: -30 }], ['尾牙抽中大獎', { m: 300 }], ['手機螢幕摔破', { m: -120 }], ['走錯路，退後 3 格', { b: 3 }], ['搭順風車回起點', { g: 0 }], ['臨時想看海，去墾丁', { g: 23 }], ['颱風假，下回合休息', { k: 1 }], ['打工發薪水', { m: 150 }], ['房子漏水，每間修 25', { h: 25 }], ['免費裝潢，最便宜的地加蓋一層', { u: 1 }]];
G.mono = {
  name: '大富翁', min: 2, max: 6, fill: 4, secs: 18, ROUNDS: 15,
  start(t) { const g = t.g = { in: t.ins.slice(), pos: {}, cash: {}, out: {}, skip: {}, own: MB.map(() => -1), lv: MB.map(() => 0), i: -1, rd: 1, dice: null, ev: '', stg: 'roll', mv: null, n: 0, ord: 0 }; for (const s of g.in) { g.pos[s] = 0; g.cash[s] = 1500; } shuffle(g.in); this.next(t); },
  alive: g => g.in.filter(s => !g.out[s]), cur: g => g.in[g.i],
  worth(g, s) { let w = g.cash[s]; g.own.forEach((o, i) => { if (o === s) w += this.price(i) + g.lv[i] * this.up(i); }); return w; },
  price: i => MB[i][1] === 'r' ? 200 : MB[i][2] || 0, up: i => Math.round((MB[i][2] || 0) / 2 / 10) * 10,
  rent(g, i) { const o = g.own[i]; if (MB[i][1] === 'r') return MSTN.every(x => g.own[x] === o) ? 120 : 50; const b = MB[i][2] * .12, full = MGRP[MB[i][1]].every(x => g.own[x] === o); return Math.round(b * [1, 3, 6.5, 11][g.lv[i]] * (full && !g.lv[i] ? 2 : full ? 1.25 : 1) / 5) * 5 + 5; },
  next(t) {
    const g = t.g; if (this.alive(g).length <= 1) return this.end(t); g.dbl = 0;
    for (;;) { g.i++; if (g.i >= g.in.length) { g.i = 0; g.rd++; if (g.rd > this.ROUNDS) return this.end(t); } const s = this.cur(g); if (g.out[s]) continue; if (g.skip[s]) { g.skip[s] = 0; t.log(`${t.nm(s)} 休息一回合`); g.ev = `${t.nm(s)} 休息一回合`; continue; } break; } this.roll(t);
  },
  roll(t) { const g = t.g; g.stg = 'roll'; g.at = -1; t.ask([this.cur(g)], this.secs * 1000); },
  go(t, s, n, to) { const g = t.g, from = g.pos[s]; const steps = to === undefined ? n : (to - from + 28) % 28; if (to === undefined && n < 0) { g.pos[s] = (from + n + 28) % 28; } else { if (from + steps >= 28) { g.cash[s] += 200; t.log(`${t.nm(s)} 經過起點，領 200`); } g.pos[s] = (from + steps) % 28; } g.mv = { s, from, n: to === undefined ? n : steps, k: ++g.n }; g.stg = 'move'; t.push(); t.later(1100 + Math.abs(g.mv.n) * 170, () => this.land(t, s)); },
  pay(t, s, n, to) { const g = t.g; g.cash[s] -= n; if (to >= 0) g.cash[to] += n; if (g.cash[s] < 0) { const L = g.own.map((o, i) => o === s ? i : -1).filter(i => i >= 0).sort((a, b) => this.price(a) - this.price(b)); while (g.cash[s] < 0 && L.length) { const i = L.shift(), v = Math.round((this.price(i) + g.lv[i] * this.up(i)) * .6); g.cash[s] += v; g.own[i] = -1; g.lv[i] = 0; t.log(`${t.nm(s)} 賣掉${MB[i][0]}還債`); } if (g.cash[s] < 0) { if (to >= 0) g.cash[to] += g.cash[s]; g.cash[s] = 0; g.out[s] = 1; t.fx('bust', { s }); t.log(`${t.nm(s)} 破產了`); return false; } } return true; },
  land(t, s) {
    const g = t.g, i = g.pos[s], b = MB[i], nm = t.nm(s); g.at = i; const done = (ms = 1500) => { g.stg = 'show'; t.push(); t.later(ms, () => this.turnEnd(t, s)); };
    if (b[2] || b[1] === 'r') {
      const o = g.own[i]; if (o < 0) { if (g.cash[s] >= this.price(i)) { g.stg = 'buy'; g.ev = `${b[0]}還沒有主人`; return t.ask([s], this.secs * 1000); } g.ev = `錢不夠買${b[0]}`; return done(); }
      if (o === s) { if (b[1] !== 'r' && g.lv[i] < 3 && g.cash[s] >= this.up(i)) { g.stg = 'up'; g.ev = `回到自己的${b[0]}`; return t.ask([s], this.secs * 1000); } g.ev = `${nm} 回到${b[0]}`; return done(1000); }
      const r = this.rent(g, i); g.ev = `${nm} 付 ${t.nm(o)} 過路費 ${r}`; t.log(g.ev); t.fx('chip'); this.pay(t, s, r, o); return done(1900);
    }
    if (b[0] === '?') { const [m, f] = pick1(MCARD); g.ev = `機會：${m}`; t.log(`${nm} 抽到「${m}」`); t.fx('card'); const A = this.alive(g).filter(x => x !== s); if (f.m > 0) g.cash[s] += f.m; if (f.m < 0) this.pay(t, s, -f.m, -1); if (f.a > 0) for (const q of A) { this.pay(t, q, f.a, s); } if (f.a < 0) for (const q of A) { if (!g.out[s]) this.pay(t, s, -f.a, q); } if (f.k) g.skip[s] = 1; if (f.h) { const n = sum(g.own.map((o, k) => o === s ? g.lv[k] : 0)); if (n) this.pay(t, s, n * f.h, -1); else g.ev += '（你沒有房子）'; } if (f.u) { const c = g.own.map((o, k) => o === s && MB[k][2] && g.lv[k] < 3 ? k : -1).filter(k => k >= 0).sort((x, y) => MB[x][2] - MB[y][2])[0]; if (c !== undefined) g.lv[c]++; else g.ev += '（你還沒有地）'; } if (f.b || f.g !== undefined) { g.stg = 'show'; t.push(); return t.later(1700, () => this.go(t, s, f.b ? -f.b : 0, f.g)); } return done(2300); }
    if (b[0] === '繳稅') { const n = Math.max(60, Math.round(this.worth(g, s) * .06 / 10) * 10); g.ev = `${nm} 繳稅 ${n}`; t.log(g.ev); this.pay(t, s, n, -1); return done(); }
    if (b[0] === '夜市') { const n = [40, 60, 80, 100, 150][rnd(5)]; g.cash[s] += n; g.ev = `${nm} 在夜市套圈圈，賺 ${n}`; t.log(g.ev); t.fx('pair'); return done(); }
    if (b[0] === '塞車') { g.skip[s] = 1; g.ev = `${nm} 塞在路上，下回合休息`; t.log(g.ev); return done(); }
    g.ev = b[0] === '溫泉' ? `${nm} 泡溫泉，什麼事都沒有` : `${nm} 停在起點`; done(1100);
  },
  turnEnd(t, s) { const g = t.g; if (this.alive(g).length <= 1) return this.end(t); if (g.dice && g.dice[0] === g.dice[1] && g.dbl < 2 && !g.out[s] && !g.skip[s]) { g.ev = `${t.nm(s)} 擲出一樣的點數，再擲一次`; return this.roll(t); } this.next(t); },
  act(t, s, a) {
    const g = t.g; if (this.cur(g) !== s) return false; const i = g.pos[s];
    if (g.stg === 'roll') { if (a.a !== 'roll') return false; t.unask(); g.dice = [1 + rnd(6), 1 + rnd(6)]; if (g.dice[0] === g.dice[1]) g.dbl++; g.ev = `${t.nm(s)} 擲出 ${g.dice[0] + g.dice[1]}`; t.fx('dice'); this.go(t, s, g.dice[0] + g.dice[1]); return true; }
    if (g.stg === 'buy') { t.unask(); if (a.a === 'yes') { g.cash[s] -= this.price(i); g.own[i] = s; g.ev = `${t.nm(s)} 買下${MB[i][0]}`; t.log(g.ev); t.fx('chip'); } else g.ev = `${t.nm(s)} 不買`; g.stg = 'show'; t.push(); t.later(1000, () => this.turnEnd(t, s)); return true; }
    if (g.stg === 'up') { t.unask(); if (a.a === 'yes') { g.cash[s] -= this.up(i); g.lv[i]++; g.ev = `${MB[i][0]}加蓋到 ${g.lv[i]} 層`; t.log(`${t.nm(s)} 把${g.ev}`); t.fx('chip'); } g.stg = 'show'; t.push(); t.later(1000, () => this.turnEnd(t, s)); return true; }
    return false;
  },
  end(t) { const g = t.g, r = g.in.map(s => ({ s, w: g.out[s] ? 0 : this.worth(g, s) })).sort((a, b) => b.w - a.w), avg = sum(r.map(x => x.w)) / r.length; g.show = true; g.stg = 'end'; t.log(`${t.nm(r[0].s)} 是首富`); t.finish(r.map(x => ({ s: x.s, d: Math.round((x.w - avg) / 10), n: g.out[x.s] ? '破產' : `身價 ${x.w}` })), { t: `${t.nm(r[0].s)} 是首富`, x: g.rd > this.ROUNDS ? `${this.ROUNDS} 輪結束，比現金加房地產` : '其他人都破產了', w: r[0].s }); },
  auto(t) { const s = t.g.stg; return { a: s === 'roll' ? 'roll' : 'no' }; },
  bot(t, s) { const g = t.g, i = g.pos[s]; if (g.stg === 'roll') return { a: 'roll' }; if (g.stg === 'buy') { const p = this.price(i), set = MB[i][1] !== 'r' && MGRP[MB[i][1]].some(x => g.own[x] === s); return { a: g.cash[s] - p > (set ? 60 : 180) ? 'yes' : 'no' }; } return { a: g.cash[s] - this.up(i) > 200 ? 'yes' : 'no' }; },
  view(t, s) { const g = t.g; return { in: g.in, pos: g.in.map(q => g.pos[q]), cash: g.in.map(q => g.cash[q]), out: g.in.map(q => g.out[q] ? 1 : 0), own: g.own.map(o => o < 0 ? -1 : g.in.indexOf(o)), lv: g.lv, rd: Math.min(g.rd, this.ROUNDS), rds: this.ROUNDS, dice: g.dice, ev: g.ev, stg: g.stg, mv: g.mv && { ...g.mv, s: g.in.indexOf(g.mv.s) }, trn: this.cur(g), at: g.at, pr: g.stg === 'buy' ? this.price(g.at) : g.stg === 'up' ? this.up(g.at) : 0, rt: g.stg === 'buy' || g.stg === 'up' ? (() => { const i = g.at, o = g.own[i], l = g.lv[i]; g.own[i] = this.cur(g); if (g.stg === 'up') g.lv[i]++; const r = this.rent(g, i); g.own[i] = o; g.lv[i] = l; return r; })() : 0, wo: g.in.map(q => this.worth(g, q)) }; }
};

// =====================================================================
// 誰是臥底（4 到 8 人）：兩個很像的詞，附幾句兩邊都說得通的描述給電腦用
// =====================================================================
const UCW = ['牛奶|豆漿|白白的，喝的|早餐常出現|可以配蛋餅|有人喝了會肚子不舒服', '珍珠奶茶|紅豆牛奶|甜甜的|手搖店買得到|可以選冰的熱的|會嚼到東西', '麻將|撲克牌|過年會玩|通常四個人|會有人輸錢|要洗牌', '高鐵|捷運|很多人坐|要刷卡進站|不能遲到|有很多節車廂', '夜市|老街|很多小吃|假日人超多|邊走邊吃|觀光客愛去', '火鍋|關東煮|冬天很適合|熱熱的|有湯|料可以自己選', '貓|狗|有毛|會撒嬌|很多人養|要買飼料', '西瓜|哈密瓜|夏天吃|水分很多|圓圓的|冰過更好吃', '籃球|排球|用手玩的|體育課會打|要跳|一隊好幾個人', '醫生|護理師|在醫院|很辛苦|要上夜班|穿制服', '口罩|安全帽|戴在頭上附近|出門會用到|保護自己|有很多花色', '蛋糕|麵包|烘焙坊有賣|甜的比較多|軟軟的|會用到麵粉', '手機|平板|螢幕可以滑|要充電|小孩很愛玩|不能進水', '雨傘|雨衣|下雨才用|容易忘記帶|便利商店買得到|用完濕濕的', '吉他|烏克麗麗|有弦|可以邊彈邊唱|要用手指|木頭做的', '太陽|月亮|在天上|圓圓的|每天都會出現|很遠', '老師|家教|會教人|會出作業|學生怕他|要備課', '便當|自助餐|中午吃|裡面有飯|有很多菜|很方便', '牙膏|洗面乳|早晚會用|擠出來的|會起泡|放在浴室', '香蕉|芒果|黃色的|熱帶水果|可以打成冰沙|要剝皮', '警察|保全|穿制服|保護大家|會站崗|有人看到他會緊張', '跳舞|唱歌|才藝表演會有|要練習|有音樂|有人很害羞', '圍巾|手套|冬天用的|可以當禮物|毛線可以織|保暖', '鳳梨酥|蛋黃酥|伴手禮|一顆一顆的|有內餡|配茶很好', '冰淇淋|雪花冰|冰的|夏天很多人吃|很多口味|吃太快頭會痛', '生日|聖誕節|會收到禮物|一年一次|可能有蛋糕|小孩很期待', '電影院|KTV|很多人約會去|裡面暗暗的|會買飲料進去|坐很久', '牛肉麵|拉麵|有湯|要用筷子|熱熱的|有肉片', '鉛筆|原子筆|寫字用的|學生都有|常常不見|長長的', '飛機|直升機|會飛|很大聲|要有駕駛|票不便宜', '臭豆腐|鹽酥雞|炸的|夜市必吃|味道很重|可以加辣', '枕頭|棉被|睡覺用的|軟軟的|在床上|要洗', '眼鏡|隱形眼鏡|看清楚用的|近視的人有|要去店裡配|不見會很慘', '游泳池|海邊|可以玩水|夏天去|要穿泳衣|會曬黑', '紅包|禮券|過年會拿到|裡面有價值|大人給的|大家都喜歡', '煙火|鞭炮|會爆開|過節會放|很大聲|要小心'].map(x => { const [a, b, ...h] = x.split('|'); return { a, b, h }; });
G.uc = {
  name: '誰是臥底', min: 4, max: 8, fill: 6, modes: 1,
  may(t, s) { const g = t.g; if (g.dead[s]) return true; return g.stg.startsWith('talk') ? g.sp === s : g.stg[0] === 'v'; },
  start(t) { const p = pick1(UCW), g = t.g = { in: t.ins.slice(), dead: {}, w: {}, u: [], rd: 0, stg: 'word', say: {}, all: {}, vote: {}, p, used: [] }, [A, B] = Math.random() < .5 ? [p.a, p.b] : [p.b, p.a]; g.u = shuffle(g.in.slice()).slice(0, g.in.length >= 7 ? 2 : 1); for (const s of g.in) g.w[s] = g.u.includes(s) ? B : A; g.A = A; g.B = B; g.until = t.now() + 7000; t.log(`這局有 ${g.u.length} 個臥底`); t.hush(); t.push(); t.later(7000, () => this.round(t)); },
  alive: g => g.in.filter(s => !g.dead[s]),
  round(t) { const g = t.g, A = this.alive(g), i = rnd(A.length); g.rd++; g.stg = 'talk'; g.say = {}; g.vote = {}; g.open = false; g.q = A.slice(i).concat(A.slice(0, i)); this.talk(t); },
  talk(t) { const g = t.g; if (!g.q.length) return this.votes(t, null); g.sp = g.q.shift(); g.bs = 0; const T = t.text ? 50000 : 35000; g.until = t.now() + T; t.hush(); t.fx('turn', { s: g.sp }); t.ask([g.sp], T); },
  votes(t, tie) { const g = t.g; g.stg = 'vote'; g.sp = -1; g.tie = tie; g.vote = {}; g.open = false; g.until = t.now() + 22000; t.hush(); t.log(tie ? '平票，再投一次' : '討論一下，投給最像臥底的人'); const A = this.alive(g), n = t.now(); t.ask(A, 22000); for (const s of A) t.pend[s].at = n + 4000 + rnd(7000); },
  act(t, s, a) {
    const g = t.g; if (g.stg === 'talk') { if (a.a !== 'ok' || s !== g.sp) return false; t.unask(); g.stg = 'talkx'; t.later(450, () => { g.stg = 'talk'; this.talk(t); }); return true; }
    if (g.stg === 'vote') { const x = a.x; if (a.a !== 'x' || (x !== -1 && (!g.in.includes(x) || g.dead[x] || x === s || (g.tie && !g.tie.includes(x))))) return false; g.vote[s] = x; t.answered(s); if (Object.keys(t.pend).length) return true; g.open = true; g.stg = 'voted'; g.until = t.now() + 4500; t.fx('vote'); const m = topOf(Object.values(g.vote)); if (m.length === 1) { const o = m[0]; g.dead[o] = 1; g.res = `${t.nm(o)} 出局，他${g.u.includes(o) ? '是臥底' : '不是臥底'}`; t.log(g.res); t.later(4500, () => this.chk(t)); } else if (m.length > 1 && !g.tie) { g.res = '平票'; t.later(3500, () => this.votes(t, m)); } else { g.res = '沒有人出局'; t.log(g.res); t.later(3500, () => g.rd >= 6 ? this.fin(t, 'u') : this.round(t)); } return true; }
    return false;
  },
  chk(t) { const g = t.g, A = this.alive(g), u = A.filter(s => g.u.includes(s)).length; if (!u) return this.fin(t, 'c'); if (A.length - u <= u || A.length <= (g.in.length >= 7 ? 3 : g.in.length === 4 ? 2 : 3)) return this.fin(t, 'u'); this.round(t); },
  fin(t, w) { const g = t.g; g.show = true; g.stg = 'end'; t.hush(); t.log(w === 'c' ? '臥底被抓到了' : '臥底獲勝'); t.finish(g.in.map(s => { const u = g.u.includes(s), win = u === (w === 'u'); return { s, d: win ? (u ? 200 : 60) : u ? -100 : -40, n: `${g.w[s]}${u ? '・臥底' : ''}` }; }).sort((a, b) => b.d - a.d), { t: w === 'c' ? '平民獲勝' : '臥底獲勝', x: `平民的詞：${g.A}　臥底的詞：${g.B}` }); },
  auto(t) { return t.g.stg === 'talk' ? { a: 'ok' } : { a: 'x', x: -1 }; },
  bot(t, s) { const g = t.g; if (g.stg === 'talk') { if (!g.bs) { g.bs = 1; const L = g.p.h.filter(x => !g.used.includes(x)); const m = L.length ? pick1(L) : pick1(['跟前面說的差不多', '大家應該都用過', '我覺得很常見', '想到就開心']); g.used.push(m); g.say[s] = m; (g.all[s] = g.all[s] || []).push(m); if (t.pend[s]) t.pend[s].at = t.now() + 3000; t.push(); return null; } return { a: 'ok' }; } const c = (g.tie || this.alive(g)).filter(x => x !== s && !g.dead[x]), sus = c.filter(x => g.u.includes(x)); return { a: 'x', x: !c.length ? -1 : sus.length && !g.u.includes(s) && Math.random() < .06 * g.rd ? sus[0] : pick1(c) }; },
  hear(t, a, b) { const g = t.g; if (g.show || g.stg === 'word' || (a >= 0 && g.dead[a])) return true; if (g.stg.startsWith('talk')) return b === g.sp; return !g.dead[b]; },
  until: t => t.g.until, secret: t => t.g.stg === 'vote',
  said(t, s, m) { const g = t.g; if (!g.w[s] || g.dead[s] || g.show) return; if (m.includes(g.w[s])) { t.tell(s, '不能直接講出你的詞'); return true; } if (g.stg === 'talk' && g.sp === s) { g.say[s] = ((g.say[s] ? g.say[s] + '　' : '') + m).slice(-220); (g.all[s] = g.all[s] || []).push(m); t.push(); } },
  view(t, s) { const g = t.g, v = { in: g.in, stg: g.stg.replace('x', ''), rd: g.rd, dead: g.in.map(q => g.dead[q] ? 1 : 0), sp: g.sp, say: g.say, all: g.all, un: g.u.length, tie: g.tie || null, vn: Object.keys(g.vote).length, al: this.alive(g).length, res: g.stg === 'voted' ? g.res : '' }; if (g.open) v.vote = g.vote; if (g.w[s]) { v.w = g.w[s]; v.my = g.vote[s]; } if (g.show) { v.ws = g.w; v.us = g.u; } return v; }
};

// =====================================================================
// 你畫我猜（3 到 8 人）
// =====================================================================
const PICW = '太陽 月亮 星星 房子 雪人 雨傘 蝴蝶 西瓜 香蕉 鳳梨 葡萄 草莓 冰淇淋 漢堡 珍珠奶茶 壽司 蛋糕 棒棒糖 牙刷 眼鏡 帽子 鞋子 襪子 手套 圍巾 書包 鉛筆 剪刀 鑰匙 手機 電視 冰箱 時鐘 檯燈 椅子 床 馬桶 浴缸 腳踏車 機車 公車 飛機 火箭 船 直升機 紅綠燈 橋 金字塔 火山 彩虹 閃電 雲 樹 花 仙人掌 香菇 魚 章魚 鯊魚 烏龜 青蛙 蛇 兔子 貓 狗 大象 長頸鹿 企鵝 貓頭鷹 蜜蜂 蝸牛 蜘蛛 恐龍 獨角獸 機器人 外星人 殭屍 骷髏 幽靈 聖誕樹 聖誕老人 禮物 氣球 煙火 紅包 燈籠 舞獅 麻將 骰子 籃球 足球 棒球 風箏 吉他 鋼琴 鼓 麥克風 相機 皇冠 寶箱 炸彈 望遠鏡 降落傘 溜滑梯 鞦韆 帳篷 營火 高麗菜 玉米 紅蘿蔔 雞蛋 水餃 粽子 月餅 湯圓 火鍋 牛排'.split(' ');
const circ = (x, y, r, n = 14) => { const p = []; for (let i = 0; i <= n; i++) p.push(Math.round(x + Math.cos(i / n * 6.283) * r), Math.round(y + Math.sin(i / n * 6.283) * r)); return p; };
const PICB = { // 電腦會畫的：[顏色, 粗細, 點…]
  太陽: [[2, 4, ...circ(160, 110, 42)], ...Array.from({ length: 8 }, (_, i) => { const a = i * .785; return [1, 4, Math.round(160 + Math.cos(a) * 54), Math.round(110 + Math.sin(a) * 54), Math.round(160 + Math.cos(a) * 80), Math.round(110 + Math.sin(a) * 80)]; })],
  房子: [[0, 4, 100, 110, 220, 110, 220, 195, 100, 195, 100, 110], [4, 4, 85, 112, 160, 45, 235, 112], [5, 4, 145, 195, 145, 145, 175, 145, 175, 195], [3, 4, 115, 125, 135, 125, 135, 145, 115, 145, 115, 125]],
  雪人: [[0, 4, ...circ(160, 150, 48)], [0, 4, ...circ(160, 72, 32)], [0, 6, 148, 66, 149, 67], [0, 6, 172, 66, 173, 67], [1, 4, 160, 74, 182, 79, 160, 82], [5, 4, 112, 140, 75, 110], [5, 4, 208, 140, 245, 110]],
  氣球: [[4, 4, ...circ(160, 80, 48)], [4, 4, 160, 128, 152, 138, 168, 138, 160, 128], [0, 3, 160, 138, 150, 160, 168, 180, 156, 208]],
  魚: [[3, 4, ...circ(150, 110, 50)], [3, 4, 198, 110, 245, 75, 245, 145, 198, 110], [0, 6, 125, 98, 126, 99], [3, 3, 108, 118, 122, 124]],
  雨傘: [[6, 4, 80, 110, 95, 70, 160, 45, 225, 70, 240, 110, 80, 110], [0, 4, 160, 110, 160, 185, 150, 198, 138, 188]],
  冰淇淋: [[7, 4, ...circ(160, 75, 38)], [5, 4, 126, 95, 160, 200, 194, 95], [5, 3, 138, 120, 182, 130], [5, 3, 182, 120, 142, 145]],
  雞蛋: [[0, 4, 160, 40, 195, 75, 210, 125, 195, 170, 160, 185, 125, 170, 110, 125, 125, 75, 160, 40]],
  星星: [[2, 4, 160, 35, 180, 90, 238, 92, 192, 128, 208, 185, 160, 150, 112, 185, 128, 128, 82, 92, 140, 90, 160, 35]],
  腳踏車: [[0, 4, ...circ(100, 145, 35)], [0, 4, ...circ(220, 145, 35)], [3, 4, 100, 145, 135, 90, 200, 90, 160, 145, 100, 145], [3, 4, 160, 145, 135, 90], [3, 4, 220, 145, 200, 80, 215, 72], [0, 5, 122, 84, 148, 84]]
};
G.pic = {
  name: '你畫我猜', min: 3, max: 8, fill: 5, SEC: 75,
  start(t) { const hu = t.ins.filter(s => !t.isBot(s)); let o = hu.length >= 2 ? hu : [...hu, ...t.ins.filter(s => t.isBot(s)).slice(0, 3)]; o = shuffle(o.slice()); if (hu.length === 2 || hu.length === 3) o = o.concat(o); const g = t.g = { in: t.ins.slice(), ord: o, i: -1, sc: {}, ink: [], got: {}, stg: 'show', used: [] }; for (const s of g.in) g.sc[s] = 0; this.next(t); },
  next(t) { const g = t.g; g.i++; g.ink = []; g.got = {}; g.word = null; t.ink(null); if (g.i >= g.ord.length) return this.end(t); const s = g.dr = g.ord[g.i], b = t.isBot(s), src = (b ? Object.keys(PICB) : PICW).filter(w => !g.used.includes(w)); g.ws = shuffle(src.slice()).slice(0, 3); g.stg = 'pick'; g.until = t.now() + 14000; t.log(`輪到 ${t.nm(s)} 畫`); t.ask([s], 14000); },
  act(t, s, a) { const g = t.g; if (g.stg === 'pick' && s === g.dr && a.a === 'w' && g.ws[a.i]) { t.unask(); g.word = g.ws[a.i]; g.used.push(g.word); g.stg = 'draw'; const n = t.now(); g.t0 = n; g.until = n + this.SEC * 1000; g.bg = {}; for (const q of g.in) if (q !== s && t.isBot(q)) g.bg[q] = Math.random() < .6 ? n + 14000 + rnd(50000) : Infinity; g.bp = t.isBot(s) && PICB[g.word] ? { l: PICB[g.word], i: 0, j: 2, at: n + 800 } : null; t.push(); return true; } if (g.stg === 'draw' && s === g.dr && a.a === 'giveup') { this.reveal(t); return true; } return false; },
  hit(t, s) { const g = t.g, f = clampF((g.until - t.now()) / (this.SEC * 1000)); const p = Math.round(40 + 60 * f); g.got[s] = p; g.sc[s] += p; g.sc[g.dr] += 25; t.log(`${t.nm(s)} 猜到了`); t.fx('pair', { s }); t.push(); if (g.in.every(q => q === g.dr || g.got[q] || (!g.bg[q] && t.isBot(q)) || g.bg[q] === Infinity)) t.later(600, () => g.stg === 'draw' && this.reveal(t)); },
  said(t, s, m) { const g = t.g; if (g.stg !== 'draw' || !g.in.includes(s)) return; const k = m.replace(/\s/g, ''); if (s === g.dr || g.got[s]) { if (k.includes(g.word)) { t.tell(s, '先不要把答案講出來'); return true; } return; } if (k === g.word) { this.hit(t, s); return true; } if (k.includes(g.word) || (g.word.length > 2 && [...g.word].filter(c => k.includes(c)).length >= g.word.length - 1)) t.tell(s, '很接近了'); },
  draw(t, s, d) { const g = t.g; if (g.stg !== 'draw' || s !== g.dr || !Array.isArray(d) || d.length > 260 || !d.every(Number.isInteger)) return; if (d[0] === -1) g.ink = []; else { if (d.length < 4 || g.ink.length > 1500) return; g.ink.push(d); } t.ink(d, s); },
  tick(t, now) { const g = t.g; if (g.stg !== 'draw') return; if (now > g.until) return this.reveal(t); for (const q in g.bg) if (now > g.bg[q] && !g.got[q]) { g.bg[q] = Infinity; this.hit(t, +q); } const b = g.bp; if (b && now > b.at && b.i < b.l.length) { const L = b.l[b.i], n = Math.min(L.length, b.j + 6); const d = [L[0], L[1], ...L.slice(b.j === 2 ? 2 : b.j - 2, n)]; if (d.length >= 6) { g.ink.push(d); t.ink(d, g.dr); } b.j = n; if (n >= L.length) { b.i++; b.j = 2; b.at = now + 700; } else b.at = now + 330; } if (!g.h1 && now > g.t0 + this.SEC * 600) { g.h1 = g.i + 1; t.push(); } if (g.h1 && g.h1 !== g.i + 1) g.h1 = 0; },
  reveal(t) { const g = t.g; if (g.stg !== 'draw') return; g.stg = 'show'; g.until = t.now() + 5000; t.log(`答案是「${g.word}」`); t.push(); t.later(5000, () => this.next(t)); },
  end(t) { const g = t.g, r = g.in.map(s => ({ s, p: g.sc[s] })).sort((a, b) => b.p - a.p), avg = sum(r.map(x => x.p)) / r.length; g.show = true; g.stg = 'end'; t.log(`${t.nm(r[0].s)} 分數最高`); t.finish(r.map(x => ({ s: x.s, d: Math.round((x.p - avg) / 2), n: `${x.p} 分` })), { t: `${t.nm(r[0].s)} 獲勝`, x: '越快猜到分數越高，有人猜到畫的人也加分', w: r[0].s }); },
  auto(t) { return { a: 'w', i: 0 }; }, bot() { return { a: 'w', i: rnd(3) }; }, until: t => t.g.until,
  view(t, s) { const g = t.g, v = { in: g.in, stg: g.stg, dr: g.dr, sc: g.in.map(q => g.sc[q]), got: g.in.map(q => g.got[q] || 0), rd: g.i + 1, rds: g.ord.length, ic: g.ink.length, len: g.word ? g.word.length : 0 }; if (g.word && (s === g.dr || g.stg !== 'draw' || g.got[s])) v.word = g.word; else if (g.word && g.h1) v.hint = g.word[0]; if (g.stg === 'pick' && s === g.dr) v.ws = g.ws; return v; }
};
const clampF = x => Math.max(0, Math.min(1, x));

// =====================================================================
// 吹牛骰子（2 到 6 人）
// =====================================================================
const DF = f => f === 1 ? 7 : f, DN = f => ['', '一', '二', '三', '四', '五', '六'][f];
G.dice = {
  name: '吹牛', min: 2, max: 6, fill: 4, secs: 22,
  start(t) { const g = t.g = { in: t.ins.slice(), d: {}, bid: null, hist: [] }; for (const s of g.in) g.d[s] = Array.from({ length: 5 }, () => 1 + rnd(6)).sort(num); t.m = t.m || { s: -1 }; const j = g.in.indexOf(t.m.s); g.i = j >= 0 ? j : rnd(g.in.length); t.fx('dice'); t.ask([g.in[g.i]], this.secs * 1000); },
  cnt(g, f) { return sum(Object.values(g.d).map(a => a.filter(x => x === f || (x === 1 && f !== 1)).length)); },
  ok(g, n, f) { const N = g.in.length; if (!Number.isInteger(n) || !Number.isInteger(f) || f < 1 || f > 6 || n > N * 5 || n < 1) return false; if (!g.bid) return n >= N; return n > g.bid.n || (n === g.bid.n && DF(f) > DF(g.bid.f)); },
  act(t, s, a) {
    const g = t.g; if (g.in[g.i] !== s) return false;
    if (a.a === 'b') { if (!this.ok(g, a.n, a.f)) return false; t.unask(); g.bid = { s, n: a.n, f: a.f }; g.hist.push([s, a.n, a.f]); if (g.hist.length > 6) g.hist.shift(); t.fx('chip', { s }); g.i = (g.i + 1) % g.in.length; t.ask([g.in[g.i]], this.secs * 1000); return true; }
    if (a.a === 'o') { if (!g.bid) return false; t.unask(); const n = this.cnt(g, g.bid.f), hit = n >= g.bid.n, L = hit ? s : g.bid.s, W = hit ? g.bid.s : s; g.show = true; g.op = { s, n }; t.fx('open', { s }); t.m.s = L; t.log(`${t.nm(s)} 開 ${t.nm(g.bid.s)}：實際 ${n} 個${DN(g.bid.f)}`); t.finish(g.in.map(q => ({ s: q, d: q === W ? 100 : q === L ? -100 : 0, n: q === L ? '輸了' : q === W ? '贏了' : '' })).sort((x, y) => y.d - x.d), { t: `實際有 ${n} 個${DN(g.bid.f)}`, x: `${t.nm(g.bid.s)} 喊 ${g.bid.n} 個${DN(g.bid.f)}，${hit ? '沒有吹牛' : '吹牛被抓到'}`, w: W }); return true; }
    return false;
  },
  auto(t, s) { return this.bot(t, s); },
  bot(t, s) {
    const g = t.g, my = g.d[s], N = g.in.length, ot = (N - 1) * 5, mine = f => my.filter(x => x === f || (x === 1 && f !== 1)).length, pr = (n, f) => { const need = n - mine(f), p = f === 1 ? 1 / 6 : 1 / 3; if (need <= 0) return 1; let q = 0, c = 1; for (let k = 0; k <= ot; k++) { if (k >= need) q += c * p ** k * (1 - p) ** (ot - k); c = c * (ot - k) / (k + 1); } return q; };
    if (g.bid && pr(g.bid.n, g.bid.f) < .3 + Math.random() * .12) return { a: 'o' }; let b = null; const n0 = g.bid ? g.bid.n : N; for (let n = n0; n <= Math.min(N * 5, n0 + 1); n++) for (let f = 1; f <= 6; f++) if (this.ok(g, n, f)) { const v = pr(n, f) + Math.random() * .2 - (n - n0) * .05; if (!b || v > b.v) b = { v, n, f }; } if (!b || (g.bid && b.v < .25)) return g.bid ? { a: 'o' } : { a: 'b', n: N, f: 2 }; return { a: 'b', n: b.n, f: b.f };
  },
  view(t, s) { const g = t.g, v = { in: g.in, bid: g.bid, hist: g.hist, trn: g.in[g.i], mx: g.in.length * 5 }; if (g.d[s]) v.h = g.d[s]; if (g.show) { v.show = g.d; v.op = g.op; } return v; }
};

// =====================================================================
// 暗棋（2 人）：棋子 = 顏色*7 + 種類，種類 0 帥 1 仕 2 相 3 俥 4 傌 5 炮 6 兵；顏色 0 紅 1 黑
// =====================================================================
const DCN = '帥仕相俥傌炮兵將士象車馬包卒', DCQ = [1, 2, 2, 2, 2, 2, 5], DCV = [90, 50, 26, 18, 12, 30, 10];
G.dc = {
  name: '暗棋', min: 2, max: 2, fill: 2, secs: 40,
  start(t) { const a = []; for (let c = 0; c < 2; c++) DCQ.forEach((n, k) => { for (let i = 0; i < n; i++) a.push(c * 7 + k); }); shuffle(a); t.m = t.m || { i: rnd(2) }; t.m.i = 1 - t.m.i; const g = t.g = { in: t.ins.slice(), b: a, u: a.map(() => 0), c: {}, i: t.m.i, idle: 0, eat: [], last: null }; t.ask([g.in[g.i]], this.secs * 1000); },
  nb(i) { const x = i % 8, y = i >> 3, o = []; if (x) o.push(i - 1); if (x < 7) o.push(i + 1); if (y) o.push(i - 8); if (y < 3) o.push(i + 8); return o; },
  beat(a, b) { const p = a % 7, q = b % 7; if (p === 0 && q === 6) return false; if (p === 6 && q === 0) return true; return p <= q; },
  tos(g, i) { const p = g.b[i]; if (p < 0 || !g.u[i]) return []; const c = Math.floor(p / 7), o = [], foe = j => g.b[j] >= 0 && g.u[j] && Math.floor(g.b[j] / 7) !== c; for (const j of this.nb(i)) if (g.b[j] < 0) o.push(j); else if (p % 7 !== 5 && foe(j) && this.beat(p, g.b[j])) o.push(j); if (p % 7 === 5) for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) { let x = i % 8 + dx, y = (i >> 3) + dy, k = 0; while (x >= 0 && x < 8 && y >= 0 && y < 4) { const j = y * 8 + x; if (g.b[j] >= 0) { k++; if (k === 2) { if (foe(j)) o.push(j); break; } } x += dx; y += dy; } } return o; },
  moves(g, c) { const o = []; for (let i = 0; i < 32; i++) if (g.b[i] >= 0 && g.u[i] && Math.floor(g.b[i] / 7) === c) for (const j of this.tos(g, i)) o.push([i, j]); return o; },
  act(t, s, a) {
    const g = t.g; if (g.in[g.i] !== s) return false; const o = g.in[1 - g.i], me = g.c[s];
    if (a.a === 'gg') { t.unask(); this.end(t, o, `${t.nm(s)} 認輸`); return true; }
    if (a.a === 'f') { if (!(g.b[a.i] >= 0) || g.u[a.i]) return false; t.unask(); g.u[a.i] = 1; g.idle = 0; g.last = [a.i]; t.fx('tile', { s }); if (me === undefined) { g.c[s] = Math.floor(g.b[a.i] / 7); g.c[o] = 1 - g.c[s]; t.log(`${t.nm(s)} 拿${g.c[s] ? '黑' : '紅'}棋`); } }
    else if (a.a === 'm') { if (me === undefined || !(g.b[a.i] >= 0) || Math.floor(g.b[a.i] / 7) !== me || !this.tos(g, a.i).includes(a.j)) return false; t.unask(); const q = g.b[a.j]; if (q >= 0) { g.eat.push(q); g.idle = 0; t.fx('boom', { s }); } else { g.idle++; t.fx('tile', { s }); } g.b[a.j] = g.b[a.i]; g.u[a.j] = 1; g.b[a.i] = -1; g.last = [a.i, a.j]; (g.pv = g.pv || {})[s] = a.i; } else return false;
    const oc = g.c[o]; if (!g.b.some(p => p >= 0 && Math.floor(p / 7) === oc)) return this.end(t, s, '把對方吃光了'), true; if (g.idle >= 40) return this.end(t, -1, '40 步沒有翻棋也沒有吃子'), true; const cl = g.b.some((p, i) => p >= 0 && !g.u[i]); if (!cl && !this.moves(g, oc).length) return this.end(t, s, '對方沒有棋可以動'), true; g.i = 1 - g.i; t.ask([g.in[g.i]], this.secs * 1000); return true;
  },
  end(t, w, x) { const g = t.g; g.show = true; const L = w < 0 ? -1 : g.in.find(s => s !== w); t.log(w < 0 ? '和局' : `${t.nm(w)} 獲勝`); t.finish(w < 0 ? g.in.map(s => ({ s, d: 0, n: '和局' })) : [{ s: w, d: 100, n: g.c[w] ? '黑棋' : '紅棋' }, { s: L, d: -100, n: g.c[L] ? '黑棋' : '紅棋' }], { t: w < 0 ? '和局' : `${t.nm(w)} 獲勝`, x, w: w < 0 ? undefined : w }); },
  auto(t, s) { return this.bot(t, s); },
  bot(t, s) {
    const g = t.g, me = g.c[s], cl = g.b.map((p, i) => p >= 0 && !g.u[i] ? i : -1).filter(i => i >= 0); if (me === undefined) return { a: 'f', i: pick1(cl) }; const dang = (g2) => { let m = 0; for (const [, j] of this.moves(g2, 1 - me)) if (g2.b[j] >= 0) m = Math.max(m, DCV[g2.b[j] % 7]); return m; }; const now = dang(g); let b = null;
    for (const [i, j] of this.moves(g, me)) { const q = g.b[j], g2 = { b: g.b.slice(), u: g.u }; const u = g.u[j]; g2.u = g.u.slice(); g2.b[j] = g2.b[i]; g2.u[j] = 1; g2.b[i] = -1; let v = (q >= 0 ? DCV[q % 7] : 0) - dang(g2) * .9 + now * .5 + Math.random() * 3; if (q < 0 && !cl.length) { let near = 9; g2.b.forEach((p, k) => { if (p >= 0 && Math.floor(p / 7) !== me && this.beat(g2.b[j], p)) near = Math.min(near, Math.abs(k % 8 - j % 8) + Math.abs((k >> 3) - (j >> 3))); }); v += (6 - near) * 1.8; } if (g.last && g.last[0] === j) v -= 2; if (q < 0 && g.pv && g.pv[s] === j) v -= 4; if (!b || v > b.v) b = { v, i, j }; }
    if (cl.length && (!b || b.v < 4 + Math.random() * 3)) return { a: 'f', i: pick1(cl) }; return b ? { a: 'm', i: b.i, j: b.j } : { a: 'gg' };
  },
  view(t, s) { const g = t.g, v = { in: g.in, b: g.b.map((p, i) => p < 0 ? -1 : g.u[i] || g.show ? p : -2), c: g.in.map(q => g.c[q] === undefined ? -1 : g.c[q]), trn: g.in[g.i], eat: g.eat, last: g.last, idle: g.idle }; if (g.in[g.i] === s && !g.show && g.c[s] !== undefined) { v.mv = {}; for (const [i, j] of this.moves(g, g.c[s])) (v.mv[i] = v.mv[i] || []).push(j); } return v; }
};

// =====================================================================
// 五子棋（2 人，15×15）
// =====================================================================
G.gm = {
  name: '五子棋', min: 2, max: 2, fill: 2, secs: 40, N: 15,
  start(t) { t.m = t.m || { i: rnd(2) }; t.m.i = 1 - t.m.i; const o = t.m.i ? t.ins.slice().reverse() : t.ins.slice(); const g = t.g = { in: o, b: new Array(225).fill(0), i: 0, n: 0, last: -1 }; t.log(`${t.nm(o[0])} 拿黑棋先下`); t.ask([o[0]], this.secs * 1000); },
  line(b, i, c) { const x0 = i % 15, y0 = Math.floor(i / 15); for (const [dx, dy] of [[1, 0], [0, 1], [1, 1], [1, -1]]) { const L = [i]; for (const k of [1, -1]) { let x = x0 + dx * k, y = y0 + dy * k; while (x >= 0 && x < 15 && y >= 0 && y < 15 && b[y * 15 + x] === c) { L.push(y * 15 + x); x += dx * k; y += dy * k; } } if (L.length >= 5) return L; } return null; },
  act(t, s, a) { const g = t.g; if (g.in[g.i] !== s) return false; const o = g.in[1 - g.i]; if (a.a === 'gg') { t.unask(); this.end(t, o, `${t.nm(s)} 認輸`); return true; } if (a.a !== 'p' || !(a.i >= 0 && a.i < 225) || g.b[a.i]) return false; t.unask(); const c = g.i + 1; g.b[a.i] = c; g.last = a.i; g.n++; t.fx('tile', { s }); const L = this.line(g.b, a.i, c); if (L) { g.win = L; this.end(t, s, '連成五顆'); return true; } if (g.n === 225) { this.end(t, -1, '棋盤下滿了'); return true; } g.i = 1 - g.i; t.ask([g.in[g.i]], this.secs * 1000); return true; },
  end(t, w, x) { const g = t.g; g.show = true; const L = g.in.find(s => s !== w); t.log(w < 0 ? '和局' : `${t.nm(w)} 獲勝`); t.finish(w < 0 ? g.in.map(s => ({ s, d: 0, n: '和局' })) : [{ s: w, d: 100, n: g.in[0] === w ? '黑棋' : '白棋' }, { s: L, d: -100, n: g.in[0] === L ? '黑棋' : '白棋' }], { t: w < 0 ? '和局' : `${t.nm(w)} 獲勝`, x, w: w < 0 ? undefined : w }); },
  auto(t, s) { return this.bot(t, s); },
  bot(t) {
    const g = t.g, b = g.b, me = g.i + 1; if (!g.n) return { a: 'p', i: 112 }; const val = (i, c) => { const x0 = i % 15, y0 = Math.floor(i / 15); let v = 0; for (const [dx, dy] of [[1, 0], [0, 1], [1, 1], [1, -1]]) { let n = 1, op = 0; for (const k of [1, -1]) { let x = x0 + dx * k, y = y0 + dy * k; while (x >= 0 && x < 15 && y >= 0 && y < 15 && b[y * 15 + x] === c) { n++; x += dx * k; y += dy * k; } if (x >= 0 && x < 15 && y >= 0 && y < 15 && !b[y * 15 + x]) op++; } v += n >= 5 ? 1e6 : n === 4 ? (op === 2 ? 5e4 : op ? 4e3 : 0) : n === 3 ? (op === 2 ? 3500 : op ? 300 : 0) : n === 2 ? (op === 2 ? 220 : 40 * op) : op * 8; } return v; };
    let m = null; for (let i = 0; i < 225; i++) { if (b[i]) continue; const x = i % 15, y = Math.floor(i / 15); let near = false; for (let dy = -2; dy <= 2 && !near; dy++) for (let dx = -2; dx <= 2; dx++) { const X = x + dx, Y = y + dy; if (X >= 0 && X < 15 && Y >= 0 && Y < 15 && b[Y * 15 + X]) { near = true; break; } } if (!near) continue; const v = val(i, me) * 1.1 + val(i, 3 - me) + Math.random() * 60 - Math.hypot(x - 7, y - 7); if (!m || v > m.v) m = { v, i }; } return { a: 'p', i: m ? m.i : b.indexOf(0) };
  },
  view(t, s) { const g = t.g; return { in: g.in, b: g.b.join(''), trn: g.in[g.i], last: g.last, win: g.win || null }; }
};
// =====================================================================
// 地圖資料：牌桌、座位、牆、互動點（伺服器和畫面共用）
// =====================================================================
const MAP = (() => {
  const W = 1760, H = 1640;
  // 座位：[x, y, 面向]，面向 0 下 1 上 2 左 3 右。順序是逆時針（跟麻將輪流方向一樣）
  const SEATS = {
    sq: [[0, 30, 1], [36, 4, 2], [0, -20, 0], [-36, 4, 3]],
    uno: [[-20, 34, 1], [20, 34, 1], [50, 16, 2], [50, -6, 2], [20, -22, 0], [-20, -22, 0], [-50, -6, 3], [-50, 16, 3]],
    oval: [[-34, 34, 1], [0, 36, 1], [34, 34, 1], [70, 6, 2], [34, -22, 0], [0, -24, 0], [-34, -22, 0], [-70, 6, 3]],
    bj: [[-60, 14, 3], [-37, 34, 1], [-12, 37, 1], [12, 37, 1], [37, 34, 1], [60, 14, 2]],
    fire: [[-18, 52, 1], [18, 52, 1], [50, 40, 2], [72, 18, 2], [72, -8, 2], [50, -30, 0], [18, -42, 0], [-18, -42, 0], [-50, -30, 0], [-72, -8, 3], [-72, 18, 3], [-50, 40, 3]],
    brd: [[-22, 44, 1], [22, 44, 1], [60, 8, 2], [22, -30, 0], [-22, -30, 0], [-60, 8, 3]],
    duo: [[-34, 5, 3], [34, 5, 2]],
    six: [[-17, 32, 1], [17, 32, 1], [46, 5, 2], [17, -21, 0], [-17, -21, 0], [-46, 5, 3]]
  };
  const SHAPE = { mj: 'sq', big2: 'sq', red: 'sq', seven: 'sq', uno: 'uno', holdem: 'oval', bj: 'bj', old: 'six', ww: 'fire', mono: 'brd', uc: 'uno', pic: 'uno', dice: 'six', dc: 'duo', gm: 'duo' };
  const BODY = { sq: [44, 30], uno: [74, 34], oval: [112, 38], bj: [104, 34], six: [66, 32], fire: [44, 26], brd: [92, 48], duo: [40, 28] };
  const tables = [];
  const add = (g, x, y) => tables.push({ i: tables.length, g, x, y, sh: SHAPE[g] });
  for (const y of [566, 716]) for (const x of [94, 234, 374, 514]) add('mj', x, y);
  for (const [g, x, y] of [['uno', 110, 946], ['uno', 280, 946], ['uno', 450, 946], ['uno', 110, 1096], ['old', 280, 1096], ['old', 450, 1096]]) add(g, x, y);
  for (const x of [1246, 1386, 1526, 1666]) add('big2', x, 566);
  for (const [g, x] of [['red', 1246], ['red', 1386], ['seven', 1526], ['seven', 1666]]) add(g, x, 716);
  for (const x of [1262, 1452, 1642]) add('holdem', x, 946);
  for (const x of [1262, 1452, 1642]) add('bj', x, 1096);
  for (const y of [1366, 1536]) for (const x of [140, 430]) add('ww', x, y);
  for (const y of [1366, 1524]) for (const x of [706, 1054]) add('mono', x, y);
  for (const [g, x] of [['pic', 1246], ['pic', 1386], ['uc', 1526], ['uc', 1666]]) add(g, x, 1338);
  for (const x of [1246, 1386]) add('dice', x, 1470);
  for (const x of [1506, 1606, 1706]) add('dc', x, 1470);
  for (const x of [1246, 1346, 1446]) add('gm', x, 1586);
  // 牆和家具（腳踩不進去的方塊）x, y, w, h
  const solids = [
    [0, 0, W, 192], [0, 0, 10, H], [W - 10, 0, 10, H], [0, H - 10, W, 10],
    [0, 412, 590, 50], [1170, 412, 590, 50],            // 上排兩間大廳的牆
    [0, 812, 470, 50], [1290, 812, 470, 50],            // 下排兩間大廳的牆
    [0, 1196, 226, 26], [364, 1196, 226, 26],            // 狼人村的木柵欄
    [590, 1200, 190, 50], [980, 1200, 190, 50], [1170, 1200, 230, 50], [1530, 1200, 230, 50], // 桌遊館和棋藝區的牆
    [736, 412, 288, 62],                                 // 舞台
    [690, 872, 380, 46],                                 // 超商後牆＋冰箱
    [716, 960, 96, 16], [856, 960, 96, 16],             // 貨架
    [716, 1024, 96, 16], [856, 1024, 96, 16],
    [992, 958, 64, 22],                                  // 櫃台
    [430, 226, 62, 26], [530, 226, 62, 26], [1168, 226, 62, 26], [1268, 226, 62, 26], // 攤車
    [588, 470, 14, 60], [588, 640, 14, 60], [1158, 470, 14, 60], [1158, 640, 14, 60],  // 廣場兩側花台
    [588, 760, 14, 50], [1158, 760, 14, 50], [588, 900, 14, 60], [1158, 900, 14, 60], [588, 1060, 14, 60], [1158, 1060, 14, 60], [588, 1290, 14, 60], [1158, 1290, 14, 60], [588, 1500, 14, 60], [1158, 1500, 14, 60], [592, 1430, 66, 20], [1100, 1430, 66, 20], [1682, 1592, 66, 20], [1586, 1580, 66, 18],
    [656, 560, 20, 12], [1084, 560, 20, 12], [656, 780, 20, 12], [1084, 780, 20, 12] // 廣場燈柱
  ];
  for (const t of tables) { const [w, h] = BODY[t.sh]; solids.push([t.x - w / 2, t.y - h / 2 + 4, w, h - 4]); if (t.g === 'bj') solids.push([t.x - 9, t.y - 28, 18, 14]); }
  // 悄悄話地毯：站在同一塊地毯上的人只聽得到彼此
  const rooms = [[40, 236, 150, 130], [220, 236, 150, 130], [1390, 236, 150, 130], [1570, 236, 150, 130]];
  // 可以坐的地方：x, y, 面向, 0 坐墊 1 沙發。編號從 1 開始，99 是坐在地上
  const sits = []; for (const r of rooms) { const c = r[0] + r[2] / 2; sits.push([c - 45, r[1] + 81, 3, 0], [c + 45, r[1] + 81, 2, 0], [c, r[1] + 115, 1, 0], [c, r[1] + 37, 0, 0]); solids.push([c - 29, r[1] + 40, 58, 26]); } // 暖桌走不過去
  for (const [x, y] of [[700, 1120], [1060, 1120], [1620, 1600]]) sits.push([x - 11, y, 0, 1], [x + 12, y, 0, 1]);
  // 拿東西、放煙火
  const items = [
    { k: 'item', v: 1, x: 461, y: 262, n: '拿熱可可' }, { k: 'item', v: 3, x: 561, y: 262, n: '拿棉花糖' }, { k: 'item', v: 2, x: 1199, y: 262, n: '拿仙女棒' }, { k: 'item', v: 6, x: 1299, y: 262, n: '拿氣球' },
    { k: 'item', v: 4, x: 1024, y: 990, n: '拿關東煮' }, { k: 'item', v: 5, x: 800, y: 930, n: '拿汽水' }, { k: 'item', v: 7, x: 904, y: 986, n: '拿飯糰' },
    { k: 'fw', v: 0, x: 700, y: 206, n: '放煙火' }, { k: 'fw', v: 1, x: 820, y: 206, n: '放煙火' }, { k: 'fw', v: 2, x: 940, y: 206, n: '放煙火' }, { k: 'fw', v: 3, x: 1060, y: 206, n: '放煙火' }
  ];
  // 可以吃喝的東西：編號 → [按鈕動詞, 名字, 吃完說的話]
  const food = { 1: ['喝', '熱可可', '好暖～'], 3: ['吃', '棉花糖', '甜！'], 4: ['吃', '關東煮', '好好吃！'], 5: ['喝', '汽水', '嗝～'], 7: ['吃', '飯糰', '飽了'] };
  const zones = [['河岸煙火區', 0, 192, W, 220], ['麻將館', 0, 412, 590, 400], ['UNO 派對區', 0, 812, 590, 388], ['撲克館', 1170, 412, 590, 400], ['德州撲克與 21 點', 1170, 812, 590, 388], ['跨年廣場', 590, 412, 580, 456], ['小超商', 590, 868, 580, 332], ['狼人村', 0, 1200, 590, 440], ['大富翁館', 590, 1200, 580, 440], ['派對桌遊區', 1170, 1200, 590, 440]];
  // 傳送點：名字、位置、旁邊的小字
  const warps = [['跨年廣場', 880, 690, '大螢幕倒數'], ['河岸煙火區', 880, 300, '煙火、悄悄話地毯'], ['麻將館', 304, 644, '台灣麻將'], ['UNO 派對區', 280, 1024, 'UNO、抽鬼牌'], ['撲克館', 1456, 644, '大老二、撿紅點、排七'], ['德州與 21 點', 1452, 1024, '德州撲克、21 點'], ['狼人村', 285, 1452, '狼人殺'], ['大富翁館', 880, 1450, '大富翁'], ['派對桌遊區', 1450, 1404, '猜畫、臥底、吹牛、棋類'], ['小超商', 884, 1090, '關東煮、飯糰、汽水']];
  const spawn = () => [760 + Math.random() * 240, 620 + Math.random() * 170];
  const blocked = (x, y) => { for (const s of solids) if (x + 6 > s[0] && x - 6 < s[0] + s[2] && y + 1 > s[1] && y - 5 < s[1] + s[3]) return true; return false; };
  const roomOf = (x, y) => { for (let i = 0; i < rooms.length; i++) { const r = rooms[i]; if (x > r[0] && x < r[0] + r[2] && y > r[1] && y < r[1] + r[3]) return i + 1; } return 0; };
  const zoneOf = (x, y) => { for (const z of zones) if (x >= z[1] && x < z[1] + z[3] && y >= z[2] && y < z[2] + z[4]) return z[0]; return ''; };
  return { W, H, SEATS, BODY, tables, solids, rooms, sits, items, food, zones, warps, spawn, blocked, roomOf, zoneOf };
})();

// =====================================================================
// 活動：管理員按一下，全場一起發生。要加新活動，在這裡加一行，
// 再到 app.js 的 EVFX 寫畫面效果（沒寫也可以，會只跳出標題）
//   k 代號、n 按鈕名稱、m 全場看到的標題、chips 每人發多少籌碼
//   yt 要播的 YouTube 影片代號、hold 會持續到管理員按「停止活動」（晚進場的人也會看到）
// =====================================================================
const EVENTS = [
  { k: 'taco', n: '塔可雨', m: '塔可雨來了！', yt: 'npjF032TDDQ', hold: 1 },
  { k: 'xf', n: '興附起來', m: '興附起來！全員換上運動服', yt: '7mNrGqrCkKU', hold: 1 },
  { k: 'show', n: '煙火秀', m: '煙火秀開始，快抬頭看！' },
  { k: 'red', n: '全場發紅包', m: '紅包來了，每人 888 籌碼！', chips: 888 }
];
// =====================================================================
// 世界：玩家、走動、聊天、牌桌、語音配對、倒數
// 正式版在 Node 伺服器裡跑；試玩版直接在瀏覽器裡跑同一份程式
// =====================================================================
const BOTN = ['阿發', '小財', '元寶', '福氣', '旺旺來', '招財', '來福', '湯圓', '年糕', '金桔', '鳳梨酥', '麻糬', '米香', '花生', '紅豆', '芋圓', '仙草', '布丁', '包子', '燒賣'];
const START_CHIPS = 3000;
class Table {
  constructor(w, d) { this.w = w; this.i = d.i; this.type = d.g; this.R = G[d.g]; this.d = d; this.seats = MAP.SEATS[d.sh].slice(0, this.R.max).map(() => null); this.phase = 'lobby'; this.g = null; this.pend = {}; this.logs = []; this.fxq = []; this.watch = new Set(); this.lat = []; this.m = null; this.ins = []; this.text = !!(w.o.solo && this.R.modes); }
  now() { return this.w.now(); }
  nm(s) { return this.seats[s] ? this.seats[s].name : '（離席）'; }
  chips(s) { const q = this.seats[s]; return q ? (q.id ? this.w.ps.get(q.id).chips : q.chips) : 1000; }
  isBot(s) { const q = this.seats[s]; return !q || !q.id || q.npc || q.away || q.afk >= 2; }
  log(x) { this.logs.push(x); if (this.logs.length > 4) this.logs.shift(); }
  fx(n, d) { this.fxq.push([n, d || {}]); }
  push() { this.dirty = true; }
  hush() { this.vd = true; }
  tell(s, m) { const q = this.seats[s]; if (q && q.id) this.w.send(q.id, { t: 'sys', m }); }
  ink(d, s) { const m = JSON.stringify({ t: 'ink', d }); for (const [i, q] of this.seats.entries()) if (q && q.id && !q.away && i !== s) this.w.send(q.id, m); for (const id of this.watch) this.w.send(id, m); }
  later(ms, fn) { this.lat.push({ at: this.now() + ms, fn }); }
  ask(ss, ms) { this.pend = {}; const n = this.now(); for (const s of ss) this.pend[s] = { until: n + ms, at: n + 650 + rnd(900) }; this.push(); }
  answered(s) { delete this.pend[s]; this.push(); }
  unask() { this.pend = {}; this.push(); }
  finish(res, info) {
    this.pend = {}; this.phase = 'end'; this.end = { ...info, r: res.map(r => ({ s: r.s, d: r.d, n: r.n || '', nm: this.nm(r.s) })) }; this.nextAt = this.now() + 16000; this.push();
    for (const r of res) { const q = this.seats[r.s]; if (!q) continue; if (q.id) this.w.addChips(q.id, r.d); else q.chips = Math.max(200, q.chips + r.d); }
    this.fx('end', { w: info.w === undefined ? -1 : info.w }); this.hush(); this.w.tbDirty.add(this.i);
  }
  humans() { return this.seats.filter(q => q && q.id && !q.away).length; }
  addBot(temp) { const i = this.seats.findIndex(q => !q); if (i < 0) return false; const used = new Set(this.seats.filter(Boolean).map(q => q.name)); const pool = BOTN.filter(n => !used.has(n)); this.seats[i] = { id: 0, name: pool[rnd(pool.length)], chips: START_CHIPS, look: this.w.botLook(), temp: !!temp }; this.w.tbDirty.add(this.i); return true; }
  start() {
    const f = () => this.seats.filter(Boolean).length;
    if (this.humans() >= 2 || f() > this.R.min) for (let i = 0; i < this.seats.length; i++) if (this.seats[i] && this.seats[i].temp && f() - 1 >= Math.max(this.R.min, this.R.fill === this.R.max ? this.R.max : 2)) this.seats[i] = null;
    const need = this.R.min === this.R.max ? this.R.max : this.humans() < 2 && this.R.fill > 1 ? this.R.fill : this.R.min; while (f() < need) if (!this.addBot(true)) break;
    this.ins = this.seats.map((q, i) => q ? i : -1).filter(i => i >= 0); this.phase = 'play'; this.end = null; this.logs = []; this.lat = []; this.pend = {}; this.fx('start'); this.push(); this.hush(); this.w.tbDirty.add(this.i);
    this.R.start(this); this.push();
  }
  act(s, a) { if (this.phase !== 'play' || !a) return false; const q = this.seats[s]; if (q) q.afk = 0; if (!this.g) return false; let ok = false; if (this.pend[s] || a.a === 'uno' || a.a === 'catch') ok = this.R.act(this, s, a); this.push(); return ok; }
  tick(n) {
    if (this.phase === 'end') { if (n > this.nextAt) { if (this.seats.some(q => q && q.id && !q.away && !(q.afk >= 2))) this.start(); else this.reset(); } return; }
    if (this.phase !== 'play') return;
    if (this.lat.length) { const due = this.lat.filter(x => x.at <= n); if (due.length) { this.lat = this.lat.filter(x => x.at > n); due.forEach(x => x.fn()); this.push(); } }
    if (this.R.tick && this.phase === 'play') this.R.tick(this, n);
    for (const k in this.pend) {
      const p = this.pend[k], s = +k; if (this.phase !== 'play' || !p) break;
      if (this.isBot(s)) { if (n >= p.at) { const a = this.R.bot(this, s); if (!a && n < p.until) { if (this.pend[k] === p && p.at <= n) p.at = n + 700; continue; } if (!a || !this.R.act(this, s, a)) this.R.act(this, s, this.R.auto(this, s)); this.push(); break; } }
      else if (n >= p.until) { const q = this.seats[s]; q.afk = (q.afk || 0) + 1; this.R.act(this, s, this.R.auto(this, s)); if (q.afk === 2) this.w.send(q.id, { t: 'sys', m: '你一陣子沒動作，先由電腦代打。點「我回來了」就能接手。' }); this.push(); break; }
    }
  }
  reset() { this.hush(); this.phase = 'lobby'; this.g = null; this.end = null; this.pend = {}; this.lat = []; this.logs = []; if (!this.humans()) { this.seats = this.seats.map(q => q && q.id && q.away ? q : null); this.m = null; this.text = !!(this.w.o.solo && this.R.modes); } this.push(); this.w.tbDirty.add(this.i); }
  view(s) {
    const n = this.now(), v = { t: 'tv', i: this.i, ph: this.phase, me: s, q: this.seats.map((q, i) => q ? [q.name, q.id ? (q.away ? 2 : q.afk >= 2 ? 3 : 0) : 1, this.chips(i), q.id || 0] : 0), log: this.logs, w: this.watch.size }; if (this.R.modes) v.md = this.text ? 't' : 'v';
    const p = this.pend[s], sec = this.phase === 'play' && this.R.secret && this.R.secret(this), ps = sec ? (p ? [s] : []) : Object.keys(this.pend).map(Number); if (ps.length) { v.pd = ps; v.dl = Math.max(0, (p || this.pend[ps[0]]).until - n); } else if (this.phase === 'play' && this.R.until && this.R.until(this)) v.dl = Math.max(0, this.R.until(this) - n);
    if (this.g) { v.g = this.R.view(this, this.ins.includes(s) ? s : -1); v.ins = this.ins; } if (this.end) { v.end = this.end; v.nx = Math.max(0, this.nextAt - n); }
    if (this.fxq.length) v.fx = this.fxq.filter(f => f[1].to === undefined || f[1].to === s);
    return v;
  }
  flush() { this.dirty = false; for (let s = 0; s < this.seats.length; s++) { const q = this.seats[s]; if (q && q.id && !q.away) this.w.send(q.id, this.view(s)); } if (this.watch.size) { const v = JSON.stringify(this.view(-1)); for (const id of this.watch) this.w.send(id, v); } this.fxq = []; }
}

class World {
  constructor(o = {}) {
    this.o = o; this.ps = new Map(); this.byTok = new Map(); this.nid = 1; this.tables = MAP.tables.map(d => new Table(this, d)); this.tbDirty = new Set(); this.tk = 0; this.gchat = []; this.moved = []; this.pairs = new Map(); this.max = o.max || 160; this.lastYear = this.year(); this.stat = { out: 0, msg: 0 };
  }
  now() { return Date.now(); }
  year() { return new Date(this.now() + 288e5).getUTCFullYear(); } // 台北時間的年份
  target() { return Date.UTC(this.year() + 1, 0, 1) - 288e5; }
  botLook() { return [rnd(5), rnd(8), rnd(8), rnd(10), 1 + rnd(10), 0]; }
  raw(p, m) { if (p.c) { this.stat.out += m.length || m.byteLength; this.stat.msg++; p.c.send(m); } }
  send(id, m) { const p = this.ps.get(id); if (p) this.raw(p, typeof m === 'string' ? m : JSON.stringify(m)); }
  all(m, f) { const s = JSON.stringify(m); for (const p of this.ps.values()) if (p.c && (!f || f(p))) this.raw(p, s); }
  row(p) { return [p.id, p.n, p.l, Math.round(p.x), Math.round(p.y), p.d, p.it, p.tb, p.st, p.mic ? 1 : 0, p.host ? 1 : 0, p.bc ? 1 : 0, p.sd || 0]; }
  tbRow(t) { return [t.i, t.phase === 'lobby' ? 0 : t.phase === 'play' ? 1 : 2, t.seats.map(q => q ? (q.id && !q.away ? q.id : [q.name, q.id ? this.ps.get(q.id) ? this.ps.get(q.id).l : null : q.look]) : 0), t.text ? 1 : 0]; }
  addChips(id, d) { const p = this.ps.get(id); if (!p) return; p.chips += d; if (p.chips < 100) { p.chips = 1000; this.send(id, { t: 'sys', m: '籌碼見底了，財神爺補你到 1000。' }); } this.send(id, { t: 'chips', c: p.chips, d }); this.save(p); }
  connect(send) { return { send, p: null, last: this.now() }; }
  recv(c, m) {
    c.last = this.now();
    if (typeof m !== 'string') return this.move(c, m);
    let d; try { d = JSON.parse(m); } catch (e) { return; } if (!d || typeof d !== 'object') return;
    if (d.t === 'hi') { if (!this.o.auth) return this.join(c, d); const a = this.o.auth.who(d.k); if (!a) return c.send('{"t":"no","m":"auth"}'); if (a.ban > this.now()) return c.send('{"t":"no","m":"ban"}'); return this.join(c, d, a); }
    const p = c.p; if (!p) return; const h = this['on_' + d.t]; if (h) h.call(this, p, d); this.flush();
  }
  clean(s, n) { return String(s || '').replace(/[\u0000-\u001f\u007f\u200b-\u200f\u202a-\u202e\u2066-\u2069]/g, '').trim().slice(0, n); }
  look(l) { const lim = [5, 9, 8, 10, 12, 3]; return lim.map((m, i) => { const v = Array.isArray(l) ? l[i] | 0 : 0; return v >= 0 && v < m ? v : 0; }); }
  save(p) { if (p.acc) { p.acc.chips = p.chips; p.acc.look = p.l; this.o.auth.touch(p.acc); } }
  join(c, d, acc) {
    if (c.p) return; const bye = m => { c.send(JSON.stringify({ t: 'no', m })); };
    if (!acc && this.o.code && this.clean(d.pw, 40) !== this.o.code) return bye('code');
    const n = acc ? acc.name : this.clean(d.n, 8) || '訪客', tok = acc ? acc.id : this.clean(d.k, 40); let p = tok && this.byTok.get(tok);
    if (p && p.ban) return bye('ban');
    if (!p && this.ps.size >= this.max) return bye('full');
    if (p) { if (p.c) { const o = p.c; p.c = null; o.p = null; try { o.send(JSON.stringify({ t: 'no', m: 'dup' })); o.close && o.close(); } catch (e) { } } p.n = n; p.l = this.look(d.l); }
    else { const [x, y] = MAP.spawn(); while (this.ps.has(this.nid)) this.nid = this.nid % 60000 + 1; p = { id: this.nid, n, l: this.look(d.l), x, y, d: 0, mv: 0, it: 0, tb: -1, st: -1, mic: 0, chips: acc ? acc.chips : START_CHIPS, tok, seq: 1 }; this.nid = this.nid % 60000 + 1; this.ps.set(p.id, p); if (tok) this.byTok.set(tok, p); }
    if (acc) { p.acc = acc; if (this.admin(acc)) p.host = 1; this.save(p); }
    c.p = p; p.c = c; p.gone = 0; p.kn = new Map(); p.mic = 0; p.bc = 0; p.sd = 0; p.peers = null; p.seq++;
    const list = []; for (const q of this.ps.values()) if (q.c) list.push(this.row(q));
    this.raw(p, JSON.stringify({ t: 'hi', id: p.id, now: this.now(), at: this.target(), y: this.year(), ps: list, tb: this.tables.map(t => this.tbRow(t)), chips: p.chips, gc: this.gchat, ice: this.o.ice || null, rtc: !this.o.solo, host: p.host ? 1 : 0, ev: this.ev || null, v: this.o.ver || '' }));
    this.all({ t: 'pj', p: this.row(p) }, q => q !== p);
    if (p.tb >= 0) { const t = this.tables[p.tb], q = t.seats[p.st]; if (q) { q.away = false; q.afk = 0; q.name = p.n; } t.push(); this.tbDirty.add(t.i); }
    this.flush();
  }
  drop(c) { const p = c.p; if (!p || p.c !== c) return; p.c = null; c.p = null; p.gone = this.now(); p.mic = 0; p.sd = 0; this.unwatch(p); if (p.tb >= 0) { const t = this.tables[p.tb], q = t.seats[p.st]; if (q) q.away = true; t.push(); this.tbDirty.add(t.i); } this.all({ t: 'pl', id: p.id }); this.flush(); }
  purge(p) { if (p.tb >= 0) this.stand(p); this.ps.delete(p.id); if (p.tok && !p.ban) this.byTok.delete(p.tok); }
  move(c, b) { const p = c.p; if (!p || p.tb >= 0) return; const a = b instanceof Uint8Array ? b : new Uint8Array(b); if (a.length < 5) return; if (p.sd) { if (!(a[4] >> 2 & 1) && Math.hypot((a[0] | a[1] << 8) - p.x, (a[2] | a[3] << 8) - p.y) < 150) return; p.sd = 0; this.upd(p, { sd: 0 }); } const ox = p.x, oy = p.y; p.x = Math.min(MAP.W - 10, Math.max(10, a[0] | a[1] << 8)); p.y = Math.min(MAP.H - 10, Math.max(190, a[2] | a[3] << 8)); p.d = a[4] & 3; p.mv = a[4] >> 2 & 1; p.seq++; if (Math.hypot(p.x - ox, p.y - oy) > 150) { const n = this.now(); if (n - (p.wpAt || 0) > 400) { p.wpAt = n; this.all({ t: 'pu', id: p.id, x: p.x, y: p.y, d: p.d }, q => q !== p); } } }
  upd(p, o) { this.all({ t: 'pu', id: p.id, ...o }); }
  // ---------- 玩家動作 ----------
  on_say(p, d) {
    const m = this.clean(d.m, 80), n = this.now(); if (!m || p.gag) return; if (n - (p.sayAt || 0) < (p.tb >= 0 ? 250 : 600)) return; p.sayAt = n;
    // 狼人殺、誰是臥底：語音局不能打字，文字局要輪到自己才能打
    { const t = p.tb >= 0 ? this.tables[p.tb] : null; if (t && t.R.modes && t.phase === 'play' && t.g && t.ins.includes(p.st)) { const no = d.g ? '這局結束前不能用全場發言' : !t.text ? '這是語音局，請用說的' : t.R.may(t, p.st) ? '' : '還沒輪到你，等一下再打字'; if (no) return this.send(p.id, { t: 'sys', m: no }); } }
    if (d.g) { if (n - (p.gAt || 0) < 3000 && !p.host) return this.send(p.id, { t: 'sys', m: '全場發言要間隔 3 秒' }); p.gAt = n; const e = { t: 'say', id: p.id, n: p.n, m, g: 1 }; this.gchat.push([p.n, m]); if (this.gchat.length > 20) this.gchat.shift(); this.all(e); if (this.o.relay) this.o.relay('c', p.n, m); }
    else {
      const t = p.tb >= 0 ? this.tables[p.tb] : null, play = t && t.phase === 'play' && t.g && t.ins.includes(p.st); if (play && t.R.said && t.R.said(t, p.st, m)) return;
      this.all({ t: 'say', id: p.id, n: p.n, m }, q => q === p || (e => e === 2 || (e === 1 && Math.abs(q.x - p.x) < 260 && Math.abs(q.y - p.y) < 220))(this.ears(q, p)));
    }
  }
  // 坐下：i 是座位編號，99 坐在地上，0 站起來
  on_sd(p, d) {
    const i = d.i | 0, s = MAP.sits[i - 1]; if (p.tb >= 0) return; if (!i) { if (p.sd) { p.sd = 0; this.upd(p, { sd: 0 }); } return; } if (!s && i !== 99) return;
    if (s) { if (Math.hypot(s[0] - p.x, s[1] - p.y) > 160) return; for (const q of this.ps.values()) if (q !== p && q.c && q.sd === i) return this.send(p.id, { t: 'sys', m: '這裡有人坐了' }); p.x = s[0]; p.y = s[1]; p.d = s[2]; }
    p.sd = i; p.mv = 0; p.seq++; this.upd(p, { sd: i, x: p.x, y: p.y, d: p.d });
  }
  on_em(p, d) { const n = this.now(); if (n - (p.emAt || 0) < 500) return; p.emAt = n; this.all({ t: 'em', id: p.id, e: d.e | 0 }, q => q.tb === p.tb && p.tb >= 0 || Math.abs(q.x - p.x) < 430 && Math.abs(q.y - p.y) < 430); }
  on_look(p, d) { p.l = this.look(d.l); const n = p.acc ? '' : this.clean(d.n, 8); if (n) p.n = n; this.save(p); this.upd(p, { l: p.l, n: p.n }); if (p.tb >= 0) { const q = this.tables[p.tb].seats[p.st]; if (q) q.name = p.n; this.tables[p.tb].push(); } }
  on_item(p, d) { const v = d.v | 0; if (v < 0 || v > 7) return; p.it = p.it === v ? 0 : v; p.bite = 4; this.upd(p, { it: p.it, bite: 4 }); }
  on_sip(p) { const n = this.now(), v = p.it; if (!MAP.food[v] || p.tb >= 0 || n - (p.sipAt || 0) < 800) return; p.sipAt = n; p.bite = (p.bite || 4) - 1; if (!p.bite) p.it = 0; this.all({ t: 'sip', id: p.id, v, l: p.bite }); }
  on_fw(p, d) { const n = this.now(), it = MAP.items.find(i => i.k === 'fw' && i.v === (d.v | 0)); if (!it || n - (p.fwAt || 0) < 1200) return; p.fwAt = n; this.all({ t: 'fw', x: it.x, s: rnd(1e6), n: p.n }, q => q.y < 760); }
  on_mic(p, d) { p.mic = d.on && !p.gag ? 1 : 0; p.lis = d.lis ? 1 : 0; if (!p.mic) p.bc = 0; this.upd(p, { mic: p.mic, bc: p.bc || 0 }); this.voice(); }
  on_rtc(p, d) { const q = this.ps.get(d.to | 0); if (q && q.c) this.send(q.id, { t: 'rtc', f: p.id, d: d.d }); }
  on_lb(p) { const l = [...this.ps.values()].filter(q => q.c).sort((a, b) => b.chips - a.chips).slice(0, 20).map(q => [q.n, q.chips, q.id]); this.send(p.id, { t: 'lb', l, n: [...this.ps.values()].filter(q => q.c).length }); }
  on_pg(p) { this.send(p.id, { t: 'pg', now: this.now() }); }
  // ---------- 牌桌 ----------
  unwatch(p) { if (p.wt >= 0) { this.tables[p.wt].watch.delete(p.id); p.wt = -1; } }
  on_watch(p, d) { this.unwatch(p); const t = this.tables[d.i | 0]; if (!t || p.tb >= 0) return; p.wt = t.i; t.watch.add(p.id); this.send(p.id, t.view(-1)); }
  on_unwatch(p) { this.unwatch(p); }
  on_sit(p, d) {
    const t = this.tables[d.i | 0]; if (!t || p.tb >= 0) return; let s = d.s === undefined ? -1 : d.s | 0; const free = q => !q || (!q.id && t.phase !== 'end');
    if (s < 0 || s >= t.seats.length || !free(t.seats[s])) { const pos = MAP.SEATS[t.d.sh], near = f => t.seats.map((q, i) => f(q) ? i : -1).filter(i => i >= 0).sort((a, b) => Math.hypot(t.d.x + pos[a][0] - p.x, t.d.y + pos[a][1] - p.y) - Math.hypot(t.d.x + pos[b][0] - p.x, t.d.y + pos[b][1] - p.y))[0]; s = near(q => !q); if (s === undefined || (t.phase === 'play' && t.seats.some(q => q && !q.id))) { const b = near(q => q && !q.id); if (b !== undefined) s = b; } if (s === undefined) return this.send(p.id, { t: 'sys', m: '這桌坐滿了，可以先觀戰' }); }
    this.unwatch(p); p.sd = 0; const old = t.seats[s]; t.seats[s] = { id: p.id, name: p.n, afk: 0 }; p.tb = t.i; p.st = s; const o = MAP.SEATS[t.d.sh][s]; p.x = t.d.x + o[0]; p.y = t.d.y + o[1]; p.d = o[2]; p.mv = 0; p.seq++;
    if (old && t.phase === 'play' && t.ins.includes(s)) t.log(`${p.n} 接手 ${old.name} 的牌`); this.upd(p, { tb: p.tb, st: p.st, sd: 0, x: p.x, y: p.y, d: p.d }); this.tbDirty.add(t.i); t.push(); this.voice();
  }
  stand(p) {
    const t = this.tables[p.tb], s = p.st; if (!t) return; const o = MAP.SEATS[t.d.sh][s];
    if (t.phase === 'play' && t.ins.includes(s)) { t.seats[s] = { id: 0, name: p.n.slice(0, 5) + '的替身', chips: START_CHIPS, look: p.l, temp: true }; if (t.pend[s]) t.pend[s].at = this.now() + 800; } else t.seats[s] = null;
    p.tb = -1; p.st = -1; p.y += o[1] > 0 ? 12 : o[1] < -10 ? -8 : 0; p.x += o[0] > 30 ? 10 : o[0] < -30 ? -10 : 0; p.seq++; this.upd(p, { tb: -1, st: -1, x: p.x, y: p.y, d: p.d });
    if (!t.seats.some(q => q && q.id)) t.reset(); t.push(); this.tbDirty.add(t.i); this.voice();
  }
  on_up(p) { if (p.tb >= 0) this.stand(p); }
  on_go(p) { const t = this.tables[p.tb]; if (t && t.phase !== 'play') t.start(); }
  on_md(p, d) { const t = this.tables[p.tb]; if (!t || !t.R.modes || t.phase === 'play') return; const v = d.m === 't'; if (v === t.text) return; t.text = v; t.log(`${p.n} 選了${v ? '文字局' : '語音局'}`); this.tbDirty.add(t.i); t.push(); }
  on_bot(p, d) { const t = this.tables[p.tb]; if (!t || t.phase === 'play') return; if (d.x) { for (let i = t.seats.length - 1; i >= 0; i--) if (t.seats[i] && !t.seats[i].id) { t.seats[i] = null; break; } } else t.addBot(false); this.tbDirty.add(t.i); t.push(); }
  on_a(p, d) { const t = this.tables[p.tb]; if (t) t.act(p.st, d.a); }
  on_ink(p, d) { const t = this.tables[p.tb]; if (t && t.phase === 'play' && t.R.draw) t.R.draw(t, p.st, d.d); }
  on_inkq(p) { const t = this.tables[p.tb >= 0 ? p.tb : p.wt]; if (t && t.g && t.g.ink) this.send(p.id, { t: 'ink', all: t.g.ink }); }
  on_back(p) { const t = this.tables[p.tb]; if (t && t.seats[p.st]) { t.seats[p.st].afk = 0; t.push(); } }
  // ---------- 管理員 ----------
  on_host(p, d) { if (this.o.hostKey && this.clean(d.k, 60) === this.o.hostKey) { p.host = 1; this.send(p.id, { t: 'host' }); this.upd(p, { host: 1 }); } else { const n = this.now(); if (n - (p.hkAt || 0) > 1000) this.send(p.id, { t: 'sys', m: '管理員密碼不對' }); p.hkAt = n; } }
  admin(a) { return !!a && (this.o.admins || []).includes(a.key); }
  on_ev(p, d) {
    const e = EVENTS.find(x => x.k === d.k), n = this.now(); if (!p.host) return; if (d.k === 'stop') { this.ev = null; return this.all({ t: 'ev', k: 'stop' }); } if (!e) return; if (n - (this.evAt || 0) < 5000) return this.send(p.id, { t: 'sys', m: '活動剛放過，等幾秒再按' }); this.evAt = n; if (e.hold) this.ev = { k: e.k, at: n };
    this.all({ t: 'ev', k: e.k, m: e.m, n: p.n, at: n }); if (e.chips) for (const q of this.ps.values()) if (q.c) this.addChips(q.id, e.chips);
  }
  on_ann(p, d) { const m = this.clean(d.m, 60); if (p.host && m) { this.all({ t: 'ann', m, n: p.n }); if (this.o.relay) this.o.relay('a', p.n, m); } }
  // 麥塊伺服器傳來的聊天，顯示在全場聊天
  mcSay(n, m) { n = '麥塊・' + this.clean(n, 16); m = this.clean(m, 80); if (!m) return; this.gchat.push([n, m]); if (this.gchat.length > 20) this.gchat.shift(); this.all({ t: 'say', id: 0, n, m, g: 1 }); }
  // 全服語音廣播：管理員開著麥克風時，全場都聽得到他，牌桌上也是
  on_bc(p, d) { if (!p.host) return; const v = d.on && p.mic ? 1 : 0; if (v && [...this.ps.values()].some(q => q !== p && q.bc)) return this.send(p.id, { t: 'sys', m: '已經有人在廣播了' }); if (v === (p.bc || 0)) return; p.bc = v; this.upd(p, { bc: v }); this.voice(); }
  on_test(p) { if (p.host) this.all({ t: 'cd', at: this.now() + 11000 }); }
  on_gag(p, d) { const q = this.ps.get(d.id | 0); if (p.host && q && !q.host) { q.gag = q.gag ? 0 : 1; if (q.gag) { q.mic = 0; q.bc = 0; this.upd(q, { mic: 0, bc: 0 }); this.voice(); } this.send(q.id, { t: 'gag', on: q.gag }); this.send(p.id, { t: 'sys', m: q.gag ? `已禁言 ${q.n}` : `已解除 ${q.n} 的禁言` }); } }
  on_rpw(p, d) { if (!p.host || !this.o.auth) return; const n = this.clean(d.n, 12), k = n.normalize('NFKC').toLowerCase(); if ((this.o.admins || []).includes(k) && !(p.acc && p.acc.key === k)) return this.send(p.id, { t: 'sys', m: '管理員的密碼只能自己改' }); this.o.auth.reset(n).then(r => { if (!r) return this.send(p.id, { t: 'sys', m: `沒有「${n}」這個帳號` }); this.send(p.id, { t: 'rpw', n: r.name, pw: r.pw }); }).catch(() => this.send(p.id, { t: 'sys', m: '重設失敗，等一下再試' })); }
  on_kick(p, d) { const q = this.ps.get(d.id | 0); if (p.host && q && !q.host) { q.ban = 1; if (q.acc) { q.acc.ban = this.now() + 432e5; this.o.auth.touch(q.acc); } const c = q.c; this.send(q.id, { t: 'no', m: 'ban' }); if (c) { this.drop(c); c.close && c.close(); } this.purge(q); this.send(p.id, { t: 'sys', m: `已請 ${q.n} 離開` }); } }
  // ---------- 房間：開打之後，牌桌就是一個房間，語音和附近聊天都只在房間裡 ----------
  sealed(p) { return p.tb >= 0 && this.tables[p.tb].phase !== 'lobby' ? p.tb : -1; }
  // a 聽不聽得到 b：0 聽不到、1 看距離、2 同桌
  ears(a, b) {
    const A = this.sealed(a), B = this.sealed(b);
    if (B >= 0) { const t = this.tables[B]; if (a.tb === B) return t.phase === 'play' && t.R.hear && t.g ? (t.R.hear(t, t.ins.includes(a.st) ? a.st : -1, b.st) && t.ins.includes(b.st) ? 2 : 0) : 2; return a.wt === B && a.tb < 0 ? (t.phase === 'play' && t.R.hear && t.g ? (t.R.hear(t, -1, b.st) ? 2 : 0) : 2) : 0; }
    if (A >= 0) return 0; if (a.tb >= 0 && a.tb === b.tb) return 2; return MAP.roomOf(a.x, a.y) === MAP.roomOf(b.x, b.y) ? 1 : 0;
  }
  // ---------- 語音配對：同桌一定連，再來是附近的人，每人最多 10 條附近的線 ----------
  hears(a, b) { if (b.bc && b.mic) return 2; const B = this.sealed(b), t = B >= 0 && this.tables[B]; return t && t.text && t.phase === 'play' ? 0 : this.ears(a, b); }
  voice() {
    if (this.o.solo) return; const L = [...this.ps.values()].filter(p => p.c), CAP = 10, cand = [], old = this.pairs, now = new Map(), deg = new Map();
    for (let i = 0; i < L.length; i++) for (let j = i + 1; j < L.length; j++) {
      const a = L[i], b = L[j]; if (!a.mic && !b.mic) continue; const key = a.id < b.id ? a.id + ',' + b.id : b.id + ',' + a.id; if (a.bc || b.bc) { cand.push([-3, key, a, b]); continue; }
      if (a.tb >= 0 && a.tb === b.tb) { cand.push([-2, key, a, b]); continue; } const x = this.hears(a, b), y = this.hears(b, a); if (!((x && b.mic) || (y && a.mic))) continue; if (x === 2 || y === 2) { cand.push([-1, key, a, b]); continue; }
      const dd = Math.hypot(a.x - b.x, a.y - b.y), lim = old.has(key) ? 215 : 175; if (dd < lim) cand.push([old.has(key) ? dd * .7 : dd, key, a, b]);
    }
    cand.sort((x, y) => x[0] - y[0]);
    for (const [d, key, a, b] of cand) { const da = deg.get(a) || 0, db = deg.get(b) || 0; if (d > -2 && (da >= CAP || db >= CAP)) continue; deg.set(a, da + 1); deg.set(b, db + 1); now.set(key, [a, b]); }
    const by = new Map(L.map(p => [p.id, []])); for (const [a, b] of now.values()) { const lo = a.id < b.id ? a : b, hi = lo === a ? b : a; by.get(lo.id).push([hi.id, 1, this.hears(lo, hi)]); by.get(hi.id).push([lo.id, 0, this.hears(hi, lo)]); }
    this.pairs = now; for (const p of L) { const s = JSON.stringify(by.get(p.id)); if (s !== (p.peers || '[]')) { p.peers = s; this.raw(p, '{"t":"vp","l":' + s + '}'); } }
  }
  // ---------- 每 1/8 秒 ----------
  tick() {
    const n = this.now(); this.tk++;
    for (const t of this.tables) if (t.phase !== 'lobby') t.tick(n);
    const L = []; for (const p of this.ps.values()) { if (p.c) L.push(p); else if (p.gone && n - p.gone > 120000) this.purge(p); }
    const full = this.tk % 40 === 0, buf = new Uint8Array(7 * L.length);
    for (const me of L) {
      let o = 0; const kn = me.kn, far = full || me.tk0 === undefined; me.tk0 = 1;
      for (const p of L) { if (p === me || kn.get(p.id) === p.seq) continue; if (!far && (Math.abs(p.x - me.x) > 430 || Math.abs(p.y - me.y) > 430)) continue; kn.set(p.id, p.seq); const x = p.x | 0, y = p.y | 0; buf[o] = p.id & 255; buf[o + 1] = p.id >> 8; buf[o + 2] = x & 255; buf[o + 3] = x >> 8; buf[o + 4] = y & 255; buf[o + 5] = y >> 8; buf[o + 6] = p.d | p.mv << 2; o += 7; }
      if (o) this.raw(me, buf.slice(0, o));
    }
    if (this.tk % 8 === 0) this.voice();
    const y = this.year(); if (y !== this.lastYear) { this.lastYear = y; for (const p of L) { p.chips += y; this.save(p); this.send(p.id, { t: 'chips', c: p.chips, d: y }); } this.all({ t: 'ny', y, at: this.target() }); }
    this.flush();
  }
  flush() { let v = false; for (const t of this.tables) { if (t.vd) { t.vd = false; v = true; } if (t.dirty) t.flush(); } if (v) this.voice(); if (this.tbDirty.size) { for (const i of this.tbDirty) this.all({ t: 'tb', r: this.tbRow(this.tables[i]) }); this.tbDirty.clear(); } }
}

module.exports = { World, Table, MAP, G, Rules };
