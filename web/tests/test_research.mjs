// 研究用 GUI のテスト(ブラウザ不要)
//   node web/tests/test_research.mjs
//   1. kifu.js: ルール判定・棋譜ツリー・読み書きの往復
//   2. engine-worker.js: Worker のメッセージプロトコル(WASM を実際に動かす)
import {
  LINES, Position, Kifu, toJSON, fromJSON, toText, parseAny, parseMoveList, toMoveList, IDX,
} from '../public/research/kifu.js';

let fail = 0;
const check = (ok, msg) => { console.log(`  [${ok ? 'OK' : 'NG'}] ${msg}`); if (!ok) fail++; };

console.log('=== rules ===');
check(LINES.length === 76, `76 lines (${LINES.length})`);
{
  const p = new Position();
  // 黒が (1,1)〜(4,1) の 1 段目、白は 2 行目
  for (const [x, y] of [[0, 0], [0, 1], [1, 0], [1, 1], [2, 0], [2, 1]]) p.play(x, y);
  check(p.winner === 0, 'no winner yet');
  check([...p.reaches(1, true)].includes(IDX(3, 0, 0)), 'black reach at (4,1)1');
  p.play(3, 0);
  check(p.winner === 1 && p.winLine.length === 4, 'black wins with a row');
  check(!p.canPlay(0, 2), 'no moves after the game ends');
}
{
  const p = new Position();
  for (let i = 0; i < 4; i++) p.play(0, 0);
  check(p.landing(0, 0) === -1 && !p.canPlay(0, 0), 'full column is illegal');
}

console.log('\n=== tree ===');
const k = new Kifu();
let n = k.root;
for (const [x, y] of [[0, 0], [1, 1], [2, 2], [3, 3]]) n = k.addMove(n, x, y);
const branchAt2 = k.root.children[0];                 // 1 手目のあと
const v = k.addMove(branchAt2, 2, 1);                  // 2 手目の変化
k.addMove(v, 2, 1);
k.root.children[0].comment = '初手コメント';
check(branchAt2.children.length === 2, 'variation added');
check(k.line().length === 4 && k.line()[2] === v, 'line follows the selected variation');
check(k.mainline().length === 5, 'mainline unchanged');
check(k.addMove(branchAt2, 1, 1) === branchAt2.children[0], 'existing move is reused');
k.promote(v);
check(branchAt2.children[0] === v && k.mainline()[2] === v, 'promote to mainline');
k.remove(v);
check(branchAt2.children.length === 1 && k.mainline().length === 5, 'remove variation');
k.addMove(k.root, 3, 0);                               // 初手の変化

console.log('\n=== io ===');
const j = fromJSON(toJSON(k));
check(toJSON(j) === toJSON(k), 'json round trip');
const txt = toText(k);
const t = parseAny(txt).kifu;
check(toJSON(t) === toJSON(k), 'text round trip');
if (toJSON(t) !== toJSON(k)) console.log(txt);

// 深い入れ子の分岐
{
  const a = new Kifu();
  let m = a.root;
  for (const [x, y] of [[0, 0], [1, 0], [2, 0], [3, 0], [0, 1], [1, 1]]) m = a.addMove(m, x, y);
  const n2 = a.mainline()[2];
  const b1 = a.addMove(n2, 3, 3);
  const b2 = a.addMove(b1, 2, 2);
  a.addMove(b1, 1, 2);                                  // 変化の中の変化
  a.addMove(b2, 0, 3);
  a.addMove(a.mainline()[4], 3, 2);
  for (const x of a.walk()) x.sel = 0;
  const back = parseAny(toText(a)).kifu;
  check(toJSON(back) === toJSON(a), 'nested variations survive text round trip');
}

check(parseMoveList('{0, 1}, {2, 3}').join('|') === '0,1|2,3', 'CLI hands (0-based)');
check(parseMoveList('(1,2) (3,4)').join('|') === '0,1|2,3', 'parenthesized (1-based)');
check(parseMoveList('12 34').join('|') === '0,1|2,3', 'two digits (1-based)');
{
  const r = parseAny('{{0,0},{1,1},{2,2},{3,3}}\n{{0,0},{1,1},{0,1},{3,3}}\n{{1,0},{1,1},{2,2},{3,3}}\n');
  check(r.format === 'openings' && r.games === 3, 'openings file');
  check(r.kifu.root.children.length === 2 && r.kifu.root.children[0].children[0].children.length === 2,
        'openings are merged into one tree');
  check(toMoveList(r.kifu.mainline()) === '{0, 0}, {1, 1}, {2, 2}, {3, 3}', 'export as CLI move list');
}
let threw = false;
try { parseAny('{0,0},{0,0},{0,0},{0,0},{0,0}'); } catch { threw = true; }
check(threw, 'illegal move list is rejected');

// ---- Worker ----
console.log('\n=== worker ===');
const inbox = [];
globalThis.self = {
  postMessage: (m) => inbox.push(m),
  set onmessage(fn) { globalThis.__onmessage = fn; },
  get onmessage() { return globalThis.__onmessage; },
};
await import('../public/research/engine-worker.js');
const send = (m) => globalThis.__onmessage({ data: m });
const waitFor = async (pred, timeoutMs = 120000) => {
  const t0 = Date.now();
  for (;;) {
    const i = inbox.findIndex(pred);
    if (i >= 0) return inbox.splice(i, 1)[0];
    if (Date.now() - t0 > timeoutMs) throw new Error('timeout');
    await new Promise((r) => setTimeout(r, 5));
  }
};

send({ type: 'init' });
const ready = await waitFor((m) => m.type === 'ready');
check(ready.models.length >= 1 && ready.models.every((m) => m.available), `models: ${ready.models.map((m) => m.engine + '/' + m.weights).join(', ')}`);
check(ready.profiles.length >= 1, `profiles: ${ready.profiles.map((p) => p.name).join(', ')}`);

// 検討: 8 → 10 手読みの 2 反復
send({ type: 'analyze', id: 1, moves: [[0, 0], [1, 1]], model: 0, startPly: 8, maxPly: 10, topK: 3 });
const it1 = await waitFor((m) => m.type === 'iter' && m.id === 1);
const it2 = await waitFor((m) => m.type === 'iter' && m.id === 1);
const end1 = await waitFor((m) => m.type === 'end' && m.id === 1);
check(it1.ply === 8 && it2.ply === 10 && end1.reason === 'maxply', `deepening 8→10 then ${end1.reason}`);
check(it2.moves.length === 3, `top 3 (${it2.moves.map((x) => x.sq + ':' + x.scoreFirst).join(' ')})`);

// 停止
send({ type: 'analyze', id: 2, moves: [], model: 0, startPly: 4, maxPly: 0, topK: 2 });
await waitFor((m) => m.type === 'iter' && m.id === 2);
send({ type: 'stop', id: 2 });
const end2 = await waitFor((m) => m.type === 'end' && m.id === 2);
check(end2.reason === 'stopped', `stop → ${end2.reason}`);

// 差し替え
send({ type: 'analyze', id: 3, moves: [], model: 0, startPly: 4, maxPly: 0, topK: 1 });
send({ type: 'analyze', id: 4, moves: [[0, 0]], model: 0, startPly: 4, maxPly: 4, topK: 1 });
const end3 = await waitFor((m) => m.type === 'end' && m.id === 3);
const end4 = await waitFor((m) => m.type === 'end' && m.id === 4);
check(end3.reason === 'replaced' && end4.reason === 'maxply', `replace → ${end3.reason} / ${end4.reason}`);

// 即勝ちのある局面
send({ type: 'analyze', id: 5, moves: [[0, 0], [0, 1], [1, 0], [1, 1], [2, 0], [2, 1]], model: 0, startPly: 8, topK: 3 });
const it5 = await waitFor((m) => m.type === 'iter' && m.id === 5);
const end5 = await waitFor((m) => m.type === 'end' && m.id === 5);
check(it5.forced === 1 && it5.moves[0].sq === IDX(3, 0, 0) && it5.moves[0].isSolved && end5.reason === 'solved',
      'immediate win is reported as solved');

// 終局後・不正な手順
send({ type: 'analyze', id: 6, moves: [[0, 0], [0, 1], [1, 0], [1, 1], [2, 0], [2, 1], [3, 0]], model: 0, startPly: 8, topK: 3 });
check((await waitFor((m) => m.type === 'end' && m.id === 6)).reason === 'invalid', 'finished game → invalid');
send({ type: 'analyze', id: 7, moves: [[0, 0], [0, 0], [0, 0], [0, 0], [0, 0]], model: 0, startPly: 8, topK: 3 });
check((await waitFor((m) => m.type === 'end' && m.id === 7)).reason === 'badmoves', 'illegal moves → badmoves');

// 対局: 黒番 AI と白番 AI。別モデルでも動くこと
const sched = [[1, 4], [21, 4], [29, 6], [37, 8]];
send({ type: 'bestmove', id: 8, moves: [], model: 0, schedule: sched, aiIsFirst: true });
const bm1 = await waitFor((m) => m.type === 'bestmove' && m.id === 8);
check(bm1.ok && bm1.sq >= 0 && bm1.sq < 16 && bm1.ply === 4, `first (white) AI move sq=${bm1.sq} score=${bm1.scoreFirst}`);
const lastModel = ready.models.length - 1;
send({ type: 'bestmove', id: 9, moves: [[bm1.sq % 4, (bm1.sq >> 2) % 4]], model: lastModel, schedule: sched, aiIsFirst: false });
const bm2 = await waitFor((m) => m.type === 'bestmove' && m.id === 9);
check(bm2.ok && bm2.sq >= 0, `second (black) AI (model ${lastModel}) move sq=${bm2.sq}`);

// 読み筋: 候補手から始まり、合法な手順になっていること
console.log('\n=== principal variation ===');
const legalLine = (root, line) => {
  const p = Position.fromMoves(root);
  for (const sq of line) {
    if (p.over) return false;
    if (p.landing(sq % 4, (sq >> 2) % 4) !== Math.floor(sq / 16)) return false;   // その列に落ちる段と一致
    p.play(sq % 4, (sq >> 2) % 4);
  }
  return true;
};
const pvRoot = [[0, 0], [3, 0], [0, 3], [3, 3]];
send({ type: 'analyze', id: 20, moves: pvRoot, model: 0, startPly: 8, maxPly: 8, topK: 3, pv: 3 });
const itPv = await waitFor((m) => m.type === 'iter' && m.id === 20);
await waitFor((m) => m.type === 'end' && m.id === 20);
check(itPv.moves.length === 3 && itPv.moves.every((c) => Array.isArray(c.pv) && c.pv[0] === c.sq), 'inline pv starts with each candidate');
check(itPv.moves.every((c) => c.pv.length === 8 && legalLine(pvRoot, c.pv)), `inline pv is a legal 8-move line (${itPv.moves.map((c) => c.pv.length).join('/')})`);
send({ type: 'analyze', id: 21, moves: pvRoot, model: 0, startPly: 8, maxPly: 8, topK: 3, pv: 1 });
const itPv1 = await waitFor((m) => m.type === 'iter' && m.id === 21);
await waitFor((m) => m.type === 'end' && m.id === 21);
check(itPv1.moves[0].pv && !itPv1.moves[1].pv, 'pv = 1 computes only the best move');
send({ type: 'pv', id: 22, moves: pvRoot, model: 0, cands: itPv.moves.map((c) => c.sq), n: 8 });
const pvMsg = await waitFor((m) => m.type === 'pv' && m.id === 22);
check(pvMsg.ok && pvMsg.lines.length === 3 && pvMsg.lines.every((l, i) => l[0] === itPv.moves[i].sq && legalLine(pvRoot, l)), 'pv request (helper worker) returns legal lines');
// 即勝ちの候補は 1 手で終わる
send({ type: 'analyze', id: 23, moves: [[0, 0], [0, 1], [1, 0], [1, 1], [2, 0], [2, 1]], model: 0, startPly: 8, topK: 1, pv: 1 });
const itWin = await waitFor((m) => m.type === 'iter' && m.id === 23);
await waitFor((m) => m.type === 'end' && m.id === 23);
check(itWin.moves[0].pv && itWin.moves[0].pv.length === 1, 'winning move has a 1-move pv');

// ---- engines.js: 止まらない反復を Worker ごと作り直して止める ----
console.log('\n=== backend restart ===');
{
  const workers = [];
  globalThis.Worker = class {
    constructor() { this.sent = []; this.dead = false; this.hang = workers.length === 0; workers.push(this); }
    terminate() { this.dead = true; }
    postMessage(m) {
      this.sent.push(m);
      const reply = (r) => setTimeout(() => { if (!this.dead) this.onmessage({ data: r }); }, 5);
      if (m.type === 'init') {
        reply({ type: 'ready', models: [{ index: 0, engine: 'alpha', weights: 'ver7.2', available: true, isDefault: true }],
                profiles: [], limits: { anaMaxK: 5, anaMaxPly: 64, schedMaxRows: 8, schedMaxPly: 30, schedMinPly: 2 } });
      } else if (m.type === 'analyze' && !this.hang) {
        reply({ type: 'iter', id: m.id, ply: m.startPly, complete: true, moves: [{ sq: 0, scoreFirst: 1 }] });
        reply({ type: 'end', id: m.id, reason: 'maxply' });
      } else if (m.type === 'bestmove' && !this.hang) {
        reply({ type: 'bestmove', id: m.id, ok: true, sq: 5 });
      } else if (m.type === 'pv' && !this.hang) {
        reply({ type: 'pv', id: m.id, ok: true, lines: m.cands.map((s) => [s, 40, 41]), ms: 1 });
      }
      // hang = true の Worker は何も返さない(深い反復で固まっている状態)
    }
  };
  const { EngineHub } = await import('../public/research/engines.js');
  const hub = new EngineHub();
  await hub.init();
  check(hub.models.length === 1 && hub.models[0].id === 'wasm:0', 'hub lists models as backend:key');
  const ends = [];
  const h1 = hub.analyze([], 'wasm:0', { startPly: 8 }, { onEnd: (r) => ends.push(['a', r]) });
  h1.stop();
  let got2 = null;
  hub.analyze([[0, 0]], 'wasm:0', { startPly: 6, maxPly: 6 }, { onIter: (m) => { got2 = m; }, onEnd: (r) => ends.push(['b', r]) });
  await new Promise((r) => setTimeout(r, 600));
  check(ends.some((e) => e[0] === 'a' && e[1] === 'stopped'), 'hung search is stopped');
  check(workers.length === 2 && workers[0].dead, 'worker was replaced');
  check(got2 && ends.some((e) => e[0] === 'b' && e[1] === 'maxply'), 'queued request was re-sent to the new worker');
  // bestMove の中止は即座に解決する
  workers[1].hang = true;
  let handle = null;
  const p = hub.bestMove([], 'wasm:0', { schedule: [[1, 4]], aiIsFirst: true, onHandle: (h) => { handle = h; } });
  handle.stop();
  const r = await p;
  check(r.ok === false && r.reason === 'cancelled', 'bestMove stop resolves immediately');
  await new Promise((res) => setTimeout(res, 50));
  check(workers.length === 3, 'worker replaced after cancelling a running bestMove');
  const r2 = await hub.bestMove([], 'wasm:0', { schedule: [[1, 4]], aiIsFirst: true });
  check(r2.ok && r2.sq === 5, 'engine usable after restart');

  // 検討の読み筋は別 Worker(読み筋専用エンジン)で求め、onPv で届く。本体には pv = 0 で頼む
  const before = workers.length;
  let pvGot = null;
  const iters = [];
  await new Promise((resolve) => {
    hub.analyze([], 'wasm:0', { startPly: 6, maxPly: 6, topK: 1, pv: 1 }, {
      onIter: (m) => iters.push(m),
      onPv: (p) => { pvGot = p; resolve(); },
      onEnd: () => {},
    });
    setTimeout(resolve, 1000);
  });
  check(workers.length === before + 1, 'a helper worker is started for the pv');
  const mainMsg = workers[before - 1].sent.filter((m) => m.type === 'analyze').pop();
  check(mainMsg && mainMsg.pv === 0, 'main worker is asked without pv (no slowdown)');
  check(pvGot && pvGot.ply === 6 && pvGot.lines[0][0] === 0, `pv arrives via onPv (${JSON.stringify(pvGot)})`);
  // 棋譜解析(pvInline)は本体で求める
  hub.analyze([], 'wasm:0', { startPly: 6, maxPly: 6, topK: 1, pv: 1, pvInline: true }, { onEnd: () => {} });
  await new Promise((r) => setTimeout(r, 50));
  const inl = workers[before - 1].sent.filter((m) => m.type === 'analyze').pop();
  check(inl.pv === 1 && workers.length === before + 1, 'pvInline asks the main worker directly');
}

console.log(fail ? `\n${fail} FAILED` : '\nALL OK');
process.exit(fail ? 1 : 0);
