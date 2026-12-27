// 研究用 GUI のエンジン Worker(WASM バックエンド)。
//
// 既存の web/worker.js と同じ yonmoku.wasm を使うが、プロトコルは「局面を持たない」形にしてある。
//   - すべての要求に着手列 moves を添える。Worker は毎回 yon_load で局面を作り直す。
//   - そのため UI 側は棋譜ツリーを自由に行き来でき、Worker と局面がずれることがない。
//   - 同じ局面を続けて解析すると、エンジン側の解析セッション(置換表・root 順)はそのまま引き継がれる
//     (engine_api2.cpp は盤面ハッシュでセッションの同一性を判定している)。
//
// 要求(UI → Worker)
//   { type:'init' }
//   { type:'analyze', id, moves:[[x,y],...], model, startPly, maxPly, topK, freshTt, deadlineMs, pv }
//       pv = 読み筋を求める候補手の数(0 = 求めない)。各候補手の moves[i].pv に手順(マス番号の列)が入る。
//       startPly から 2 手ずつ深めて maxPly まで(0 = 上限なし)。1 反復ごとに 'iter' を返す。
//       startPly == maxPly にすれば「N 手読みを 1 回だけ」になる(棋譜解析で使う)。
//   { type:'stop', id }               走っている analyze を反復の合間で止める
//   { type:'bestmove', id, moves, model, schedule:[[turn,ply],...], aiIsFirst }
//   { type:'pv', id, moves, model, cands:[sq...], n, deadlineMs }   候補手それぞれの読み筋だけを求める
//       対局用。読み手数スケジュールに従って 1 手だけ考える(着手はしない)。
//
// 応答(Worker → UI)
//   { type:'ready', models, profiles, limits }
//   { type:'iter', id, ply, complete, forced, rootMoves, tied, ms, nodes, pvMs, moves:[{sq,scoreFirst,winRateFirst,isSolved,pv?}] }
//   { type:'end', id, reason }        stopped / maxply / exhausted / solved / deadline / invalid / badmoves / badmodel
//   { type:'bestmove', id, ok, sq, scoreFirst, winRateFirst, mate, ms, nodes, ply }
//   { type:'error', id?, message }
import YonmokuModule from '../yonmoku.js';
import { loadEndgameTable } from '../endgame-table.js';

let M = null;
let api = null;
let movesPtr = 0;
let schedTurnPtr = 0;
let schedPlyPtr = 0;
let maxRows = 8;

const SOLVED = 1e8;   // |評価値| がこれ以上なら勝敗を読み切っている

function post(m) { self.postMessage(m); }

async function boot() {
  M = await YonmokuModule();
  const c = (n, r, a) => M.cwrap(n, r, a);
  api = {
    init:         c('yon_init', null, []),
    newGame:      c('yon_new_game', null, ['number', 'number']),
    load:         c('yon_load', 'number', ['number', 'number']),
    analyze:      c('yon_analyze', 'number', []),
    status:       c('yon_status', 'number', []),
    moveCount:    c('yon_move_count', 'number', []),
    humanIsBlack: c('yon_human_is_black', 'number', []),
    lastScore:    c('yon_last_score', 'number', []),
    lastIsMate:   c('yon_last_is_mate', 'number', []),
    lastMs:       c('yon_last_ms', 'number', []),
    lastNodes:    c('yon_last_nodes', 'number', []),
    winRate:      c('yon_win_rate_black', 'number', []),
    currentPly:   c('yon_current_ply', 'number', []),
    setModel:     c('yon_set_model', 'number', ['number']),
    modelNum:     c('yon_model_num', 'number', []),
    modelCur:     c('yon_model_current', 'number', []),
    modelName:    c('yon_model_name', 'string', ['number']),
    modelWeights: c('yon_model_weights', 'string', ['number']),
    modelAvail:   c('yon_model_available', 'number', ['number']),
    modelDef:     c('yon_model_default', 'number', []),
    modelByStrength: c('yon_model_by_strength', 'number', ['number']),
    profileNum:   c('yon_profile_num', 'number', []),
    profileDef:   c('yon_profile_default', 'number', []),
    profileName:  c('yon_profile_name', 'string', ['number']),
    profilePlies: c('yon_profile_plies', 'number', ['number', 'number']),
    profileTurn:  c('yon_profile_turn', 'number', ['number']),
    setSchedule:  c('yon_set_schedule', 'number', ['number', 'number', 'number']),
    schedLen:     c('yon_schedule_len', 'number', []),
    schedTurn:    c('yon_schedule_turn', 'number', ['number']),
    schedPly:     c('yon_schedule_ply', 'number', ['number']),
    schedMaxRows: c('yon_schedule_max_rows', 'number', []),
    schedMaxPly:  c('yon_schedule_max_ply', 'number', []),
    schedMinPly:  c('yon_schedule_min_ply', 'number', []),
    setSeed:      c('yon_set_seed', null, ['number']),
    analyzePly:   c('yon_analyze_ply', 'number', ['number', 'number', 'number', 'number']),
    anaCount:     c('yon_ana_count', 'number', []),
    anaSq:        c('yon_ana_sq', 'number', ['number']),
    anaScore:     c('yon_ana_score', 'number', ['number']),
    anaWinrate:   c('yon_ana_winrate', 'number', ['number']),
    anaTied:      c('yon_ana_tied', 'number', []),
    anaForced:    c('yon_ana_forced', 'number', []),
    anaMs:        c('yon_ana_ms', 'number', []),
    anaNodes:     c('yon_ana_nodes', 'number', []),
    anaRootMoves: c('yon_ana_root_moves', 'number', []),
    anaMaxK:      c('yon_ana_max_k', 'number', []),
    anaMaxPly:    c('yon_ana_max_ply', 'number', []),
  };
  api.init();
  api.newGame(1, -1);
  movesPtr = M._malloc(64 * 2 * 4);
  maxRows = api.schedMaxRows();
  schedTurnPtr = M._malloc(maxRows * 4);
  schedPlyPtr = M._malloc(maxRows * 4);

  const models = [];
  for (let k = 0; k < api.modelNum(); k++) {
    const i = api.modelByStrength(k);   // 一覧は強い順(番号の順ではない)
    models.push({
      index: i,
      engine: api.modelName(i),      // 探索エンジン名 "alpha" / "core" / "plane" / "fast" / "plane_US_stick"
      weights: api.modelWeights(i),  // 重みバージョン "ver7.2" など
      available: api.modelAvail(i) === 1,
      isDefault: i === api.modelDef(),
    });
  }
  const profiles = [];
  for (let i = 0; i < api.profileNum(); i++) {
    profiles.push({
      index: i,
      name: api.profileName(i),
      rows: [0, 1, 2, 3].map((b) => [api.profileTurn(b), api.profilePlies(i, b)]),
      isDefault: i === api.profileDef(),
    });
  }
  post({
    type: 'ready',
    models,
    profiles,
    limits: {
      schedMaxRows: maxRows,
      schedMaxPly: api.schedMaxPly(),
      schedMinPly: api.schedMinPly(),
      anaMaxK: api.anaMaxK(),
      anaMaxPly: api.anaMaxPly(),
    },
  });
}

// ---- 局面・モデルの準備 ----

function useModel(index) {
  if (typeof index !== 'number' || index === api.modelCur()) return true;
  return api.setModel(index) === 0;
}

// 最終盤の判定表(約 31 MB)は、使う探索(core / plane / plane_US_stick / fast)で検討・対局を始めたときに裏で読む。届くまでは表なしで読む。
// この Worker は停止のたびに作り直されるので、1 秒たっても使われているときだけ読む(すぐ捨てられる Worker で無駄に読まない)。
// 読み筋専用の Worker では読まない(メモリが約 100 MB 増えるため)。
let table = 0;   // 0 = まだ / 1 = 予約・読み込み中・済み
function wantTable() {
  if (table || api.modelName(api.modelCur()) === 'alpha') return;
  table = 1;
  setTimeout(() => loadEndgameTable(M).then(() => post({ type: 'table', ok: true }), (err) => {
    table = 0;
    console.warn('判定表なしで続けます:', err);
    post({ type: 'table', ok: false });
  }), 1000);
}

function loadMoves(moves) {
  const n = moves.length;
  if (n > 64) return false;
  for (let i = 0; i < n; i++) {
    M.HEAP32[(movesPtr >> 2) + i * 2] = moves[i][0];
    M.HEAP32[(movesPtr >> 2) + i * 2 + 1] = moves[i][1];
  }
  return api.load(movesPtr, n * 2) === n;
}

function sameSchedule(rows) {
  if (api.schedLen() !== rows.length) return false;
  for (let i = 0; i < rows.length; i++) {
    if (api.schedTurn(i) !== rows[i][0] || api.schedPly(i) !== rows[i][1]) return false;
  }
  return true;
}

function writeSchedule(rows) {
  if (sameSchedule(rows)) return 0;   // ★設定すると置換表が消えるので、同じなら触らない
  for (let i = 0; i < rows.length; i++) {
    M.HEAP32[(schedTurnPtr >> 2) + i] = rows[i][0];
    M.HEAP32[(schedPlyPtr >> 2) + i] = rows[i][1];
  }
  return api.setSchedule(schedTurnPtr, schedPlyPtr, rows.length);
}

// ---- 読み筋 ----
// エンジンは root の各手の評価値しか返さないので、手順は「指して → 残りの手数で読み直す」を繰り返して求める。
//   root を N 手読みしたあと、候補手 c の読み筋は
//     c を指した局面を N-2 手読み(残り N-1 手を、評価関数の偶数手読みの前提に合わせて偶数に切り下げる)→ 最善手 m1
//     m1 を指した局面を N-2 手読み → m2、その次は N-4 手読み … と、残りの手数が尽きるか終局するまで続ける。
//   ★切り上げると root 探索より深く読むことになり、置換表が効かず桁違いに遅くなる(実測で 14 手読みが数分以上)。
//   直前の root 探索の置換表が残っているので、ほとんどの探索は置換表で早く終わる。
//   ★これは探索木の最善応手列(PV)そのものではなく「同じ深さで読み直した最善手の列」である。
function readPv(rootMoves, first, n, deadlineMs) {
  const line = [first];
  const moves = rootMoves.concat([[first % 4, (first >> 2) % 4]]);
  for (let i = 1; i < n; i++) {
    if (!loadMoves(moves) || api.status() !== 0) break;
    const r = n - i;                 // この局面から読みの末端までの残り手数
    const p = Math.max(2, r - (r % 2));   // 偶数に切り下げ(最後の 1 手だけは 2 手読み)
    if (64 - api.moveCount() < 1) break;
    if (api.analyzePly(p, 1, 0, deadlineMs) < 0 || api.anaCount() < 1) break;
    const sq = api.anaSq(0);
    line.push(sq);
    moves.push([sq % 4, (sq >> 2) % 4]);
  }
  return line;
}

// ---- 検討(反復深化)----
// WASM の探索は同期実行で Worker をブロックする。1 反復 = 1 タスクに切り出して
// setTimeout でキューへ戻し、反復の合間に stop を受け付ける(web/worker.js と同じ方式)。

let job = null;   // { id, ply, maxPly, topK, freshTt, deadlineMs, stop }

function endJob(reason) {
  const id = job ? job.id : undefined;
  job = null;
  post({ type: 'end', id, reason });
}

function step(j) {
  if (!job || j !== job) return;   // 差し替えられた古い検討の続きは捨てる
  if (job.stop) return endJob('stopped');
  if (job.maxPly > 0 && job.ply > job.maxPly) return endJob('maxply');
  if (!loadMoves(job.moves)) return endJob('badmoves');   // 読み筋で局面を動かしているので毎回 root に戻す
  const empty = 64 - api.moveCount();
  if (job.ply > empty) return endJob('exhausted');

  const r = api.analyzePly(job.ply, job.topK, job.freshTt ? 1 : 0, job.deadlineMs);
  if (r < 0) return endJob('invalid');

  const moves = [];
  for (let i = 0; i < api.anaCount(); i++) {
    const s = api.anaScore(i);
    moves.push({ sq: api.anaSq(i), scoreFirst: s, winRateFirst: api.anaWinrate(i), isSolved: Math.abs(s) >= SOLVED });
  }
  const forced = api.anaForced();
  const info = { rootMoves: api.anaRootMoves(), tied: api.anaTied(), ms: api.anaMs(), nodes: api.anaNodes() };
  // 読み筋(完走した深さだけ。途中で打ち切った深さの値は不完全なので求めない)
  let pvMs = 0;
  if (job.pv > 0 && r === 1) {
    const t0 = performance.now();
    for (let i = 0; i < Math.min(job.pv, moves.length); i++) {
      moves[i].pv = moves[i].isSolved && forced === 1 ? [moves[i].sq] : readPv(job.moves, moves[i].sq, job.ply, job.deadlineMs);
    }
    pvMs = performance.now() - t0;
  }
  post({
    type: 'iter',
    id: job.id,
    ply: job.ply,
    complete: r === 1,
    forced,
    ...info,
    pvMs,
    moves,
  });

  if (r === 0) return endJob('deadline');
  if (forced === 1) return endJob('solved');
  if (moves.length && moves[0].isSolved) return endJob('solved');

  job.ply += 2;
  setTimeout(step, 0, job);
}

function startAnalyze(m) {
  if (job) endJob('replaced');   // 前の検討は捨てる(結果は id で区別される)
  if (!useModel(m.model)) return post({ type: 'end', id: m.id, reason: 'badmodel' });
  if (!loadMoves(m.moves)) return post({ type: 'end', id: m.id, reason: 'badmoves' });
  if (api.status() !== 0) return post({ type: 'end', id: m.id, reason: 'invalid' });
  wantTable();
  api.setSeed(12345);
  let start = m.startPly | 0;
  if (start < 2) start = 2;
  if (start % 2) start += 1;
  job = {
    id: m.id,
    ply: start,
    maxPly: m.maxPly | 0,
    topK: Math.max(1, Math.min(api.anaMaxK(), m.topK | 0 || 3)),
    freshTt: !!m.freshTt,
    deadlineMs: Math.max(0, m.deadlineMs | 0),
    pv: Math.max(0, m.pv | 0),
    moves: m.moves,
    stop: false,
  };
  setTimeout(step, 0, job);
}

// ---- 読み筋だけを求める(読み筋専用の 2 つめの Worker が受ける)----
//   { type:'pv', id, moves, model, cands:[sq...], n, deadlineMs } → { type:'pv', id, ok, lines:[[sq...]...], ms }
function pvRequest(m) {
  if (job) endJob('replaced');
  if (!useModel(m.model)) return post({ type: 'pv', id: m.id, ok: false, reason: 'badmodel' });
  const t0 = performance.now();
  const lines = m.cands.map((sq) => readPv(m.moves, sq, m.n | 0, Math.max(0, m.deadlineMs | 0)));
  post({ type: 'pv', id: m.id, ok: true, lines, ms: performance.now() - t0 });
}

// ---- 対局(1 手だけ考える)----

function bestMove(m) {
  if (job) endJob('replaced');
  if (!useModel(m.model)) return post({ type: 'bestmove', id: m.id, ok: false, reason: 'badmodel' });
  // 評価関数の先後エントリは「AI の色」で決まる(engine_api2.cpp の ensure_ai)。
  // 色が変わるときだけ new_game で付け替える(置換表が消えるので毎手は呼ばない)。
  const humanIsBlack = m.aiIsFirst ? 0 : 1;
  if (api.humanIsBlack() !== humanIsBlack) api.newGame(humanIsBlack, -1);
  if (Array.isArray(m.schedule) && m.schedule.length) {
    const r = writeSchedule(m.schedule);
    if (r !== 0) return post({ type: 'bestmove', id: m.id, ok: false, reason: 'badschedule', code: r });
  }
  if (!loadMoves(m.moves)) return post({ type: 'bestmove', id: m.id, ok: false, reason: 'badmoves' });
  wantTable();
  const ply = api.currentPly();
  const sq = api.analyze();
  if (sq < 0) return post({ type: 'bestmove', id: m.id, ok: false, reason: 'invalid' });
  post({
    type: 'bestmove',
    id: m.id,
    ok: true,
    sq,
    scoreFirst: api.lastScore(),
    winRateFirst: api.winRate(),
    mate: api.lastIsMate() === 1,
    ms: api.lastMs(),
    nodes: api.lastNodes(),
    ply,
  });
}

self.onmessage = (e) => {
  const m = e.data;
  if (m.type === 'init') {
    boot().catch((err) => post({ type: 'error', message: String(err && err.message || err) }));
    return;
  }
  if (!api) return post({ type: 'error', id: m.id, message: 'engine not ready' });
  try {
    switch (m.type) {
      case 'analyze': startAnalyze(m); break;
      case 'stop': if (job && (m.id === undefined || m.id === job.id)) job.stop = true; break;
      case 'bestmove': bestMove(m); break;
      case 'pv': pvRequest(m); break;
      default: break;
    }
  } catch (err) {
    job = null;
    post({ type: 'error', id: m.id, message: String(err && err.message || err) });
  }
};
