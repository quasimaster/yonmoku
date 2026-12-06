// 立体四目並べ 研究盤(将棋 GUI 風の研究用 UI)
//
// 構成
//   kifu.js           盤面ルール・棋譜ツリー・読み書き(DOM 非依存)
//   engines.js        AI モデルの登録簿(バックエンド × モデル)
//   engine-worker.js  WASM エンジンを動かす Worker(局面を持たない。毎回着手列を受け取る)
//   app.js            画面(このファイル)
//
// 「局面」は常に棋譜ツリー上のノード cur で表す。着手は必ずツリーに追加され、
// 既存と違う手なら新しい変化になる。検討・解析・対局のすべてがこのツリーを読み書きする。
//
// 色: 先手 = 白(○)、後手 = 黒(●)。評価値・勝率はすべて先手(白)視点(+ なら白有利)。
// 用語は本文 tex に合わせる(決勝点 = そこに置けば 4 つ並ぶマス、浮き決勝点 = 直下が空いていてまだ置けない決勝点)。
import {
  Position, Kifu, sqX, sqY, sqZ, IDX, sqText, colorMark, colorName,
  toJSON, fromJSON, toText, parseAny, toMoveList,
} from './kifu.js';
import { EngineHub, SOLVED } from './engines.js';

const $ = (id) => document.getElementById(id);
const el = (tag, cls, text) => {
  const e = document.createElement(tag);
  if (cls) e.className = cls;
  if (text !== undefined) e.textContent = text;
  return e;
};
// 石の印(○●の文字だと選択行の白文字で見分けがつかなくなるので、色の固定された丸で描く)
const stoneMark = (i) => el('span', 'smark ' + (i % 2 === 0 ? 'w' : 'b'));
const moveEl = (tag, cls, n) => {
  const e = el(tag, cls);
  e.appendChild(stoneMark(n.ply - 1));
  e.appendChild(document.createTextNode(sqText(n.sq)));
  return e;
};

// ---------------------------------------------------------------------------
// 評価値の表記
// ---------------------------------------------------------------------------
const isSolved = (s) => Math.abs(s) >= SOLVED;
const winRate = (s) => (isSolved(s) || Math.abs(s) >= 1e6 ? (s > 0 ? 100 : 0) : 100 / (1 + Math.exp(-s / 400)));
function fmtScore(s) {
  if (s === undefined || s === null) return '—';
  if (isSolved(s)) return s > 0 ? '白 勝ち' : '黒 勝ち';
  return s > 0 ? `+${s}` : String(s);
}
function fmtScoreLong(s) {
  if (isSolved(s)) return s > 0 ? '先手(白) 勝ち(読み切り)' : '後手(黒) 勝ち(読み切り)';
  if (s === 0) return '互角 0';
  return s > 0 ? `白 +${s}` : `黒 +${-s}`;
}
const fmtMs = (ms) => (ms >= 10000 ? `${(ms / 1000).toFixed(1)}s` : ms >= 1000 ? `${(ms / 1000).toFixed(2)}s` : `${Math.round(ms)}ms`);
const fmtNodes = (n) => (n < 0 ? '—' : n >= 1e8 ? `${(n / 1e8).toFixed(2)}億` : n >= 1e4 ? `${(n / 1e4).toFixed(1)}万` : String(Math.round(n)));

// 手の良し悪し(解析結果がある場合のみ)。指した側から見た勝率の下落で判定する
const BAD_DROP = 20;
const DUBIOUS_DROP = 10;
function judge(n) {
  if (!n || !n.parent || !n.analysis || !n.parent.analysis) return null;
  const before = winRate(n.parent.analysis.scoreFirst);
  const after = winRate(n.analysis.scoreFirst);
  const drop = n.mover === 1 ? before - after : after - before;
  const match = n.parent.analysis.best === n.sq;
  let mark = null;
  if (!match && drop >= BAD_DROP) mark = 'bad';
  else if (!match && drop >= DUBIOUS_DROP) mark = 'dub';
  return { drop, match, mark };
}

// ---------------------------------------------------------------------------
// 状態
// ---------------------------------------------------------------------------
const hub = new EngineHub();
let kifu = new Kifu();
let cur = kifu.root;
let pos = new Position();
let hoverCol = -1;
let game = null;          // 対局中なら { players, token, record }
let gameToken = 0;
let batch = null;         // 棋譜解析中なら { cancel, handle }
let board3d = null;       // 3D 盤(初めて 3D に切り替えたときに作る)
let board3dLoading = null;
let animateNext = false;  // 次の描画で 3D の落下アニメーションを出すか(1 手指したときだけ)

const consider = {
  on: false, token: 0, handle: null, node: null,
  iter: null, hist: [], running: false, startedAt: 0, endReason: '',
};

const SETTINGS_KEY = 'yonmoku-research-settings';
const KIFU_KEY = 'yonmoku-research-kifu';
const settings = Object.assign({
  flipped: false, showReach: true, showTop: true, graphMode: 'score', showMarks: true, view: '2d', xray: false,
  consModel: '', consStart: 8, consMax: 0, consTopK: 3, consLimit: 600000, consFresh: false, consRecord: true, consPv: 'all', aPv: true,
  aModel: '', aPly: 12, aLimit: 60000,
  g: { p0: 'human', p1: 'ai', m0: '', m1: '', s0: '', s1: '', start: 'root', record: true },
  tab: 'graph',
}, JSON.parse(localStorage.getItem(SETTINGS_KEY) || '{}'));
const saveSettings = () => localStorage.setItem(SETTINGS_KEY, JSON.stringify(settings));

let saveTimer = 0;
function autosave() {
  clearTimeout(saveTimer);
  saveTimer = setTimeout(() => {
    try {
      localStorage.setItem(KIFU_KEY, JSON.stringify({ kifu: JSON.parse(toJSON(kifu)), cursor: cur.moves() }));
    } catch (e) { console.warn('autosave failed', e); }
  }, 400);
}

function toast(msg, err = false) {
  const t = $('toast');
  t.textContent = msg;
  t.className = 'toast' + (err ? ' err' : '');
  clearTimeout(toast.timer);
  toast.timer = setTimeout(() => t.classList.add('hidden'), err ? 5000 : 2200);
}

// ---------------------------------------------------------------------------
// 盤(4 段を横に並べた 2D 表示 + 俯瞰図)
// ---------------------------------------------------------------------------
const cellEls = new Array(64);
const tvEls = new Array(16);

// 表示上の (行 r, 列 c) → 盤の (x, y)。r = 0 が一番上の行。
// 左下が (1,1): x は左→右に 1〜4、y は下→上に 1〜4(数学の座標と同じ向き)。反転時は 180° 回して右上が (1,1)。
function displayToXY(r, c) {
  return settings.flipped ? [3 - c, r] : [c, 3 - r];
}

function buildBoard() {
  const layers = $('layers');
  layers.innerHTML = '';
  for (let z = 0; z < 4; z++) {
    const L = el('div', 'layer');
    L.appendChild(el('div', 'layer-title', `${z + 1} 段目${z === 0 ? '(下)' : z === 3 ? '(上)' : ''}`));
    const g = el('div', 'grid4');
    for (let r = 0; r < 4; r++) {
      const [, yLabel] = displayToXY(r, 0);
      g.appendChild(el('div', 'axis', String(yLabel + 1)));
      for (let c = 0; c < 4; c++) {
        const [x, y] = displayToXY(r, c);
        const cell = el('div', 'cell');
        cell.dataset.x = x; cell.dataset.y = y;
        cellEls[IDX(x, y, z)] = cell;
        g.appendChild(cell);
      }
    }
    g.appendChild(el('div', 'axis', ''));
    for (let c = 0; c < 4; c++) g.appendChild(el('div', 'axis', String(displayToXY(0, c)[0] + 1)));
    L.appendChild(g);
    layers.appendChild(L);
  }
  const tv = $('topview');
  tv.innerHTML = '';
  for (let r = 0; r < 4; r++) for (let c = 0; c < 4; c++) {
    const [x, y] = displayToXY(r, c);
    const col = el('div', 'tv-col');
    col.dataset.x = x; col.dataset.y = y;
    col.title = `(${x + 1},${y + 1})`;
    for (let z = 0; z < 4; z++) col.appendChild(el('span', 'e'));
    tvEls[x + y * 4] = col;
    tv.appendChild(col);
  }
}

function onBoardEvent(e) {
  const t = e.target.closest('.cell, .tv-col');
  if (e.type === 'mouseleave') { setHover(-1); return; }
  if (!t) { if (e.type === 'mouseover') setHover(-1); return; }
  const x = Number(t.dataset.x), y = Number(t.dataset.y);
  if (e.type === 'mouseover') setHover(x + y * 4);
  else if (e.type === 'click') playByUser(x, y);
}

function setHover(col) {
  if (col === hoverCol) return;
  hoverCol = col;
  renderBoard();
}

function currentCands() {
  // 検討中ならその結果、そうでなければ棋譜に記録された解析結果
  if (consider.on && consider.node === cur && consider.iter) {
    return { stored: false, list: consider.iter.moves.map((m) => m.sq) };
  }
  if (cur.analysis && cur.analysis.cands) return { stored: true, list: cur.analysis.cands.map((c) => c.sq) };
  if (cur.analysis && cur.analysis.best >= 0) return { stored: true, list: [cur.analysis.best] };
  return { stored: true, list: [] };
}

function renderBoard() {
  const last = cur.sq;
  const win = new Set(pos.winLine || []);
  const reachF = settings.showReach ? pos.reaches(1) : new Set();
  const reachS = settings.showReach ? pos.reaches(2) : new Set();
  const cands = currentCands();
  const rankOf = new Map(cands.list.map((sq, i) => [sq, i + 1]));
  const canInput = canUserPlay();
  // 手順番号(石の上に小さく出す)
  const order = new Map(cur.path().slice(1).map((n) => [n.sq, n.ply]));
  // 読み筋のプレビュー: 読み筋の石を薄く置き、その石が何手目になるか(実際の石の手数の続き)を書く
  const pvOrder = new Map();
  let view = pos;
  if (pvPreview && pvPreview.node === cur) {
    view = pos.clone();
    for (const sq of pvPreview.line) {
      if (!view.play(sqX(sq), sqY(sq))) break;
      pvOrder.set(sq, cur.ply + pvOrder.size + 1);
    }
  }

  for (let sq = 0; sq < 64; sq++) {
    const x = sqX(sq), y = sqY(sq), z = sqZ(sq);
    const cell = cellEls[sq];
    const v = view.cells[sq];
    const landingZ = pos.landing(x, y);
    const landing = !pos.over && landingZ === z;
    const col = x + y * 4;
    cell.className = 'cell';
    if (v === 0 && pos.landing(x, y) >= 0 && z > pos.landing(x, y)) cell.classList.add('dim');
    if (col === hoverCol) cell.classList.add('col-hover');
    if (landing) cell.classList.add('landing');
    if (landing && col === hoverCol && canInput) cell.classList.add('ghost');
    if (!canInput || pos.landing(x, y) < 0) cell.classList.add('blocked');
    if (sq === last) cell.classList.add('last');
    if (win.has(sq)) cell.classList.add('win');
    cell.innerHTML = '';
    if (v) {
      const isPv = pvOrder.has(sq);
      const s = el('div', 'stone ' + (v === 1 ? 'w' : 'b') + (isPv ? ' pv' : ''));
      s.appendChild(el('span', 'num', String(isPv ? pvOrder.get(sq) : order.get(sq) || '')));
      cell.appendChild(s);
    }
    const floating = landingZ >= 0 && z > landingZ;   // 直下が空いている = 浮き決勝点
    if (!v && reachF.has(sq)) cell.appendChild(el('span', 'reach w' + (floating ? ' float' : ''), '▲'));
    if (!v && reachS.has(sq)) cell.appendChild(el('span', 'reach b' + (floating ? ' float' : ''), '▲'));
    if (rankOf.has(sq) && !v && !pvOrder.size) {
      const r = rankOf.get(sq);
      cell.appendChild(el('span', 'cand ' + (cands.stored ? 'stored' : r <= 3 ? `r${r}` : 'rn'), String(r)));
    }
    const kind = floating ? '浮き決勝点' : '決勝点';
    cell.title = `(${x + 1},${y + 1}) ${z + 1}段` + (reachF.has(sq) ? ` / 白の${kind}` : '') + (reachS.has(sq) ? ` / 黒の${kind}` : '');
  }
  for (let c = 0; c < 16; c++) {
    const spans = tvEls[c].children;
    for (let z = 0; z < 4; z++) {
      const v = view.cells[c + z * 16];
      spans[z].className = (v === 1 ? 'w' : v === 2 ? 'b' : 'e') + (pvOrder.has(c + z * 16) ? ' pv' : '');
    }
  }
  $('topview-wrap').classList.toggle('hidden', !settings.showTop);
  render3D(cands, reachF, reachS, view, pvOrder);
}

// ---------------------------------------------------------------------------
// 3D 盤(board3d.js)。three.js は 3D に切り替えたときに初めて読み込む
// ---------------------------------------------------------------------------
function render3D(cands, reachF, reachS, view = pos, pvOrder = new Map()) {
  if (!board3d || settings.view !== '3d') return;
  const landing = [];
  for (let y = 0; y < 4; y++) for (let x = 0; x < 4; x++) landing.push(pos.over ? -1 : pos.landing(x, y));
  board3d.update({
    cells: view.cells,
    pvSet: new Set(pvOrder.keys()),
    last: cur.sq,
    winLine: pos.winLine || [],
    landing,
    canInput: canUserPlay(),
    firstToMove: pos.firstToMove,
    cands: pvOrder.size ? [] : cands.list,
    candsStored: cands.stored,
    reachFirst: reachF,
    reachSecond: reachS,
    animate: animateNext,
  });
  animateNext = false;
}

async function setView(view) {
  if (view === '3d' && !board3d) {
    try {
      board3dLoading = board3dLoading || import('./board3d.js');
      const { createBoard3D } = await board3dLoading;
      board3d = createBoard3D($('board3d'), { onColumnClick: (x, y) => playByUser(x, y) });
      board3d.setXray(settings.xray);
      board3d.setFlipped(settings.flipped);
    } catch (e) {
      console.warn('3D view unavailable', e);
      board3dLoading = null;
      toast('3D 表示を開始できませんでした(WebGL が使えない環境の可能性があります)', true);
      view = '2d';
    }
  }
  settings.view = view;
  saveSettings();
  const is3d = view === '3d';
  $('board-wrap').classList.toggle('hidden', is3d);
  $('board3d').classList.toggle('hidden', !is3d);
  $('view3d-tools').classList.toggle('hidden', !is3d);
  $('view-2d').classList.toggle('on', !is3d);
  $('view-3d').classList.toggle('on', is3d);
  if (board3d) board3d.setVisible(is3d);
  renderBoard();
}

// ---------------------------------------------------------------------------
// 局面移動
// ---------------------------------------------------------------------------
function goTo(node, { fromGame = false } = {}) {
  if (!node) return;
  if (game && !fromGame && node !== cur) { toast('対局中は棋譜を移動できません(中断してください)'); return; }
  cur = node;
  kifu.select(node);
  pos = Position.fromMoves(node.moves());
  renderAll();
  autosave();
  scheduleConsider();
}

function lineNodes() { return kifu.line(); }

function navigate(cmd) {
  const line = lineNodes();
  const i = line.indexOf(cur);
  const to = (k) => goTo(line[Math.max(0, Math.min(line.length - 1, k))]);
  switch (cmd) {
    case 'first': to(0); break;
    case 'last': to(line.length - 1); break;
    case 'prev': to(i - 1); break;
    case 'next': to(i + 1); break;
    case 'back5': to(i - 5); break;
    case 'fwd5': to(i + 5); break;
    default: break;
  }
}

function switchVariation(delta) {
  // この手の変化(兄弟)を切り替える。分岐が無ければ次の手の変化を切り替える
  let sib = cur.parent ? cur.parent.children : [];
  let base = cur;
  if (sib.length < 2 && cur.children.length > 1) {
    sib = cur.children; base = cur.children[Math.min(cur.sel, sib.length - 1)];
    const j = (sib.indexOf(base) + delta + sib.length) % sib.length;
    cur.sel = j;
    renderAll(); autosave();
    return;
  }
  if (sib.length < 2) return;
  const j = (sib.indexOf(base) + delta + sib.length) % sib.length;
  goTo(sib[j]);
}

function canUserPlay() {
  if (pos.over || batch) return false;
  if (!game) return true;
  return game.players[pos.firstToMove ? 0 : 1].type === 'human';
}

function playByUser(x, y) {
  if (!canUserPlay()) {
    if (game) toast('AI の手番です');
    else if (batch) toast('棋譜解析中です');
    return;
  }
  if (!pos.canPlay(x, y)) { toast('その列は満杯です'); return; }
  playMove(x, y);
}

function playMove(x, y) {
  const n = kifu.addMove(cur, x, y, pos.clone());
  if (!n) return false;
  animateNext = true;
  goTo(n, { fromGame: true });
  if (game) setTimeout(gameStep, 30);
  return true;
}

// ---------------------------------------------------------------------------
// 表示の更新
// ---------------------------------------------------------------------------
function renderAll() {
  renderBoard();
  renderPlayers();
  renderEval();
  renderKifu();
  renderVariations();
  renderComment();
  renderConsider();
  renderGraph();
  if (settings.tab === 'tree') renderTree();
  if (settings.tab === 'report') renderReport();
}

function renderPlayers() {
  $('name-first').textContent = '先手(白) ' + (kifu.meta.first || '');
  $('name-second').textContent = '後手(黒) ' + (kifu.meta.second || '');
  const bt = !pos.over && pos.firstToMove;
  const wt = !pos.over && !pos.firstToMove;
  $('bar-first').classList.toggle('active', bt);
  $('bar-second').classList.toggle('active', wt);
  $('pos-info').textContent = cur.isRoot ? '開始局面' : `${cur.ply} 手目 ${colorMark(cur.ply - 1)}${sqText(cur.sq)}`;
  const sl = $('status-line');
  if (pos.winner === 1 || pos.winner === 2) sl.textContent = `まで ${pos.count} 手で${pos.winner === 1 ? '先手(白)' : '後手(黒)'}の勝ち`;
  else if (pos.winner === 3) sl.textContent = '盤が埋まって引き分け';
  else {
    const rb = pos.reaches(1, true).size, rw = pos.reaches(2, true).size;
    const parts = [];
    if (rb) parts.push(`白の決勝点(すぐ置ける) ${rb}`);
    if (rw) parts.push(`黒の決勝点(すぐ置ける) ${rw}`);
    sl.textContent = parts.join(' / ');
  }
}

function currentEval() {
  if (pos.winner === 1) return { s: 1e9, src: '終局' };
  if (pos.winner === 2) return { s: -1e9, src: '終局' };
  if (pos.winner === 3) return { s: 0, src: '終局' };
  if (consider.on && consider.node === cur && consider.iter && consider.iter.moves.length) {
    return { s: consider.iter.moves[0].scoreFirst, src: `検討 ${consider.iter.ply} 手読み` };
  }
  if (cur.analysis) return { s: cur.analysis.scoreFirst, src: `${cur.analysis.ply} 手読み` };
  return null;
}

function renderEval() {
  const e = currentEval();
  if (!e) {
    $('eval-label').textContent = '評価値 —';
    $('eval-wr').textContent = '未解析';
    $('evalbar-first').style.width = '50%';
    return;
  }
  const wr = winRate(e.s);
  $('eval-label').textContent = fmtScoreLong(e.s);
  $('eval-wr').textContent = `白 ${wr.toFixed(1)}%`;
  $('eval-wr').title = e.src;
  $('evalbar-first').style.width = `${wr}%`;
}

function renderKifu() {
  const tb = $('kifu-list').tBodies[0];
  tb.innerHTML = '';
  const line = lineNodes();
  let curRow = null;
  for (const n of line) {
    const tr = el('tr');
    tr.dataset.id = n.id;
    if (n === cur) { tr.className = 'cur'; curRow = tr; }
    tr.appendChild(el('td', 'ply', String(n.ply)));
    const mv = n.isRoot ? el('td') : moveEl('td', '', n);
    if (n.isRoot) mv.textContent = '=== 開始局面 ===';
    else {
      if (n.siblings().length > 1) mv.appendChild(el('span', 'branch', '+'));
    }
    if (n.comment) mv.appendChild(el('span', 'cm', '*'));
    tr.appendChild(mv);
    tr.appendChild(el('td', 'ev', n.analysis ? fmtScore(n.analysis.scoreFirst) : ''));
    const mk = el('td');
    const j = settings.showMarks ? judge(n) : null;
    if (j && j.mark === 'bad') mk.appendChild(el('span', 'mark bad', '悪手'));
    else if (j && j.mark === 'dub') mk.appendChild(el('span', 'mark dub', '疑問'));
    tr.appendChild(mk);
    tb.appendChild(tr);
  }
  const last = line[line.length - 1];
  const endPos = last === cur ? pos : Position.fromMoves(last.moves());
  if (endPos.over) {
    const tr = el('tr');
    tr.appendChild(el('td', 'ply', ''));
    const td = el('td', 'muted', endPos.winner === 3 ? `まで${last.ply}手で引き分け` : `まで${last.ply}手で${endPos.winner === 1 ? '黒' : '白'}の勝ち`);
    td.colSpan = 3;
    tr.appendChild(td);
    tb.appendChild(tr);
  }
  $('kifu-title').textContent = `${kifu.countNodes() - 1} 局面`;
  if (curRow) curRow.scrollIntoView({ block: 'nearest' });
}

function renderVariations() {
  const ul = $('var-list');
  ul.innerHTML = '';
  let list = [], selected = null, label = '';
  if (cur.parent && cur.parent.children.length > 1) {
    list = cur.parent.children; selected = cur; label = `${cur.ply} 手目の変化 ${list.length} 通り(↑↓)`;
  } else if (cur.children.length > 1) {
    list = cur.children; selected = cur.children[Math.min(cur.sel, list.length - 1)];
    label = `次の ${cur.ply + 1} 手目の変化 ${list.length} 通り(↑↓)`;
  } else {
    label = 'なし';
  }
  $('var-info').textContent = label;
  list.forEach((n, i) => {
    const li = el('li');
    if (n === selected) li.className = 'sel';
    li.appendChild(el('span', '', `${i === 0 ? '本譜' : '変化' + i}`));
    li.appendChild(moveEl('span', '', n));
    li.appendChild(el('span', 'ev', n.analysis ? fmtScore(n.analysis.scoreFirst) : ''));
    li.onclick = () => { if (!game) goTo(n); };
    ul.appendChild(li);
  });
}

function renderComment() {
  const ta = $('comment');
  if (document.activeElement !== ta || ta.dataset.id !== String(cur.id)) {
    ta.value = cur.comment || '';
    ta.dataset.id = cur.id;
  }
}

// ---------------------------------------------------------------------------
// 評価値グラフ
// ---------------------------------------------------------------------------
function renderGraph() {
  const svg = $('graph');
  const w = svg.clientWidth || 600, h = svg.clientHeight || 160;
  svg.setAttribute('viewBox', `0 0 ${w} ${h}`);
  const line = lineNodes();
  const maxPly = Math.max(20, line[line.length - 1].ply);
  const padL = 44, padR = 10, padT = 8, padB = 18;
  const gw = w - padL - padR, gh = h - padT - padB;
  const X = (ply) => padL + (gw * ply) / maxPly;
  const pts = line.filter((n) => n.analysis).map((n) => ({ n, s: n.analysis.scoreFirst }));
  const wrMode = settings.graphMode === 'wr';
  let ymax = 1000;
  if (!wrMode) {
    for (const p of pts) if (!isSolved(p.s)) ymax = Math.max(ymax, Math.abs(p.s));
    ymax = Math.min(ymax, 5000);
    ymax = Math.ceil(ymax / 500) * 500;
  }
  const val = (s) => (wrMode ? winRate(s) - 50 : Math.max(-ymax, Math.min(ymax, isSolved(s) ? Math.sign(s) * ymax : s)));
  const range = wrMode ? 50 : ymax;
  const Y = (v) => padT + gh / 2 - (gh / 2) * (v / range);

  const parts = [];
  parts.push(`<rect x="${padL}" y="${padT}" width="${gw}" height="${gh / 2}" fill="#f4f1ea"/>`);
  parts.push(`<rect x="${padL}" y="${padT + gh / 2}" width="${gw}" height="${gh / 2}" fill="#ffffff"/>`);
  // 目盛り
  const ticks = wrMode ? [50, 25, 0, -25, -50] : [ymax, ymax / 2, 0, -ymax / 2, -ymax];
  for (const t of ticks) {
    const lab = wrMode ? `${t + 50}%` : (t > 0 ? `+${t}` : String(t));
    parts.push(`<line x1="${padL}" x2="${w - padR}" y1="${Y(t)}" y2="${Y(t)}" stroke="${t === 0 ? '#9a948a' : '#e3dfd6'}" stroke-width="1"/>`);
    parts.push(`<text x="${padL - 4}" y="${Y(t) + 4}" font-size="10" text-anchor="end" fill="#7a746a">${lab}</text>`);
  }
  for (let p = 0; p <= maxPly; p += 8) {
    parts.push(`<line x1="${X(p)}" x2="${X(p)}" y1="${padT}" y2="${padT + gh}" stroke="#eeeae2"/>`);
    parts.push(`<text x="${X(p)}" y="${h - 4}" font-size="10" text-anchor="middle" fill="#7a746a">${p}</text>`);
  }
  if (pts.length) {
    const d = pts.map((p, i) => `${i ? 'L' : 'M'}${X(p.n.ply).toFixed(1)},${Y(val(p.s)).toFixed(1)}`).join(' ');
    const area = `M${X(pts[0].n.ply)},${Y(0)} ` + pts.map((p) => `L${X(p.n.ply).toFixed(1)},${Y(val(p.s)).toFixed(1)}`).join(' ') + ` L${X(pts[pts.length - 1].n.ply)},${Y(0)} Z`;
    parts.push(`<path d="${area}" fill="rgba(42,111,219,.12)"/>`);
    parts.push(`<path d="${d}" fill="none" stroke="#2a6fdb" stroke-width="1.8"/>`);
    for (const p of pts) {
      const j = settings.showMarks ? judge(p.n) : null;
      const color = j && j.mark === 'bad' ? '#d23c3c' : j && j.mark === 'dub' ? '#d98a1c' : p.n.mover === 1 ? '#ffffff' : '#1f1f22';
      const r = j && j.mark ? 4 : 2.6;
      parts.push(`<circle cx="${X(p.n.ply)}" cy="${Y(val(p.s))}" r="${r}" fill="${color}" stroke="#2a6fdb" stroke-width="1"/>`);
    }
  }
  parts.push(`<line x1="${X(cur.ply)}" x2="${X(cur.ply)}" y1="${padT}" y2="${padT + gh}" stroke="#d23c3c" stroke-width="1.5"/>`);
  svg.innerHTML = parts.join('');
  svg.onclick = (ev) => {
    const r = svg.getBoundingClientRect();
    const ply = Math.round(((ev.clientX - r.left) * (w / r.width) - padL) / gw * maxPly);
    const tgt = line.find((n) => n.ply === Math.max(0, Math.min(ply, line[line.length - 1].ply)));
    if (tgt) goTo(tgt);
  };
  const analyzed = pts.length;
  $('graph-legend').textContent = `${wrMode ? '先手(白)勝率' : '評価値(先手 = 白 視点。上が白有利)'} / 解析済み ${analyzed} / ${line.length} 局面` +
    (analyzed ? '' : ' — 検討(棋譜に記録)か棋譜解析を行うと表示されます') + ' / 赤 = 悪手, 橙 = 疑問手';
}

// ---------------------------------------------------------------------------
// 分岐ツリー
// ---------------------------------------------------------------------------
const TREE_MAX = 5000;
function renderTree() {
  const svg = $('tree');
  const total = kifu.countNodes();
  if (total > TREE_MAX) {
    svg.setAttribute('width', 400); svg.setAttribute('height', 40);
    svg.innerHTML = `<text x="8" y="24" font-size="12" fill="#7a746a">局面数が多すぎるため(${total})ツリーを表示できません</text>`;
    return;
  }
  const DX = 24, DY = 22, R = 7, OX = 14, OY = 14;
  const at = new Map();
  let row = 0, maxPly = 0;
  const lay = (n) => {
    at.set(n, { x: OX + n.ply * DX, y: OY + row * DY });
    maxPly = Math.max(maxPly, n.ply);
    n.children.forEach((c, i) => { if (i > 0) row++; lay(c); });
  };
  lay(kifu.root);
  const onLine = new Set(lineNodes());
  const edges = [], nodes = [];
  for (const [n, p] of at) {
    if (n.parent) {
      const q = at.get(n.parent);
      const hl = onLine.has(n);
      edges.push(`<path d="M${q.x},${q.y} L${q.x + DX / 2},${p.y} L${p.x},${p.y}" fill="none" stroke="${hl ? '#2a6fdb' : '#b9b2a5'}" stroke-width="${hl ? 2 : 1}"/>`);
    }
    const fill = n.isRoot ? '#c8a165' : n.mover === 1 ? '#f7f5ef' : '#1f1f22';
    const j = settings.showMarks ? judge(n) : null;
    const stroke = n === cur ? '#d23c3c' : j && j.mark === 'bad' ? '#d23c3c' : j && j.mark === 'dub' ? '#d98a1c' : '#555';
    const sw = n === cur ? 3 : j && j.mark ? 2 : 1;
    const title = n.isRoot ? '開始局面' : `${n.ply}手目 ${colorMark(n.ply - 1)}${sqText(n.sq)}` + (n.analysis ? ` 評価値 ${fmtScore(n.analysis.scoreFirst)}` : '') + (n.comment ? `\n${n.comment}` : '');
    nodes.push(`<g class="tn" data-id="${n.id}"><title>${title.replace(/[<&]/g, (c) => (c === '<' ? '&lt;' : '&amp;'))}</title><circle cx="${p.x}" cy="${p.y}" r="${R}" fill="${fill}" stroke="${stroke}" stroke-width="${sw}"/>${n.comment ? `<circle cx="${p.x + 6}" cy="${p.y - 6}" r="2.5" fill="#2a6fdb"/>` : ''}</g>`);
  }
  const W = OX * 2 + maxPly * DX, H = OY * 2 + row * DY;
  svg.setAttribute('width', W); svg.setAttribute('height', H);
  // 手数の目盛り
  const ruler = [];
  for (let p = 0; p <= maxPly; p += 4) ruler.push(`<text x="${OX + p * DX}" y="${H - 1}" font-size="9" text-anchor="middle" fill="#a8a196">${p}</text>`);
  svg.innerHTML = edges.join('') + nodes.join('') + ruler.join('');
  svg.onclick = (ev) => {
    const g = ev.target.closest('.tn');
    if (!g) return;
    const n = kifu.findById(Number(g.dataset.id));
    if (n) goTo(n);
  };
  const p = at.get(cur);
  const wrap = $('tree-wrap');
  if (p && (p.x < wrap.scrollLeft || p.x > wrap.scrollLeft + wrap.clientWidth - 20 || p.y < wrap.scrollTop || p.y > wrap.scrollTop + wrap.clientHeight - 20)) {
    wrap.scrollTo({ left: p.x - wrap.clientWidth / 2, top: p.y - wrap.clientHeight / 2 });
  }
}

// ---------------------------------------------------------------------------
// 解析レポート(表示中の手順)
// ---------------------------------------------------------------------------
function renderReport() {
  const box = $('report');
  const line = lineNodes().slice(1);
  const stat = [0, 1].map(() => ({ n: 0, match: 0, bad: [], dub: [], loss: 0 }));
  for (const n of line) {
    const j = judge(n);
    if (!j) continue;
    const s = stat[n.mover === 1 ? 0 : 1];
    s.n++;
    if (j.match) s.match++;
    s.loss += Math.max(0, j.drop);
    if (j.mark === 'bad') s.bad.push(n);
    if (j.mark === 'dub') s.dub.push(n);
  }
  const models = new Set(line.filter((n) => n.analysis).map((n) => n.analysis.model));
  const plies = new Set(line.filter((n) => n.analysis && n.analysis.src !== 'terminal').map((n) => n.analysis.ply));
  const link = (n) => `<span class="mv-link" data-id="${n.id}">${n.ply}手目 ${sqText(n.sq)}</span>`;
  const pct = (a, b) => (b ? `${((a / b) * 100).toFixed(1)}%` : '—');
  box.innerHTML = `
    <div>表示中の手順(${line.length} 手)の解析結果。判定は「指した側から見た勝率」の下落で、
    ${BAD_DROP} pt 以上 = 悪手 / ${DUBIOUS_DROP} pt 以上 = 疑問手(最善手と一致した手は除く)。</div>
    <table>
      <tr><th></th><th>○ 先手(白)</th><th>● 後手(黒)</th></tr>
      <tr><td>判定できた手</td><td>${stat[0].n}</td><td>${stat[1].n}</td></tr>
      <tr><td>最善手との一致率</td><td>${pct(stat[0].match, stat[0].n)}</td><td>${pct(stat[1].match, stat[1].n)}</td></tr>
      <tr><td>平均勝率損失</td><td>${stat[0].n ? (stat[0].loss / stat[0].n).toFixed(1) + ' pt' : '—'}</td><td>${stat[1].n ? (stat[1].loss / stat[1].n).toFixed(1) + ' pt' : '—'}</td></tr>
      <tr><td>悪手</td><td>${stat[0].bad.length}</td><td>${stat[1].bad.length}</td></tr>
      <tr><td>疑問手</td><td>${stat[0].dub.length}</td><td>${stat[1].dub.length}</td></tr>
    </table>
    <div>悪手: ${[...stat[0].bad, ...stat[1].bad].sort((a, b) => a.ply - b.ply).map(link).join('、') || 'なし'}</div>
    <div>疑問手: ${[...stat[0].dub, ...stat[1].dub].sort((a, b) => a.ply - b.ply).map(link).join('、') || 'なし'}</div>
    <p class="note">使われた解析: モデル ${[...models].map((m) => (hub.model(m) ? hub.model(m).label : m)).join(', ') || '—'} /
    読み手数 ${[...plies].sort((a, b) => a - b).join(', ') || '—'}。読み手数やモデルが混ざると比較の精度が下がります。</p>`;
  box.querySelectorAll('.mv-link').forEach((a) => { a.onclick = () => goTo(kifu.findById(Number(a.dataset.id))); });

  // 悪手・疑問手ごとに「最善手とその読み筋」を並べる(指す前の局面の解析結果から)
  const marked = [...stat[0].bad, ...stat[1].bad, ...stat[0].dub, ...stat[1].dub].sort((a, b) => a.ply - b.ply);
  if (!marked.length) return;
  const tbl = el('table', 'report-pv');
  tbl.innerHTML = '<tr><th>手</th><th>判定</th><th>勝率の下落</th><th>最善手と読み筋</th><th></th></tr>';
  for (const n of marked) {
    const j = judge(n);
    const a = n.parent.analysis;
    const best = a.cands && a.cands.find((c) => c.sq === a.best);
    const tr = el('tr');
    const mv = el('td');
    const ln = el('span', 'mv-link', `${n.ply}手目 `);
    ln.appendChild(stoneMark(n.ply - 1));
    ln.appendChild(document.createTextNode(sqText(n.sq)));
    ln.onclick = () => goTo(n);
    mv.appendChild(ln);
    tr.appendChild(mv);
    tr.appendChild(el('td', j.mark === 'bad' ? 'mark bad' : 'mark dub', j.mark === 'bad' ? '悪手' : '疑問'));
    tr.appendChild(el('td', '', `${j.drop.toFixed(1)} pt`));
    const pvTd = el('td', 'pv-cell');
    if (best && best.pv) pvTd.appendChild(pvLineEl(best.pv, n.ply - 1));
    else pvTd.appendChild(el('span', 'pv-line', a.best >= 0 ? `${colorMark(n.ply - 1)}${sqText(a.best)}(読み筋なし)` : '—'));
    tr.appendChild(pvTd);
    const act = el('td');
    if (best && best.pv) {
      const b = el('button', '', '変化に追加');
      b.title = '指す前の局面から、この読み筋を変化として追加';
      b.onclick = () => { const back = cur; goTo(n.parent); addPvToKifu(best.pv); goTo(back); };
      b.disabled = !!game || !!batch;
      act.appendChild(b);
    }
    tr.appendChild(act);
    tbl.appendChild(tr);
  }
  box.appendChild(el('div', 'report-sub', '悪手・疑問手と、その局面での最善手の読み筋'));
  box.appendChild(tbl);
}

// ---------------------------------------------------------------------------
// 検討
// ---------------------------------------------------------------------------
let considerTimer = 0;
function scheduleConsider() {
  if (!consider.on) return;
  clearTimeout(considerTimer);
  considerTimer = setTimeout(restartConsider, 120);
}

function considerOpts() {
  return {
    startPly: Number($('cons-start').value),
    maxPly: Number($('cons-max').value),
    topK: Number($('cons-topk').value),
    deadlineMs: Number($('cons-limit').value),
    freshTt: $('cons-fresh').checked,
    // 読み筋: 'all' = 全候補 / '1' = 1 位のみ / '0' = 求めない。別スレッドで並行して求める(engines.js)
    pv: $('cons-pv').value === 'all' ? Number($('cons-topk').value) : Number($('cons-pv').value),
  };
}

function restartConsider() {
  if (!consider.on) return;
  const token = ++consider.token;
  if (consider.handle) consider.handle.stop();
  consider.node = cur;
  consider.iter = null;
  consider.pv = null;
  consider.hist = [];
  consider.endReason = '';
  if (pos.over) {
    consider.running = false;
    consider.endReason = '終局しています';
    renderConsider();
    return;
  }
  consider.running = true;
  consider.startedAt = performance.now();
  const modelId = $('cons-model').value;
  const node = cur;
  consider.handle = hub.analyze(node.moves(), modelId, considerOpts(), {
    onIter: (m) => {
      if (token !== consider.token) return;
      consider.iter = m;
      consider.hist.unshift(m);
      if (m.complete && $('cons-record').checked && m.moves.length) recordAnalysis(node, modelId, m, 'consider');
      renderConsider();
      renderBoard();
      renderEval();
      if (node === cur) { renderKifu(); renderGraph(); }
    },
    onPv: (p) => {
      if (token !== consider.token) return;
      consider.pv = p;
      // 同じ深さの結果を棋譜に記録済みなら、その候補手に読み筋も付ける
      const a = node.analysis;
      if (a && a.src === 'consider' && a.ply === p.ply && a.cands) {
        a.cands.forEach((c, i) => { if (p.lines[i] && p.lines[i][0] === c.sq) c.pv = p.lines[i]; });
        autosave();
      }
      renderConsider();
    },
    onEnd: (reason) => {
      if (token !== consider.token) return;
      consider.running = false;
      consider.endReason = reason;
      renderConsider();
    },
  });
  renderConsider();
}

// 候補手 sq の読み筋(手順のマス番号の列)と、それが何手読みの時点のものか
function pvFor(sq, i) {
  const it = consider.on && consider.node === cur ? consider.iter : null;
  if (it) {
    if (it.moves[i] && it.moves[i].pv) return { line: it.moves[i].pv, ply: it.ply };
    const p = consider.pv;
    if (p) { const line = p.lines.find((l) => l[0] === sq); if (line) return { line, ply: p.ply }; }
    return null;
  }
  const c = cur.analysis && cur.analysis.cands && cur.analysis.cands.find((x) => x.sq === sq);
  return c && c.pv ? { line: c.pv, ply: cur.analysis.ply } : null;
}

// 読み筋を cur からの変化として棋譜に追加する(表示は cur のまま。棋譜リストにはその手順が続いて出る)
function addPvToKifu(line) {
  if (game || batch) return;
  let n = cur;
  const p = pos.clone();
  for (const sq of line) {
    const c = kifu.addMove(n, sqX(sq), sqY(sq), p);
    if (!c) break;
    p.play(sqX(sq), sqY(sq));
    n = c;
  }
  goTo(cur);
  toast(`読み筋 ${line.length} 手を変化として追加しました`);
}

// 候補手の行にマウスを乗せている間、その読み筋を盤に薄く並べて見せる
let pvPreview = null;   // { node, line }
function setPvPreview(line) {
  pvPreview = line ? { node: cur, line } : null;
  renderBoard();
}

function pvLineEl(line, startPly) {
  const span = el('span', 'pv-line');
  line.forEach((sq, k) => {
    const t = el('span', 'pv-mv');
    t.appendChild(stoneMark(startPly + k));
    t.appendChild(document.createTextNode(`(${sqX(sq) + 1},${sqY(sq) + 1})${sqZ(sq) + 1}`));
    span.appendChild(t);
  });
  return span;
}

function recordAnalysis(node, modelId, m, src) {
  const best = m.moves[0];
  const prev = node.analysis;
  // 浅い結果で深い結果を上書きしない(同じモデルなら読み手数で比べる)
  if (prev && prev.model === modelId && prev.ply > m.ply && !isSolved(best.scoreFirst)) return;
  node.analysis = {
    model: modelId,
    ply: m.ply,
    scoreFirst: best.scoreFirst,
    winRateFirst: Math.round(best.winRateFirst * 10) / 10,
    best: best.sq,
    cands: m.moves.map((c) => (c.pv ? { sq: c.sq, scoreFirst: c.scoreFirst, pv: c.pv } : { sq: c.sq, scoreFirst: c.scoreFirst })),
    src,
  };
  autosave();
}

function setConsider(on) {
  if (on && (game || batch)) { toast(game ? '対局中は検討できません' : '棋譜解析中は検討できません'); return; }
  consider.on = on;
  if (!on) {
    consider.token++;
    if (consider.handle) consider.handle.stop();
    consider.handle = null;
    consider.running = false;
    consider.endReason = 'stopped';
  } else {
    restartConsider();
  }
  renderConsider();
  renderBoard();
  renderEval();
}

const END_TEXT = {
  stopped: '停止しました',
  maxply: '上限の読み手数に達しました',
  exhausted: '全読みに到達(これ以上深めても値は変わりません)',
  solved: '勝敗を読み切りました',
  deadline: '1 反復の上限時間に達したので止めました',
  invalid: 'この局面は解析できません',
  badmoves: '局面をエンジンに渡せませんでした',
  badmodel: 'このモデルは使えません',
  replaced: '',
};

function renderConsider() {
  const btn = $('cons-toggle');
  btn.textContent = consider.on ? '検討停止' : '検討開始';
  btn.classList.toggle('primary', !consider.on);
  $('q-consider').textContent = consider.on ? '■ 検討中' : '▶ 検討';
  $('q-consider').classList.toggle('on', consider.on);
  const st = $('cons-state');
  st.textContent = consider.on ? (consider.running ? '思考中' : '待機') : '停止';
  st.className = 'tag' + (consider.on && consider.running ? ' live' : '');

  const tb = $('cons-table').tBodies[0];
  tb.innerHTML = '';
  const it = consider.on && consider.node === cur ? consider.iter : null;
  const stored = !it && cur.analysis && cur.analysis.cands ? cur.analysis : null;
  const rows = it ? it.moves : stored ? stored.cands.map((c) => ({ sq: c.sq, scoreFirst: c.scoreFirst, winRateFirst: winRate(c.scoreFirst) })) : [];
  rows.forEach((m, i) => {
    const tr = el('tr');
    const rk = el('td');
    const b = el('span', 'rank-badge', String(i + 1));
    b.style.background = ['#d4a017', '#8f99a6', '#b06b35'][i] || '#6e7781';
    rk.appendChild(b);
    tr.appendChild(rk);
    const mvTd = el('td');
    mvTd.appendChild(stoneMark(cur.ply));
    mvTd.appendChild(document.createTextNode(sqText(m.sq)));
    tr.appendChild(mvTd);
    tr.appendChild(el('td', '', fmtScore(m.scoreFirst)));
    tr.appendChild(el('td', '', `${winRate(m.scoreFirst).toFixed(1)}%`));
    const act = el('td');
    const play = el('button', '', '指す');
    play.title = 'この手を指す(変化として追加)';
    play.onclick = () => { if (!game) playMove(sqX(m.sq), sqY(m.sq)); };
    play.disabled = !!game || !!batch;
    act.appendChild(play);
    const pv = pvFor(m.sq, i);
    if (pv && pv.line.length > 1) {
      const add = el('button', '', '読み筋を追加');
      add.title = 'この読み筋を丸ごと変化として棋譜に追加';
      add.onclick = () => addPvToKifu(pv.line);
      add.disabled = !!game || !!batch;
      act.appendChild(add);
    }
    tr.appendChild(act);
    tb.appendChild(tr);
    // 読み筋の行(将棋 GUI の「読み筋」欄)
    const pr = el('tr', 'pv-row');
    const td = el('td');
    td.colSpan = 5;
    if (pv) {
      td.appendChild(el('span', 'pv-label', '読み筋'));
      td.appendChild(pvLineEl(pv.line, cur.ply));
      if (it && pv.ply < it.ply) td.appendChild(el('span', 'pv-stale', `(${pv.ply} 手読み時点)`));
    } else {
      td.appendChild(el('span', 'pv-label muted', $('cons-pv').value === '0' || (i > 0 && $('cons-pv').value === '1') ? '' : (it ? '読み筋を計算中…' : '')));
    }
    pr.appendChild(td);
    tb.appendChild(pr);
    for (const row of [tr, pr]) {
      row.addEventListener('mouseenter', () => { if (pv) setPvPreview(pv.line); });
      row.addEventListener('mouseleave', () => setPvPreview(null));
    }
  });

  const sum = $('cons-summary');
  const note = $('cons-note');
  const notes = [];
  if (it) {
    const el2 = ((performance.now() - consider.startedAt) / 1000).toFixed(1);
    const nps = it.nodes > 0 && it.ms > 0 ? ` / ${fmtNodes((it.nodes / it.ms) * 1000)} nps` : '';
    sum.textContent = `${hub.model($('cons-model').value)?.label || ''} / ${it.ply} 手読み${it.complete ? '' : '(途中)'} / ${fmtMs(it.ms)} / ${fmtNodes(it.nodes)} ノード${nps} / 合法手 ${it.rootMoves} / 経過 ${el2}s`;
    if (it.forced === 1) notes.push('即勝ちがあるので探索せずに勝ち手を返しています。');
    if (it.forced === 2) notes.push(`相手にすぐ置ける決勝点があるので、候補はそこを塞ぐ手 ${it.rootMoves} 手のみです。`);
    if (it.tied > 0) notes.push(`最下位と同値の可能性がある手が他に ${it.tied} 手あります。`);
  } else if (stored) {
    sum.textContent = `記録済み: ${hub.model(stored.model)?.label || stored.model} / ${stored.ply} 手読み(${stored.src === 'game' ? '対局' : stored.src === 'batch' ? '棋譜解析' : '検討'})`;
  } else {
    sum.textContent = consider.on ? (consider.running ? '思考中…' : '—') : '検討を開始すると、表示中の局面の候補手を読み続けます。';
  }
  if (consider.on && consider.endReason && END_TEXT[consider.endReason]) notes.push(END_TEXT[consider.endReason] + '。');
  if (consider.on && consider.running) notes.push('停止は反復の合間に効きます。');
  note.textContent = notes.join(' ');

  const hb = $('cons-hist').tBodies[0];
  hb.innerHTML = '';
  const hist = consider.on && consider.node === cur ? consider.hist : [];
  for (const h of hist) {
    const tr = el('tr', h.complete ? '' : 'partial');
    const b = h.moves[0];
    tr.appendChild(el('td', '', String(h.ply)));
    tr.appendChild(el('td', '', b ? sqText(b.sq) : '—'));
    tr.appendChild(el('td', '', b ? fmtScore(b.scoreFirst) : '—'));
    tr.appendChild(el('td', '', fmtMs(h.ms)));
    tr.appendChild(el('td', '', fmtNodes(h.nodes)));
    hb.appendChild(tr);
  }
}

// ---------------------------------------------------------------------------
// 棋譜解析
// ---------------------------------------------------------------------------
function analyzeOnce(moves, modelId, ply, deadlineMs, onHandle, pv = false) {
  return new Promise((resolve) => {
    let last = null;
    // 棋譜解析は 1 局面ずつなので、読み筋(最善手のみ)は同じ Worker で root 探索の直後に求める
    const h = hub.analyze(moves, modelId, { startPly: ply, maxPly: ply, topK: 3, deadlineMs, freshTt: false, pv: pv ? 1 : 0, pvInline: true }, {
      onIter: (m) => { last = m; },
      onEnd: (reason) => resolve({ last, reason }),
    });
    onHandle(h);
  });
}

async function runBatch(opts) {
  setConsider(false);
  let targets;
  if (opts.range === 'all') targets = [...kifu.walk()];
  else if (opts.range === 'main') targets = kifu.mainline();
  else targets = lineNodes();
  targets = targets.filter((n) => n.ply >= opts.from && n.ply <= opts.to);
  batch = { cancel: false, handle: null };
  const prog = $('progress');
  prog.classList.remove('hidden');
  const t0 = performance.now();
  let done = 0, skipped = 0;
  renderBoard();
  for (const n of targets) {
    if (batch.cancel) break;
    $('progress-text').textContent = `棋譜解析中 ${done + skipped + 1} / ${targets.length}(${n.ply} 手目)— ${hub.model(opts.model)?.label} / ${opts.ply} 手読み`;
    $('progress-fill').style.width = `${((done + skipped) / targets.length) * 100}%`;
    const p = Position.fromMoves(n.moves());
    if (p.over) {
      n.analysis = { model: opts.model, ply: 0, scoreFirst: p.winner === 1 ? 1e9 : p.winner === 2 ? -1e9 : 0, winRateFirst: p.winner === 1 ? 100 : p.winner === 2 ? 0 : 50, best: -1, src: 'terminal' };
      done++;
      continue;
    }
    if (!opts.overwrite && n.analysis && n.analysis.model === opts.model && n.analysis.ply >= opts.ply) { skipped++; continue; }
    const r = await analyzeOnce(n.moves(), opts.model, opts.ply, opts.limit, (h) => { batch.handle = h; }, opts.pv);
    if (batch.cancel) break;
    if (r.last && r.last.moves.length) {
      n.analysis = null;   // 解析し直し(浅い値で上書きしない規則を外す)
      recordAnalysis(n, opts.model, r.last, 'batch');
    }
    done++;
    if (lineNodes().includes(n)) { renderGraph(); renderKifu(); }
  }
  const cancelled = batch.cancel;
  batch = null;
  prog.classList.add('hidden');
  renderAll();
  autosave();
  toast(`${cancelled ? '棋譜解析を中止しました' : '棋譜解析が終わりました'}: ${done} 局面を解析${skipped ? `、${skipped} 局面は解析済みのため省略` : ''}(${((performance.now() - t0) / 1000).toFixed(1)} 秒)`);
  if (!cancelled) showTab('report');
}

// ---------------------------------------------------------------------------
// 対局
// ---------------------------------------------------------------------------
function strengthOptions(sel) {
  sel.innerHTML = '';
  for (const p of hub.profiles) {
    const o = el('option', '', `${p.name}(${p.rows.map((r) => r[1]).join('/')} 手読み)`);
    o.value = `p:${p.index}`;
    sel.appendChild(o);
  }
  const lim = hub.limits;
  for (let n = lim.schedMinPly; n <= lim.schedMaxPly; n += 2) {
    const o = el('option', '', `${n} 手読み固定`);
    o.value = `n:${n}`;
    sel.appendChild(o);
  }
  const def = hub.profiles.find((p) => p.isDefault);
  if (def) sel.value = `p:${def.index}`;
}

function strengthToSchedule(v) {
  const [k, num] = v.split(':');
  if (k === 'p') return hub.profiles[Number(num)].rows;
  return [[1, Number(num)]];
}
function strengthLabel(v) {
  const [k, num] = v.split(':');
  return k === 'p' ? hub.profiles[Number(num)].name : `${num}手読み`;
}

function openGameDialog() {
  if (batch) { toast('棋譜解析中です'); return; }
  const g = settings.g;
  document.querySelector(`input[name=p0-type][value=${g.p0}]`).checked = true;
  document.querySelector(`input[name=p1-type][value=${g.p1}]`).checked = true;
  document.querySelector(`input[name=g-start][value=${g.start}]`).checked = true;
  for (const i of [0, 1]) {
    if (g[`m${i}`] && hub.model(g[`m${i}`])) $(`g${i}-model`).value = g[`m${i}`];
    if (g[`s${i}`]) $(`g${i}-strength`).value = g[`s${i}`];
  }
  $('g-record').checked = g.record;
  $('dlg-game').showModal();
}

function startGameFromDialog() {
  const g = settings.g;
  g.p0 = document.querySelector('input[name=p0-type]:checked').value;
  g.p1 = document.querySelector('input[name=p1-type]:checked').value;
  g.start = document.querySelector('input[name=g-start]:checked').value;
  g.m0 = $('g0-model').value; g.m1 = $('g1-model').value;
  g.s0 = $('g0-strength').value; g.s1 = $('g1-strength').value;
  g.record = $('g-record').checked;
  saveSettings();
  setConsider(false);
  const players = [0, 1].map((i) => {
    const type = g[`p${i}`];
    const model = g[`m${i}`];
    const label = type === 'human' ? '人間' : `AI ${hub.model(model)?.label} ${strengthLabel(g[`s${i}`])}`;
    return { type, model, schedule: strengthToSchedule(g[`s${i}`]), label };
  });
  const startNode = g.start === 'root' ? kifu.root : cur;
  game = { players, token: ++gameToken, record: g.record };
  kifu.meta.first = players[0].label;
  kifu.meta.second = players[1].label;
  if (!kifu.meta.date) kifu.meta.date = new Date().toLocaleString('ja-JP');
  goTo(startNode, { fromGame: true });
  renderGameBar();
  gameStep();
}

function renderGameBar() {
  $('game-bar').classList.toggle('hidden', !game);
  if (!game) return;
  $('game-info').textContent = `対局中: ○ 先手 ${game.players[0].label} vs ● 後手 ${game.players[1].label}`;
}

async function gameStep() {
  if (!game) return;
  if (pos.over) { endGame(); return; }
  const side = pos.firstToMove ? 0 : 1;
  const p = game.players[side];
  renderBoard();
  if (p.type === 'human') return;
  const token = game.token;
  const at = cur;
  $('engine-status').textContent = `${colorName(side)} AI 思考中…`;
  const r = await hub.bestMove(at.moves(), p.model, {
    schedule: p.schedule, aiIsFirst: side === 0, onHandle: (h) => { game.aiHandle = h; },
  });
  $('engine-status').textContent = engineStatusText();
  if (!game || game.token !== token || cur !== at) return;
  game.aiHandle = null;
  if (!r.ok) { toast(`AI がエラーになりました(${r.reason || ''})`, true); endGame(); return; }
  const s = r.mate ? (side === 0 ? 1e9 : -1e9) : r.scoreFirst;
  if (game.record && !at.analysis) {
    at.analysis = { model: p.model, ply: r.ply, scoreFirst: s, winRateFirst: winRate(s), best: r.sq, cands: [{ sq: r.sq, scoreFirst: s }], src: 'game' };
  }
  playMove(sqX(r.sq), sqY(r.sq));
}

function endGame(manual = false) {
  if (!game) return;
  game.token++;
  if (game.aiHandle) game.aiHandle.stop();
  game = null;
  renderGameBar();
  renderAll();
  if (pos.winner) toast(pos.winner === 3 ? '引き分けです' : `${pos.winner === 1 ? '先手(白)' : '後手(黒)'}の勝ちです`);
  else if (manual) toast('対局を中断しました');
}

function matta() {
  if (!game) return;
  const isHuman = (n) => game.players[n.ply % 2 === 0 ? 0 : 1].type === 'human';
  let n = cur.parent;
  while (n && !isHuman(n)) n = n.parent;
  if (!n) { toast('戻せる手がありません'); return; }
  game.token++;
  if (game.aiHandle) { game.aiHandle.stop(); game.aiHandle = null; }
  goTo(n, { fromGame: true });
  gameStep();
}

// ---------------------------------------------------------------------------
// ファイル
// ---------------------------------------------------------------------------
function download(name, text, type) {
  const a = document.createElement('a');
  a.href = URL.createObjectURL(new Blob([text], { type }));
  a.download = name;
  a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 1000);
}
const stamp = () => new Date().toISOString().slice(0, 16).replace(/[-:T]/g, '');

function confirmDiscard() {
  return kifu.countNodes() <= 1 || confirm('いまの棋譜を閉じます。保存していない変更は失われますがよろしいですか?(ブラウザの自動保存も上書きされます)');
}

function loadKifu(k, cursorMoves = null) {
  if (game) endGame(true);
  kifu = k;
  let n = kifu.root;
  if (cursorMoves) for (const [x, y] of cursorMoves) { const c = n.childFor(x, y); if (!c) break; n = c; }
  goTo(n);
}

// 別の棋譜を変化として統合する(同じ手順は共有し、コメント・解析は空いている所にだけ入れる)
function mergeKifu(src) {
  const rec = (dst, s) => {
    if (!dst.comment && s.comment) dst.comment = s.comment;
    if (!dst.analysis && s.analysis) dst.analysis = s.analysis;
    for (const c of s.children) {
      const d = kifu.addMove(dst, c.move[0], c.move[1]);
      if (d) rec(d, c);
    }
  };
  rec(kifu.root, src.root);
}

function importText(text, { merge = false, name = '' } = {}) {
  try {
    const r = parseAny(text);
    if (merge) { mergeKifu(r.kifu); goTo(cur); }
    else loadKifu(r.kifu);
    const what = r.format === 'openings' ? `${r.games} 本の手順をツリーに統合` : `${r.format === 'json' ? 'JSON' : r.format === 'text' ? 'テキスト棋譜' : '着手列'}`;
    toast(`${name ? name + ' を' : ''}読み込みました(${what} / ${kifu.countNodes() - 1} 局面)`);
  } catch (e) {
    toast('読み込めませんでした: ' + e.message, true);
  }
}

async function copy(text, what) {
  try { await navigator.clipboard.writeText(text); toast(`${what}をコピーしました`); }
  catch { prompt(`${what}(コピーしてください)`, text); }
}

function urlFor(node) {
  const m = node.moves().map(([x, y]) => `${x + 1}${y + 1}`).join('');
  return `${location.origin}${location.pathname}#m=${m}`;
}

function importFromHash() {
  const m = location.hash.match(/m=([1-4]*)/);
  if (!m || !m[1]) return false;
  const pairs = m[1].match(/[1-4]{2}/g) || [];
  let n = kifu.root;
  const p = new Position();
  for (const s of pairs) {
    const x = Number(s[0]) - 1, y = Number(s[1]) - 1;
    const c = kifu.addMove(n, x, y, p);
    if (!c) break;
    p.play(x, y);
    n = c;
  }
  history.replaceState(null, '', location.pathname);
  goTo(n);
  return true;
}

// ---------------------------------------------------------------------------
// コマンド
// ---------------------------------------------------------------------------
const commands = {
  new: () => { if (confirmDiscard()) { loadKifu(new Kifu()); toast('新しい棋譜'); } },
  open: () => { if (confirmDiscard()) $('file-input').click(); },
  paste: () => { $('paste-text').value = ''; $('dlg-paste').showModal(); },
  'save-json': () => download(`yonmoku_${stamp()}.json`, toJSON(kifu), 'application/json'),
  'save-text': () => download(`yonmoku_${stamp()}.txt`, toText(kifu), 'text/plain'),
  'copy-text': () => copy(toText(kifu), '棋譜'),
  'copy-moves': () => copy(toMoveList(lineNodes()), '手順'),
  'copy-url': () => copy(urlFor(cur), '局面 URL'),
  meta: () => {
    $('m-first').value = kifu.meta.first || ''; $('m-second').value = kifu.meta.second || '';
    $('m-event').value = kifu.meta.event || ''; $('m-date').value = kifu.meta.date || '';
    $('dlg-meta').showModal();
  },
  promote: () => {
    if (game || cur.isRoot) return;
    kifu.promote(cur); renderAll(); autosave(); toast('本譜にしました');
  },
  delete: () => {
    if (game || batch) return;
    if (cur.isRoot) {
      if (!cur.children.length || !confirm('すべての手を削除しますか?')) return;
    } else if (!confirm(`${cur.ply} 手目 ${sqText(cur.sq)} 以降(${[...kifu.walk(cur)].length} 局面)を削除しますか?`)) return;
    goTo(kifu.remove(cur));
  },
  'clear-analysis': () => {
    if (!confirm('棋譜に記録された解析結果をすべて消去しますか?')) return;
    for (const n of kifu.walk()) n.analysis = null;
    renderAll(); autosave();
  },
  game: openGameDialog,
  'game-stop': () => endGame(true),
  matta,
  consider: () => setConsider(!consider.on),
  'kifu-analysis': () => {
    if (game) { toast('対局中は解析できません'); return; }
    if (batch) return;
    const line = lineNodes();
    $('a-from').value = 0;
    $('a-to').value = line[line.length - 1].ply;
    $('dlg-analysis').showModal();
  },
  'analysis-stop': () => { if (batch) { batch.cancel = true; if (batch.handle) batch.handle.stop(); } },
  flip: () => {
    settings.flipped = !settings.flipped; saveSettings(); buildBoard(); renderBoard();
    if (board3d) board3d.setFlipped(settings.flipped);
  },
  'view-2d': () => setView('2d'),
  'view-3d': () => setView('3d'),
  'view-toggle': () => setView(settings.view === '3d' ? '2d' : '3d'),
  'toggle-xray': () => { settings.xray = !settings.xray; $('xray').checked = settings.xray; saveSettings(); if (board3d) board3d.setXray(settings.xray); },
  'reset-camera': () => { if (board3d) board3d.setFlipped(settings.flipped); },
  'toggle-reach': () => { settings.showReach = !settings.showReach; saveSettings(); renderBoard(); },
  'toggle-topview': () => { settings.showTop = !settings.showTop; saveSettings(); renderBoard(); },
  'toggle-graphmode': () => { settings.graphMode = settings.graphMode === 'wr' ? 'score' : 'wr'; saveSettings(); renderGraph(); },
  help: () => $('dlg-help').showModal(),
  first: () => navigate('first'), last: () => navigate('last'), prev: () => navigate('prev'),
  next: () => navigate('next'), back5: () => navigate('back5'), fwd5: () => navigate('fwd5'),
};

function showTab(name) {
  settings.tab = name; saveSettings();
  document.querySelectorAll('.tab').forEach((t) => t.classList.toggle('active', t.dataset.tab === name));
  for (const t of ['graph', 'tree', 'report']) $(`tab-${t}`).classList.toggle('hidden', t !== name);
  if (name === 'graph') renderGraph();
  if (name === 'tree') renderTree();
  if (name === 'report') renderReport();
}

function engineStatusText() {
  const n = hub.models.filter((m) => m.available).length;
  return `エンジン準備完了(モデル ${n} 種)`;
}

// ---------------------------------------------------------------------------
// 起動
// ---------------------------------------------------------------------------
function fillModelSelect(sel, value) {
  sel.innerHTML = '';
  const groups = new Map();
  for (const m of hub.models) {
    if (!groups.has(m.backendLabel)) {
      const g = document.createElement('optgroup');
      g.label = m.backendLabel;
      groups.set(m.backendLabel, g);
      sel.appendChild(g);
    }
    const o = el('option', '', m.label + (m.isDefault ? '(既定)' : '') + (m.available ? '' : '(読込不可)'));
    o.value = m.id;
    o.disabled = !m.available;
    groups.get(m.backendLabel).appendChild(o);
  }
  sel.value = value && hub.model(value) ? value : hub.defaultModelId();
}

function fillSelect(sel, items, value) {
  sel.innerHTML = '';
  for (const [v, label] of items) { const o = el('option', '', label); o.value = String(v); sel.appendChild(o); }
  sel.value = String(value);
  if (sel.selectedIndex < 0) sel.selectedIndex = 0;
}

const LIMITS = [[10000, '10 秒'], [30000, '30 秒'], [60000, '1 分'], [180000, '3 分'], [600000, '10 分'], [0, '無制限']];

function setupControls() {
  const lim = hub.limits;
  const maxAna = Math.min(lim.anaMaxPly, 64);
  fillModelSelect($('cons-model'), settings.consModel);
  fillSelect($('cons-start'), Array.from({ length: 9 }, (_, i) => [4 + i * 2, `${4 + i * 2} 手`]), settings.consStart);
  fillSelect($('cons-max'), [[0, '無制限'], ...Array.from({ length: (maxAna - 4) / 2 + 1 }, (_, i) => [4 + i * 2, `${4 + i * 2} 手`])], settings.consMax);
  fillSelect($('cons-topk'), Array.from({ length: lim.anaMaxK }, (_, i) => [i + 1, `${i + 1} 手`]), settings.consTopK);
  fillSelect($('cons-limit'), LIMITS, settings.consLimit);
  $('cons-fresh').checked = settings.consFresh;
  $('cons-pv').value = settings.consPv;
  $('a-pv').checked = settings.aPv;
  $('cons-record').checked = settings.consRecord;
  for (const id of ['cons-model', 'cons-start', 'cons-max', 'cons-topk', 'cons-limit', 'cons-fresh', 'cons-record', 'cons-pv']) {
    $(id).addEventListener('change', () => {
      settings.consModel = $('cons-model').value;
      settings.consStart = Number($('cons-start').value);
      settings.consMax = Number($('cons-max').value);
      settings.consTopK = Number($('cons-topk').value);
      settings.consLimit = Number($('cons-limit').value);
      settings.consFresh = $('cons-fresh').checked;
      settings.consRecord = $('cons-record').checked;
      settings.consPv = $('cons-pv').value;
      saveSettings();
      if (id !== 'cons-record') scheduleConsider();
    });
  }

  fillModelSelect($('a-model'), settings.aModel);
  fillSelect($('a-ply'), Array.from({ length: 14 }, (_, i) => [4 + i * 2, `${4 + i * 2} 手読み`]), settings.aPly);
  fillSelect($('a-limit'), LIMITS, settings.aLimit);

  for (const i of [0, 1]) {
    fillModelSelect($(`g${i}-model`), settings.g[`m${i}`]);
    strengthOptions($(`g${i}-strength`));
  }
  $('xray').checked = settings.xray;
  $('xray').addEventListener('change', () => { settings.xray = $('xray').checked; saveSettings(); if (board3d) board3d.setXray(settings.xray); });
  $('show-marks').checked = settings.showMarks;
  $('show-marks').addEventListener('change', () => { settings.showMarks = $('show-marks').checked; saveSettings(); renderAll(); });
}

function setupEvents() {
  // メニュー
  document.querySelectorAll('.menu-btn').forEach((b) => {
    b.addEventListener('click', (e) => {
      e.stopPropagation();
      const m = b.parentElement;
      const open = m.classList.contains('open');
      document.querySelectorAll('.menu.open').forEach((x) => x.classList.remove('open'));
      if (!open) m.classList.add('open');
    });
    b.addEventListener('mouseenter', () => {
      if (document.querySelector('.menu.open') && !b.parentElement.classList.contains('open')) {
        document.querySelectorAll('.menu.open').forEach((x) => x.classList.remove('open'));
        b.parentElement.classList.add('open');
      }
    });
  });
  document.addEventListener('click', (e) => {
    const c = e.target.closest('[data-cmd]');
    if (!e.target.closest('.menu-btn')) document.querySelectorAll('.menu.open').forEach((x) => x.classList.remove('open'));
    if (c && commands[c.dataset.cmd]) commands[c.dataset.cmd]();
  });

  // 盤
  for (const id of ['layers', 'topview']) {
    const b = $(id);
    b.addEventListener('click', onBoardEvent);
    b.addEventListener('mouseover', onBoardEvent);
    b.addEventListener('mouseleave', onBoardEvent);
  }

  // 棋譜リスト
  $('kifu-list').addEventListener('click', (e) => {
    const tr = e.target.closest('tr[data-id]');
    if (tr) goTo(kifu.findById(Number(tr.dataset.id)));
  });

  // コメント
  $('comment').addEventListener('input', () => {
    const n = kifu.findById(Number($('comment').dataset.id));
    if (!n) return;
    n.comment = $('comment').value;
    autosave();
    clearTimeout(renderKifu.t);
    renderKifu.t = setTimeout(() => { renderKifu(); if (settings.tab === 'tree') renderTree(); }, 300);
  });

  // タブ
  document.querySelectorAll('.tab').forEach((t) => t.addEventListener('click', () => showTab(t.dataset.tab)));

  // ダイアログ
  $('dlg-game').addEventListener('close', () => { if ($('dlg-game').returnValue === 'ok') startGameFromDialog(); });
  $('dlg-analysis').addEventListener('close', () => {
    if ($('dlg-analysis').returnValue !== 'ok') return;
    settings.aModel = $('a-model').value;
    settings.aPly = Number($('a-ply').value);
    settings.aPv = $('a-pv').checked;
    settings.aLimit = Number($('a-limit').value);
    saveSettings();
    runBatch({
      model: settings.aModel, ply: settings.aPly, limit: settings.aLimit,
      range: $('a-range').value, from: Number($('a-from').value), to: Number($('a-to').value),
      overwrite: $('a-overwrite').checked,
      pv: $('a-pv').checked,
    });
  });
  $('dlg-paste').addEventListener('close', () => {
    if ($('dlg-paste').returnValue !== 'ok') return;
    const merge = $('paste-merge').checked;
    if (!merge && !confirmDiscard()) return;
    importText($('paste-text').value, { merge });
  });
  $('dlg-meta').addEventListener('close', () => {
    if ($('dlg-meta').returnValue !== 'ok') return;
    kifu.meta.first = $('m-first').value; kifu.meta.second = $('m-second').value;
    kifu.meta.event = $('m-event').value; kifu.meta.date = $('m-date').value;
    renderPlayers(); autosave();
  });
  $('file-input').addEventListener('change', async () => {
    const f = $('file-input').files[0];
    if (!f) return;
    importText(await f.text(), { name: f.name });
    $('file-input').value = '';
  });

  // ドラッグ&ドロップで棋譜を開く
  document.addEventListener('dragover', (e) => e.preventDefault());
  document.addEventListener('drop', async (e) => {
    e.preventDefault();
    const f = e.dataTransfer.files[0];
    if (f && confirmDiscard()) importText(await f.text(), { name: f.name });
  });

  // キーボード
  document.addEventListener('keydown', (e) => {
    const tag = (e.target.tagName || '').toLowerCase();
    if (tag === 'textarea' || tag === 'input' || tag === 'select') return;
    if (document.querySelector('dialog[open]')) return;
    const ctrl = e.ctrlKey || e.metaKey;
    const map = {
      ArrowLeft: 'prev', ArrowRight: 'next', Home: 'first', End: 'last', PageUp: 'back5', PageDown: 'fwd5', Delete: 'delete',
    };
    if (!ctrl && map[e.key]) { e.preventDefault(); commands[map[e.key]](); return; }
    if (!ctrl && e.key === 'ArrowUp') { e.preventDefault(); if (!game) switchVariation(-1); return; }
    if (!ctrl && e.key === 'ArrowDown') { e.preventDefault(); if (!game) switchVariation(1); return; }
    if (!ctrl && (e.key === 'f' || e.key === 'F')) { commands.flip(); return; }
    if (!ctrl && (e.key === 'v' || e.key === 'V')) { commands['view-toggle'](); return; }
    if (!ctrl && (e.key === 'x' || e.key === 'X')) { commands['toggle-xray'](); return; }
    if (ctrl) {
      const k = e.key.toLowerCase();
      const cmd = { n: 'new', o: 'open', s: 'save-json', g: 'game', e: 'consider', k: 'kifu-analysis' }[k];
      if (k === 'v' && e.shiftKey) { e.preventDefault(); commands.paste(); return; }
      if (cmd) { e.preventDefault(); commands[cmd](); }
    }
  });

  window.addEventListener('resize', () => { renderGraph(); });
  window.addEventListener('hashchange', () => { if (!game) importFromHash(); });
}

async function boot() {
  buildBoard();
  setupEvents();
  try {
    await hub.init();
  } catch (e) {
    $('boot-msg').textContent = 'エンジンを読み込めませんでした: ' + e.message + '(HTTP サーバ経由で開いてください)';
    return;
  }
  setupControls();
  $('engine-status').textContent = engineStatusText();
  $('boot').classList.add('hidden');

  // 自動保存の復元
  const saved = localStorage.getItem(KIFU_KEY);
  if (saved) {
    try {
      const d = JSON.parse(saved);
      loadKifu(fromJSON(d.kifu), d.cursor);
    } catch (e) { console.warn('restore failed', e); }
  }
  if (!importFromHash()) goTo(cur);
  showTab(settings.tab || 'graph');
  setView(settings.view || '2d');
}

boot();
