import { HEX, SHORT, board3dState, clean, evalMarks, fmtSec, play, scheduleError, shortMark, slotsText } from '/core.js';

const $ = (id) => document.getElementById(id);
const GB = 1024 ** 3;
let env = null, board = null, cur = '', future = '', posReq = 0, listReq = 0, offset = 0, total = 0, jobOpen = null;

// ---- 小道具 ----
function el(tag, attrs = {}, ...kids) {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (k.startsWith('on')) e.addEventListener(k.slice(2), v);
    else if (v !== null && v !== undefined && v !== false) e.setAttribute(k, v === true ? '' : v);
  }
  e.append(...kids.filter((k) => k !== null && k !== undefined));
  return e;
}
let errNo = 0;                  // 出したエラーの通し番号
function showError(m) { if (m) errNo++; $('error').textContent = m || ''; $('error').hidden = !m; }
async function api(path, body) {
  let r;
  try {
    r = await fetch('/api/' + path, body ? { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(body) } : {});
  } catch { throw new Error('サーバにつながりません。python server.py が動いているか確かめてください'); }
  const j = await r.json();
  if (!r.ok) throw new Error(j.error || r.status);
  return j;
}
// 時間帯の表の編集(devui の自己対戦と同じ形)。get() は今の値を返し、誤りがあれば例外を出す
// 本数は必須。start が無ければ空の欄から始める。max は実行中の計算だけ
function scheduleEditor(box, start, max) {
  const sch = { default: start ? start.default : NaN, slots: (start?.slots || []).map((s) => [...s]) };
  const val = (n) => (Number.isNaN(n) ? '' : n), lim = { type: 'number', min: 0, step: 1, required: true, ...(max ? { max } : {}) };
  const err = el('p', { class: 'ng' });
  const num = (v) => (v === '' ? NaN : Number(v));
  const check = () => { err.textContent = scheduleError(sch, max); };
  const input = (attrs, set) => el('input', { ...attrs, oninput: (e) => { set(e.target.value); check(); } });
  const draw = () => {
    box.replaceChildren(
      el('label', {}, 'スレッド数(必須) ', input({ ...lim, value: val(sch.default) }, (v) => { sch.default = num(v); }), ' 本'),
      el('span', { class: 'note' }, ` (${max ? `0〜${max}。` : ''}下の時間帯以外で使う数)`),
      ...sch.slots.map((s, i) => el('div', { class: 'slot' },
        input({ type: 'time', value: s[0], 'aria-label': `時間帯 ${i + 1} の開始` }, (v) => { s[0] = v; }), ' 〜 ',
        input({ type: 'time', value: s[1], 'aria-label': `時間帯 ${i + 1} の終了` }, (v) => { s[1] = v; }), ' → ',
        input({ ...lim, value: val(s[2]), 'aria-label': `時間帯 ${i + 1} のスレッド数` }, (v) => { s[2] = num(v); }), ' スレッド ',
        el('button', { type: 'button', 'aria-label': `時間帯 ${i + 1} を削除`, onclick: () => { sch.slots.splice(i, 1); draw(); } }, '削除'))),
      el('button', { type: 'button', onclick: () => { sch.slots.push(['22:00', '07:00', NaN]); draw(); } }, '時間帯を追加'),
      el('span', { class: 'note' }, ' 日付をまたいでも構いません(例 22:00〜07:00)。0 にすると、その間は休みます。'), err);
    check();
  };
  draw();
  return { get() { const m = scheduleError(sch, max); if (m) throw new Error(m); return { default: sch.default, slots: sch.slots.map((s) => [...s]) }; } };
}
// うまくいったら前のエラーを消す。待っている間に別の操作が出したエラーは残す
const guard = (fn) => async (...a) => { const no = errNo; try { const r = await fn(...a); if (no === errNo) showError(''); return r; } catch (e) { showError(e.message); } };
const tag = (s) => el('span', { class: `tag s-${s.state}` }, s.label);
const posLink = (seq, text) => el('a', { href: '#/pos/' + seq }, text ?? (seq || '(空の盤)'));

// ---- 台帳の一覧 ----
function treeRow(x, move) {
  const kids = el('div', { class: 'kids', hidden: true });
  let loaded = false;
  const toggle = async () => {
    const open = kids.hidden;
    if (open && !loaded) {
      const p = await api('pos?seq=' + x.seq);
      loaded = true;
      const ks = p.children.filter((k) => k.state !== 'none');
      if (p.derived_move) kids.append(el('div', { class: 'note' }, `この値を決めた手: ${p.derived_move}`));
      for (const k of ks) kids.append(treeRow({ ...k, seq: x.seq + k.move, n: x.n + 1, turn: x.turn === '黒' ? '白' : '黒' }, k.move));
      if (!ks.length) kids.append(el('div', { class: 'note' }, 'この先の記録はありません'));
    }
    kids.hidden = !open;
    tw.textContent = open ? '▾' : '▸';
    tw.setAttribute('aria-expanded', String(open));
  };
  const tw = el('button', { class: 'tw', title: '子の局面を開く', 'aria-expanded': 'false', onclick: guard(toggle) }, '▸');
  return el('div', {}, el('div', { class: 'row' }, x.over ? el('span', { class: 'tw' }) : tw, el('span', { class: 'n' }, `${x.n} 石 ${x.over ? '' : x.turn + '番'}`),
    move ? el('b', {}, move) : null, posLink(x.seq), tag(x)), kids);
}
let skip4 = false;
const setSkip4 = (v) => { skip4 = v; offset = 0; for (const b of [$('modeall'), $('modeskip')]) b.setAttribute('aria-pressed', String((b === $('modeskip')) === v)); };
$('modeall').onclick = () => { setSkip4(false); loadList(); };
$('modeskip').onclick = () => { setSkip4(true); loadList(); };
const loadList = guard(async () => {
  const f = new FormData($('filter')), q = new URLSearchParams({ offset, limit: 50 });
  for (const k of ['prefix', 'nmin', 'nmax', 'state', 'mark']) if (f.get(k)) q.set(k, k === 'prefix' ? clean(f.get(k)) : f.get(k));
  if (f.get('deep')) q.set('deep', '1');
  if (skip4) q.set('skip4', '1');
  const id = ++listReq;
  $('range').textContent = '読み込み中…';
  let r;
  try { r = await api('list?' + q); } catch (e) { if (id === listReq) $('range').textContent = ''; throw e; }
  if (id !== listReq) return;
  total = r.total;
  $('range').textContent = total ? `${total.toLocaleString()} 件のうち ${offset + 1}〜${offset + r.rows.length}` : '当てはまる局面はありません';
  $('rows').replaceChildren(...r.rows.map((x) => treeRow(x)));
  document.querySelector('[data-page="-1"]').disabled = offset === 0;
  document.querySelector('[data-page="1"]').disabled = offset + 50 >= total;
});
const loadOverview = guard(async () => {
  const o = await api('overview');
  const known = o.by_n.reduce((a, r) => a + r.B + r.N + r.W + r.D, 0), sum = (k) => o.by_n.reduce((a, r) => a + r[k], 0).toLocaleString();
  $('modeall').textContent = `既知の局面をすべて数える(${sum('minimal')} 件)`;
  $('modeskip').textContent = `次の 1 手で 4 連になる局面を数えない(${sum('minimal2')} 件)`;
  $('ov').textContent = `分かっている局面 ${known.toLocaleString()}。検査に合格した証明木 ${o.proofs_ok} 本(不合格 ${o.proofs_ng})。`
    + `食い違い ${o.conflicts} 件。台帳を作った時刻 ${o.built || '—'}。`;
  const cols = [['n', '石数'], ['B', '黒勝ち'], ['N', '黒勝ちでない'], ['W', '白勝ち'], ['D', '引き分け'], ['open', '未決'], ['C', '食い違い'], ['minimal', '最も浅い'], ['minimal2', '最も浅い(すぐ 4 連を除く)']];
  $('ovtable').replaceChildren(el('table', {}, el('tr', {}, ...cols.map((c) => el('th', {}, c[1]))),
    ...o.by_n.map((r) => el('tr', {}, ...cols.map((c) => el('td', { class: 'r' }, r[c[0]].toLocaleString()))))));
});
$('filter').addEventListener('submit', (e) => { e.preventDefault(); offset = 0; loadList(); });
document.querySelectorAll('[data-page]').forEach((b) => b.addEventListener('click', () => { offset = Math.max(0, offset + 50 * Number(b.dataset.page)); loadList(); }));
$('prdet').addEventListener('toggle', guard(async () => {
  if (!$('prdet').open) return;
  const ps = await api('proofs');
  $('prtable').replaceChildren(el('table', {}, el('tr', {}, ...['根', '目標', '検査', '検査器', 'ファイル', '検査器の出力'].map((t) => el('th', {}, t))),
    ...ps.map((p) => el('tr', {}, el('td', {}, posLink(p.root || '')), el('td', {}, p.goal === 'black' ? '黒勝ち' : '黒勝ちでない'), el('td', { class: p.ok ? null : 'ng' }, p.ok ? '合格' : '不合格'),
      el('td', {}, p.checker || ''), el('td', {}, p.file), el('td', {}, el('details', {}, el('summary', {}, '見る'), el('pre', {}, p.output || '')))))));
}));

// ---- 局面 ----
function go(seq) { location.hash = '#/pos/' + seq; }
// 「1 手進める」用の控え future は、別の手を打ったら捨てる
function addMove(m) { go(cur + m); }
async function ensureBoard() {
  if (board) return;
  board = { update() {}, setXray() {}, resetCamera() {}, setVisible() {} };
  try {
    const { createBoard3D } = await import('/web/research/board3d.js');
    board = createBoard3D($('board3d'), { onColumnClick: (x, y) => addMove(HEX[x + 4 * y]) });
  } catch (e) {
    $('board3d').textContent = `3D の盤を表示できません(${e.message})。下の 16 マスで操作できます。`;
  }
}
const loadPos = guard(async (seq) => {
  const p = play(seq);
  $('seq').value = seq;
  if (p.error) throw new Error(p.error);
  const prev = cur;
  const line = cur + future;
  future = line.startsWith(seq) ? line.slice(seq.length) : '';
  cur = seq;
  const id = ++posReq;
  $('fwd').disabled = !future;
  $('back').disabled = $('first').disabled = !seq;
  drawGrid(p, null);
  $('status').textContent = '読み込み中…';
  $('ev').replaceChildren();
  $('anc').replaceChildren();
  $('runmsg').textContent = '';
  $('leanform').hidden = true;
  $('est').replaceChildren();
  showEval();
  await ensureBoard();
  if (id !== posReq) return;
  board.update(board3dState(p, seq.length === prev.length + 1 && seq.startsWith(prev)));
  await readPos(seq, id);
});
// 台帳での状態を読んで描く
async function readPos(seq, id) {
  const p = play(seq);
  let r;
  try { r = await api('pos?seq=' + seq); } catch (e) { if (id === posReq) $('status').textContent = ''; throw e; }
  if (id !== posReq) return;
  drawGrid(p, r.children);
  const st = r.status;
  $('status').replaceChildren(el('h2', {}, `${r.n} 石・${r.over ? '終局' : r.turn + '番'}`), tag(st),
    el('p', {}, st.derived && r.derived_move ? `この値を決めた手: ${r.derived_move}。` : '',
      !st.derived && st.dval ? `子の局面からも「${SHORT[st.dval]}」が導けます(いちばん弱い根拠: ${st.dbasis})。` : '',
      !st.value && (st.marks || []).includes('timeout') ? '時間内に解けていないだけで、黒勝ちでないという意味ではありません。' : '',
      st.state === 'cand' ? '試した候補の手が尽きただけで、厳密な結果ではありません。' : '',
      r.minimal ? '一覧に出る、最も浅い既知の局面です。' : ''));
  $('anc').replaceChildren(...(r.ancestors.length ? [el('div', { class: 'note' }, 'この手順の手前で分かっている局面: ',
    ...r.ancestors.slice(0, 6).flatMap((a) => [posLink(a.seq), ` ${a.label}　`]))] : []));
  drawEv(r);
  $('run').hidden = !!r.over;
  $('leanform').hidden = !env.lean || !!r.over || !['B', 'N', 'W', 'D'].includes(st.value);
  leanGoal = st.value === 'B' ? 'black' : 'notblack';
  $('leanmsg').textContent = (st.marks || []).includes('lean') ? 'この局面は Lean 検証済みです。' : st.value === 'W' || st.value === 'D' ? '検証するのは「黒勝ちでない」ことまでです。' : '';
}
let gridArgs = null;
function drawGrid(p, kids) {
  gridArgs = [p, kids];
  const ev = Object.fromEntries((evals.get(cur)?.moves || []).map((m) => [m.move, m]));
  const mk = evalMarks(evals.get(cur)?.moves || []);
  const by = Object.fromEntries((kids || []).map((k) => [k.move, k]));
  const cells = [];
  for (let y = 3; y >= 0; y--) for (let x = 0; x < 4; x++) {      // 奥(y4)を上、手前(y1)を下に
    const c = x + 4 * y, k = by[HEX[c]], full = p.height[c] >= 4 || !!p.win;
    cells.push(el('button', { class: (k ? `s-${k.state}` : 's-none') + (mk[HEX[c]] ? ` ev-${mk[HEX[c]]}` : ''), disabled: full, title: k ? k.label : '', onclick: () => addMove(HEX[c]) },
      el('b', {}, HEX[c]), el('br'), full ? '—' : k ? SHORT[k.state] : '…', k && shortMark(k) ? el('span', {}, el('br'), shortMark(k)) : null,
      ev[HEX[c]] && !full ? el('span', {}, el('br'), ({ top: '上位 ', low: '下位 ' }[mk[HEX[c]]] || '評価 ') + evalText(ev[HEX[c]])) : null));
  }
  $('grid').replaceChildren(...cells);
}
// ---- モデルの評価 ----
const evals = new Map();        // 手順 → 最後の評価(画面を開いている間だけ覚える)
let evalReq = 0;
const evalGone = new Map();     // 手順 → 評価を消したときの番号(それより前に頼んだ評価があとで届いても、出さない)
const evalText = (m) => (m.win ? `${m.win}の勝ち` : `黒 ${Math.round(m.rate)} %`);
function showEval() {
  const r = evals.get(cur);
  $('evalclear').hidden = !r;
  if (!r) { $('evalout').replaceChildren(); return; }
  $('evalout').replaceChildren(
    el('p', {}, el('b', {}, r.win ? `読みの中では${r.win}の勝ち` : `黒の勝率の目安 ${Math.round(r.rate)} %(評価値 ${r.score > 0 ? '+' : ''}${r.score})`),
      `　${r.label}・読み ${r.depth} 手・${r.sec} 秒`),
    el('details', {}, el('summary', {}, `手ごとの評価(${cur.length % 2 ? '白' : '黒'}番に良い順)`),
      el('table', {}, el('tr', {}, ...['手', '黒の勝率の目安', '評価値(+ は黒が良い)'].map((t) => el('th', {}, t))),
        ...r.moves.map((m) => el('tr', {}, el('td', { class: 'seq' }, m.move), el('td', { class: 'r' }, evalText(m)), el('td', { class: 'r' }, m.win ? '—' : String(m.score)))))));
}
$('evalform').addEventListener('submit', async (e) => {
  e.preventDefault();
  const f = new FormData($('evalform')), seq = cur, id = ++evalReq;
  $('evalout').textContent = `評価しています…(最長 ${f.get('sec')} 秒ほど)`;
  try {
    const r = await api('eval', { seq, model: f.get('model'), sec: Number(f.get('sec')) });
    if (id <= (evalGone.get(seq) || 0)) return;
    evals.set(seq, r);
    if (seq !== cur) return;
    showEval();
    if (gridArgs) drawGrid(...gridArgs);
  } catch (x) { if (id === evalReq && seq === cur && id > (evalGone.get(seq) || 0)) $('evalout').textContent = x.message; }
});

// この局面の評価を消して、16 マスを台帳の状態の表示に戻す
$('evalclear').onclick = () => {
  evals.delete(cur);
  evalGone.set(cur, evalReq);
  showEval();
  if (gridArgs) drawGrid(...gridArgs);
};

function drawEv(r) {
  if (!r.evidence.length) { $('ev').textContent = r.status.derived ? '直接の根拠はありません。子の局面から導いた値です。' : 'この局面の記録はありません。'; return; }
  const rows = r.evidence.map((e) => el('tr', {}, el('td', {}, e.text + (e.move ? `: ${e.move}` : '')), el('td', {}, e.solver === 'tree' ? '証明木' : e.solver),
    el('td', { class: 'r' }, e.sec === null ? '' : fmtSec(e.sec)), el('td', { class: 'r' }, e.limit ? fmtSec(e.limit) : ''),
    el('td', {}, e.file + (e.line ? ` の ${e.line} 行目` : '') + (e.count > 1 ? `(同じ行が全部で ${e.count} 回)` : '')),
    el('td', { class: 'seq' }, e.same ? '同じ手順' : el('span', {}, e.orig_seq, el('br'), `この向きでは ${e.seq}`))));
  $('ev').replaceChildren(el('div', { class: 'scroll' }, el('table', {}, el('tr', {}, ...['内容', '探索器', 'かかった時間', '制限', 'ファイル', '元の手順'].map((t) => el('th', {}, t))), ...rows)),
    ...(r.evidence_total > r.evidence.length ? [el('p', { class: 'note' }, `${r.evidence_total} 件のうち ${r.evidence.length} 件`)] : []));
}
$('seqform').addEventListener('submit', (e) => { e.preventDefault(); const s = clean($('seq').value); if (location.hash === '#/pos/' + s) loadPos(s); else go(s); });
$('first').onclick = () => go('');
$('back').onclick = () => go(cur.slice(0, -1));
$('fwd').onclick = () => { if (future) go(cur + future[0]); };
let xray = false;
$('xray').onclick = () => { xray = !xray; board?.setXray(xray); };
$('cam').onclick = () => board?.resetCamera();

// ---- 計算の起動 ----
let sched = null;
function runBody() {
  const f = new FormData($('run'));
  return { seq: cur, goal: f.get('goal'), schedule: sched.get(), sec: Number(f.get('min')) * 60,
    tt: Number(f.get('tt')), leaf: f.get('leaf'), model: f.get('model'), cand: Number(f.get('cand')), use_known: !!f.get('known') };
}
$('check').onclick = async () => {
  $('est').replaceChildren();
  const seq = cur;
  try {
    const r = await api('check', runBody());
    if (seq !== cur) return;
    $('est').replaceChildren(...(r.est ?? ['サーバが古いままです。server.py を起動し直してください。']).map((t) => el('li', {}, t)));
    $('runmsg').textContent = (r.ok ? `始められます(メモリの見込み ${(r.mem / GB).toFixed(2)} GB)。` : '始められません。' + r.why.join(' ')) + (r.note || '');
  } catch (e) { $('runmsg').textContent = e.message; }
};
$('run').addEventListener('submit', async (e) => {
  e.preventDefault();
  const b = e.submitter;
  if (b) b.disabled = true;
  $('runmsg').textContent = '始めています…';
  try {
    const r = await api('jobs', runBody());
    $('runmsg').textContent = '';
    sched = scheduleEditor($('sched'));          // 次の計算でも、本数を改めて入れてもらう
    openJob(r.id);
  } catch (x) { $('runmsg').textContent = x.message; } finally { if (b) b.disabled = false; }
});

// ---- Lean の検証 ----
let leanGoal = 'black';
$('leancheck').onclick = async () => {
  const seq = cur;
  $('leanmsg').textContent = '調べています…';
  try {
    const r = await api('lean?seq=' + seq);
    if (seq !== cur) return;
    $('leanmsg').textContent = r.done ? 'この局面は Lean 検証済みです。'
      : `検査が要る末端 ${r.leaves.toLocaleString()} 個(ほかに検証済み ${r.passed.toLocaleString()} 個)、その上の木 ${r.upper.toLocaleString()} 局面。`
        + `末端の元の計算時間は合計 ${fmtSec(r.sec)}、最長 ${fmtSec(r.longest)}${r.unknown ? `(記録の無い ${r.unknown} 個は 5 分と仮定)` : ''}。元の時間は少なめに記録されていることがあり、検証にはこの数倍〜十数倍かかることがあります。`;
  } catch (e) { if (seq === cur) $('leanmsg').textContent = e.message; }
};
async function startLean(e, msg, form, body) {
  e.preventDefault();
  const b = e.submitter;
  if (b) b.disabled = true;
  $(msg).textContent = '始めています…';
  try {
    const r = await api('jobs', { kind: 'lean', ...body });
    $(msg).textContent = '';
    $(form).elements.n.value = '';
    openJob(r.id);
  } catch (x) { $(msg).textContent = x.message; } finally { if (b) b.disabled = false; }
}
$('leanform').addEventListener('submit', (e) => {
  const f = new FormData($('leanform'));
  startLean(e, 'leanmsg', 'leanform', { mode: 'root', seq: cur, goal: leanGoal, sec: Number(f.get('min')) * 60, schedule: { default: Number(f.get('n')), slots: [] } });
});
$('sampleform').addEventListener('submit', (e) => {
  const f = new FormData($('sampleform'));
  startLean(e, 'samplemsg', 'sampleform', { mode: 'sample', count: Number(f.get('count')), limit: Number(f.get('limit')), run: f.get('run'), sec: Number(f.get('min')) * 60, schedule: { default: Number(f.get('n')), slots: [] } });
});
// 抜き取りの範囲に選べる計算(探索だけ)。選んでいる最中に描き直さないよう、変わったときだけ作り直す
function fillSampleRuns(js) {
  const sel = $('sampleform').elements.run, xs = js.filter((j) => j.settings.kind !== 'lean' && !['running', 'importing'].includes(j.state));
  const sig = xs.map((j) => j.id).join();
  if (sel.dataset.sig === sig) return;
  const v = sel.value;
  sel.dataset.sig = sig;
  sel.replaceChildren(el('option', { value: '' }, '台帳全体'), ...xs.map((j) => el('option', { value: j.id }, `計算 ${j.created} ${j.settings.seq || '(空の盤)'}`)));
  if (xs.some((j) => j.id === v)) sel.value = v;
}
function leanCard(j, full) {
  const s = j.settings, t = j.status || {}, led = j.exit?.ledger;
  return el('div', { class: 'job' + (['running', 'importing'].includes(j.state) ? ' live' : '') },
    el('div', {}, el('b', {}, j.settled ? `${j.filed ? '終了' : '停止中'}: ${j.settled.label}と確定` : ST[j.state] || j.state), j.settled ? `(この計算自体は${j.verdict_label || ST[j.state]}。その後、台帳で確定。根拠: ${j.settled.basis})` : '', !j.settled && j.verdict_label && j.state !== 'running' ? el('span', { class: j.verdict === 'LEAN_NG' || j.verdict === 'LEAN_STUCK' ? 'ng' : null }, `: ${j.verdict_label}`) : '', '　',
      s.mode === 'root' ? rootLink(s.seq) : '', `　${j.goal_label}　`, jobLink(j.id, '詳しく')),
    el('div', { class: 'note' }, `開始 ${j.created}${again(j)}　${s.mode === 'sample' ? `範囲 ${s.run || '台帳全体'}(元の計算 ${s.limit} 秒以内)　` : ''}時間 ${fmtSec(s.sec)}　本数 ${s.schedule.default}${s.schedule.slots.length ? `(${slotsText(s.schedule.slots)})` : ''}　メモリの見込み ${(j.mem / GB).toFixed(2)} GB`),
    el('div', {}, `経過 ${fmtSec(t.elapsed) || '—'}　${j.state === 'running' ? `遅くとも ${fmtClock(j.ends)} に終了　動いている本数 ${t.workers_active ?? 0}(今の目標 ${j.target_now})　` : ''}合格 ${t.leaves_done ?? 0} / ${t.leaves_total ?? '—'} 個`
      + `${t.leaves_split ? `　先の局面に分けた末端 ${t.leaves_split} 個` : ''}${t.skipped ? `　調べられなかった ${t.skipped} 個` : ''}`),
    t.current?.length && j.state === 'running' ? el('div', { class: 'note seq' }, '検査している局面: ' + t.current.join(' ')) : null,
    t.bad?.length ? el('div', { class: 'ng' }, '食い違い: ', ...t.bad.flatMap((b) => [posLink(b.seq), b.why === 'WRONG' ? '(解き直すと逆の答え) ' : '(証明書が検査に不合格) '])) : null,
    t.message ? el('div', { class: 'ng' }, t.message) : null,
    led ? el('div', { class: 'note' }, `台帳で ${led.new_positions} 局面を Lean 検証済みにした。`, led.new_conflicts?.length ? el('b', { class: 'ng' }, `食い違いが出た局面: ${led.new_conflicts.join(' ')}`) : '') : null,
    j.exit?.error ? el('div', { class: 'ng' }, j.exit.error) : null,
    el('div', { class: 'bar' }, ...jobButtons(j)),
    full ? el('div', {}, el('p', { class: 'note' }, `実行フォルダ: ${j.dir}`), el('pre', {}, j.log || '(記録なし)')) : null);
}

// ---- 計算の一覧 ----
const ST = { running: '実行中', importing: '台帳に取り込み中', done: '終了', stopped: '停止中', error: 'エラー' };
const CLOSED = ['BLACKWIN', 'NOTBLACK', 'EXACT_OTHER', 'LEAN_OK', 'LEAN_NG', 'SAMPLE_OK'];
// 一覧は 3 秒ごとに描き直すので、編集は別の枠(dialog)で行う
// 実行中なら本数の変更、止まっていれば再開(本数と時間を決める)
function openSched(j, resume = false) {
  const box = el('div'), ed = scheduleEditor(box, j.settings.schedule, resume ? undefined : j.max_workers);
  const min = el('input', { type: 'number', min: 1, step: 1, value: Math.max(1, Math.round(j.settings.sec / 60)) });
  $('scheddlgbody').replaceChildren(box, ...(resume ? [el('label', {}, 'あと何分計算するか ', min)] : [el('p', { class: 'note' }, `${j.max_workers} 本より増やすには、停止してから「再開」で本数を指定します。`)]));
  $('scheddlgt').textContent = resume ? '再開する' : '本数を変える';
  $('scheddlgok').textContent = resume ? '再開する' : '変更を反映';
  $('scheddlgmsg').textContent = '';
  $('scheddlgok').onclick = async () => {
    try {
      await (resume ? api(`jobs/${j.id}/resume`, { sec: Number(min.value) * 60, schedule: ed.get() }) : api(`jobs/${j.id}/schedule`, ed.get()));
      $('scheddlg').close();
      loadJobs();
    } catch (e) { $('scheddlgmsg').textContent = e.message; }
  };
  $('scheddlgno').onclick = () => $('scheddlg').close();
  $('scheddlg').showModal();
}
// 計算を始めた局面と、その手数(= 石の数)・手番
const jobLink = (id, text) => el('a', { href: '#/jobs' + (id ? '/' + id : ''), onclick: (e) => {
  if (e.ctrlKey || e.metaKey || e.shiftKey) return;      // 別のタブで開く操作は、ブラウザに任せる
  e.preventDefault();
  if (id) openJob(id); else closeJob();
} }, text);
const rootLink = (seq) => el('span', {}, posLink(seq), `(${seq.length} 手・${seq.length % 2 ? '白' : '黒'}番)`);
function again(j) {
  const r = (j.attempts || []).filter((a) => (a.mode || 'run') === 'run');
  return r.length > 1 ? `　再開 ${r[r.length - 1].started}` : '';
}
function jobButtons(j) {
  const b = [];
  const act = (path, body) => guard(async () => { await api(`jobs/${j.id}/${path}`, body || {}); await refreshJobs(); });
  if (j.state === 'running') {
    b.push(el('button', { onclick: act('stop', { mode: 'graceful' }), disabled: j.stopping }, j.stopping ? '停止を待っています' : '停止'));
    b.push(el('button', { onclick: act('stop', { mode: 'kill' }) }, '強制終了'));
    b.push(el('button', { onclick: () => openSched(j) }, '本数を変える'));
  } else if (j.state !== 'importing') {
    if (!CLOSED.includes(j.verdict) && !j.settled) b.push(el('button', { onclick: () => openSched(j, true) }, '再開'));
    if (j.settled) b.push(el('button', { onclick: act('file', { on: !j.filed }) }, j.filed ? '停止中に戻す' : '終了に移す'));
    // 取り込みは計算が止まると自動で済む。PC が落ちたときや失敗したときだけ、人が押す
    if (!j.exit?.ledger) b.push(el('span', { class: 'ng' }, 'この計算の結果は、まだ台帳に入っていません。'), el('button', { onclick: act('import') }, '台帳に取り込む'));
  }
  return b;
}
// 計算の途中で勝敗が分かった局面(「詳しく」の画面)
// 石数で絞るのも、ページを送るのもサーバで行う(全部の局面が対象)。再起動前の古いサーバの返事には by_n が無い
const FOUND_PAGE = 50;
let foundSel = { id: null, n: null, offset: 0 };
const foundQuery = (id) => {
  if (foundSel.id !== id) foundSel = { id, n: null, offset: 0 };
  const q = new URLSearchParams();
  if (foundSel.n !== null) q.set('n', foundSel.n);
  if (foundSel.offset) q.set('offset', foundSel.offset);
  return q.size ? '?' + q : '';
};
function foundList(f) {
  const n = f ? f.black + f.notblack : 0, total = f?.total ?? n, at = f?.offset ?? 0;
  const go = (x) => () => { foundSel = { ...foundSel, ...x }; loadJobs(); };
  const pick = (k, text) => el('button', { type: 'button', 'aria-pressed': String((f.n ?? null) === k), onclick: go({ n: k, offset: 0 }) }, text);
  return el('div', {}, el('h2', {}, 'この計算で勝敗が分かった局面'),
    el('p', {}, f ? `${n.toLocaleString()} 局面(黒勝ち ${f.black.toLocaleString()}、黒勝ちでない ${f.notblack.toLocaleString()})。時間切れは ${f.timeouts.toLocaleString()} 回。` : 'まだ記録がありません。',
      f?.by_n ? '' : n > f?.rows.length ? `新しい順に ${f.rows.length} 局面を出しています。` : n ? '新しい順です。' : ''),
    n && f.by_n ? el('div', { class: 'bar', role: 'group', 'aria-label': '石数で絞る' }, pick(null, `すべて(${n.toLocaleString()})`), ...f.by_n.map(([k, c]) => pick(k, `${k} 石(${c.toLocaleString()})`))) : null,
    n && f.by_n ? el('div', { class: 'pager' }, el('button', { type: 'button', disabled: at <= 0, onclick: go({ offset: Math.max(0, at - FOUND_PAGE) }) }, `新しい ${FOUND_PAGE} 件`),
      el('span', {}, `${f.n === null ? '' : `${f.n} 石の `}${total.toLocaleString()} 局面のうち ${total ? at + 1 : 0}〜${at + f.rows.length}(新しい順)`),
      el('button', { type: 'button', disabled: at + FOUND_PAGE >= total, onclick: go({ offset: at + FOUND_PAGE }) }, `古い ${FOUND_PAGE} 件`)) : null,
    n ? el('div', { class: 'scroll' }, el('table', {}, el('tr', {}, ...['手順', '石数', '手番', '結果', 'かかった時間', ''].map((t) => el('th', {}, t))),
      ...f.rows.map((r) => el('tr', {}, el('td', { class: 'seq' }, posLink(r.seq)), el('td', { class: 'r' }, String(r.n)), el('td', {}, r.turn),
        el('td', {}, el('span', { class: `tag s-${r.state}` }, SHORT[r.state])), el('td', { class: 'r' }, fmtSec(r.sec)), el('td', {}, r.known ? '既知' : ''))))) : null);
}
const fmtClock = (t) => new Date(t * 1000).toLocaleString('ja-JP', { month: 'numeric', day: 'numeric', hour: '2-digit', minute: '2-digit' });
function jobCard(j, full) {
  if (j.settings.kind === 'lean') return leanCard(j, full);
  const s = j.settings, t = j.status || {};
  const pn = (v) => (v === undefined ? '—' : v === -1 ? '∞' : v);
  const led = j.exit?.ledger, chk = led?.checks || [];
  return el('div', { class: 'job' + (['running', 'importing'].includes(j.state) ? ' live' : '') },
    el('div', {}, el('b', {}, j.settled ? `${j.filed ? '終了' : '停止中'}: ${j.settled.label}と確定` : ST[j.state] || j.state), j.settled ? `(この計算自体は${j.verdict_label || ST[j.state]}。その後、台帳で確定。根拠: ${j.settled.basis})` : '', !j.settled && j.verdict_label && j.state !== 'running' ? `: ${j.verdict_label}` : '', '　', rootLink(s.seq), `　${j.goal_label}　`, jobLink(j.id, '詳しく')),
    el('div', { class: 'note' }, `開始 ${j.created}${again(j)}　葉 ${s.leaf}　モデル ${s.model_id}　候補 ${s.cand} 手　時間 ${fmtSec(s.sec)}　本数 ${s.schedule.default}${s.schedule.slots.length ? `(${slotsText(s.schedule.slots)})` : ''}　メモリの見込み ${(j.mem / GB).toFixed(2)} GB`),
    el('div', {}, `経過 ${fmtSec(t.elapsed) || '—'}　${j.state === 'running' ? `遅くとも ${fmtClock(j.ends)} に終了　` : ''}動いている葉 ${t.workers_active ?? '—'}(今の目標 ${j.target_now})　証明数 ${pn(t.pn)}　反証数 ${pn(t.dn)}　解いた葉 ${t.leaves_solved ?? '—'}　節点 ${(t.nodes ?? 0).toLocaleString()}`),
    t.current?.length && j.state === 'running' ? el('div', { class: 'note seq' }, '解いている局面: ' + t.current.join(' ')) : null,
    led ? el('div', { class: 'note' }, `台帳に ${led.new_positions} 局面の根拠を足した。`, ...chk.map((c) => el('span', { class: c.ok ? null : 'ng' }, `証明木 ${c.file} は検査に${c.ok ? '合格' : '不合格'}。`)),
      led.new_conflicts?.length ? el('b', { class: 'ng' }, `食い違いが出た局面: ${led.new_conflicts.join(' ')}`) : '') : null,
    j.exit?.error ? el('div', { class: 'ng' }, j.exit.error) : null,
    el('div', { class: 'bar' }, ...jobButtons(j)),
    full ? el('div', {}, foundList(j.found), el('p', { class: 'note' }, `実行フォルダ: ${j.dir}`), el('pre', {}, j.log || '(記録なし)'), el('pre', {}, j.outer_log || '(探索器の記録なし)')) : null);
}
// 状態ごとのタブ。エラーで止まった計算は、再開できるので「停止中」に入れる
const JOB_TABS = { run: ['実行中', ['running', 'importing'], '今、実行中の計算はありません。上の「この局面から計算する」から始めます。'],
  stop: ['停止中', ['stopped', 'error'], '停止中の計算はありません。'], done: ['終了', ['done'], '終了した計算はありません。'] };
// 止まったあと局面の勝敗が台帳で確定した計算(settled)は、人が「終了に移す」を押したら(filed)「終了」に入れる
const jobGroup = (j) => (j.settled && j.filed ? 'done' : Object.keys(JOB_TABS).find((k) => JOB_TABS[k][1].includes(j.state)) || 'stop');
let jobTab = 'run', jobList = [], jobWas = null;
const openBy = { run: null, stop: null, done: null };      // タブごとに、開いている詳しい記録の計算
function drawJobs() {
  for (const [k, [name]] of Object.entries(JOB_TABS)) {
    const b = $('jt-' + k), n = jobList.filter((j) => jobGroup(j) === k).length;
    b.textContent = `${name}(${n})`;
    b.setAttribute('aria-selected', String(k === jobTab));
  }
  const xs = jobList.filter((j) => jobGroup(j) === jobTab);       // サーバが新しい順に並べて返す
  $('jobs').replaceChildren(...(xs.length ? xs.map((j) => jobCard(j)) : [el('p', { class: 'note' }, JOB_TABS[jobTab][2])]));
  $('sampleform').hidden = !env.lean || jobTab !== 'run';
}
for (const k of Object.keys(JOB_TABS)) $('jt-' + k).onclick = () => {
  if (k === jobTab) return;
  jobTab = k;
  $('job').replaceChildren();
  drawJobs();
  setOpen(openBy[k]);       // そのタブで開いていた詳しい記録を、また出す
  loadJobs();
};
let jobShow = false;          // 詳しい記録を開いた直後だけ、そこまで動かす
// 開いている詳しい記録は、見ている局面とは別に覚える(ページを再読み込みしても残す)
function setOpen(id) { jobOpen = id; globalThis.sessionStorage?.setItem('job', id || ''); }
function openJob(id) { setOpen(id); jobShow = true; return loadJobs(); }
function closeJob() { setOpen(null); openBy[jobTab] = null; return loadJobs(); }
let jobReq = 0, jobDrawn = 0, ledgerSig = null;
async function refreshJobs() {
  const my = ++jobReq;
  const [js, e] = await Promise.all([api('jobs'), api('env')]);
  const want = jobOpen, fq = want ? foundQuery(want) : '', one = want ? await api('jobs/' + want + fq).catch((x) => { if (js.some((j) => j.id === want)) throw x; return null; }) : null;
  if (my < jobDrawn) return;                       // もっと新しい返事を描いたあとに届いた、古い返事
  if (want !== jobOpen) return;                    // 読んでいる間に、別の記録かタブに変わった(そちらの読み込みが描く)
  if (want && fq !== foundQuery(want)) return;     // 読んでいる間に、石数かページを変えた
  jobDrawn = my;
  if (want && !one) setOpen(null);                 // もう無い計算の記録
  env = e;
  drawEnv();
  const now = env.own.reduce((a, o) => a + o.now, 0), dv = env.devui.reduce((a, d) => a + d.now, 0);
  $('usage').textContent = `この UI の計算 今 ${now} 本、メモリの見込み ${(env.own.reduce((a, o) => a + o.mem, 0) / GB).toFixed(2)} GB。devui の処理 今 ${dv} 本`
    + `(1 日の最大 ${Math.max(0, ...env.devui_hours)} 本)。この PC の論理スレッドは ${env.cpus ?? '—'} 本です${now + dv > env.cpus ? '。今はこれを超えているので、互いに遅くなります' : ''}。`;
  fillSampleRuns(js);
  jobList = js;
  // 詳しい記録を開いた直後と、開いている計算の状態が変わったときは、その計算のタブに移る
  if (one && (jobShow || jobGroup(one) !== jobWas)) jobTab = jobGroup(one);
  jobWas = one ? jobGroup(one) : null;
  for (const k of Object.keys(openBy)) {           // 状態が変わった計算の記録は、移った先のタブで開いておく
    const j = js.find((x) => x.id === openBy[k]);
    if (j && jobGroup(j) !== k) { openBy[jobGroup(j)] ??= j.id; openBy[k] = null; }
  }
  if (one) openBy[jobTab] = one.id;
  drawJobs();
  $('job').replaceChildren(...(one ? [el('h2', {}, '詳しい記録　', jobLink(null, '閉じる')), jobCard(one, true)] : []));
  if (one && jobShow) $('job').scrollIntoView?.({ block: 'start' });
  jobShow = false;
  // 計算の結果が台帳に入ったら、見ている局面の状態も読み直す
  const sig = js.filter((j) => j.exit?.ledger && !['running', 'importing'].includes(j.state)).map((j) => j.id + (j.attempts || []).length).sort().join();
  const changed = ledgerSig !== null && sig !== ledgerSig;
  ledgerSig = sig;
  if (changed) await readPos(cur, posReq);
}
// 3 秒ごとに呼ばれるので、うまくいっても、ほかの操作のエラーは消さない
let jobErr = '';
async function loadJobs() {
  try {
    await refreshJobs();
    if (jobErr && $('error').textContent === jobErr) showError('');
    jobErr = '';
  } catch (e) { jobErr = e.message; showError(jobErr); }
}

// ---- 共通 ----
function drawEnv() {
  $('envline').textContent = `空きメモリ ${(env.mem_free / GB).toFixed(1)} GB` + (env.engine ? '' : '　探索器がありません(engine\\build.py で作ってください)');
}
function fillForm() {
  const f = $('run').elements;
  f.tt.replaceChildren(...env.tt.map((t) => el('option', { value: t.tt, selected: t.tt === 22 }, `1 本 約 ${(t.mb / 1024).toFixed(2)} GB(置換表 2^${t.tt})`)));
  f.leaf.replaceChildren(...Object.entries(env.leaves).map(([k, v]) => el('option', { value: k }, v)));
  for (const sel of [f.model, $('evalform').elements.model]) sel.replaceChildren(...env.models.map((m) => el('option', { value: m.id }, m.label)));
  sched = scheduleEditor($('sched'));
}
// 「局面」の画面に、盤・局面の情報・計算をまとめて出す。#/jobs と #/jobs/番号 は、その画面の「計算」の所を開く
let posLoaded = false;
async function route() {
  const [, tab = 'list', arg = ''] = (location.hash || '#/list').split('/');
  const t = tab === 'jobs' || tab === 'pos' ? 'pos' : 'list', came = $('tab-pos').hidden;
  for (const x of ['list', 'pos']) {
    $('tab-' + x).hidden = x !== t;
    document.querySelector(`[data-tab=${x}]`).classList.toggle('on', x === t);
  }
  board?.setVisible(t === 'pos');
  if (t === 'list') { loadOverview(); if (!$('rows').childElementCount) loadList(); }
  if (tab === 'pos') {
    posLoaded = true;
    const seq = clean(decodeURIComponent(arg)), done = loadPos(seq);
    document.querySelector('[data-tab=pos]').href = '#/pos/' + cur;
    await Promise.all([done, came ? loadJobs() : null]);
  }
  if (tab === 'jobs') {
    history.replaceState(null, '', '#/pos/' + cur);      // 見ている局面は変えない
    if (!posLoaded) { posLoaded = true; await loadPos(cur); }
    if (arg) await openJob(arg); else { await loadJobs(); showJobs(); }
  }
}
function showJobs() { $('jobpane').scrollIntoView?.({ block: 'start' }); }
// 縦に並ぶ狭い画面では、計算の所で手順を押すと盤が見えないので、盤まで動かす
$('jobpane').addEventListener('click', (e) => {
  const a = e.target.closest?.('a');
  if (a?.getAttribute('href').startsWith('#/pos/') && $('board3d').getBoundingClientRect().bottom < 0) $('board3d').scrollIntoView({ block: 'start' });
});
jobOpen = globalThis.sessionStorage?.getItem('job') || null;
window.addEventListener('hashchange', route);
setInterval(() => { if (!$('tab-pos').hidden && !document.hidden) loadJobs(); }, 3000);
await guard(async () => { env = await api('env'); drawEnv(); fillForm(); setSkip4(!!env.config.list_skip_four); })();
route();
