// 盤の規則と文字の組み立て(画面に触らないので Node でも試験できる)。柱 c = x + 4y、マス = c + 16 × 段。黒が先手。
export const HEX = '0123456789abcdef';

const LINES = (() => {
  const out = new Set();
  for (let q = 0; q < 64; q++) for (let d = 0; d < 27; d++) {
    const v = [d % 3 - 1, Math.floor(d / 3) % 3 - 1, Math.floor(d / 9) - 1];
    if (!v[0] && !v[1] && !v[2]) continue;
    const p = [q % 4, Math.floor(q / 4) % 4, Math.floor(q / 16)];
    const cells = [];
    for (let i = 0; i < 4; i++) {
      const r = p.map((a, k) => a + i * v[k]);
      if (r.some((a) => a < 0 || a > 3)) break;
      cells.push(r[0] + 4 * r[1] + 16 * r[2]);
    }
    if (cells.length === 4) out.add(cells.sort((a, b) => a - b).join(','));
  }
  return [...out].map((s) => s.split(',').map(Number));
})();
export const lineCount = LINES.length;

// 手順 → { cells: 64 個(0 空 / 1 黒 / 2 白), height: 16 個, last, win: 4 連のマス or null, turn: 1 黒 / 2 白, error }
export function play(seq) {
  const cells = new Array(64).fill(0);
  const height = new Array(16).fill(0);
  let last = -1, win = null;
  for (let i = 0; i < seq.length; i++) {
    const c = HEX.indexOf(seq[i]);
    if (c < 0) return { error: `${i + 1} 手目の「${seq[i]}」は柱の番号(0〜9, a〜f)ではありません` };
    if (win) return { error: `${i} 手目で 4 連ができているので、その先の手は打てません` };
    if (height[c] >= 4) return { error: `${i + 1} 手目の柱 ${seq[i]} はもう 4 段埋まっています` };
    last = c + 16 * height[c]++;
    const me = i % 2 ? 2 : 1;
    cells[last] = me;
    win = LINES.find((l) => l.includes(last) && l.every((q) => cells[q] === me)) || null;
  }
  return { cells, height, last, win, turn: seq.length % 2 ? 2 : 1, n: seq.length };
}

// board3d.js に渡す形。board3d は 1 を白、2 を黒で描くので、黒(先手)を 2、白を 1 に入れ替える
export function board3dState(p, animate) {
  const over = !!p.win || p.n >= 64;
  return {
    cells: p.cells.map((v) => (v === 0 ? 0 : v === 1 ? 2 : 1)),
    last: p.last, animate: !!animate, cands: [], candsStored: false, reachFirst: [], reachSecond: [],
    landing: p.height.map((h) => (h < 4 ? h : -1)),
    canInput: !over,
    firstToMove: p.turn === 2,      // 置く前の影の色: 真なら白
    winLine: p.win, pvSet: null,
  };
}

export const clean = (s) => { s = (s || '').toLowerCase().replace(/\s+/g, ''); return s === '-' ? '' : s; };

export const SHORT = { B: '黒勝ち', N: '黒勝ちでない', W: '白勝ち', D: '引き分け', conflict: '食い違い', cand: '候補の範囲で消えた', timeout: '未決(時間切れ)', none: '記録なし' };
export function shortMark(s) {
  if (!'BNWD'.includes(s.state)) return '';
  if (s.over) return '終局';
  if (s.derived) return '導出';
  const m = s.marks || [];
  return m.includes('lean') ? 'Lean 済' : m.includes('strict') ? '厳密' : m.includes('checked') ? '検査済' : m.includes('single') ? '1 系統' : '未検査';
}

export function fmtSec(t) {
  if (t === null || t === undefined) return '';
  if (t < 60) return `${Math.round(t * 10) / 10} 秒`;
  t = Math.round(t);
  if (t < 3600) return `${Math.floor(t / 60)} 分 ${t % 60} 秒`;
  return `${Math.floor(t / 3600)} 時間 ${Math.floor(t / 60) % 60} 分`;
}

// 時間帯の表 {default, slots: [[開始, 終了, 本数]]} の誤りを文で返す(なければ '')。終了が開始より前なら日付をまたぐ
// max は実行中の計算の本数を変えるときだけ(始めたときの最大の本数)
export function scheduleError(sch, max = Infinity) {
  const ok = (n) => Number.isInteger(n) && n >= 0 && n <= max, rule = max === Infinity ? '0 以上の整数' : `0〜${max} の整数`;
  if (Number.isNaN(sch.default)) return 'スレッド数を入れてください(必須)';
  if (!ok(sch.default)) return `ふだんのスレッド数は ${rule}にしてください`;
  const used = new Array(1440).fill(0);
  for (const [i, [a, b, n]] of sch.slots.entries()) {
    if (!/^\d\d:\d\d/.test(a) || !/^\d\d:\d\d/.test(b)) return `時間帯 ${i + 1}: 開始と終了の時刻を入れてください`;
    if (a === b) return `時間帯 ${i + 1}: 開始と終了が同じです`;
    if (!ok(n)) return `時間帯 ${i + 1}: スレッド数は ${rule}にしてください`;
    const [s, e] = [a, b].map((t) => Number(t.slice(0, 2)) * 60 + Number(t.slice(3, 5)));
    for (let m = s; m !== e; m = (m + 1) % 1440) {
      if (used[m]) return `時間帯 ${used[m]} と時間帯 ${i + 1} が重なっています`;
      used[m] = i + 1;
    }
  }
  return sch.default || sch.slots.some((x) => x[2]) ? '' : 'どの時間帯もスレッド数が 0 です';
}
// 評価の手(手番側に良い順)→ { 手: 'top' | 'low' }。上位 2 手と下位 2 手。2 番目と同じ評価値の手も含める。両方に当たる手は上位、全部同じなら印なし
export function evalMarks(moves) {
  const out = {}, n = moves.length;
  if (n < 2 || moves[0].score === moves[n - 1].score) return out;
  const [hi, lo] = [moves.slice(0, 2), moves.slice(-2)].map((a) => a.map((m) => m.score));
  for (const m of moves) if (lo.includes(m.score)) out[m.move] = 'low';
  for (const m of moves) if (hi.includes(m.score) && (m.score !== moves[n - 1].score)) out[m.move] = 'top';
  return out;
}
export const slotsText = (slots) => (slots || []).map((s) => `${s[0]}-${s[1]}=${s[2]}`).join(', ');
