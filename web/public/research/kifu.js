// 盤面ルールと棋譜ツリー(DOM に依存しない。Node からもテストできる)
//
// 座標: x, y = 0..3(列)、z = 0..3(段。0 が一番下)。マス番号 sq = x + y*4 + z*16(エンジンと同じ)。
// 表示は 1 始まり: (x+1, y+1) と z+1 段。
//
// 色: 先手 = 白(○)、後手 = 黒(●)。本文 tex・C++ 側(enum Color {Draw, White, Black})と同じ。
// 内部では cells[sq] = 1 が先手(白)、2 が後手(黒)。

export const SIZE = 4;
export const CELLS = 64;
export const sqX = (sq) => sq % 4;
export const sqY = (sq) => Math.floor(sq / 4) % 4;
export const sqZ = (sq) => Math.floor(sq / 16);
export const IDX = (x, y, z) => x + y * 4 + z * 16;

// ---- 76 本の勝ちライン ----
export const LINES = (() => {
  const out = [];
  const dirs = [];
  for (let dx = -1; dx <= 1; dx++) for (let dy = -1; dy <= 1; dy++) for (let dz = -1; dz <= 1; dz++) {
    if (dx === 0 && dy === 0 && dz === 0) continue;
    // 向きの重複を除く(最初の非 0 成分が正のものだけ)
    const f = dx !== 0 ? dx : dy !== 0 ? dy : dz;
    if (f > 0) dirs.push([dx, dy, dz]);
  }
  const inside = (v) => v >= 0 && v < 4;
  for (const [dx, dy, dz] of dirs) {
    for (let x = 0; x < 4; x++) for (let y = 0; y < 4; y++) for (let z = 0; z < 4; z++) {
      // 始点は「1 歩戻ると盤外」になるマスだけ
      if (inside(x - dx) && inside(y - dy) && inside(z - dz)) continue;
      const line = [];
      for (let k = 0; k < 4; k++) {
        const a = x + dx * k, b = y + dy * k, c = z + dz * k;
        if (!inside(a) || !inside(b) || !inside(c)) break;
        line.push(IDX(a, b, c));
      }
      if (line.length === 4) out.push(line);
    }
  }
  return out;
})();
const LINES_OF = Array.from({ length: CELLS }, () => []);
LINES.forEach((l, i) => l.forEach((sq) => LINES_OF[sq].push(i)));

// ---- 盤面 ----
// cells[sq] = 0 空 / 1 先手(白) / 2 後手(黒)
export class Position {
  constructor() {
    this.cells = new Uint8Array(CELLS);
    this.height = new Uint8Array(16);
    this.count = 0;
    this.winner = 0;        // 0 未決 / 1 先手(白) / 2 後手(黒) / 3 引分
    this.winLine = null;
  }

  static fromMoves(moves) {
    const p = new Position();
    for (const [x, y] of moves) {
      if (!p.play(x, y)) throw new Error(`不正な手: (${x + 1}, ${y + 1})`);
    }
    return p;
  }

  clone() {
    const p = new Position();
    p.cells.set(this.cells);
    p.height.set(this.height);
    p.count = this.count;
    p.winner = this.winner;
    p.winLine = this.winLine;
    return p;
  }

  get firstToMove() { return this.count % 2 === 0; }   // 先手(白)の番か
  get toMove() { return this.firstToMove ? 1 : 2; }
  get over() { return this.winner !== 0; }

  landing(x, y) {
    const h = this.height[x + y * 4];
    return h < 4 ? h : -1;
  }

  canPlay(x, y) {
    return !this.over && x >= 0 && x < 4 && y >= 0 && y < 4 && this.landing(x, y) >= 0;
  }

  // 着手。成功すればマス番号、失敗すれば -1 を返す(false 扱いにならないよう sq+1 ではなく真偽で使うときは >= 0)
  play(x, y) {
    if (!this.canPlay(x, y)) return false;
    const z = this.height[x + y * 4]++;
    const sq = IDX(x, y, z);
    const c = this.toMove;
    this.cells[sq] = c;
    this.count++;
    for (const li of LINES_OF[sq]) {
      const l = LINES[li];
      if (l.every((s) => this.cells[s] === c)) { this.winner = c; this.winLine = l; break; }
    }
    if (!this.winner && this.count === CELLS) this.winner = 3;
    return true;
  }

  // color の決勝点(そこに置けば 4 つ並ぶ空きマス)。onlyPlayable なら今すぐ置けるマスだけ
  // (onlyPlayable = false なら、直下が空いている浮き決勝点も含む)
  reaches(color, onlyPlayable = false) {
    const out = new Set();
    for (const l of LINES) {
      let mine = 0, empty = -1, bad = false;
      for (const s of l) {
        const v = this.cells[s];
        if (v === color) mine++;
        else if (v === 0) { if (empty >= 0) { bad = true; break; } empty = s; }
        else { bad = true; break; }
      }
      if (!bad && mine === 3 && empty >= 0) {
        if (!onlyPlayable || this.landing(sqX(empty), sqY(empty)) === sqZ(empty)) out.add(empty);
      }
    }
    return out;
  }
}

// ---- 表記 ----
export const colorMark = (i) => (i % 2 === 0 ? '○' : '●');        // i = 0 始まりの手の index。先手 = 白 ○
export const colorName = (i) => (i % 2 === 0 ? '白' : '黒');
export const moveText = (x, y, z) => `(${x + 1},${y + 1})` + (z >= 0 ? `${z + 1}段` : '');
export const sqText = (sq) => (sq < 0 ? '—' : moveText(sqX(sq), sqY(sq), sqZ(sq)));

// ---- 棋譜ツリー ----
let NODE_SEQ = 0;

export class Node {
  constructor(parent, move) {
    this.id = ++NODE_SEQ;
    this.parent = parent;
    this.move = move;          // [x, y](ルートは null)
    this.sq = -1;              // 着手マス(z を含む)。追加時に計算する
    this.children = [];        // children[0] が本譜(その分岐点での主変化)
    this.sel = 0;              // 最後に選ばれた子(表示中の変化をたどるのに使う)
    this.comment = '';
    this.analysis = null;      // この局面の解析結果 { model, ply, scoreFirst, winRateFirst, best, cands, src }(先手視点)
    this.ply = parent ? parent.ply + 1 : 0;   // この局面までの手数
  }

  get isRoot() { return !this.parent; }
  get mover() { return this.ply % 2 === 1 ? 1 : 2; }   // この手を指した側(1 先手=白 / 2 後手=黒)

  path() {
    const out = [];
    for (let n = this; n; n = n.parent) out.push(n);
    return out.reverse();
  }

  moves() {
    return this.path().slice(1).map((n) => n.move);
  }

  childFor(x, y) {
    return this.children.find((c) => c.move[0] === x && c.move[1] === y) || null;
  }

  // 分岐点としての兄弟(自分を含む)
  siblings() { return this.parent ? this.parent.children : [this]; }
}

export class Kifu {
  constructor() {
    this.root = new Node(null, null);
    this.meta = { first: '', second: '', event: '', date: '', result: '' };   // first = 先手(白)の対局者名
  }

  // node から (x, y) を指す。既にあればその子を、無ければ新しい変化を追加して返す。不正なら null
  addMove(node, x, y, pos = null) {
    const p = pos || Position.fromMoves(node.moves());
    const z = p.landing(x, y);
    if (!p.canPlay(x, y)) return null;
    let c = node.childFor(x, y);
    if (!c) {
      c = new Node(node, [x, y]);
      c.sq = IDX(x, y, z);
      node.children.push(c);
    }
    node.sel = node.children.indexOf(c);
    return c;
  }

  // ルートから sel をたどった「いま見ている変化」の全手順(ルートを含む)
  line(from = this.root) {
    const out = from.path();
    let n = from;
    while (n.children.length) {
      n = n.children[Math.min(n.sel, n.children.length - 1)];
      out.push(n);
    }
    return out;
  }

  // node へのルートを選択状態にする(棋譜リストに node が表示されるように)
  select(node) {
    for (let n = node; n.parent; n = n.parent) n.parent.sel = n.parent.children.indexOf(n);
  }

  mainline() {
    const out = [this.root];
    let n = this.root;
    while (n.children.length) { n = n.children[0]; out.push(n); }
    return out;
  }

  // 変化を本譜(children[0])へ昇格する。分岐点ごとに 1 段ずつ上げるのではなく、ルートまで全部昇格する
  promote(node) {
    for (let n = node; n.parent; n = n.parent) {
      const sib = n.parent.children;
      const i = sib.indexOf(n);
      if (i > 0) { sib.splice(i, 1); sib.unshift(n); }
      n.parent.sel = 0;
    }
  }

  // node 以降(node を含む)を削除する。戻り値は削除後に表示すべき局面
  remove(node) {
    if (!node.parent) { node.children = []; node.sel = 0; return node; }
    const sib = node.parent.children;
    const i = sib.indexOf(node);
    sib.splice(i, 1);
    node.parent.sel = Math.max(0, Math.min(node.parent.sel, sib.length - 1));
    if (node.parent.sel >= i && node.parent.sel > 0) node.parent.sel--;
    return node.parent;
  }

  // 全ノード(深さ優先)
  *walk(n = this.root) {
    yield n;
    for (const c of n.children) yield* this.walk(c);
  }

  countNodes() { let k = 0; for (const _ of this.walk()) k++; return k; }

  findById(id) { for (const n of this.walk()) if (n.id === id) return n; return null; }
}

// ===== 読み書き =====

// --- JSON(分岐・コメント・解析結果をすべて保存する正式形式)---
export function toJSON(kifu) {
  const enc = (n) => {
    const o = {};
    if (n.move) o.m = [n.move[0] + 1, n.move[1] + 1];
    if (n.comment) o.c = n.comment;
    if (n.analysis) o.a = n.analysis;
    if (n.children.length) o.v = n.children.map(enc);
    return o;
  };
  return JSON.stringify({ format: 'yonmoku-kifu', version: 1, meta: kifu.meta, tree: enc(kifu.root) }, null, 1);
}

export function fromJSON(text) {
  const d = typeof text === 'string' ? JSON.parse(text) : text;
  if (!d || d.format !== 'yonmoku-kifu') throw new Error('立体四目並べの棋譜(JSON)ではありません');
  const k = new Kifu();
  const meta = { ...(d.meta || {}) };
  // 旧形式(先手を黒と呼んでいた頃の black / white キー)も読む
  if (meta.black !== undefined && meta.first === undefined) meta.first = meta.black;
  if (meta.white !== undefined && meta.second === undefined) meta.second = meta.white;
  delete meta.black; delete meta.white;
  Object.assign(k.meta, meta);
  const fixA = (a) => {
    if (!a) return a;
    if (a.scoreBlack !== undefined && a.scoreFirst === undefined) { a.scoreFirst = a.scoreBlack; delete a.scoreBlack; }
    if (a.winRateBlack !== undefined && a.winRateFirst === undefined) { a.winRateFirst = a.winRateBlack; delete a.winRateBlack; }
    for (const c of a.cands || []) if (c.scoreBlack !== undefined) { c.scoreFirst = c.scoreBlack; delete c.scoreBlack; }
    return a;
  };
  const build = (node, o, pos) => {
    if (o.c) node.comment = String(o.c);
    if (o.a) node.analysis = fixA(o.a);
    for (const ch of o.v || []) {
      const x = ch.m[0] - 1, y = ch.m[1] - 1;
      const p = pos.clone();
      const c = k.addMove(node, x, y, p);
      if (!c) throw new Error(`${node.ply + 1} 手目 (${x + 1},${y + 1}) は指せません`);
      p.play(x, y);
      build(c, ch, p);
    }
    node.sel = 0;
  };
  build(k.root, d.tree || {}, new Position());
  return k;
}

// --- テキスト(KIF 風。人が読めて、貼り付けでも読み込める)---
//   手数----指手---------
//      1 ●(1,1)1段
//   変化：5手
//      5 ○(2,3)1段
export function toText(kifu) {
  const out = [];
  out.push('# 立体四目並べ 棋譜 (yonmoku-kifu text 1)');
  out.push('# 座標は (x,y) が 1〜4、段は自動(重力)');
  if (kifu.meta.event) out.push(`棋戦：${kifu.meta.event}`);
  if (kifu.meta.date) out.push(`日時：${kifu.meta.date}`);
  out.push(`先手：${kifu.meta.first || ''}`);
  out.push(`後手：${kifu.meta.second || ''}`);
  if (kifu.root.comment) kifu.root.comment.split('\n').forEach((l) => out.push('*' + l));
  out.push('手数----指手---------');
  const emitLine = (start) => {
    // start から children[0] をたどって出力し、途中の分岐を後ろに積む
    const branches = [];
    let n = start;
    for (;;) {
      out.push(`${String(n.ply).padStart(4)} ${colorMark(n.ply - 1)}${moveText(n.move[0], n.move[1], sqZ(n.sq))}`);
      if (n.comment) n.comment.split('\n').forEach((l) => out.push('*' + l));
      if (n.parent && n === n.parent.children[0]) {
        for (let i = n.parent.children.length - 1; i >= 1; i--) branches.push(n.parent.children[i]);
      }
      if (!n.children.length) break;
      n = n.children[0];
    }
    const end = n;
    if (end.ply > 0) {
      const p = Position.fromMoves(end.moves());
      if (p.winner === 1 || p.winner === 2) out.push(`まで${end.ply}手で${p.winner === 1 ? '先手(白)' : '後手(黒)'}の勝ち`);
      else if (p.winner === 3) out.push(`まで${end.ply}手で引き分け`);
    }
    // 深い分岐から順に(KIF と同じく、後ろの分岐ほど浅い)
    while (branches.length) {
      const b = branches.pop();
      out.push('');
      out.push(`変化：${b.ply}手`);
      emitLine(b);
    }
  };
  if (kifu.root.children.length) {
    const first = kifu.root.children[0];
    // ルート直下の変化も扱えるように、ダミーとして first から出力
    emitLine(first);
  }
  return out.join('\n') + '\n';
}

// テキスト形式の読み込み(toText の出力)
function parseKifText(text) {
  const k = new Kifu();
  const lines = text.split(/\r?\n/);
  let cur = k.root;            // 直前に追加したノード
  let lastAdded = k.root;
  const moveRe = /^\s*(\d+)\s*[●○▲△☗☖]?\s*\(\s*([1-4])\s*,\s*([1-4])\s*\)/;
  for (const raw of lines) {
    const line = raw.replace(/\s+$/, '');
    if (!line || line.startsWith('#')) continue;
    let m;
    if ((m = line.match(/^先手[：:](.*)$/))) { k.meta.first = m[1].trim(); continue; }
    if ((m = line.match(/^後手[：:](.*)$/))) { k.meta.second = m[1].trim(); continue; }
    if ((m = line.match(/^棋戦[：:](.*)$/))) { k.meta.event = m[1].trim(); continue; }
    if ((m = line.match(/^日時[：:](.*)$/))) { k.meta.date = m[1].trim(); continue; }
    if ((m = line.match(/^変化[：:]\s*(\d+)\s*手/))) {
      const ply = Number(m[1]);
      // 本譜側(直前の行)から ply-1 手目の局面を探す: lastAdded の祖先をたどる
      let n = lastAdded;
      while (n && n.ply > ply - 1) n = n.parent;
      if (!n || n.ply !== ply - 1) throw new Error(`変化：${ply}手 の分岐元が見つかりません`);
      cur = n;
      continue;
    }
    if (line.startsWith('*')) {
      const c = line.slice(1);
      lastAdded.comment = lastAdded.comment ? lastAdded.comment + '\n' + c : c;
      continue;
    }
    if ((m = line.match(moveRe))) {
      const ply = Number(m[1]);
      if (ply !== cur.ply + 1) throw new Error(`${ply} 手目の前の手が抜けています`);
      const x = Number(m[2]) - 1, y = Number(m[3]) - 1;
      const c = k.addMove(cur, x, y);
      if (!c) throw new Error(`${ply} 手目 (${x + 1},${y + 1}) は指せません`);
      cur = c;
      lastAdded = c;
      continue;
    }
  }
  for (const n of k.walk()) n.sel = 0;
  return k;
}

// 着手列だけのテキスト(いろいろな書き方を受け付ける)
//   {0, 1}, {2, 3}, ...   … CLI の hands 出力 / unique_openings_*.txt(0 始まり)
//   (1,2) (3,4) ...        … 1 始まり
//   12 34 21 ...           … 1 始まりの 2 桁
// 1 行に {{...}} が並ぶ定跡ファイルは、行ごとに 1 本の変化として読み込む。
export function parseMoveList(s) {
  const t = s.trim();
  let moves = [];
  if (/\{\s*\d+\s*,\s*\d+\s*\}/.test(t)) {
    for (const m of t.matchAll(/\{\s*(\d+)\s*,\s*(\d+)\s*\}/g)) moves.push([Number(m[1]), Number(m[2])]);
  } else if (/\(\s*\d+\s*,\s*\d+\s*\)/.test(t)) {
    for (const m of t.matchAll(/\(\s*(\d+)\s*,\s*(\d+)\s*\)/g)) moves.push([Number(m[1]) - 1, Number(m[2]) - 1]);
  } else {
    for (const m of t.matchAll(/(?<!\d)([1-4])\s*[,\-]?\s*([1-4])(?!\d)/g)) moves.push([Number(m[1]) - 1, Number(m[2]) - 1]);
  }
  if (moves.some(([x, y]) => x < 0 || x > 3 || y < 0 || y > 3)) throw new Error('座標が範囲外です');
  return moves;
}

// どの形式でも読み込む。戻り値 { kifu, format, games }
export function parseAny(text) {
  const t = text.replace(/^﻿/, '');
  const head = t.trimStart();
  if (head.startsWith('{') && head.includes('"yonmoku-kifu"')) return { kifu: fromJSON(head), format: 'json', games: 1 };
  if (/手数-+指手/.test(t)) return { kifu: parseKifText(t), format: 'text', games: 1 };

  // 定跡ファイル: {{ で始まる行が複数
  const gameLines = t.split(/\r?\n/).filter((l) => /^\s*\{\s*\{/.test(l));
  const sources = gameLines.length > 1 ? gameLines : [t];
  const k = new Kifu();
  let games = 0;
  for (const src of sources) {
    const moves = parseMoveList(src);
    if (!moves.length) continue;
    let n = k.root;
    const pos = new Position();
    for (let i = 0; i < moves.length; i++) {
      const [x, y] = moves[i];
      if (pos.over) break;
      const c = k.addMove(n, x, y, pos);
      if (!c) throw new Error(`${games + 1} 局目の ${i + 1} 手目 (${x + 1},${y + 1}) は指せません`);
      pos.play(x, y);
      n = c;
    }
    games++;
  }
  if (!games) throw new Error('棋譜として読める手がありませんでした');
  for (const n of k.walk()) n.sel = 0;
  return { kifu: k, format: gameLines.length > 1 ? 'openings' : 'moves', games };
}

// CLI と同じ 0 始まりの着手列({x, y}, ...)
export function toMoveList(nodes) {
  return nodes.filter((n) => n.move).map((n) => `{${n.move[0]}, ${n.move[1]}}`).join(', ');
}
