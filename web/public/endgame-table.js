// 最終盤の判定表(57 手目以降の勝敗)を取得して、エンジンに読ませる。worker.js と research/engine-worker.js が使う。
//   表の中身は weights/endgame/ の 2 ファイルを gzip にしたもの(web/tools/build.ps1 が作る)。名前の末尾は元のファイルの sha256 の先頭。
//   エンジン側(code/endgame_table.hpp)が sha256 を確かめるので、壊れた表が使われることはない。
//   失敗したら例外を投げる。そのときエンジンは表なしのまま使い続けられる。
const FILES = [
  ['atlas_e7.bin', './endgame/e7-9d80596f.bin.gz'],
  ['atlas_canonical_compact_e8.bin', './endgame/e8-29078062.bin.gz'],
];

async function get(path) {
  const r = await fetch(new URL(path, import.meta.url));
  if (!r.ok) throw new Error(`${path}: HTTP ${r.status}`);
  const b = await r.blob();
  const head = new Uint8Array(await b.slice(0, 2).arrayBuffer());
  if (head[0] !== 0x1f || head[1] !== 0x8b) return new Uint8Array(await b.arrayBuffer());   // 配信側で展開済み
  return new Uint8Array(await new Response(b.stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer());
}

export async function loadEndgameTable(M) {
  const bin = await Promise.all(FILES.map(([, path]) => get(path)));
  // ここから先は同期処理(約 0.3 秒)。探索の合間にだけ走る
  const paths = FILES.map(([name]) => '/endgame/' + name);
  if (!M.FS.analyzePath('/endgame').exists) M.FS.mkdir('/endgame');
  try {
    paths.forEach((p, i) => M.FS.writeFile(p, bin[i], { canOwn: true }));
    if (M._yon_table_load() !== 1) throw new Error('判定表を読めませんでした');
  } finally {
    for (const p of paths) if (M.FS.analyzePath(p).exists) M.FS.unlink(p);   // エンジンが写し終えたので捨てる
  }
}
