// 最終盤の判定表の読み込みと、表あり・なしで勝敗が変わらないことの確認(ブラウザ不要)。
//   node web/tests/test_table.mjs
import fs from 'node:fs';
import { fileURLToPath } from 'node:url';
import YonmokuModule from '../public/yonmoku.js';
import { loadEndgameTable } from '../public/endgame-table.js';

let fail = 0;
const check = (ok, msg) => { console.log(`  [${ok ? 'OK' : 'NG'}] ${msg}`); if (!ok) fail++; };

// Node の fetch は file: を読めないので、配信サーバの代わりをする
let mode = 'ok';
globalThis.fetch = async (url) => {
  if (mode === 'missing') return new Response('', { status: 404 });
  const b = fs.readFileSync(fileURLToPath(url));
  if (mode === 'broken') return new Response(new Uint8Array(1000));
  return new Response(b);
};

const open = async () => {
  const M = await YonmokuModule(), N = 'number', c = (n, r, a) => M.cwrap(n, r, a);
  const a = {
    M, newGame: c('yon_new_game', null, [N, N]), seed: c('yon_set_seed', null, [N]), model: c('yon_set_model', N, [N]),
    play: c('yon_play', N, [N, N]), analyze: c('yon_analyze', N, []), score: c('yon_last_score', N, []),
    mate: c('yon_last_is_mate', N, []), ms: c('yon_last_ms', N, []), status: c('yon_status', N, []),
    ply: c('yon_analyze_ply', N, [N, N, N, N]), anaScore: c('yon_ana_score', N, [N]),
  };
  a.newGame(1, 3);
  return a;
};
const wdl = (a) => (a.mate() || Math.abs(a.score()) >= 9e8 ? Math.sign(a.score()) : a.score() === 0 ? 0 : NaN);

console.log('=== load ===');
const off = await open(), on = await open();
for (const m of ['missing', 'broken']) {
  mode = m;
  let threw = false;
  try { await loadEndgameTable(on.M); } catch { threw = true; }
  check(threw && on.analyze() >= 0, `${m}: 例外になり、エンジンは動き続ける`);
}
mode = 'ok';
const t0 = performance.now();
await loadEndgameTable(on.M);
console.log(`  読み込み ${(performance.now() - t0).toFixed(0)} ms(通信を除く)`);
check(on.M._yon_table_load() === 1, 'table loaded');
check(!on.M.FS.analyzePath('/endgame/atlas_e7.bin').exists, '元のファイルは MEMFS から消えている');

console.log('=== 表あり・なしの勝敗(core / plane Mercury・Mercury2 / fast Venus / plane_US_stick Mercury3、44 手目以降)===');
const GAMES = ['0c22e36aa9a1299b813f79c5d5dfaff55118dd8332cc664777eee'];
const list = fs.existsSync(process.argv[2] || '') ? fs.readFileSync(process.argv[2], 'utf8').trim().split('\n').map((l) => l.split(' ')[0]) : GAMES;
for (const model of [4, 5, 6, 7, 8]) {
  let n = 0, bad = 0, tOn = 0, tOff = 0, anaBad = 0;
  for (const g of list) {
    for (const a of [off, on]) { a.model(model); a.newGame(1, 3); a.seed(1); }
    for (let i = 0; i < g.length && off.status() === 0; i++) {
      if (i >= 43) {
        off.analyze(); on.analyze(); tOff += off.ms(); tOn += on.ms(); n++;
        if (!Object.is(wdl(off), wdl(on))) bad++;
        if (i >= 50 && !on.mate()) {   // 研究モード(全読みになる深さ)も同じ勝敗になること
          const p = (64 - i) & ~1;
          if (on.ply(p, 1, 1, 0) !== 1 || Math.sign(on.anaScore(0)) !== wdl(off)) anaBad++;
        }
      }
      const q = parseInt(g[i], 16);
      off.play(q % 4, q >> 2); on.play(q % 4, q >> 2);
    }
  }
  check(n > 0 && bad === 0 && anaBad === 0, `model ${model}: ${n} 局面で勝敗の違い ${bad}、研究モードの違い ${anaBad}(${tOff.toFixed(0)} → ${tOn.toFixed(0)} ms)`);
}
console.log(`\n==== ${fail === 0 ? 'ALL PASS' : 'FAILED'} (${fail} failures) ====`);
process.exit(fail === 0 ? 0 : 1);
