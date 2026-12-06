// 研究盤のスクリーンショットを撮る(マニュアル用)
//   node shots.mjs <出力ディレクトリ>
import puppeteer from 'puppeteer';
import fs from 'node:fs';

const OUT = process.argv[2];
fs.mkdirSync(OUT, { recursive: true });
const URL_ = 'http://127.0.0.1:8777/research/';

const browser = await puppeteer.launch({
  headless: 'shell',
  protocolTimeout: 600000,
  args: ['--no-sandbox', '--use-angle=swiftshader', '--enable-unsafe-swiftshader', '--lang=ja-JP'],
});
const page = await browser.newPage();
await page.setViewport({ width: 1440, height: 900, deviceScaleFactor: 2 });
const errors = [];
page.on('pageerror', (e) => errors.push('pageerror: ' + e.message));
page.on('console', (m) => { if (m.type() === 'error') errors.push('console: ' + m.text()); });
page.on('dialog', (d) => d.accept());
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const Q = (s) => page.$(s);
const shot = async (name, sel = null, pad = 0) => {
  await sleep(250);
  await page.evaluate(() => document.getElementById('toast').classList.add('hidden'));   // 通知を写さない
  if (!sel) { await page.screenshot({ path: `${OUT}/${name}.png` }); return; }
  const e = await Q(sel);
  const b = await e.boundingBox();
  await page.screenshot({ path: `${OUT}/${name}.png`, clip: { x: Math.max(0, b.x - pad), y: Math.max(0, b.y - pad), width: b.width + pad * 2, height: b.height + pad * 2 } });
};
const cmd = async (c) => page.evaluate((c) => document.querySelector(`[data-cmd="${c}"]`).click(), c);
const cell = (x, y, z = 0) => `#layers .layer:nth-child(${z + 1}) .cell[data-x="${x}"][data-y="${y}"]`;
const posInfo = () => page.$eval('#pos-info', (e) => e.textContent);

await page.goto(URL_);
await page.evaluate(() => localStorage.clear());
await page.goto(URL_);
await page.waitForSelector('#boot.hidden', { timeout: 60000 });
console.log('booted');

// --- 1. AI 同士の対局で 1 局作る ---
await page.click('.quick button[data-cmd="game"]');
await page.click('input[name=p0-type][value=ai]');
await page.click('input[name=p1-type][value=ai]');
await page.select('#g0-strength', 'n:6');
await page.select('#g1-strength', 'n:6');
await page.select('#g1-model', 'wasm:4');
await shot('dlg_game', '#dlg-game', 4);
await page.click('#dlg-game button[value="ok"]');
await sleep(1500);
await shot('game_running');
await page.waitForSelector('#game-bar.hidden', { timeout: 600000 });
console.log('game over at', await posInfo());

// --- 2. 棋譜解析(本譜 10 手読み)---
await page.click('.quick button[data-cmd="kifu-analysis"]');
await page.select('#a-ply', '10');
await page.select('#a-limit', '30000');
await shot('dlg_analysis', '#dlg-analysis', 4);
await page.click('#dlg-analysis button[value="ok"]');
await sleep(1200);
await shot('analysis_progress', '#progress', 6);
await page.waitForSelector('#progress.hidden', { timeout: 900000 });
console.log('analysis done');
await shot('report', '#side-tabs');
// レポート下部の「悪手・疑問手と最善手の読み筋」の表(タブの外にはみ出すので要素ごと撮る)
const pvTable = await page.$('#report table.report-pv');
if (pvTable) await pvTable.screenshot({ path: `${OUT}/report_pv.png` });

// --- 3. 途中の局面で変化と コメント ---
await page.keyboard.press('Home');
for (let i = 0; i < 14; i++) await page.keyboard.press('ArrowRight');
await page.click('#comment');
await page.keyboard.type('ここが分岐点。AI は別の手を推している。');
// 検討の 2 位の手を変化として指す
await page.select('#cons-start', '8');
await page.select('#cons-max', '12');
await cmd('consider');
// 12 手読みの結果と、その深さの読み筋(別スレッドで少し遅れて届く)がそろうまで待つ
await page.waitForFunction(() => document.querySelector('#cons-summary').textContent.includes('12 手読み')
  && document.querySelectorAll('#cons-table .pv-row .pv-line').length > 0
  && document.querySelectorAll('#cons-table .pv-row .pv-line').length === document.querySelectorAll('#cons-table tbody tr:not(.pv-row)').length
  && !document.querySelector('#cons-table .pv-stale'), { timeout: 300000, polling: 500 });
await sleep(400);
await shot('consider', '#consider-pane');
await shot('board2d', '#board-pane');
await shot('overview');
// 1 位の候補手の行にマウスを乗せて、読み筋を盤に並べる
const candRows = await page.$$('#cons-table tbody tr:not(.pv-row)');
await candRows[0].hover();
await sleep(300);
await shot('pv_preview2d', '#board-wrap', 6);
await shot('consider_pv', '#consider-pane');
await page.mouse.move(5, 5);
// 2 位の候補手を「指す」(候補が 1 つしかなければ 1 位)
// ★表は読み筋が届くたびに描き直されるので、要素を掴んでからクリックせずにページ内で押す
await page.evaluate(() => {
  const rows = [...document.querySelectorAll('#cons-table tbody tr:not(.pv-row)')];
  rows[Math.min(1, rows.length - 1)].querySelector('button').click();
});
await sleep(300);
// 変化をさらに 3 手(検討の最善手)
for (let k = 0; k < 3; k++) {
  await page.waitForFunction(() => document.querySelector('#cons-summary').textContent.includes('12 手読み'), { timeout: 300000 });
  await page.evaluate(() => document.querySelector('#cons-table tbody tr:not(.pv-row) button').click());
  await sleep(300);
}
await cmd('consider');
await sleep(300);
await page.click('#comment');
await page.keyboard.type('変化の検討');
await shot('kifu_pane', '#kifu-pane');
await page.click('.tab[data-tab="tree"]');
await shot('tree', '#side-tabs');
// 本譜に戻ってグラフ
await page.keyboard.press('ArrowUp');
await page.click('.tab[data-tab="graph"]');
await sleep(200);
await shot('graph', '#side-tabs');
await shot('overview_branch');

// --- 4. 3D 表示 ---
await cmd('view-3d');
await sleep(2500);
await shot('board3d', '#board-pane');
await shot('overview3d');
await page.keyboard.press('x');
await sleep(800);
await shot('board3d_xray', '#board3d');
await page.keyboard.press('x');
await sleep(500);
// 3D でも読み筋のプレビュー(記録済みの候補手の読み筋)
const pvRow3d = await page.$('#cons-table tbody tr:not(.pv-row)');
if (pvRow3d && await page.$('#cons-table .pv-row .pv-line')) {
  await pvRow3d.hover();
  await sleep(800);
  await shot('pv_preview3d', '#board3d');
  await page.mouse.move(5, 5);
}
await cmd('view-2d');

// --- 5. メニュー・貼り付け ---
await page.click('.menu-btn');
await sleep(200);
await shot('menu_file', '.menu.open .menu-pop', 4);
await page.click('#kifu-title');
await page.keyboard.down('Control'); await page.keyboard.down('Shift'); await page.keyboard.press('KeyV');
await page.keyboard.up('Shift'); await page.keyboard.up('Control');
await page.waitForSelector('#dlg-paste[open]');
await page.type('#paste-text', '{{0, 0}, {1, 1}, {2, 2}, {3, 3}}\n{{0, 0}, {1, 1}, {1, 2}}\n{{1, 0}, {2, 1}}');
await shot('dlg_paste', '#dlg-paste', 4);
await page.click('#dlg-paste button[value="cancel"]');

// --- 6. 盤のクローズアップ(決勝点の例)---
// 決勝点が最も多い本譜の局面を選ぶ
await page.keyboard.press('Home');
let best = { n: -1, ply: 0 };
for (let i = 0; i < 64; i++) {
  const n = await page.$$eval('#layers .reach', (t) => t.length);
  const ply = parseInt(await posInfo()) || 0;
  const over = (await page.$eval('#status-line', (e) => e.textContent)).includes('勝ち');
  if (!over && n > best.n) best = { n, ply };
  const before = await posInfo();
  await page.keyboard.press('ArrowRight');
  if ((await posInfo()) === before) break;
}
await page.keyboard.press('Home');
for (let i = 0; i < best.ply; i++) await page.keyboard.press('ArrowRight');
console.log('reach shot at', best);
await shot('board_reach', '#board-wrap', 6);
await shot('statusline', '#board-pane');

fs.writeFileSync(`${OUT}/errors.txt`, errors.join('\n'));
console.log('errors:', errors.length, errors.slice(0, 5));
await browser.close();
