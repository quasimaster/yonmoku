// 立体四目 モデル開発 UI(外部ライブラリなし)。
"use strict";

// ---------------------------------------------------------------- 共通
const $ = (s, r = document) => r.querySelector(s);
const esc = s => String(s ?? "").replace(/[&<>"']/g, c => ({"&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;"}[c]));
const UNK = '<span class="unknown">不明</span>';
const fmtInt = n => (n == null ? "—" : Number(n).toLocaleString("ja-JP"));
const fmtBytes = b => b == null ? "—" : b >= 1024 ** 3 ? (b / 1024 ** 3).toFixed(1) + " GB" : b >= 1024 ** 2 ? (b / 1024 ** 2).toFixed(1) + " MB" : (b / 1024).toFixed(0) + " KB";
function fmtDur(s) {
  if (s == null || !isFinite(s)) return "—";
  s = Math.max(0, Math.round(s));
  const h = Math.floor(s / 3600), m = Math.floor(s / 60) % 60, x = s % 60;
  return `${h}:${String(m).padStart(2, "0")}:${String(x).padStart(2, "0")}`;
}
// 残り時間の目安。自己対戦は幅(eta_lo〜eta_hi)付き。細かい桁は意味がないので丸める
function fmtRough(s) {
  const m = Math.round(s / 60);
  return m < 1 ? "1 分未満" : m < 60 ? `${m} 分` : m < 600 ? `${Math.floor(m / 60)} 時間 ${m % 60} 分` : `${Math.round(m / 60)} 時間`;
}
function fmtEta(p) {
  if (p.eta == null) return "計算中";
  const range = p.eta_lo != null && p.eta_hi != null ? `(${fmtRough(p.eta_lo)}〜${fmtRough(p.eta_hi)})` : "";
  return `約 ${fmtRough(p.eta)}${range}${p.eta_rough ? "・まだ不正確" : ""}`;
}
const fmtTime = iso => iso ? iso.replace("T", " ").replace(/\+\d\d:\d\d$/, "") : "—";
const pct = f => (f == null ? "—" : (100 * f).toFixed(1) + " %");

// サーバーが古いプログラムのまま動いていると、画面の指定が黙って無視されることがある。そのときは新しい処理を始めない
// (code_stale を返さないサーバーは、この確認ができる前の古いもの)
const STALE_MSG = "サーバーが古いプログラムのまま動いています。このまま始めると、選んだ教師データなどの指定が無視されることがあるため、新しい処理は始められません。サーバーを止めて python devui/server.py で起動し直し、この画面を再読み込みしてください(実行中の処理は止まりません)";
const isStale = env => env.code_stale !== false;
async function api(method, path, body) {
  if (method === "POST" && ["train", "selfplay", "rate", "speed", "fast", "release", "release/rename", "release/cancel"].includes(path) && isStale(await api("GET", "env"))) { $("#stale").hidden = false; throw new Error(STALE_MSG); }
  const opt = {method, headers: {}};
  if (body !== undefined) { opt.headers["Content-Type"] = "application/json"; opt.body = JSON.stringify(body); }
  let r;
  try { r = await fetch("/api/" + path, opt); }
  catch { throw new Error("サーバーに接続できません(devui/server.py が動いているか確認してください)"); }
  let j;
  try { j = await r.json(); } catch { throw new Error(`サーバーの応答を読めません(${r.status})`); }
  if (!r.ok) throw new Error(j.error || r.statusText);
  return j;
}
// 通知。エラーは閉じるまで残し、成功は数秒で消す
function toast(msg, kind = "error") {
  const t = $("#toast");
  t.className = kind; t.setAttribute("role", kind === "error" ? "alert" : "status");
  t.innerHTML = `<span>${esc(msg)}</span><button type="button" aria-label="閉じる">×</button>`;
  t.hidden = false;
  t.querySelector("button").onclick = () => (t.hidden = true);
  clearTimeout(toast._t);
  if (kind !== "error") toast._t = setTimeout(() => (t.hidden = true), 4000);
}
const ok = msg => toast(msg, "ok");
// ボタンを押した直後に無効化し、終わったら戻す(二度押し防止)
async function busy(btn, fn) {
  if (!btn || btn.disabled) return;
  btn.disabled = true;
  try { return await fn(); } finally { btn.disabled = false; }
}
// 表の行をクリックと Enter / Space で選べるようにする
function selectableRows(table, onSelect) {
  table.classList.add("clickable");
  table.querySelectorAll("tbody tr[data-key]").forEach(tr => {
    tr.tabIndex = 0;
    tr.setAttribute("aria-selected", tr.classList.contains("sel") ? "true" : "false");
    tr.onclick = ev => { if (!ev.target.closest("button, a, input, select")) onSelect(tr.dataset.key, tr); };
    tr.onkeydown = ev => { if ((ev.key === "Enter" || ev.key === " ") && ev.target === tr) { ev.preventDefault(); onSelect(tr.dataset.key, tr); } };
  });
}
function markSelected(table, key) {
  table.querySelectorAll("tbody tr[data-key]").forEach(tr => {
    const on = tr.dataset.key === key;
    tr.classList.toggle("sel", on); tr.setAttribute("aria-selected", on ? "true" : "false");
  });
}
// ---- 列の幅の変更。data-cols="名前" を付けた表は、見出しの右端をドラッグすると列の幅が変わる
// 幅は表の名前と列の見出しごとに、この PC のブラウザに残す。残すのは変えた列だけで、ほかの列は中身に合わせた幅のまま
const COL_MIN = 36;
let colDrag = false;   // ドラッグ中は、定期更新で表を描き直さない(every)
const colNames = t => [...t.tHead.rows[0].cells].map(th => th.textContent.trim());
function setCols(t, w) {
  let g = t.querySelector("colgroup");
  if (!g) { g = document.createElement("colgroup"); t.prepend(g); }
  g.innerHTML = w.map(x => `<col style="width:${x}px">`).join("");
  t.classList.add("fixed"); t.style.width = w.reduce((a, b) => a + b, 0) + "px";
}
const measureCols = t => [...t.tHead.rows[0].cells].map(th => th.getBoundingClientRect().width);
// 描き直した表に、つまみと、残してある幅を付ける。隠れている表は幅を測れないので、表示したときにもう一度呼ぶ
function fitCols(t) {
  if (!t.tHead) return;
  t.classList.add("rsz");
  const heads = [...t.tHead.rows[0].cells];
  heads.forEach((th, i) => {
    if (th.querySelector(".grip")) return;
    const grip = document.createElement("span");
    grip.className = "grip"; grip.title = "ドラッグで列の幅を変更。ダブルクリックで元の幅に戻す";
    grip.onpointerdown = ev => dragCol(ev, t, i);
    grip.ondblclick = () => { const s = store.get("cols." + t.dataset.cols, {}); delete s[colNames(t)[i]]; store.set("cols." + t.dataset.cols, s); fitCols(t); };
    th.append(grip);
  });
  t.classList.remove("fixed"); t.style.width = ""; t.querySelector("colgroup")?.remove();
  const saved = store.get("cols." + t.dataset.cols, {}), names = colNames(t);
  if (!names.some(n => saved[n]) || !t.offsetWidth) return;
  const now = measureCols(t);
  setCols(t, names.map((n, i) => saved[n] || now[i]));
}
function dragCol(ev, t, i) {
  if (ev.button) return;
  ev.preventDefault();   // 文字の選択を始めない
  const key = t.dataset.cols, name = colNames(t)[i], w = measureCols(t), w0 = w[i], x0 = ev.clientX;
  let moved = false;
  colDrag = true; document.body.classList.add("coldrag");
  const move = e => {
    if (!moved && Math.abs(e.clientX - x0) < 3) return;
    moved = true; w[i] = Math.max(COL_MIN, Math.round(w0 + e.clientX - x0)); setCols(t, w);
  };
  const end = () => {
    window.removeEventListener("pointermove", move); window.removeEventListener("pointerup", end); window.removeEventListener("pointercancel", end);
    colDrag = false; document.body.classList.remove("coldrag");
    if (!moved) return;
    store.set("cols." + key, {...store.get("cols." + key, {}), [name]: w[i]});
    if (!t.isConnected) document.querySelectorAll(`table[data-cols="${key}"]`).forEach(fitCols);   // ドラッグ中に描き直されていたら、新しい表に付ける
  };
  window.addEventListener("pointermove", move); window.addEventListener("pointerup", end); window.addEventListener("pointercancel", end);
}
// 表が描き直されたら(= 見出しにつまみがなければ)、画面に出る前に付け直す
new MutationObserver(() => document.querySelectorAll("#main table[data-cols]").forEach(t => { if (t.tHead && !t.tHead.querySelector(".grip")) fitCols(t); }))
  .observe($("#main"), {childList: true, subtree: true});
// 幅が足りずに切れているマス目は、マウスを合わせると全文を出す
$("#main").addEventListener("mouseover", ev => {
  const td = ev.target.closest?.("table.rsz td");
  if (td && !td.title && td.scrollWidth > td.clientWidth) td.title = td.innerText.trim();
});
// 選んだ詳細が画面の外なら見える位置までスクロールする
function reveal(el) {
  if (!el) return;
  const r = el.getBoundingClientRect();
  if (r.top > window.innerHeight - 80 || r.bottom < 60) el.scrollIntoView({behavior: "smooth", block: "start"});
}
const NAME_RE = /^[A-Za-z0-9_]{1,60}$/;
// 教師データのフォルダ {teacher_dir, exists, saved}。この設定ができる前の古いサーバーでは null
const getFolder = () => api("GET", "settings").catch(() => null);
// フォルダ名とファイル名をつなぐ(区切りはフォルダ側の書き方に合わせる)
const inFolder = (dir, file) => { const sep = dir.includes("\\") ? "\\" : "/"; return dir + (dir.endsWith(sep) ? "" : sep) + file; };
const store = {
  get(k, d) { try { return JSON.parse(localStorage.getItem("devui." + k)) ?? d; } catch { return d; } },
  set(k, v) { localStorage.setItem("devui." + k, JSON.stringify(v)); },
};
// ---- 記録の値を読める言葉にする
const readDepth = d => d >= 33 ? "全読み" : `${d + 1} 手読み`;
// "1:7,27:15,29:33" → "8 手読み、27 手目から 16 手読み、29 手目から 全読み"(手入力などで書式が違えばそのまま)
function fmtDepth(v) {
  if (!/^\d+:\d+(,\d+:\d+)*$/.test(v || "")) return String(v ?? "");
  return v.split(",").map(x => x.split(":").map(Number)).map(([a, d], i) => (i ? `${a} 手目から ` : "") + readDepth(d)).join("、");
}
const fmtOpenings = (file, count) => { const m = /unique_openings_(\d+)\.txt$/.exec(file || ""); return `${m ? `最初の ${m[1]} 手` : String(file || "").split("/").pop()}(${fmtInt(count)} 通り)`; };
const fmtGit = g => g ? String(g).replace("+dirty", "(+ 未コミットの変更)") : "—";
// レーティングの条件名 L8_S35_open4-2925(Rating/rate.py の cond_name)
function fmtCond(c) {
  const m = /^L(\d+)_S(\d+)_open(\d+)-(\d+)$/.exec(c || "");
  return m ? `${m[1]} 手読み・${m[2]} 手目から全読み・定跡 ${m[3]} 手の ${fmtInt(+m[4])} 通り` : String(c ?? "");
}
// 強さの計測の、比べる相手(前は 1 つだけだったので、古い記録では文字列)
const fmtPrev = v => [].concat(v).join("・");
// 強さの計測で対局させた組。1 つのモデルと相手、または組を 1 つずつ選んだもの(対戦結果の表から)
const rateWhat = s => !s.pairs ? `${s.new} 対 ${fmtPrev(s.prev)}` : s.pairs[0].join(" 対 ") + (s.pairs.length > 1 ? ` ほか ${s.pairs.length - 1} 組` : "");
const STD_COND = "L8_S35_open4-2925";   // 標準の対局条件(devui_lib/scan.py の STANDARD_COND)
// 条件名 → {level, solve, moves(定跡の手数), openings(定跡の数)}。読めなければ標準の条件
function parseCond(c) {
  const re = /^L(\d+)_S(\d+)_open(\d+)-(\d+)$/, m = re.exec(c || "") || re.exec(STD_COND);
  return {level: +m[1], solve: +m[2], moves: +m[3], openings: +m[4]};
}
// ---- 勝敗 [勝, 負, 引き分け] の計算と表示
const addWL = (a, b) => a.map((x, i) => x + b[i]);
const fmtWL = a => a.map(fmtInt).join("-");
const winScore = a => { const n = a[0] + a[1] + a[2]; return n ? 100 * (a[0] + 0.5 * a[2]) / n : null; };   // 勝率 %(引き分け = 0.5 勝)
const fmtScore = a => { const s = winScore(a); return s == null ? "—" : s.toFixed(2) + " %"; };
// core / alpha は「先手用・後手用 × 手数の 4 区間」の 8 区分を別々に学習する
const BUCKET_TURN = {fir: ["4〜17", "18〜31", "32〜45", "46〜59"], sec: ["5〜18", "19〜32", "33〜46", "47〜60"]};
const SIDE_JA = {fir: "先手用", sec: "後手用"};
const bucketName = (side, b) => `${SIDE_JA[side]} ${BUCKET_TURN[side][b]} 手目`;
// 学習時の損失。plane = {fir: {train, cv_val, ...}, sec: ...} / core・alpha = {"fir.bucket0": 値, ...}
function lossSummary(L) {
  if (L.fir || L.sec) return ["fir", "sec"].filter(k => L[k]).map(k => `${SIDE_JA[k]} ${(L[k].cv_search ?? L[k].cv_val ?? L[k].train)?.toFixed(5) ?? "—"}`).join(" / ");   // 結果を混ぜた学習でも比べられるように、探索値との損失を出す
  return ["fir", "sec"].map(k => {
    const v = [0, 1, 2, 3].map(b => L[`${k}.bucket${b}`]);
    return `${SIDE_JA[k]} 計 ${v.some(x => x == null) ? "—" : fmtInt(Math.round(v.reduce((a, b) => a + b, 0)))}`;
  }).join(" / ");
}
function lossTable(L) {
  if (typeof L === "string") return esc(L);
  const cmp = ["fir", "sec"].some(k => L[k]?.cv_search != null);   // 混ぜ方の違うモデルどうしで比べるための値(この機能より前のモデルには無い)
  if (L.fir || L.sec) return `<table class="mini"><thead><tr><th></th><th class="num">確認用の損失</th><th class="num">(学習前)</th><th class="num">学習用の損失</th><th class="num">反復回数</th>${cmp ? '<th class="num">探索値との損失</th><th class="num">対局の結果との損失</th>' : ""}</tr></thead><tbody>${["fir", "sec"].filter(k => L[k]).map(k =>
    `<tr><td>${SIDE_JA[k]}</td><td class="num">${L[k].cv_val?.toFixed(5) ?? "—"}</td><td class="num">${L[k].cv_init?.toFixed(5) ?? "—"}</td><td class="num">${L[k].train?.toFixed(5) ?? "—"}</td><td class="num">${fmtInt(L[k].iters)}</td>${cmp ? `<td class="num">${L[k].cv_search?.toFixed(5) ?? "—"}</td><td class="num">${L[k].cv_result?.toFixed(5) ?? "—"}</td>` : ""}</tr>`).join("")}</tbody></table>
    <span class="muted small">1 局面あたりの値。小さいほど教師データに近い。確認用 = 学習に使わなかった試合で測った値の平均${cmp ? "。右の 2 つも確認用の試合で測った値で、対局の結果を混ぜたかどうかに関係なく、同じ教師データ・同じ組分けのモデルどうしで比べられる" : ""}</span>`;
  return `<table class="mini"><thead><tr><th>先手用</th><th class="num">損失</th><th>後手用</th><th class="num">損失</th></tr></thead><tbody>${[0, 1, 2, 3].map(b =>
    `<tr>${["fir", "sec"].map(k => `<td>${BUCKET_TURN[k][b]} 手目</td><td class="num">${L[`${k}.bucket${b}`] == null ? "—" : fmtInt(Math.round(L[`${k}.bucket${b}`]))}</td>`).join("")}</tr>`).join("")}</tbody></table>
    <span class="muted small">全局面の合計。小さいほど教師データに近い。同じ教師データで学習したモデルの、同じ区分どうしでだけ比べられる</span>`;
}
// 開始すると作られるファイルの一覧(学習・教師データ作成の画面)
const fileList = rows => `<table class="mini files"><tbody>${rows.map(([p, d]) => `<tr><td><code>${esc(p)}</code></td><td class="muted">${esc(d)}</td></tr>`).join("")}</tbody></table>`;
// 学習に使った教師データ(2 つ以上のこともある)。names = 名前の配列。dataset は 1 つだけだったころの記録
const dsNames = o => (o?.datasets ?? (o?.dataset != null ? [o.dataset] : [])).map(x => typeof x === "string" ? x : x.name);
const dsLabel = o => dsNames(o).map(n => n || "(名前なし)").join(" + ");
const dsDetail = o => (o.datasets || []).length > 1 ? `${o.datasets.map(x => `${x.name || "(名前なし)"}(${fmtInt(x.games)} 試合)`).join(" + ")} = 合計 ${fmtInt(o.games)} 試合` : `${dsLabel(o)}(${fmtInt(o.games)} 試合)`;
function kindTag(kind) { return kind && kind !== "記録" ? ` <span class="kind">(${esc(kind)})</span>` : ""; }

// ---------------------------------------------------------------- 環境バー・ページ切替
let ENV = null;
async function refreshEnv() {
  try {
    ENV = await api("GET", "env");
    $("#stale").textContent = STALE_MSG; $("#stale").hidden = !isStale(ENV);
    $("#envbar").textContent = `実行中の処理 ${ENV.running_jobs} 件・使用中 ${ENV.running_threads}/${ENV.logical_cores} スレッド・搭載メモリ ${fmtBytes(ENV.mem_total)}`;
    drawCpuLimit(ENV.cpu_limit);
  } catch (e) { $("#envbar").textContent = "サーバーに接続できません"; }
}
// CPU の速度上限(Windows の電源設定)。選ぶとすぐに反映する。実行中の処理は止まらない
const CPU_LIMITS = [100, 80, 70, 60, 50, 40, 30];
const cpuLimitName = p => p === 100 ? "制限なし" : p + " %";
let cpuLimitBusy = false;
function drawCpuLimit(c) {
  const box = $("#cpulimit"), sel = $("select", box);
  box.hidden = !c?.supported;   // Windows 以外と、この機能より前のサーバーでは出さない
  if (box.hidden || cpuLimitBusy || document.activeElement === sel) return;   // 選んでいる途中の欄は書き換えない
  const now = c.percent == null ? "" : String(c.percent);   // 空 = コアの種類によって違う(Windows の設定で別々に変えたとき)
  const list = c.percent == null || CPU_LIMITS.includes(c.percent) ? CPU_LIMITS : [...CPU_LIMITS, c.percent].sort((a, b) => b - a);
  sel.innerHTML = (now ? "" : '<option value="" disabled>コアごとに違う</option>') + list.map(p => `<option value="${p}">${cpuLimitName(p)}</option>`).join("");
  sel.value = now;
  box.classList.toggle("on", c.percent !== 100);
}
$("#cpulimit select").onchange = async ev => {
  const sel = ev.target, percent = +sel.value;
  let c = ENV.cpu_limit;
  cpuLimitBusy = true; sel.disabled = true;
  try {
    c = await api("PUT", "cpu-limit", {percent});
    ok(percent === 100 ? "CPU の速度上限をなくしました" : `CPU の速度上限を ${percent} % にしました。「制限なし」に戻すまで続きます`);
  } catch (e) { toast(e.message); }
  cpuLimitBusy = false; sel.disabled = false; sel.blur();
  ENV.cpu_limit = c; drawCpuLimit(c);
};
const PAGES = {data: pageData, models: pageModels, train: pageTrain, selfplay: pageSelfplay, jobs: pageJobs};
let pageTimer = null, NAV = 0;
// ページを切り替えるたびに世代を進める。古いページの非同期処理は live() が false になったら何もしない
function navGuard() { const g = NAV; return () => g === NAV; }
function route() {
  const name = (location.hash || "#data").slice(1).split("/")[0];
  const page = PAGES[name] ? name : "data";
  if (!PAGES[name] && location.hash) history.replaceState(null, "", "#data");
  document.querySelectorAll("#tabs a").forEach(a => {
    const on = a.getAttribute("href") === "#" + page;
    a.classList.toggle("active", on);
    if (on) a.setAttribute("aria-current", "page"); else a.removeAttribute("aria-current");
  });
  clearInterval(pageTimer); pageTimer = null; NAV++;
  const live = navGuard();
  $("#main").innerHTML = '<p class="muted">読み込み中…</p>';
  Promise.resolve().then(PAGES[page]).catch(e => {
    if (!live()) return;
    $("#main").innerHTML = `<div class="card"><p class="err">画面を表示できませんでした: ${esc(e.message)}</p><button id="retry">再読み込み</button></div>`;
    $("#retry").onclick = route;
  });
}
// 定期更新。表示中のページのものだけを動かし、前回の更新が終わるまでは次を始めない
function every(ms, fn) {
  const live = navGuard();
  if (!live()) return;
  clearInterval(pageTimer);
  let running = false;
  const run = async () => {
    if (!live()) { clearInterval(t); return; }
    if (running || colDrag) return;
    running = true;
    try { await fn(); } finally { running = false; }
  };
  const t = setInterval(run, ms);
  pageTimer = t; run();
}
function setHeaderHeight() { document.documentElement.style.setProperty("--hdr-h", $("header").offsetHeight + "px"); }
new ResizeObserver(setHeaderHeight).observe($("header"));   // 折り返しで高さが変わったときも追う
window.addEventListener("hashchange", route);
setInterval(refreshEnv, 3000);

// ---------------------------------------------------------------- 小さなグラフ(SVG。軸 1 本、ホバーで値)
// series: [{name, color, points: [[x, y], ...], band: [[x, lo, hi]]?}]
function lineChart(el, series, opt = {}) {
  const W = opt.width || 640, H = opt.height || 240, L = 64, R = 16, T = 12, B = 34;
  const pts = series.flatMap(s => s.points.concat((s.band || []).flatMap(b => [[b[0], b[1]], [b[0], b[2]]])));
  if (!pts.length) { el.innerHTML = '<div class="muted">データがありません</div>'; return; }
  let x0 = Math.min(...pts.map(p => p[0])), x1 = Math.max(...pts.map(p => p[0]));
  const only = x0 === x1 ? x0 : null;   // 横軸の値が 1 つだけ
  let y0 = Math.min(...pts.map(p => p[1])), y1 = Math.max(...pts.map(p => p[1]));
  if (x0 === x1) { x0 -= 1; x1 += 1; }
  if (y0 === y1) { y0 -= Math.abs(y0) * 0.01 + 1; y1 += Math.abs(y1) * 0.01 + 1; }
  const pad = (y1 - y0) * 0.06; y0 -= pad; y1 += pad;
  const sx = x => L + (x - x0) / (x1 - x0) * (W - L - R), sy = y => T + (1 - (y - y0) / (y1 - y0)) * (H - T - B);
  const fx = opt.fmtX || (v => String(Math.round(v))), fy = opt.fmtY || (v => v.toPrecision(5));
  let g = "";
  for (let i = 0; i <= 4; i++) {
    const yv = y0 + (y1 - y0) * i / 4, y = sy(yv);
    g += `<line x1="${L}" x2="${W - R}" y1="${y}" y2="${y}" stroke="var(--grid)"/><text x="${L - 6}" y="${y + 4}" text-anchor="end" font-size="11" fill="var(--text-secondary)">${esc(fy(yv))}</text>`;
  }
  // x の目盛り。反復回数などの整数軸は切りのよい値(1, 2, 5 × 10^k 刻み)にする
  let xt = [0, 1, 2, 3, 4].map(i => x0 + (x1 - x0) * i / 4);
  if (!opt.fmtX) {
    const raw = (x1 - x0) / 4, p10 = 10 ** Math.floor(Math.log10(raw));
    const step = [1, 2, 5, 10].map(m => m * p10).find(v => v >= raw && v >= 1);
    xt = [];
    for (let v = Math.ceil(x0 / step) * step; v <= x1 + 1e-9; v += step) xt.push(v);
  }
  if (only != null) xt = [only];
  xt = xt.filter((v, i) => !i || fx(v) !== fx(xt[i - 1]));   // 同じ文字の目盛り(同じ日付など)を並べない
  xt.forEach(xv => {
    const X = sx(xv), anchor = X - L < 20 ? "start" : W - R - X < 20 ? "end" : "middle";
    g += `<text x="${X}" y="${H - 12}" text-anchor="${anchor}" font-size="11" fill="var(--text-secondary)">${esc(fx(xv))}</text>`;
  });
  if (opt.xLabel) g += `<text x="${W - R}" y="${H - 1}" text-anchor="end" font-size="11" fill="var(--text-secondary)">${esc(opt.xLabel)}</text>`;
  for (const s of series) {
    if (s.band && s.band.length > 1) {
      const up = s.band.map(b => `${sx(b[0])},${sy(b[2])}`), lo = s.band.slice().reverse().map(b => `${sx(b[0])},${sy(b[1])}`);
      g += `<polygon points="${up.concat(lo).join(" ")}" fill="${s.color}" opacity="0.12"/>`;
    }
    if (s.points.length > 1) g += `<polyline fill="none" stroke="${s.color}" stroke-width="${s.width || 2}" stroke-linejoin="round" stroke-linecap="round" opacity="${s.opacity || 1}" points="${s.points.map(p => `${sx(p[0])},${sy(p[1])}`).join(" ")}"/>`;
    if (s.points.length <= 40 || s.markers) for (const p of s.points) g += `<circle cx="${sx(p[0])}" cy="${sy(p[1])}" r="4" fill="${s.color}" stroke="var(--surface-1)" stroke-width="2"/>`;
  }
  g += `<line class="xh" x1="0" x2="0" y1="${T}" y2="${H - B}" stroke="var(--text-secondary)" stroke-dasharray="3 3" visibility="hidden"/>`;
  el.classList.add("chart");
  el.innerHTML = `<svg width="${W}" height="${H}" viewBox="0 0 ${W} ${H}" role="img">${g}<rect x="${L}" y="${T}" width="${W - L - R}" height="${H - T - B}" fill="transparent"/></svg><div class="tip" hidden></div>`;
  const svg = el.querySelector("svg"), tip = el.querySelector(".tip"), xh = el.querySelector(".xh");
  svg.addEventListener("mousemove", ev => {
    const r = svg.getBoundingClientRect(), mx = ev.clientX - r.left;
    if (mx < L || mx > W - R) { tip.hidden = true; xh.setAttribute("visibility", "hidden"); return; }
    const xv = x0 + (mx - L) / (W - L - R) * (x1 - x0);
    let rows = [], bx = null;
    const hits = [];
    for (const s of series.slice().sort((a, b) => String(a.name).localeCompare(String(b.name), "ja", {numeric: true}))) {
      if (!s.points.length || s.noTip) continue;
      let best = s.points[0];
      for (const p of s.points) if (Math.abs(p[0] - xv) < Math.abs(best[0] - xv)) best = p;
      if (bx == null || Math.abs(best[0] - xv) < Math.abs(bx - xv)) bx = best[0];   // 途中で終わった線ではなく、マウスに一番近い点に合わせる
      hits.push({s, best});
    }
    if (bx == null) return;
    if (hits.length <= 8) rows = hits.map(({s, best}) => `<span style="color:${s.color}">■</span> ${esc(s.name)}: ${esc(fy(best[1]))}${s.extra ? esc(s.extra(best)) : ""}`);
    else {   // 線が多いときは 1 本ずつ出すと枠からあふれるので、まとまりごとの範囲にする(その位置に値がある線だけ)
      const groups = new Map();
      for (const {s, best} of hits) if (best[0] === bx) { const k = s.group || "全体"; if (!groups.has(k)) groups.set(k, {color: s.color, v: []}); groups.get(k).v.push(best[1]); }
      rows = [...groups].map(([k, x]) => { const v = x.v.sort((a, b) => a - b); return `<span style="color:${x.color}">■</span> ${esc(k)} ${v.length} 本: ${esc(fy(v[0]))}〜${esc(fy(v[v.length - 1]))}(中央 ${esc(fy(v[v.length >> 1]))})`; });
    }
    xh.setAttribute("x1", sx(bx)); xh.setAttribute("x2", sx(bx)); xh.setAttribute("visibility", "visible");
    tip.innerHTML = `<b>${esc(fx(bx))}</b><br>` + rows.join("<br>");
    tip.hidden = false;
    tip.style.left = "0px"; tip.style.top = "8px";
    const tw = tip.offsetWidth;   // 右に入らなければマウスの左に出す
    tip.style.left = Math.max(0, mx + 12 + tw <= W ? mx + 12 : mx - 12 - tw) + "px";
  });
  svg.addEventListener("mouseleave", () => { tip.hidden = true; xh.setAttribute("visibility", "hidden"); });
}
function legend(items) {
  return `<div class="legend">${items.map(i => `<i style="background:${i.color}"></i>${esc(i.name)}`).join("")}</div>`;
}

// ---------------------------------------------------------------- 1. データ一覧
async function pageData() {
  const main = $("#main");
  main.innerHTML = `<h2>データ一覧</h2><p class="lead">モデルの学習に使う教師データ(自己対戦の記録)の一覧です。行を選ぶと詳細が下に出ます。</p>
    <div class="card" id="folder"><label class="folder">教師データのフォルダ <input type="text" id="fd" spellcheck="false" autocomplete="off" aria-describedby="fdmsg"></label>
      <button id="fd-pick">参照…</button> <button id="fd-save">このフォルダを使う</button><p class="muted" id="fdmsg"></p></div>
    <div class="card"><label>状態 <select id="f-st"><option value="">すべて</option><option>正常</option><option>空</option><option>欠け</option><option>行数不一致</option></select></label>
    <button id="reload">再読込</button> 
    <details class="help"><summary>表の見方</summary><dl class="kv"><dt>教師データ</dt><dd>CSV 3 つで 1 組(棋譜 record・先手の評価値 first_evaluate・後手の評価値 second_evaluate)。学習では、この評価値を正解として使います。上の「教師データのフォルダ」の中のファイルを表示しています</dd>
      <dt>状態</dt><dd>正常 = 3 つがそろい、行数も同じ(学習に使える)\n空 = 中身が 0 行 / 欠け = 3 つのどれかが無い / 行数不一致 = 3 つの行数が違う(どれも学習に使えない)</dd>
      <dt>定跡</dt><dd>対局を始めるときに、あらかじめ決めておく最初の数手</dd><dt>ランダム性</dt><dd>1 手ごとに、読みを使わずランダムな手を指す割合</dd>
      <dt>不明</dt><dd>記録が残っていない項目。行を選ぶと下の欄から入力できます</dd></dl></details></div>
    <div class="card scroll"><table id="t" data-cols="data"></table></div><div id="detail"></div>`;
  const live = navGuard();
  let list = [], shown = null, folder = null, loadSeq = 0;
  function drawFolder() {
    const none = !folder;
    for (const id of ["fd", "fd-pick", "fd-save"]) $("#" + id).disabled = none;
    const msg = $("#fdmsg");
    msg.className = folder && !folder.exists ? "err" : "muted";
    if (none) { msg.textContent = "フォルダを選ぶには、サーバー(devui/server.py)を起動し直してください"; return; }
    $("#fd").value = folder.exists || folder.saved ? folder.teacher_dir : "";
    msg.textContent = folder.exists ? "学習ではこのフォルダのデータを読み、教師データ作成ではこのフォルダに保存します。選んだ場所はこの PC に記録され、次に開いたときも使われます"
      : folder.saved ? "このフォルダが見つかりません。ドライブがつながっているか確認するか、別のフォルダを選んでください"
      : "教師データのフォルダを選んでください。「参照…」で選ぶか、場所を入力して「このフォルダを使う」を押します";
  }
  async function saveFolder(dir) {
    const f = await api("PUT", "settings", {teacher_dir: dir});
    if (!live()) return;
    folder = f; drawFolder(); ok("教師データのフォルダを変更しました"); await loadSafe();
  }
  // 「参照…」は、この PC の画面にフォルダの選択画面を開く(サーバーが開くので、ブラウザの外に出る)
  $("#fd-pick").onclick = ev => busy(ev.currentTarget, async () => {
    $("#fdmsg").className = "muted"; $("#fdmsg").textContent = "フォルダの選択画面を開いています…(ブラウザとは別のウィンドウで開きます)";
    try { const r = await api("POST", "settings/pick-folder", {}); if (!live()) return; drawFolder(); if (r.path) await saveFolder(r.path); }
    catch (e) { if (live()) drawFolder(); toast(e.message); }
  });
  $("#fd-save").onclick = ev => busy(ev.currentTarget, () => saveFolder($("#fd").value).catch(e => toast(e.message)));
  $("#fd").onkeydown = ev => { if (ev.key === "Enter") $("#fd-save").click(); };
  async function load() {
    $("#t").innerHTML = "<tr><td>読み込み中…(初回は行数を数えるので少し時間がかかります)</td></tr>";
    const seq = ++loadSeq;
    const l = await api("GET", "datasets");
    if (!live() || seq !== loadSeq) return;   // フォルダを変えた後に、前のフォルダの一覧が遅れて届いても使わない
    list = l; shown = null;
    draw();
  }
  function genCell(d) {
    const g = d.meta?.generator, m = d.meta?.manual || {};
    if (g) return g.first_model.id === g.second_model.id ? `${esc(g.first_model.id)} 同士` : `${esc(g.first_model.id)} 対 ${esc(g.second_model.id)}`;
    if (m.first_model) return esc(m.first_model) + (m.second_model && m.second_model !== m.first_model ? " 対 " + esc(m.second_model) : " 同士") + kindTag("手入力");
    return UNK;
  }
  function field(d, gkey, mkey, f = x => x) {
    const g = d.meta?.generator, m = d.meta?.manual || {};
    if (g && g[gkey] != null) return esc(f(g[gkey]));
    if (m[mkey]) return esc(mkey === "depth" ? fmtDepth(m[mkey]) : m[mkey]) + kindTag("手入力");
    return UNK;
  }
  function draw() {
    const st = $("#f-st").value;
    const rows = list.filter(d => !st || d.status === st);
    $("#t").innerHTML = `<thead><tr><th>名前</th><th>状態</th><th class="num">試合数</th><th>作成日時</th><th>生成に使ったモデル</th><th>定跡</th><th>読みの深さ</th><th>ランダム性</th><th class="num">サイズ</th><th>このデータで学習したモデル</th></tr></thead><tbody>` +
      (rows.length ? "" : `<tr><td colspan="10" class="muted">${list.length ? "この状態のデータはありません" : folder && !folder.exists ? "教師データのフォルダを選ぶと、ここに一覧が出ます" : "このフォルダに教師データがありません"}</td></tr>`) +
      rows.map(d => `<tr data-key="${esc(d.name)}" class="${d.name === store.get("dataSel") ? "sel" : ""}">
        <td>${d.name ? esc(d.name) : '<span class="muted">(名前なし)</span>'}</td>
        <td><span class="tag st-${esc(d.status)}">${esc(d.status)}</span>${d.notes.length ? ` <span class="muted">${esc(d.notes.join(" / "))}</span>` : ""}</td>
        <td class="num">${fmtInt(d.games)}</td>
        <td>${esc(fmtTime(d.created))}${kindTag(d.created_kind)}</td>
        <td>${genCell(d)}</td>
        <td>${field(d, "openings", "openings", o => fmtOpenings(o.file, o.count))}</td>
        <td>${field(d, "depth_stages", "depth", fmtDepth)}</td>
        <td>${field(d, "random_pct", "random", v => v + " %")}</td>
        <td class="num">${fmtBytes(d.size)}</td>
        <td>${d.trained_models.length ? d.trained_models.map(esc).join(", ") : '<span class="muted">—</span>'}</td></tr>`).join("") + "</tbody>";
    selectableRows($("#t"), key => select(key, true));
    select(store.get("dataSel"), false);
  }
  // 詳細を出す。同じデータを選び直しても描き直さない(手入力の途中の値を消さない)
  function select(key, byUser) {
    const d = list.find(x => x.name === key);
    markSelected($("#t"), d ? key : null);
    if (!d) { $("#detail").innerHTML = ""; shown = null; return; }
    store.set("dataSel", key);
    if (shown !== key) {
      $("#detail").innerHTML = detail(d); shown = key;
      bindManual(d);
    }
    if (byUser) reveal($("#detail"));
  }
  function detail(d) {
    const g = d.meta?.generator, m = d.meta?.manual || {};
    const lines = Object.entries(d.lines).map(([k, v]) => `<dt>${{record: "棋譜", first_evaluate: "先手の評価値", second_evaluate: "後手の評価値"}[k] || k}</dt><dd>${esc(d.files[k])}  ${v == null ? '<span class="err">ファイルがありません</span>' : fmtInt(v) + " 行"}</dd>`).join("");
    let gen = '<p class="muted">この画面で作ったデータではないため、生成条件の記録がありません。分かる項目は下の欄に入力できます。</p>';
    if (g) {
      const th = g.threads || {};
      gen = `<dl class="kv"><dt>生成プログラム</dt><dd>${esc(g.program)}</dd><dt>先手のモデル</dt><dd>${esc(g.first_model.id)}${g.first_model.sha256 ? ` <span class="muted small" title="モデルファイルの中身を見分ける値(sha256)">照合値 ${esc(g.first_model.sha256.slice(0, 16))}…</span>` : ""}</dd>
        <dt>後手のモデル</dt><dd>${esc(g.second_model.id)}</dd><dt>定跡</dt><dd>${esc(fmtOpenings(g.openings.file, g.openings.count))} × ${fmtInt(g.passes)} 巡</dd>
        <dt>読みの深さ</dt><dd>${esc(fmtDepth(g.depth_stages))}</dd><dt>ランダム性</dt><dd>${g.random_pct} %</dd>
        <dt>結果</dt><dd>先手勝ち ${fmtInt(g.results?.white)} / 後手勝ち ${fmtInt(g.results?.black)} / 引き分け ${fmtInt(g.results?.draw)}</dd>
        <dt>所要時間</dt><dd>${fmtDur(g.elapsed_sec)}${d.games && g.game_sec_sum != null ? `(1 局に平均 ${(g.game_sec_sum / d.games).toFixed(2)} 秒)` : ""}${g.attempts > 1 ? `、途中で ${g.attempts - 1} 回再開` : ""}</dd>
        <dt>最大スレッド数</dt><dd>${th.max}</dd>
        <dt>スレッド数の設定の履歴</dt><dd>${(th.schedule_history || []).map(s => `${fmtTime(s.time)}: ふだん ${s.default}${s.slots.map(x => `、${x[0]}〜${x[1]} は ${x[2]}`).join("")}`).map(esc).join("\n")}</dd>
        <dt>スレッド数の変化</dt><dd>${(th.target_history || []).map(t => `${t.time}  目標 ${t.target}(その時の実行中 ${t.active})${t.stop ? "・区切りで停止" : ""}`).map(esc).join("\n") || "—"}</dd>
        <dt>コードの版(git)</dt><dd>${esc(fmtGit(g.git))}</dd><dt>ビルド設定</dt><dd>${esc(g.build_flags)}</dd><dt>実行 ID</dt><dd>${esc(g.run_id)}</dd></dl>`;
    }
    const f = (k, label, ph = "") => `<label>${label} <input type="text" data-k="${k}" value="${esc(m[k] || "")}" placeholder="${ph ? "例: " + esc(ph) : ""}" size="28"></label>`;
    return `<div class="card"><h3>${d.name ? esc(d.name) : "(名前なし)"} の詳細</h3><dl class="kv">${lines}</dl><h3>生成条件</h3>${gen}
      <h3>自分で記入する <span class="muted">(任意。記録がない項目を補うためのメモです。一覧には「手入力」と付けて表示し、教師データのファイルは変わりません)</span></h3>
      <div id="manual">${f("created", "作成日時", "2026-09-12")}${f("first_model", "先手のモデル", "alpha-ver8_1")}${f("second_model", "後手のモデル(先手と同じなら空)")}
      ${f("openings", "定跡", "4 手 × 32 巡")}${f("depth", "読みの深さ", "8 手読み、29 手目から全読み")}${f("random", "ランダム性(%)", "15")}${f("note", "メモ")}
      <button id="save-manual">保存</button></div></div>`;
  }
  function bindManual(d) {
    $("#save-manual").onclick = ev => busy(ev.currentTarget, async () => {
      const body = {};
      $("#manual").querySelectorAll("input").forEach(i => body[i.dataset.k] = i.value);
      try { await api("PUT", "meta/datasets/" + encodeURIComponent(d.name || "_noname"), body); ok("保存しました"); await load(); }
      catch (e) { toast(e.message); }
    });
  }
  const loadSafe = () => load().catch(e => { if (live()) $("#t").innerHTML = `<tr><td class="err">${esc(e.message)}</td></tr>`; });
  const refreshAll = async () => { const f = await getFolder(); if (!live()) return; folder = f; drawFolder(); await loadSafe(); };
  $("#f-st").onchange = draw; $("#reload").onclick = ev => busy(ev.currentTarget, refreshAll);
  refreshAll();
}

// ---------------------------------------------------------------- 2. モデル一覧
const MODEL_VIEWS = {list: "一覧", map: "強さと速さ", cross: "対戦結果"};
async function pageModels() {
  const main = $("#main");
  const live = navGuard();
  const [models, rt, datasets, speed] = await Promise.all([api("GET", "models"), api("GET", "ratings"), api("GET", "datasets"),
    api("GET", "speed").catch(() => null)]);   // null = 速さの計測ができる前の古いサーバー
  if (!live()) return;
  main.innerHTML = `<h2>モデル一覧</h2><p class="lead">学習済みのモデル(評価関数の重みファイル)と、その強さ・計算の速さの一覧です。行を選ぶと詳細が下に出ます。「強さと速さ」と「対戦結果」に切り替えると、図と表で見比べられます。</p>
    <div class="card"><label>強さを測った対局の条件 <select id="cond"></select></label> <span class="muted">強さは条件ごとに別の表です。条件が違う値どうしは比べられません</span>
    <details class="help"><summary>表の見方</summary><dl class="kv"><dt>リリース名</dt><dd>${esc(REL_DESC)}\n「元の名前で公開」= ${esc(PUB_DESC)}\nどちらも無いモデルは公開されません(weights/plane/ などの内部のファイルは git に入りません)。この欄の「リリースする…」でリリースし、「変更」でリリース名と表示名を変えられます(行を選んだ詳細の「リリース」の欄からもできます)。高速版は、元の重みのコピーを同梱するので、それだけでリリースできます</dd>
      <dt>名前</dt><dd>内部の名前。「種類-ファイル名」です(plane-ver0_1 は weights/plane/ver0_1.bin)。「変更」で後から変えられます</dd>
      <dt>種類</dt><dd>${Object.entries(TYPE_INFO).map(([k, t]) => `${k} = ${t.desc}`).join("\n")}\nplane_US_stick = plane に、棒(縦に積む 4 マス)ごとの点数を足したもの(リリース済みのモデルだけ。この画面では学習できません)\nfast = ${FAST_DESC}</dd>
      <dt>強さ μ</dt><dd>対局の勝敗から計算した強さ(TrueSkill)。大きいほど強い</dd><dt>誤差 σ</dt><dd>強さの推定の不確かさ。対局を重ねるほど小さくなる</dd>
      <dt>控えめな強さ μ−3σ</dt><dd>誤差を差し引いた強さ。順位はこの値の大きい順です</dd><dt>Elo</dt><dd>別の方法で計算した参考値。random8 を 0 とする。対局をたどって random8 につながらないモデルは「—」</dd>
      <dt>random8</dt><dd>Elo の基準(0)にする相手。弱すぎて差が出にくいので、強さの計測では、選んだときだけ対局します。8 手先まで読むが、勝ち負けが見えなければランダムに指す。読む手数を変えた条件では、同じ手数だけ読むので random10 のように数字が変わります。モデル一覧には出ませんが順位には数えるので、順位の番号が飛ぶことがあります</dd>
      <dt>速さ</dt><dd>教師データ作成 1 局分の計算が、基準のモデル(${esc(speed?.condition.reference ?? "—")})の何倍速いか。2.0 倍なら半分の時間で終わります。下の「速さの比較」に内訳が出ます</dd>
      <dt>学習時の損失</dt><dd>自己対戦のときの評価値(探索の結果)を勝率に直したものとの、ずれの大きさ(交差エントロピー)。試合の勝敗とのずれではありません。小さいほど近い。「結果も学習」と付いたモデルは、対局の結果も混ぜて学習したもので、この値は大きめに出ます\nplane で始まる 4 つの種類は 1 局面あたりの平均、core と alpha は全局面の合計(計)。教師データが違うモデルや、この 2 つのグループをまたぐモデルどうしでは比べられません。plane で始まる 4 つの種類の「確認用の損失」は、教師データ・交差検証の分割数・組分けの乱数の種・対局の結果の混ぜ方が同じなら、種類が違っても比べられます</dd></dl></details></div>
    <div class="card"><div class="views" role="group" aria-label="表示の切り替え">${Object.entries(MODEL_VIEWS).map(([k, l]) => `<button type="button" data-view="${k}">${l}</button>`).join("")}</div>
      <div id="v-list" class="scroll"><table id="t" data-cols="models"></table></div><div id="v-map" hidden></div><div id="v-cross" hidden></div></div><div id="rate-box"></div><div id="detail"></div><div class="card" id="speed"></div><div class="card"><h3>データとモデルのつながり</h3><div id="lineage"></div></div>`;
  const conds = rt.conditions;
  let cond = store.get("cond", conds[0]);
  if (!conds.includes(cond)) cond = conds[0];
  RATINGS = rt; COND = cond;
  $("#cond").innerHTML = conds.map(c => `<option value="${esc(c)}" ${c === cond ? "selected" : ""}>${esc(fmtCond(c))}${c === STD_COND ? "(標準)" : ""}${rt.by_condition[c]?.table.length ? "" : "(まだ結果なし)"}</option>`).join("") || "<option>(記録なし)</option>";
  $("#cond").onchange = () => { cond = COND = $("#cond").value; store.set("cond", cond); picked.clear(); if ($("#rate-box .x-dlg")) $("#rate-box").innerHTML = ""; drawTable(); };
  function speedCell(m) {
    const r = speed?.latest[m.id];
    if (!r) return `<td class="num"><button data-speed="${esc(m.id)}" ${speed ? "" : "disabled"}>速さを測る…</button></td>`;
    return `<td class="num" title="${esc(fmtTime(r.measured))} に測定">${m.id === speed.condition.reference ? "1(基準)" : fmtRatio(r.ratio)}<br><span class="muted small">1 局 ${fmtSec(r.sec_per_game)}</span></td>`;
  }
  function lossCell(m) {
    if (m.fast) return `<span class="muted">${esc(m.fast.base_id)} と同じ重み</span>`;
    if (!m.loss) return UNK;
    if (typeof m.loss === "string") return esc(m.loss) + kindTag(m.loss_kind);
    return esc(lossSummary(m.loss));   // 区分ごとの値は詳細に出す
  }
  let R;
  const picked = new Map();   // 対戦結果の表で、強さを測るために選んだ組
  function drawTable() {
    R = rt.by_condition[cond] || {table: [], history: {}, vs: {}};
    const rank = Object.fromEntries(R.table.map((r, i) => [r.model, {...r, rank: i + 1}]));
    // 表示順: 計測済み(μ-3σ の大きい順)→ 未計測
    const sorted = models.slice().sort((a, b) => (rank[a.rating_id]?.rank ?? 1e9) - (rank[b.rating_id]?.rank ?? 1e9));
    $("#t").innerHTML = `<thead><tr><th class="num">順位</th><th>リリース名</th><th>名前</th><th>種類</th><th class="num">強さ μ</th><th class="num">誤差 σ</th><th class="num">控えめな<br>強さ μ−3σ</th><th class="num">Elo<br>(参考)</th><th class="num">対局数</th><th>強さの計測</th><th class="num">速さ<br>(基準比)</th><th>学習に使った教師データ</th><th>作成日時</th><th>学習時の損失</th></tr></thead><tbody>` +
      (sorted.length ? "" : '<tr><td colspan="14" class="muted">weights フォルダにモデルがありません</td></tr>') +
      sorted.map(m => {
        const r = rank[m.rating_id];
        const rc = r ? `<td class="num">${r.rank}</td>` : "<td></td>";
        const rv = r ? `<td class="num">${r.mu.toFixed(2)}</td><td class="num">${r.sigma.toFixed(3)}</td><td class="num">${r.conservative.toFixed(2)}</td><td class="num">${r.elo?.toFixed(0) ?? "—"}</td><td class="num">${fmtInt(r.games)}</td>`
          : '<td colspan="5" class="muted">未計測</td>';
        const rb = `<td><button data-rate="${esc(m.id)}">強さを測る…</button></td>`;   // 測った後も、相手を変えて測り足せるように残す
        return `<tr data-key="${esc(m.id)}" class="${m.id === store.get("modelSel") ? "sel" : ""}">${rc}<td>${releaseCell(m)}</td><td>${esc(m.id)}${m.is_release ? "" : ` <button type="button" class="link small" data-ren="${esc(m.id)}" title="モデル名を変える">変更</button>`}${m.rating_id !== m.id ? ` <span class="kind">(強さの記録では ${esc(m.rating_id)})</span>` : ""}${m.meta?.training?.settings?.result_weight > 0 ? ' <span class="tag" title="対局の結果も混ぜて学習したモデル。その分、探索値との損失は大きめに出ます">結果も学習</span>' : ""}${fastTag(m)}</td><td>${m.type}</td>${rv}${rb}${speedCell(m)}
          <td>${m.fast ? `<span class="muted">${esc(m.fast.base_id)} と同じ重み</span>` : dsNames(m).length ? esc(dsLabel(m)) + kindTag(m.dataset_kind) : UNK}</td><td>${esc(fmtTime(m.created))}${kindTag(m.created_kind)}</td><td>${lossCell(m)}</td></tr>`;
      }).join("") + "</tbody>";
    $("#t").querySelectorAll("button[data-rate]").forEach(b => b.onclick = () => rateDialog(models, b.dataset.rate));
    $("#t").querySelectorAll("button[data-speed]").forEach(b => b.onclick = () => speedDialog(models, speed, [b.dataset.speed]));
    // リリース名の欄のボタン: その行の詳細を開き、詳細の「リリースする…」「名前を変える…」と同じ欄を出す
    $("#t").querySelectorAll("button[data-rel]").forEach(b => b.onclick = () => { select(b.dataset.id, false, true); $(b.dataset.rel === "edit" ? "#rel-edit" : "#rel-new")?.click(); });
    $("#t").querySelectorAll("button[data-ren]").forEach(b => b.onclick = () => { select(b.dataset.ren, false, true); $("#ren-btn")?.click(); });
    selectableRows($("#t"), key => select(key, true));
    drawMap($("#v-map"), models, R, speed, key => select(key, true));
    drawCross($("#v-cross"), R, cond, models, picked);
    select(store.get("modelSel"), false, true);
  }
  function showView(v) {
    if (!MODEL_VIEWS[v]) v = "list";
    store.set("modelView", v);
    for (const k of Object.keys(MODEL_VIEWS)) $("#v-" + k).hidden = k !== v;
    $("#v-" + v).querySelectorAll("table[data-cols]").forEach(fitCols);   // 隠れている間は列の幅を測れない
    main.querySelectorAll("button[data-view]").forEach(b => b.setAttribute("aria-pressed", b.dataset.view === v ? "true" : "false"));
  }
  main.querySelectorAll("button[data-view]").forEach(b => b.onclick = () => showView(b.dataset.view));
  // 行を選ぶと、その詳細だけを描き直す(一覧の取り直しはしない)
  function select(key, byUser, force = false) {
    const m = models.find(x => x.id === key);
    markSelected($("#t"), m ? key : null);
    $("#v-map").querySelectorAll("g.pt").forEach(n => n.classList.toggle("sel", !!m && n.dataset.key === key));
    if (!m) { $("#detail").innerHTML = ""; return; }
    if (!force && $("#detail").dataset.id === key) { if (byUser) reveal($("#detail")); return; }
    store.set("modelSel", key);
    drawModelDetail(m, R, models, cond, speed, () => { $("#detail").dataset.id = ""; route(); });
    $("#detail").dataset.id = key;
    if (byUser) reveal($("#detail"));
  }
  drawTable();
  showView(store.get("modelView", "list"));
  drawSpeed($("#speed"), models, speed);
  drawLineage($("#lineage"), models, datasets);
}

// ---- 強さと速さの図(横 = 速さ、縦 = 強さ)。どちらかが未計測のモデルは、左端か下端の専用の帯に置く
const TYPE_COLOR = {plane: "var(--series-1)", plane_US_stick: "var(--series-5)", core: "var(--series-2)", alpha: "var(--series-3)", fast: "var(--fast)"};
const FAR_MU = 8;   // いちばん強いモデルより μ がこれ以上低いモデルは、初めは目盛りの外にする(入れると、ほかのモデルが 1 か所に固まって読めない)
const MAP_R = m => m.release ? 9 : 6, MAP_FONT = m => m.release ? 15 : 12;   // 点の半径と名前の文字の大きさ。リリースしたモデルは大きくする
const textWidth = s => [...s].reduce((a, c) => a + (c.charCodeAt(0) < 256 ? 6.9 : 12), 0);   // 12px の文字の幅の目安
function drawMap(el, models, R, speed, onSelect) {
  const rank = Object.fromEntries(R.table.map((r, i) => [r.model, {...r, rank: i + 1}]));
  const items = models.map(m => ({m, r: rank[m.rating_id], s: speed?.latest[m.id], label: m.id + (m.release ? `(${m.release.name})` : "")}));   // label は幅の計算と読み上げに使う
  const rated = items.filter(p => p.r), best = Math.max(...rated.map(p => p.r.mu));
  if (!rated.length) { el.innerHTML = '<p class="muted">この条件で強さを測ったモデルがありません。一覧の「強さを測る…」で測ると、ここに出ます。</p>'; return; }
  const far = rated.filter(p => p.r.mu <= best - FAR_MU), all = store.get("mapAll", false);
  const shown = items.filter(p => (p.r || p.s) && (all || !far.includes(p)));
  const noSpeed = shown.filter(p => !p.s), noRate = shown.filter(p => !p.r), none = items.filter(p => !p.r && !p.s);
  const labelWidth = p => textWidth(p.label) * MAP_FONT(p.m) / 12 * (p.m.release ? 1.1 : 1);   // 太字は幅が広い
  const W = 1040, H = 580, L = 52, T = 14, X1 = W - 16, YB = H - 46;
  const PX = L + (noSpeed.length ? Math.max(130, Math.min(320, Math.max(...noSpeed.map(p => labelWidth(p))) + 48)) : 0);   // 速さの目盛りの左端
  const PY = YB - (noRate.length ? 92 : 0);                                                                                      // 強さの目盛りの下端
  // 縦軸は μ、横軸は倍率の対数(2 倍速いことと半分の速さが、同じ幅になる)
  const mus = shown.filter(p => p.r).map(p => p.r.mu), pad = Math.max(0.4, (Math.max(...mus) - Math.min(...mus)) * 0.08);
  const y0 = Math.min(...mus) - pad, y1 = Math.max(...mus) + pad, sy = v => T + (y1 - v) / (y1 - y0) * (PY - T);
  const rs = [1, ...shown.filter(p => p.s).map(p => p.s.ratio)], lx0 = Math.log(Math.min(...rs) / 1.5), lx1 = Math.log(Math.max(...rs) * 1.5);
  const sx = v => PX + (Math.log(v) - lx0) / (lx1 - lx0) * (X1 - PX);
  const line = (xa, ya, xb, yb, css = 'stroke="var(--grid)"') => `<line x1="${xa}" y1="${ya}" x2="${xb}" y2="${yb}" ${css}/>`;
  const text = (x, y, s, anchor = "middle") => `<text x="${x}" y="${y}" text-anchor="${anchor}" font-size="12" fill="var(--text-secondary)">${esc(s)}</text>`;
  let g = "";
  if (noSpeed.length) g += `<rect x="${L}" y="${T}" width="${PX - L}" height="${PY - T}" fill="var(--surface-0)"/>` + text((L + PX) / 2, YB + 17, "速さは未計測");
  if (noRate.length) g += `<rect x="${PX}" y="${PY}" width="${X1 - PX}" height="${YB - PY}" fill="var(--surface-0)"/>` + text(PX - 8, (PY + YB) / 2 + 4, "強さは未計測", "end");
  const step = [0.5, 1, 2, 5, 10].find(s => (y1 - y0) / s <= 8) || 20;
  for (let v = Math.ceil(y0 / step) * step; v <= y1; v += step) g += line(L, sy(v), X1, sy(v)) + text(L - 6, sy(v) + 4, String(v), "end");
  for (const v of [0.01, 0.02, 0.05, 0.1, 0.2, 0.5, 1, 2, 3, 5, 10, 20, 50, 100]) {
    if (Math.log(v) < lx0 || Math.log(v) > lx1) continue;
    g += line(sx(v), T, sx(v), YB, v === 1 ? 'stroke="var(--text-secondary)" stroke-dasharray="4 4"' : undefined) + text(sx(v), YB + 17, v === 1 ? "1 倍(基準)" : `${v} 倍`);
  }
  g += line(L, YB, X1, YB, 'stroke="var(--border)"') + text(X1, H - 8, "速さ(右ほど速い)→", "end") + text(L + 6, T + 12, "↑ 強さ μ(上ほど強い)", "start");
  // 名前は点の右か左に置く。ほかの名前や点と重なるときは上下にずらし、離れたら線でつなぐ
  for (const p of shown) { p.x = p.s ? sx(p.s.ratio) : L + 16; p.y = p.r ? sy(p.r.mu) : (PY + YB) / 2; }
  for (const p of shown) { p.rad = MAP_R(p.m); p.font = MAP_FONT(p.m); p.w = labelWidth(p); }
  const boxes = shown.map(p => [p.x - p.rad - 1, p.y - p.rad - 1, p.x + p.rad + 1, p.y + p.rad + 1]);
  boxes.push([L, T - 2, L + 6 + textWidth("↑ 強さ μ(上ほど強い)"), T + 16]);
  const hit = b => boxes.some(o => b[0] < o[2] && o[0] < b[2] && b[1] < o[3] && o[1] < b[3]);
  shown.sort((a, b) => a.y - b.y || a.x - b.x);
  for (const p of shown) {
    const w = p.w, h = p.font / 2 + 1, gap = p.rad + 5, lo = p.s ? PX : L, hi = p.s ? X1 : PX, top = p.r ? T : PY, bottom = p.r ? PY : YB;
    let pick = null;
    for (const d of [0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5]) for (const side of [1, -1]) {
      const y = p.y + d * 13, xa = side > 0 ? p.x + gap : p.x - gap - w, b = [xa, y - h, xa + w, y + h];
      if (!pick && b[0] >= lo && b[2] <= hi && b[1] >= top && b[3] <= bottom && !hit(b)) pick = {b, y, side, far: Math.abs(d) > 1};
    }
    pick ||= {b: [p.x + gap, p.y - h, p.x + gap + w, p.y + h], y: p.y, side: 1};
    boxes.push(pick.b); p.at = pick;
  }
  // リリースしたモデルは名前全体を太字にし、リリース名には一覧と同じ色を付ける。大きい丸は先に描き、重なった小さい丸を隠さないようにする
  const relLabel = (p, tag, attr) => esc(p.m.id) + (p.m.release ? `(<${tag} ${attr}>${esc(p.m.release.name)}</${tag}>)` : "");
  const sel = store.get("modelSel");
  g += shown.map((p, i) => [p, i]).sort(([a], [b]) => b.rad - a.rad).map(([p, i]) => `<g class="pt${p.m.release ? " released" : ""}${p.m.id === sel ? " sel" : ""}" data-i="${i}" data-key="${esc(p.m.id)}" tabindex="0" role="button" aria-label="${esc(p.label)}">
    ${p.at.far ? line(p.x, p.y, p.x + p.at.side * (p.rad + 3), p.at.y, 'stroke="var(--text-secondary)"') : ""}<rect x="${Math.min(p.x - 10, p.at.b[0])}" y="${Math.min(p.y, p.at.y) - 9}" width="${Math.max(p.x + 10, p.at.b[2]) - Math.min(p.x - 10, p.at.b[0])}" height="${Math.abs(p.y - p.at.y) + 18}" fill="transparent"/>
    <circle cx="${p.x}" cy="${p.y}" r="${p.rad}" fill="${TYPE_COLOR[p.m.type] || "var(--text-secondary)"}" stroke="var(--surface-1)" stroke-width="2"/><text x="${p.at.side > 0 ? p.at.b[0] : p.at.b[2]}" y="${p.at.y + p.font / 3}" text-anchor="${p.at.side > 0 ? "start" : "end"}" font-size="${p.font}" fill="var(--text-primary)">${relLabel(p, "tspan", 'class="rel"')}</text></g>`).join("");
  const names = (ps, f = p => p.m.id) => ps.map(p => esc(f(p))).join("、");
  el.innerHTML = `<p class="muted">右上ほど、速くて強いモデルです。点を選ぶと詳細が下に出ます。${speed ? `速さは基準のモデル(${esc(speed.condition.reference)})の何倍かで、教師データ作成の読みの深さで測った値です。強さを測る対局とは読む手数が違います。` : "速さを表示するには、サーバー(devui/server.py)を起動し直してください。"}</p>
    ${far.length ? `<p><label><input type="checkbox" class="map-all" ${all ? "checked" : ""}> 大きく離れて弱いモデルも入れる</label> <span class="muted">${names(far, p => `${p.m.id}(μ ${p.r.mu.toFixed(2)})`)}</span></p>` : ""}
    <div class="legend dots">${Object.keys(TYPE_COLOR).filter(t => shown.some(p => p.m.type === t)).map(t => `<i style="background:${TYPE_COLOR[t]}"></i>${t}${t === "fast" ? "(高速版)" : ""}`).join("")}${shown.some(p => p.m.release) ? "<span class=\"rel-note\"><b>大きい丸と太字</b>: リリースしたモデル</span>" : ""}</div>
    <div class="chart"><svg width="${W}" height="${H}" viewBox="0 0 ${W} ${H}" role="group" aria-label="横軸が速さ、縦軸が強さの図">${g}</svg><div class="tip" hidden></div></div>
    ${none.length ? `<p class="muted">強さも速さも未計測: ${names(none)}</p>` : ""}`;
  if (far.length) el.querySelector(".map-all").onchange = ev => { store.set("mapAll", ev.target.checked); drawMap(el, models, R, speed, onSelect); };
  const tip = el.querySelector(".tip");
  el.querySelectorAll("g.pt").forEach(n => {
    const p = shown[+n.dataset.i];
    const show = () => {
      tip.innerHTML = `<b>${relLabel(p, "span", 'class="relname"')}</b><br>` + (p.r ? `強さ μ ${p.r.mu.toFixed(2)} ± ${(3 * p.r.sigma).toFixed(2)}(3σ)・${p.r.rank} 位・Elo ${p.r.elo?.toFixed(0) ?? "—"}` : "強さ 未計測") + "<br>"
        + (p.s ? `速さ ${fmtRatio(p.s.ratio)}${p.s.ratio_lo == null ? "(基準)" : `(対局による幅 ${p.s.ratio_lo.toFixed(1)}〜${p.s.ratio_hi.toFixed(1)})`}・1 局 ${fmtSec(p.s.sec_per_game)}` : "速さ 未計測");
      tip.hidden = false;
      tip.style.left = Math.max(0, Math.min(p.x + 12, W - tip.offsetWidth)) + "px";
      tip.style.top = (p.y + 16 + tip.offsetHeight <= H ? p.y + 16 : p.y - 16 - tip.offsetHeight) + "px";
    };
    n.onmouseenter = n.onfocus = show;
    n.onmouseleave = n.onblur = () => { tip.hidden = true; };
    n.onclick = () => onSelect(p.m.id);
    n.onkeydown = ev => { if (ev.key === "Enter" || ev.key === " ") { ev.preventDefault(); onSelect(p.m.id); } };
  });
}

// ---- 対戦結果の表(行のモデルから見た、列のモデルとの対局の結果)
const CROSS_MODES = {rate: "勝率(先手と後手の合計)", first: "行のモデルが先手のときの勝率", second: "行のモデルが後手のときの勝率", wl: "勝-負-引き分け(合計)"};
// 表の並び(強い順)。Elo は全部の対局からまとめて計算するので、直接の勝敗と食い違いにくい。μ は対局を 1 局ずつ順に反映するため、
// 相手の組み合わせが偏ると、負け越している相手より上に来ることがある。Elo の付かないモデルは μ−3σ の順で、未計測のモデルはその後ろ
function crossOrder(R, models, cond) {
  const r = Object.fromEntries(R.table.map(x => [x.model, x]));
  const names = [...new Set([...R.table.map(x => x.model), ...Object.keys(R.vs), ...models.map(m => m.rating_id), `random${parseCond(cond).level}`])];
  const by = f => (a, b) => (f(r[b]) ?? -Infinity) - (f(r[a]) ?? -Infinity) || 0;   // 両方とも値がなければ NaN なので 0 にする
  return names.sort((a, b) => by(x => x?.elo)(a, b) || by(x => x?.conservative)(a, b));
}
// picked: 強さを測る組として選んだマス(キー → [行, 列])。表を描き直しても残す
function drawCross(el, R, cond, models, picked) {
  const names = crossOrder(R, models, cond);
  const elo = Object.fromEntries(R.table.map(r => [r.model, r.elo]));
  const idOf = crossIds(models, cond);
  let mode = store.get("crossMode", "rate");
  if (!CROSS_MODES[mode]) mode = "rate";
  const cell = (a, b) => {
    if (a === b) return '<td class="self"></td>';
    const v = (R.vs[a] || []).find(x => x.opponent === b), sum = v && addWL(v.first, v.second);
    if (!v || winScore(sum) == null) return idOf(a) && idOf(b) ? `<td class="none"><button type="button" class="pk" data-a="${esc(a)}" data-b="${esc(b)}" title="${esc(`${a} 対 ${b}\n未対局。押すと、強さを測る組に選びます`)}"></button></td>`
      : `<td class="none" title="モデルのファイルがないので、対局できません">—</td>`;
    const x = mode === "first" ? v.first : mode === "second" ? v.second : sum, s = winScore(x);
    // 五分五分から離れるほど濃くする(20 % 以下と 80 % 以上は同じ濃さ)。青 = 勝ち越し、橙 = 負け越し
    const deep = Math.round(Math.min(1, Math.abs(s - 50) / 30) * 45);
    const title = `${a} 対 ${b}(勝-負-引き分け)\n合計 ${fmtWL(sum)}(${fmtScore(sum)})\n先手のとき ${fmtWL(v.first)}(${fmtScore(v.first)})\n後手のとき ${fmtWL(v.second)}(${fmtScore(v.second)})\n記録日時 ${fmtTime(v.completed)}`;
    return `<td title="${esc(title)}" style="background:color-mix(in srgb, var(--series-${s >= 50 ? 1 : 2}) ${deep}%, var(--surface-1))">${mode === "wl" ? fmtWL(x) : s.toFixed(1)}</td>`;
  };
  el.innerHTML = `<p><label>表示する値 <select class="x-mode">${Object.entries(CROSS_MODES).map(([k, l]) => `<option value="${k}" ${k === mode ? "selected" : ""}>${esc(l)}</option>`).join("")}</select></label>
      <span class="muted">${esc(fmtCond(cond || STD_COND))}</span></p>
    <p class="muted">左のモデル(行)から見た、上のモデル(列)との結果です。上から強い順(Elo の大きい順)に並べています。一覧の順位は μ−3σ の順なので、並びが違うことがあります。${mode === "wl" ? "" : "単位は %、引き分けは 0.5 勝と数えます。"}青は勝ち越し、橙は負け越しです。マス目にマウスを合わせると、先手・後手ごとの勝敗が出ます。</p>
    <p class="x-bar"><b>「—」は未対局の組です。押すかドラッグして選ぶと(いくつでも)、まとめて強さを測れます。</b> <button type="button" class="primary x-go"></button> <button type="button" class="x-clear">選択をすべて外す</button></p>
    <div class="tscroll"><table class="cross" data-cols="${mode === "wl" ? "crossWl" : "cross"}"><thead><tr><th class="num">Elo</th><th class="name">モデル</th>${names.map(n => `<th class="col"><span>${esc(n)}</span></th>`).join("")}</tr></thead>
    <tbody>${names.map(a => `<tr><td class="num">${elo[a]?.toFixed(0) ?? "—"}</td><th class="name" scope="row">${esc(a)}</th>${names.map(b => cell(a, b)).join("")}</tr>`).join("")}</tbody></table></div>`;
  const q = s => el.querySelector(s), key = (a, b) => [a, b].sort().join("\n");
  const buttons = [...el.querySelectorAll("button.pk")];
  // 同じ組のマスは表に 2 つある(行と列が逆)ので、両方に印を付ける
  function mark() {
    for (const b of buttons) {
      const on = picked.has(key(b.dataset.a, b.dataset.b));
      b.textContent = on ? "✓" : "—"; b.setAttribute("aria-pressed", on ? "true" : "false");
    }
    q(".x-go").textContent = picked.size ? `選んだ ${picked.size} 組の強さを測る…` : "選んだ組の強さを測る…";
    q(".x-go").disabled = q(".x-clear").disabled = !picked.size;
    $("#rate-box .x-dlg")?.refresh();   // 設定欄を開いたまま選び直したとき
  }
  let dragged = false;   // 直前の操作がドラッグだった(指を離したときの click を、1 マスの切り替えとして扱わない)
  buttons.forEach(b => b.onclick = ev => {
    if (dragged && ev.detail) return;      // detail が 0 なのは、キーボードで押したとき
    const {a, b: c} = b.dataset, k = key(a, c);
    if (!picked.delete(k)) picked.set(k, [a, c]);
    mark();
  });
  // ドラッグすると、始めのマスから今のマスまでの長方形に入る未対局の組を、まとめて選ぶ(始めのマスが選択済みなら、まとめて外す)。
  // タッチは、表のスクロールに使うので対象にしない
  const table = q("table.cross");
  const at = new Map(buttons.map(b => { const td = b.parentElement; return [b, [td.parentElement.rowIndex, td.cellIndex]]; }));
  table.onpointerdown = ev => {
    dragged = false;
    const b0 = ev.target.closest("button.pk");
    if (!b0 || ev.button !== 0 || ev.pointerType === "touch") return;
    const [r0, c0] = at.get(b0), before = new Map(picked), on = !picked.has(key(b0.dataset.a, b0.dataset.b)), stop = new AbortController();
    let last = `${r0},${c0}`;
    const put = m => { picked.clear(); for (const [k, v] of m) picked.set(k, v); };
    const end = () => { stop.abort(); table.classList.remove("dragging"); };
    const opt = {signal: stop.signal};
    table.classList.add("dragging");
    window.addEventListener("pointermove", e => {
      if (!(e.buttons & 1) || !table.isConnected) { end(); return; }     // 窓の外で離したとき、表が描き直されたとき
      const td = e.target.closest?.("table.cross tbody td");
      if (!td || !table.contains(td) || td.cellIndex < 2) return;        // 見出しや表の外では、最後のマスのまま
      const r = td.parentElement.rowIndex, c = td.cellIndex;
      if (last === `${r},${c}`) return;
      last = `${r},${c}`; dragged = true;
      const [r1, r2, c1, c2] = [Math.min(r0, r), Math.max(r0, r), Math.min(c0, c), Math.max(c0, c)], next = new Map(before);
      for (const [b, [y, x]] of at) {
        if (y < r1 || y > r2 || x < c1 || x > c2) continue;
        const k = key(b.dataset.a, b.dataset.b);
        if (!on) next.delete(k); else if (!next.has(k)) next.set(k, [b.dataset.a, b.dataset.b]);
      }
      put(next); mark();
    }, opt);
    window.addEventListener("pointerup", end, opt);
    window.addEventListener("pointercancel", end, opt);
    window.addEventListener("keydown", e => { if (e.key === "Escape") { end(); dragged = true; put(before); mark(); } }, opt);   // 取りやめて、始める前に戻す
  };
  q(".x-clear").onclick = () => { picked.clear(); mark(); };
  q(".x-go").onclick = () => ratePairsDialog(models, R, cond, picked);
  q(".x-mode").onchange = ev => { store.set("crossMode", ev.target.value); drawCross(el, R, cond, models, picked); };
  mark();
}
// 表の名前(強さの記録での名前)→ モデルの id。ランダム打ちは名前のまま。ファイルがないモデルは undefined
function crossIds(models, cond) {
  const ids = new Map(models.map(m => [m.rating_id, m.id])), rnd = `random${parseCond(cond).level}`;
  return n => n === rnd ? rnd : ids.get(n);
}
// 対戦結果の表で選んだ組を、まとめて対局させる設定欄。条件は、表に表示中のもの
function ratePairsDialog(models, R, cond, picked) {
  const box = $("#rate-box"), cores = ENV?.logical_cores || 8, c = parseCond(cond), idOf = crossIds(models, cond);
  box.innerHTML = `<div class="card dialog x-dlg"><h3>選んだ組の強さを測る(レーティング計測) <button type="button" class="close" aria-label="閉じる">×</button></h3>
    <p>対局の条件: ${esc(fmtCond(cond || STD_COND))}${(cond || STD_COND) === STD_COND ? "(標準)" : ""}</p>
    <p class="x-sum"></p><ul class="x-pairs"></ul><p class="x-apart warn"></p><p class="x-fast"></p>
    <p>全部の組の局を 1 つの列に並べ、空いたスレッドから順に打ちます。<span class="r-last"></span>途中で止めても続きから再開できます。強さは、全部の組が終わってからまとめて計算し直します。</p>
    <label>スレッド数 <input class="r-th" type="number" min="1" max="${cores}" value="${cores}"></label>
    <span class="muted r-mem"></span> <button class="primary r-go">計測を開始</button></div>`;
  const q = s => box.querySelector(s), dlg = q(".x-dlg");
  q(".close").onclick = () => (box.innerHTML = "");
  const mem = () => (q(".r-mem").textContent = `必要メモリの目安 約 ${fmtBytes(RATE_MEM(q(".r-th").value))}`);
  q(".r-th").oninput = mem; mem();
  dlg.refresh = () => {
    const ps = [...picked.values()];
    q(".x-sum").textContent = ps.length ? `次の ${ps.length} 組、全部で ${fmtInt(ps.length * 2 * c.openings)} 局(1 組 ${fmtInt(2 * c.openings)} 局)を対局させます。表のマスを押すと、組を増やしたり減らしたりできます。` : "表の「—」のマスを押して、対局させる組を選んでください。";
    q(".x-pairs").innerHTML = ps.map(([a, b]) => `<li>${esc(a)} 対 ${esc(b)}</li>`).join("");
    // 選んだ組を打ち終わっても、強さが出ているモデルと対局でつながらないモデル(強さを比べられない)
    const known = new Set(R.table.map(x => x.model));
    for (let grow = known.size > 0; grow;) { grow = false; for (const [a, b] of ps) if (known.has(a) !== known.has(b)) { known.add(a); known.add(b); grow = true; } }
    const apart = known.size ? [...new Set(ps.flat())].filter(n => !known.has(n)) : [];
    q(".x-apart").textContent = apart.length ? `${apart.join("、")} は、強さが出ているモデルと対局でつながらないので、ほかのモデルとは強さを比べられません。比べたいときは、強さが出ているモデルとの組も選んでください。` : "";
    q(".x-fast").textContent = fastNotes(models, [...new Set(ps.flat())].map(idOf), c);
    q(".r-go").disabled = !ps.length;
  };
  dlg.refresh();
  lastRate(q(".r-last"));
  q(".r-go").onclick = ev => busy(ev.currentTarget, async () => {
    const threads = +q(".r-th").value;
    if (!Number.isInteger(threads) || threads < 1 || threads > cores) { toast(`スレッド数は 1〜${cores} の整数で指定してください`); return; }
    try {
      if (!(await confirmStart(threads, RATE_MEM(threads)))) return;
      const r = await api("POST", "rate", {pairs: [...picked.values()].map(p => p.map(idOf)), threads, level: c.level, solve_turn: c.solve, open_moves: c.moves});
      ok("強さの計測を開始しました"); location.hash = "#jobs/" + r.id;
    } catch (e) { toast(e.message); }
  });
  reveal(box);
}

// ---- 速さの比較
const fmtRatio = r => `${r >= 10 ? r.toFixed(0) : r >= 0.1 ? r.toFixed(1) : r.toFixed(2)} 倍`;
const fmtSec = s => `${s >= 10 ? s.toFixed(0) : s >= 1 ? s.toFixed(1) : s.toFixed(2)} 秒`;
const SPEED_PHASES = [["open", "18 手目まで"], ["mid", "19〜26"], ["late", "27〜34"], ["end", "35 手目から"]];
function drawSpeed(el, models, speed) {
  if (!speed) { el.innerHTML = '<h3>速さの比較</h3><p class="muted">速さを測るには、サーバー(devui/server.py)を起動し直してください</p>'; return; }
  const ref = speed.condition.reference;
  const rows = models.filter(m => speed.latest[m.id]).map(m => ({m, ...speed.latest[m.id]})).sort((a, b) => b.ratio - a.ratio);
  const max = Math.max(1, ...rows.map(r => r.ratio));
  el.innerHTML = `<h3>速さの比較 <span class="muted">(教師データ作成 1 局分の計算時間。基準 = ${esc(ref)})</span></h3>
    ${rows.length ? `<div class="tscroll"><table data-cols="speed"><thead><tr><th>モデル</th><th>速さ(基準の何倍)</th><th class="num">対局による幅</th><th class="num">真ん中の局<br>での倍率</th><th class="num">1 局の<br>計算時間</th>${SPEED_PHASES.map(([, l]) => `<th class="num">うち<br>${l}</th>`).join("")}<th class="num">1 局で読む<br>局面の数</th><th class="num">1 秒に読む<br>局面の数</th><th>読みの深さ</th><th>測定日時</th></tr></thead><tbody>${rows.map(r =>
      `<tr><td>${esc(r.m.id)}${fastTag(r.m)}</td><td><div class="ratio"><span class="rbar" style="width:${(120 * r.ratio / max).toFixed(1)}px"></span><b>${r.m.id === ref ? "1(基準)" : fmtRatio(r.ratio)}</b></div></td>
        <td class="num">${r.ratio_lo == null ? "—" : `${r.ratio_lo.toFixed(1)}〜${r.ratio_hi.toFixed(1)}`}</td><td class="num">${r.ratio_median == null ? "—" : fmtRatio(r.ratio_median)}</td><td class="num">${fmtSec(r.sec_per_game)}</td>${SPEED_PHASES.map(([k]) => `<td class="num">${fmtSec(r.phase_sec[k])}</td>`).join("")}
        <td class="num">${fmtInt(Math.round(r.nodes_per_game / 1e4))} 万</td><td class="num">${fmtInt(Math.round(r.nodes_per_sec / 1e4))} 万</td><td class="muted small depth">${esc(fmtDepth(r.depth_stages))}</td><td>${esc(fmtTime(r.measured))}</td></tr>`).join("")}</tbody></table></div>`
      : '<p class="muted">まだ速さを測っていません。</p>'}
    <p><button id="speed-go">速さを測る…</button></p>
    <details class="help"><summary>速さの測り方</summary><dl class="kv"><dt>測るもの</dt><dd>記録済みの同じ ${fmtInt(speed.games)} 局の全部の手番を、各モデルに読み直させたときの計算時間。モデルどうしを対局させて測ると、1 局ごとの時間の差が大きすぎて比べられないため、同じ局面を使います(時間の内訳のほかに、1 局ごとの準備の時間が少しあります)</dd>
      <dt>読みの深さ</dt><dd>${esc(fmtDepth(speed.condition.standard_stages))}。高速版だけは、それぞれの「勧める読みの深さ」で測ります</dd>
      <dt>比べ方</dt><dd>毎回、基準のモデルも一緒に測り、その何倍速いかで比べます。同じ局を同じコアで続けて読ませ、実際に使った CPU 時間を数えるので、ほかの処理が動いていても倍率はほとんど変わりません。時間そのものは PC が混んでいると延びるので、基準のモデルがいちばん速く終わった回に合わせて換算した値を表示しています</dd>
      <dt>対局による幅</dt><dd>測る対局を選び直したときに倍率が動く範囲(およそ 95 %)。1 局の時間は一部の長い局に偏るので、幅は広めに出ます。幅が 1 倍をまたぐときは、基準より速いとも遅いとも言えません</dd>
      <dt>真ん中の局での倍率</dt><dd>局ごとに倍率を出して並べたときの真ん中の値。長い局の影響を受けません</dd>
      <dt>1 秒に読む局面の数</dt><dd>評価関数の計算の軽さの目安です。これが同じでも、読む局面の数が減れば速くなります</dd></dl></details>`;
  $("#speed-go").onclick = () => speedDialog(models, speed, []);
}

// 速さの計測の設定欄。強さの計測と同じ場所に出す
function speedDialog(models, speed, picked) {
  const box = $("#rate-box"), ref = speed.condition.reference, cores = ENV?.logical_cores || 8;
  const others = models.filter(m => m.id !== ref);
  box.innerHTML = `<div class="card dialog"><h3>速さを測る <button type="button" class="close" aria-label="閉じる">×</button></h3>
    <p>記録済みの同じ ${fmtInt(speed.games)} 局を読み直させて、基準のモデル <b>${esc(ref)}</b> の何倍速いかを測ります。基準のモデルはいつも一緒に測ります。</p>
    <p><button type="button" class="small s-all">すべて選ぶ</button> <button type="button" class="small s-none">すべて外す</button></p>
    <div class="dslist s-ms" role="group" aria-label="速さを測るモデル">${others.map(m => `<label><input type="checkbox" value="${esc(m.id)}" ${picked.includes(m.id) ? "checked" : ""}><span>${esc(m.id)}${fastTag(m)}</span><span class="num muted">${speed.latest[m.id] ? fmtRatio(speed.latest[m.id].ratio) : "未計測"}</span><span></span></label>`).join("")}</div>
    <p class="s-est muted"></p>
    <label>スレッド数 <input class="s-th" type="number" min="1" max="${cores}" value="${Math.min(4, cores)}"></label> <span class="muted">CPU の速いコアの数まで使います。多いほど早く終わり、倍率は変わりません</span>
    <p><button class="primary s-go">計測を開始</button></p></div>`;
  const q = x => box.querySelector(x), ids = () => [...box.querySelectorAll(".s-ms input:checked")].map(i => i.value);
  q(".close").onclick = () => (box.innerHTML = "");
  // 所要時間の目安: 測ったことのあるモデルはその時間、無ければ基準と同じとみなす
  const est = () => {
    const r = speed.latest[ref], th = +q(".s-th").value;
    q(".s-est").textContent = !r || !(th >= 1) ? "所要時間の目安: 4 スレッドなら、モデル 1 つにつき 10〜20 秒(ほかの処理が動いていると長くなります)"
      : `所要時間の目安: 約 ${fmtDur([ref, ...ids()].reduce((a, i) => a + (speed.latest[i] || r).sec_per_game, 0) * speed.games / th)}(ほかの処理が動いていると長くなります)`;
  };
  box.querySelector(".dialog").oninput = est; est();
  const checkAll = on => { box.querySelectorAll(".s-ms input").forEach(i => i.checked = on); est(); };
  q(".s-all").onclick = () => checkAll(true);
  q(".s-none").onclick = () => checkAll(false);
  q(".s-go").onclick = ev => busy(ev.currentTarget, async () => {
    const threads = +q(".s-th").value, ms = ids();
    if (!Number.isInteger(threads) || threads < 1 || threads > cores) { toast(`スレッド数は 1〜${cores} の整数で指定してください`); return; }
    try {
      if (!(await confirmStart(threads, playMem(threads, others.some(m => ms.includes(m.id) && solverFrom(m.fast)))))) return;
      const r = await api("POST", "speed", {models: ms.length ? ms : [ref], threads});
      ok("速さの計測を開始しました"); location.hash = "#jobs/" + r.id;
    } catch (e) { toast(e.message); }
  });
  reveal(box);
}

const FAST_DESC = "高速版。元のモデル(ほかのどの種類でもよい)と同じ重みのまま、読み方だけを変えて速くしたもの。読み方は作るときに選べ、手を省く設定では読みは厳密ではなくなる(読み切りで決まる勝敗は厳密)";
const FAST_PRESET = {rec: "推奨", speed: "速さ優先", exact: "厳密なまま", custom: "個別の設定"};
const fastTag = m => m.fast ? ` <span class="tag fast" title="${esc(FAST_DESC)}">高速版</span>` : "";
// .fast ファイルの書き方("3 4 2"、使わないものは "off")→ 画面と API で使う設定の形(devui_lib/fast.py と同じ)
function fastSettings(f) {
  const v = k => f[k] && f[k] !== "off" ? f[k].split(" ").map(Number) : null;
  return {lmr: v("lmr"), top: v("top"), cut: v("cut"), order: v("order")?.[0] ?? null, solver: solverFrom(f), depth_plus: +f.depth_plus, stages: f.stages.split(",").map(x => x.split(":").map(Number))};
}
// 読み切りの探索器 v3 を使い始める手(.fast の "solver v3 27")。使わないモデルと、高速版でないモデルは null
const solverFrom = f => f?.solver && f.solver !== "off" ? +f.solver.split(" ")[1] : null;
const fastPreset = f => (FAST_PRESET[f.preset] || "個別の設定") + (solverFrom(f) ? ` + 探索器 v3(${solverFrom(f)} 手目から)` : "");
// 対局のプログラムが使うメモリの目安(devui_lib/jobs.py の _play_mem と同じ)。solver = 読み切りの探索器を使うか
const playMem = (threads, solver) => (threads * (solver ? 165 : 130) + (solver ? 55 : 0)) * 1024 ** 2;
// 設定の内容を、1 行 1 項目の文にする
function fastMethods(s) {
  const l = [];
  if (s.lmr) l.push(`見込みの薄い手を浅く読む: 先頭の ${s.lmr[1]} 手より後の手は ${s.lmr[2]} 手浅く読み、良さそうなら通常の深さで読み直す(残り ${s.lmr[0]} 手以上のとき)`);
  if (s.cut) l.push(`結果がほぼ見えた局面は読まない: 残り ${s.cut[0]} 手以下で、今の評価値から結果が見込めるとき(見込みの幅は標準偏差の ${s.cut[1]} 倍)`);
  if (s.top) l.push(`先頭の手だけを読む: 先頭の ${s.top[1]} 手だけを読み、残りは読まない(残り ${s.top[0]} 手以上のとき)`);
  if (s.order) l.push(`評価の良い順に並べてから読む(残り ${s.order} 手以上のとき)`);
  l.push(l.length ? "勝敗を読み切る手番では、どれも使わない(読み切りの結果は厳密)" : "手は省かない(値は厳密なまま)");
  if (s.solver) l.push(`${s.solver} 手目からは、読み切りの探索器 v3 で勝ち・引き分け・負けを決める: 決まった手番では、評価値ではなく勝敗で手を選び、勝敗(確定値)を記録する。決まらなければ、上の読み方で打つ`);
  return l;
}
const fastRate = (plus, level = 8) => `${Math.max(2, level + plus)} 手読み(${plus ? `ほかのモデルより ${Math.abs(plus)} 手${plus > 0 ? "深い" : "浅い"}` : "ほかのモデルと同じ"})`;

// モデルの詳細のうち、高速版についての欄
function fastSection(m, models) {
  if (m.fast) {
    const s = fastSettings(m.fast);
    return `<h3>高速版の内容</h3><dl class="kv"><dt>元のモデル</dt><dd>${models.some(x => x.id === m.fast.base_id) ? `<button type="button" class="link" data-open="${esc(m.fast.base_id)}">${esc(m.fast.base_id)}</button>` : esc(m.fast.base_id)}(重みは同じ)</dd>
      <dt>設定</dt><dd>${esc(fastPreset(m.fast))}</dd><dt>速くする方法</dt><dd>${esc(fastMethods(s).join("\n"))}</dd>
      <dt>勧める読みの深さ</dt><dd>${esc(fmtDepth(m.fast.stages))}(教師データ作成で選べます)</dd>
      <dt>強さの計測</dt><dd>標準の条件では、${esc(fastRate(s.depth_plus))}で打つ。35 手目の勝敗の判定はほかのモデルと同じ</dd></dl>`;
  }
  if (m.is_release) return "";
  const fs = models.filter(x => x.fast?.base_id === m.id);
  return `<h3>高速版</h3><p class="muted">同じ重みのまま、読み方を変えて計算を速くしたモデルを作れます。強さと速さを測ったり、教師データ作成で選んだりできます。設定を変えて、いくつでも作れます。</p>
    ${fs.length ? `<p>このモデルの高速版: ${fs.map(f => `<button type="button" class="link" data-open="${esc(f.id)}">${esc(f.id)}</button>(${esc(fastPreset(f.fast))})`).join("、")}</p>` : ""}
    <p><button type="button" id="fast-new">高速版を作る…</button></p><div id="fast-form"></div>`;
}

// 高速版を作る欄。プリセットを選ぶか、「自分で設定する」で 1 つずつ決める
async function fastForm(box, m, models, open) {
  const {presets, default: def, level} = await api("GET", "fast/presets");
  let key = def, named = false;
  let cur = copy(presets.find(p => p.key === key).settings);   // 「自分で設定する」の欄は、直前に選んでいた組の値から始める
  const solver = () => q("#f-sv").checked ? Number(q("#f-svt").value) : null;   // 読み切りの探索器を使い始める手。使わなければ null
  const full = () => ({...cur, solver: solver()});
  const used = new Set(models.filter(x => x.fast).map(x => x.stem.toLowerCase()));
  const suggest = () => {
    const b = (m.stem.replace(/[^A-Za-z0-9_]/g, "_") + (key === def ? "" : "_" + key) + (solver() ? "_s" + solver() : "")).slice(0, 56);
    let n = b;
    for (let k = 2; used.has(n.toLowerCase()); k++) n = `${b}_${k}`;
    return n;
  };
  const num = (k, v, lo, hi, step = 1) => `<input type="number" data-f="${k}" value="${v}" min="${lo}" max="${hi}" step="${step}">`;
  const row = (k, on, label, body, desc) => `<div class="fopt"><label><input type="checkbox" data-on="${k}" ${on ? "checked" : ""}> <b>${label}</b></label><div class="fbody">${body}<span class="muted small">${desc}</span></div></div>`;
  box.innerHTML = `<div class="filebox"><fieldset class="fpre"><legend>速くする方法</legend>
      ${[...presets, {key: "custom", label: "自分で設定する", desc: "速くする方法を 1 つずつ選び、どこまで省くかを決めます"}].map(p =>
        `<label><input type="radio" name="fpre" value="${p.key}" ${p.key === key ? "checked" : ""}> <b>${esc(p.label)}</b> <span class="muted">${esc(p.desc)}</span></label>`).join("")}</fieldset>
    <div class="fopt"><label><input type="checkbox" id="f-sv"> <b>終盤の勝ち・引き分け・負けを、読み切りの探索器 v3 で決める</b></label><div class="fbody"><label><input type="number" id="f-svt" min="20" max="60" required> 手目から</label>
      <span class="muted small">教師データ作成が速くなります。決まった手番の値は、評価値ではなく勝敗(確定値)になり、打つ手も変わるので、使わないモデルとは別の名前にしてください。強さの計測で打つ手にも使います</span></div></div>
    <div id="f-conf"></div>
    <p><label>名前 fast-<input type="text" id="f-name" maxlength="60" size="28" pattern="[A-Za-z0-9_]{1,60}" required></label> <span class="muted">半角の英数字と _ が使えます。weights/fast/ にこの名前のファイルを作ります</span></p>
    <p class="err" id="f-err"></p>
    <p><button type="button" class="primary" id="f-go">高速版を作る</button> <button type="button" id="f-cancel">やめる</button> <span class="muted">数秒〜数十秒で終わります(初回はプログラムの準備にもう 1 分ほどかかります)</span></p></div>`;
  const q = s => box.querySelector(s);
  const name = () => q("#f-name").value.trim();
  // 使わない方法の欄にも値を残しておき、もう一度選んだときに戻す
  const vals = () => ({lmr: [3, 4, 2], cut: [4, 2], top: [3, 6], order: 3, ...Object.fromEntries(Object.entries(cur).filter(([, v]) => v != null))});
  let err = "";
  function check() {
    const st = checkStages(cur.stages);
    if (q("#f-stg")) markStages(q("#f-stg"), st);
    const bad = [...box.querySelectorAll("#f-conf .fopt")].filter(d => d.querySelector("[data-on]").checked)
      .flatMap(d => [...d.querySelectorAll("input[data-f]")]).find(i => !i.checkValidity() || i.value === "");
    const sv = q("#f-svt");
    err = bad ? `${bad.closest(".fopt").querySelector("b").textContent}: ${bad.min}〜${bad.max} の${bad.step === "1" ? "整数" : "数"}にしてください`
      : solver() != null && !sv.checkValidity() ? `探索器 v3 を使い始める手: ${sv.min}〜${sv.max} の整数にしてください`
      : cur.lmr && cur.lmr[0] <= cur.lmr[2] ? `見込みの薄い手を浅く読む: ${cur.lmr[2]} 手浅くするときは、残りの手数を ${cur.lmr[2] + 1} 手以上にしてください`
      : st ? st.msg : !NAME_RE.test(name()) ? "名前は半角の英数字と _ で、1〜60 文字にしてください"
      : used.has(name().toLowerCase()) ? `高速版 fast-${name()} はすでにあります。別の名前にしてください` : "";
    q("#f-err").textContent = err;
  }
  function conf() {
    const el = q("#f-conf");
    if (key !== "custom") {
      el.innerHTML = `<dl class="kv"><dt>内容</dt><dd>${esc(fastMethods(full()).join("\n"))}</dd><dt>勧める読みの深さ</dt><dd>${esc(fmtDepth(cur.stages.map(x => x.join(":")).join(",")))}(教師データ作成で選べます)</dd><dt>強さの計測</dt><dd>標準の条件では、${esc(fastRate(cur.depth_plus))}</dd></dl>`;
      return;
    }
    const v = vals();
    el.innerHTML = row("lmr", cur.lmr, "見込みの薄い手を浅く読む", `先頭の ${num("lmr.1", v.lmr[1], 1, 15)} 手より後の手を <select data-f="lmr.2">${[2, 4, 6].map(x => `<option ${x === v.lmr[2] ? "selected" : ""}>${x}</option>`).join("")}</select> 手浅く読む(残り ${num("lmr.0", v.lmr[0], 1, 30)} 手以上のとき) `,
        "浅く読んで良さそうなら、通常の深さで読み直します。先頭の手の数を減らすほど速くなり、見落としが増えます")
      + row("cut", cur.cut, "結果がほぼ見えた局面は読まない", `残り ${num("cut.0", v.cut[0], 1, 6)} 手以下で、見込みの幅を標準偏差の ${num("cut.1", v.cut[1], .5, 10, .1)} 倍にする `,
        "今の評価値から幅を見込んでも結果が変わらない局面を、読まずに済ませます。倍率を小さくするほど速くなり、間違いが増えます")
      + row("top", cur.top, "先頭の手だけを読む", `先頭の ${num("top.1", v.top[1], 1, 15)} 手だけを読む(残り ${num("top.0", v.top[0], 1, 30)} 手以上のとき) `,
        "残りの手はまったく読みません。最善手そのものを見落とすことがあるので、推奨の設定では使っていません")
      + row("order", cur.order, "評価の良い順に並べてから読む", `残り ${num("order", v.order, 1, 30)} 手以上のとき `,
        "上の「浅く読む」「先頭の手だけ」を使うときは、良い手が先頭に来るように、これも使ってください")
      + `<p><label>強さの計測で読む手数(標準の条件のとき) <select id="f-plus">${[-4, -2, 0, 2, 4, 6, 8].map(x => `<option value="${x}" ${x === cur.depth_plus ? "selected" : ""}>${level + x} 手読み${x ? "" : "(ほかのモデルと同じ)"}</option>`).join("")}</select></label></p>
        <p class="muted">教師データ作成で勧める読みの深さ(教師データを作るときに変えられます。速さもこの深さで測ります)。読み切りを始める手を遅らせるほど速くなります</p>
        <table class="stages"><thead><tr><th>何手目から</th><th>深さ</th><th>読む手数</th><th></th></tr></thead><tbody id="f-stg"></tbody></table><button type="button" id="f-addst">段階を追加</button>`;
    el.querySelectorAll("[data-on]").forEach(c => c.onchange = () => { const k = c.dataset.on; cur[k] = c.checked ? vals()[k] : null; read(); });
    el.querySelectorAll("[data-f]").forEach(i => i.oninput = read);
    q("#f-plus").onchange = () => { cur.depth_plus = +q("#f-plus").value; };
    stageEditor(q("#f-stg"), q("#f-addst"), () => cur.stages, check)();
  }
  // 使う方法の欄だけを設定に写す
  function read() {
    const g = k => Number(q(`[data-f="${k}"]`).value), on = k => q(`[data-on="${k}"]`).checked;
    cur.lmr = on("lmr") ? [g("lmr.0"), g("lmr.1"), g("lmr.2")] : null;
    cur.cut = on("cut") ? [g("cut.0"), g("cut.1")] : null;
    cur.top = on("top") ? [g("top.0"), g("top.1")] : null;
    cur.order = on("order") ? g("order") : null;
    check();
  }
  box.querySelectorAll("input[name=fpre]").forEach(r => r.onchange = () => {
    key = r.value;
    if (key !== "custom") { cur = copy(presets.find(p => p.key === key).settings); showSolver(); }
    if (!named) q("#f-name").value = suggest();
    conf(); check();
  });
  const showSolver = () => { q("#f-sv").checked = cur.solver != null; q("#f-svt").value = cur.solver ?? 27; };
  q("#f-sv").onchange = q("#f-svt").oninput = () => {
    if (!named) q("#f-name").value = suggest();
    if (key !== "custom") conf();
    check();
  };
  q("#f-name").oninput = () => { named = true; check(); };
  q("#f-cancel").onclick = () => (box.innerHTML = "");
  q("#f-go").onclick = ev => busy(ev.currentTarget, async () => {
    check();
    if (err) { toast(err); return; }
    const b = q("#f-go"); b.textContent = "作っています…";
    try { const r = await api("POST", "fast", {model: m.id, name: name(), settings: full()}); ok(`高速版 ${r.id} を作りました`); open(r.id); }
    catch (e) { b.textContent = "高速版を作る"; toast(e.message); }
  });
  showSolver();
  q("#f-name").value = suggest();
  conf(); check(); reveal(box);
}

function drawModelDetail(m, R, models, cond, speed, reload) {
  const vs = R.vs[m.rating_id] || [];
  const vsRows = vs.map(v => `<tr><td>${esc(v.opponent)}</td><td class="num">${fmtWL(addWL(v.first, v.second))}</td><td class="num">${fmtWL(v.first)}</td><td class="num">${fmtWL(v.second)}</td><td class="num">${fmtScore(addWL(v.first, v.second))}</td><td>${esc(fmtTime(v.completed))}</td></tr>`).join("");
  const tr = m.meta?.training;
  const man = m.meta?.manual || {};
  const f = (k, label, ph = "") => `<label>${label} <input type="text" data-k="${k}" value="${esc(man[k] || "")}" placeholder="${ph ? "例: " + esc(ph) : ""}" size="28"></label>`;
  $("#detail").innerHTML = `<div class="card"><h3>${m.release ? `<span class="relname" title="リリース名">${esc(m.release.name)}</span> ` : ""}${esc(m.id)}${fastTag(m)} <span class="muted">${esc(m.path)}</span></h3>
    <p class="muted">対局画面での表示名: ${esc(m.internal_name || "—")}${m.meta?.previous_names?.length ? `・前のモデル名: ${esc(m.meta.previous_names.join("、"))}` : ""} <button type="button" id="ren-btn">モデル名を変える…</button></p><div id="ren-form"></div>
    <div class="row"><div class="fit"><h3>相手ごとの勝敗 <span class="muted">(勝-負-引き分け。${esc(fmtCond(cond))})</span></h3>
      ${vs.length ? `<div class="tscroll"><table data-cols="vs"><thead><tr><th>相手</th><th class="num">合計</th><th class="num">先手のとき</th><th class="num">後手のとき</th><th class="num">勝率(引き分け = 0.5 勝)</th><th>記録日時</th></tr></thead><tbody>${vsRows}</tbody></table></div>` : '<p class="muted">この条件の対局はありません</p>'}
      </div><div class="fit"><h3>強さの推移 <span class="muted">(線 = 強さ μ、薄い帯 = 誤差の範囲 ±3σ)</span></h3><p class="muted small">計測のたびに全モデルの対局から計算し直すので、モデルが同じでも値は動きます</p><div id="hist"></div></div></div>
    ${fastSection(m, models)}
    ${m.fast ? "" : `<h3>学習の記録</h3><dl class="kv">${tr ? `<dt>教師データ</dt><dd>${esc(dsDetail(tr))}</dd>
      <dt>学習の設定</dt><dd>${esc(fmtSetting("params", tr.settings))}${tr.trials ? `、${PARAM_INFO.trials[0]} ${tr.trials}` : ""}</dd>` : ""}
      <dt>損失</dt><dd class="rich">${m.loss ? lossTable(m.loss) + kindTag(m.loss_kind) : UNK}</dd>
      ${tr ? `<dt>所要時間</dt><dd>${fmtDur(tr.elapsed_sec)}(${tr.threads} スレッド)</dd><dt>プログラム</dt><dd>${esc(tr.program)}</dd><dt>コードの版(git)</dt><dd>${esc(fmtGit(tr.git))}</dd><dt>ビルド設定</dt><dd>${esc(tr.build_flags)}</dd>` : ""}</dl>
      ${tr ? "" : '<p class="muted">この画面で学習したモデルではないため、設定などの記録はありません。分かる項目は下の欄に入力できます。</p>'}`}
    ${releaseSection(m)}
    <h3>自分で記入する <span class="muted">(任意。記録がない項目を補うためのメモです。一覧には「手入力」と付けて表示し、モデルのファイルは変わりません)</span></h3><div id="manual">${f("created", "作成日時")}${m.fast ? "" : f("dataset", "学習に使った教師データ(データ一覧の名前。2 つ以上は , で区切る)", "ver8_1, ver8_2") + f("loss", "学習時の損失")}${f("note", "メモ")}
      <button id="save-manual">保存</button></div>
    <p><button id="rate-btn">このモデルの強さを測る…</button> <button id="speed-btn" ${speed ? "" : "disabled"}>このモデルの速さを測る…</button></p></div>`;
  const h = R.history[m.rating_id] || [];
  if (h.length) {
    const t = h.map(r => Date.parse(r.computed.replace(" ", "T")));
    lineChart($("#hist"), [{name: "μ", color: "var(--series-1)", points: h.map((r, i) => [t[i], r.mu]),
      band: h.map((r, i) => [t[i], r.mu - 3 * r.sigma, r.mu + 3 * r.sigma]), markers: true,
      extra: p => { const r = h[t.indexOf(p[0])]; return r ? `(σ ${r.sigma.toFixed(3)}、Elo ${r.elo?.toFixed(0) ?? "—"}、${fmtInt(r.games)} 局)` : ""; }}],
      {width: 520, height: 220, fmtY: v => v.toFixed(2),
       // 記録が 2 日以内に収まるときは時刻まで出す(同じ日付ばかり並ばないように)
       fmtX: v => (t[t.length - 1] - t[0] < 2 * 86400e3 ? new Date(v).toLocaleString("ja-JP", {month: "numeric", day: "numeric", hour: "2-digit", minute: "2-digit"}) : new Date(v).toLocaleDateString("ja-JP"))});
  } else $("#hist").innerHTML = '<p class="muted">まだ強さを測っていません</p>';
  $("#save-manual").onclick = ev => busy(ev.currentTarget, async () => {
    const body = {};
    $("#manual").querySelectorAll("input").forEach(i => body[i.dataset.k] = i.value);
    try { await api("PUT", "meta/models/" + encodeURIComponent(m.id), body); ok("保存しました"); reload(); } catch (e) { toast(e.message); }
  });
  $("#rate-btn").onclick = () => rateDialog(models, m.id);
  $("#speed-btn").onclick = () => speedDialog(models, speed, [m.id]);
  const open = id => { store.set("modelSel", id); reload(); };
  $("#detail").querySelectorAll("button[data-open]").forEach(b => b.onclick = () => open(b.dataset.open));
  if ($("#fast-new")) $("#fast-new").onclick = ev => busy(ev.currentTarget, () => fastForm($("#fast-form"), m, models, open).catch(e => toast(e.message)));
  if ($("#ren-btn")) $("#ren-btn").onclick = () => renameForm($("#ren-form"), m, models, open);
  if ($("#rel-new")) $("#rel-new").onclick = () => releaseForm($("#rel-form"), m, models, reload);
  if ($("#rel-edit")) $("#rel-edit").onclick = () => releaseForm($("#rel-form"), m, models, reload, m.release);
  if ($("#rel-cancel")) $("#rel-cancel").onclick = ev => busy(ev.currentTarget, async () => {
    if (!confirm(`リリース ${m.release.name} を取り消します。${relFiles(m.release).join("、")} と、リリースの一覧の記録を消します(内部のモデル ${m.id} は変わりません)。よろしいですか?`)) return;
    try { await api("POST", "release/cancel", {name: m.release.name}); ok(`リリース ${m.release.name} を取り消しました`); reload(); } catch (e) { toast(e.message); }
  });
}

// ---- モデル名の変更。サーバー側は devui_lib/rename.py(変えられない場合の検査もそちら)
function renameForm(box, m, models, open) {
  const used = new Map(models.filter(x => x.id !== m.id).map(x => [x.id.toLowerCase(), x.id]));
  const kids = models.filter(x => x.fast?.base_id === m.id).map(x => x.id);
  box.innerHTML = `<div class="filebox"><p><label>新しいモデル名 ${esc(m.type)}- <input type="text" id="n-name" maxlength="60" size="32" value="${esc(m.stem)}"></label> <span class="muted">半角の英数字と _ が使えます。種類(${esc(m.type)})は変えられません</span></p>
    <p class="muted">重みのファイル名と、対局の記録・強さと速さの記録・教師データやリリースの記録に出てくる名前を、まとめて新しい名前にします。強さや速さの値、重みの中身、対局画面での表示名${m.release ? "、リリース名" : ""}は変わりません。${kids.length ? `このモデルから作った高速版(${esc(kids.join("、"))})の名前はそのままで、元の重みの指定だけを直します。` : ""}</p>
    <p class="err" id="n-err"></p><p><button type="button" class="primary" id="n-go">名前を変える</button> <button type="button" id="n-cancel">やめる</button></p></div>`;
  const q = s => box.querySelector(s), name = () => q("#n-name").value.trim();
  const check = () => {
    const n = name(), id = `${m.type}-${n}`, dup = used.get(id.toLowerCase());
    return q("#n-err").textContent = !NAME_RE.test(n) ? "モデル名は半角の英数字と _ で、1〜60 文字にしてください" : dup ? `${dup} はすでにあります。別の名前にしてください` : "";
  };
  q("#n-name").oninput = check;
  q("#n-cancel").onclick = () => (box.innerHTML = "");
  const go = () => busy(q("#n-go"), async () => {
    const err = check() || (name() === m.stem ? "モデル名が変わっていません" : "");
    if (err) { toast(err); return; }
    try {
      const r = await api("POST", "models/rename", {model: m.id, new_name: name()});
      const sp = store.get("spForm", null);                 // 教師データ作成の画面で選んでいたモデル
      if (sp?.model === r.old_id) store.set("spForm", {...sp, model: r.id});
      ok(`${r.old_id} の名前を ${r.id} に変えました`);
      open(r.id);
    } catch (e) { toast(e.message); }
  });
  q("#n-go").onclick = go;
  q("#n-name").onkeydown = ev => { if (ev.key === "Enter" && !ev.isComposing) go(); };
  reveal(box); q("#n-name").focus(); q("#n-name").select();
}

// ---- リリース(公開するモデル)。サーバー側は devui_lib/release.py
// 内部のモデル(weights/plane/ など)は git に入れない。リリースすると、リリース名のコピーを weights/release/ に作り、git に入るのはそのコピーだけ
const REL_DESC = "公開するときに決めた名前。weights/release/ にこの名前のコピーがあり、git に入るのはこのコピーだけです(内部の名前のファイルは入りません)";
const PUB_DESC = "リリースの仕組みを作る前から git に入っているファイル。今の名前のまま公開しています";
const SHIPPED_DESC = "リポジトリに入っている、リリース済みのモデル。対局や計測の相手に使えますが、名前の変更と高速版の作成はできません";
const DISPLAY_RE = /^[A-Za-z0-9._+\-]+$/;
const DISPLAY_MAX = {plane: 31, fast: 40, core: 60, alpha: 60};   // devui_lib/release.py の DISPLAY_MAX と同じ
const MODEL_EXT = {plane: ".bin", core: ".txt", alpha: ".txt", fast: ".fast"};
// 高速版は、元の重みのコピーを同梱してリリースする。その拡張子(.bin = plane / .txt = core・alpha)
const fastWeightsExt = m => { const b = m.release?.weights?.path || m.fast?.base || ""; return b.slice(b.lastIndexOf(".")); };
// 表示名の上限。高速版は同梱する重みにも同じ名前を入れるので、plane などのバイナリの重みなら 31 文字(devui_lib/release.py の display_max)
const relDisplayMax = m => m.type === "fast" && fastWeightsExt(m) === ".bin" ? DISPLAY_MAX.plane : DISPLAY_MAX[m.type];
const relFiles = r => [...(r.weights ? [r.weights.path] : []), r.path];   // リリースのファイル(高速版は同梱した重みも)
// 一覧の「リリース名」の欄。決まっていなければ、リリースするボタンを出す
function releaseCell(m) {
  if (m.is_release) return `<span class="tag pub" title="${esc(SHIPPED_DESC)}">リリース済み</span>`;
  const r = m.release;
  if (r) return `<b class="relname" title="${esc(REL_DESC)}">${esc(r.name)}</b>${r.problem ? ` <span class="tag st-error" title="${esc(r.problem)}">要確認</span>` : ""} <button type="button" class="link small" data-rel="edit" data-id="${esc(m.id)}" title="リリース名と表示名を変える">変更</button>`;
  return `${m.public_in_place ? `<span class="tag pub" title="${esc(PUB_DESC)}">元の名前で公開</span> ` : ""}<button type="button" class="small" data-rel="new" data-id="${esc(m.id)}">リリースする…</button>`;
}
// モデルの詳細のうち、リリースについての欄
function releaseSection(m) {
  if (m.is_release) return `<h3>リリース</h3><p class="muted">${esc(SHIPPED_DESC)}。</p>`;
  const r = m.release;
  if (r) return `<h3>リリース</h3><dl class="kv"><dt>リリース名</dt><dd><b class="relname">${esc(r.name)}</b>${r.previous_names?.length ? ` <span class="muted">(前の名前: ${esc(r.previous_names.join("、"))})</span>` : ""}</dd>
      <dt>ファイル</dt><dd>${relFiles(r).map(p => `<code>${esc(p)}</code>`).join("\n")}\n<span class="muted">git に入るのはこのファイルです。コミットして push すると公開されます${r.weights ? "。高速版は、元の重みのコピーを同梱しています" : ""}</span></dd>
      <dt>対局画面での表示名</dt><dd>${esc(r.display_name)}</dd>
      <dt>リリースした日時</dt><dd>${esc(fmtTime(r.released))}${r.renamed ? `(${esc(fmtTime(r.renamed))} に名前を変更)` : ""}</dd>${r.problem ? `<dt>確認</dt><dd class="err">${esc(r.problem)}</dd>` : ""}</dl>
    <p><button type="button" id="rel-edit">名前を変える…</button> <button type="button" class="danger" id="rel-cancel">リリースを取り消す…</button> <span class="muted">取り消すと、リリースしたファイルを消します。push した後なら、コミットして push すると公開中のものから消えます(過去のコミットには残ります)</span></p><div id="rel-form"></div>`;
  return `<h3>リリース</h3><p class="muted">${m.public_in_place ? esc(PUB_DESC) + `(${esc(m.path)})。リリース名を付けて公開し直すこともできます(元のファイルはそのまま残ります)。`
      : `まだ公開していません。内部の重み(weights/${esc(m.type)}/)は git に入りません。リリースすると、リリース名のコピーを weights/release/ に作り、そのコピーが git に入るようになります。`}${m.fast ? "高速版は、元の重みのコピーを同梱してリリースします(元のモデルはリリースしなくてかまいません)。" : ""}</p>
    <p><button type="button" id="rel-new">リリースする…</button></p><div id="rel-form"></div>`;
}
// リリースの欄(cur を渡すと、そのリリースの名前を変える欄)。リリース名を決め、表示名(既定はリリース名の _ を . にしたもの)を確かめてから作る
function releaseForm(box, m, models, reload, cur = null) {
  const used = new Map(models.filter(x => x.release && x.id !== m.id).map(x => [x.release.name.toLowerCase(), x.id]));
  const max = relDisplayMax(m), auto = n => n.replace(/_/g, ".");
  const custom = !!cur && cur.display_name !== auto(cur.name);   // 表示名を、リリース名とは別に決めていたか
  box.innerHTML = `<div class="filebox">
    <p><label>${cur ? "新しいリリース名" : "リリース名"} <input type="text" id="r-name" maxlength="60" size="28" pattern="[A-Za-z0-9_]{1,60}" required value="${esc(cur?.name ?? "")}"></label> <span class="muted">半角の英数字と _ が使えます。公開する名前で、内部の名前(${esc(m.id)})はそのままです</span></p>
    <p><label><input type="checkbox" id="r-dn-on" ${custom ? "checked" : ""}> 対局画面での表示名を変える</label> <input type="text" id="r-dn" maxlength="${max}" size="24" value="${esc(custom ? cur.display_name : "")}" ${custom ? "" : "hidden"}> <span class="muted">変えなければ、リリース名の _ を . にしたものになります(${max} 文字まで)</span></p>
    <div id="r-files"></div><p class="err" id="r-err"></p>
    ${cur ? '<p class="muted">名前を変えると、前の名前のファイルは消えます。push した後なら、コミットして push すると公開中のものも変わります(前の名前は過去のコミットに残ります)。</p>' : ""}
    <p><button type="button" class="primary" id="r-go">${cur ? "名前を変える" : "リリースする"}</button> <button type="button" id="r-cancel">やめる</button></p></div>`;
  const q = s => box.querySelector(s);
  const name = () => q("#r-name").value.trim();
  const dn = () => q("#r-dn-on").checked ? q("#r-dn").value.trim() : auto(name());
  let err = "";
  function check() {
    const n = name(), d = dn();
    err = !NAME_RE.test(n) ? "リリース名は半角の英数字と _ で、1〜60 文字にしてください"
      : used.has(n.toLowerCase()) ? `リリース名 ${n} は ${used.get(n.toLowerCase())} で使っています。別の名前にしてください`
      : !d || !DISPLAY_RE.test(d) ? "表示名は、半角の英数字と . _ + - で入れてください"
      : d.length > max ? `${m.type} の表示名は ${max} 文字までです(「対局画面での表示名を変える」で短くしてください)`
      : cur && n === cur.name && d === cur.display_name ? "リリース名も表示名も変わっていません" : "";
    q("#r-err").textContent = err;
    const rows = !NAME_RE.test(n) ? [] : m.type !== "fast" ? [[`weights/release/${m.type}/${n}${MODEL_EXT[m.type]}`, `${m.path} のコピー。対局画面での表示名を「${d}」にします(重みは同じ)`]]
      : [[`weights/release/fast/${n}${fastWeightsExt(m)}`, `元の重み(weights/${m.fast.base})のコピー。表示名を「${d}」にします(重みは同じ)`],
         [`weights/release/fast/${n}.fast`, `${m.path} のコピー。表示名を「${d}」にし、上の重みを使うように書き換えます`]];
    q("#r-files").innerHTML = rows.length ? `<p class="muted">${cur ? `名前を変えた後のファイル(今は ${relFiles(cur).join("、")})` : "作るファイル(git に入ります)"}:</p>` + fileList(rows) : "";
  }
  q("#r-dn-on").onchange = () => { q("#r-dn").hidden = !q("#r-dn-on").checked; if (q("#r-dn-on").checked && !q("#r-dn").value) q("#r-dn").value = dn() || auto(name()); check(); };
  q("#r-name").oninput = check; q("#r-dn").oninput = check;
  q("#r-cancel").onclick = () => (box.innerHTML = "");
  q("#r-go").onclick = ev => busy(ev.currentTarget, async () => {
    check();
    if (err) { toast(err); return; }
    try {
      if (cur) {
        const r = await api("POST", "release/rename", {name: cur.name, new_name: name(), display_name: dn()});
        ok(`リリース名を ${r.name}(表示名 ${r.display_name})にしました。git でコミットして push すると公開中のものも変わります`);
      } else {
        const r = await api("POST", "release", {model: m.id, name: name(), display_name: dn()});
        ok(`リリース ${r.name} を作りました。git でコミットして push すると公開されます`);
      }
      reload();
    } catch (e) { toast(e.message); }
  });
  check(); reveal(box); q("#r-name").focus();
}

// レーティング計測の設定欄。1 つだけ出す(別のモデルで開くと置き換える)
let RATINGS = null, COND = STD_COND;   // /api/ratings の内容と、一覧に表示中の条件
// 対局の条件の選択肢。強さは条件ごとに別の表になるので、細かくは選ばせない(コマンドからは自由に指定できる)
// 定跡は、最初の何手までの全初期局面を使うかで選ぶ(/api/ratings の open_choices。3・4・5 手)
const RATE_LEVELS = [4, 6, 8, 10, 12], RATE_SOLVES = [33, 35, 37, 39, 41, 43];
const RATE_MEM = th => playMem(th, true) + 90 * 1024 ** 2;   // 勝敗の判定に、いつも読み切りの探索器 v3 を使う。90 MB は判定表(全スレッドで共有)
// 1 局の計算時間の目安(標準の 8 手読み = 1。測り方は Rating/README.md)。勝敗を読み切りの探索器 v3 で決めるので、全読みを始める手(33〜43 手目)では時間がほとんど変わらない
const RATE_COST = {4: .05, 6: .17, 8: 1, 10: 7.4, 12: 50};
const rateCost = c => RATE_COST[c.level];   // 表にない値なら undefined(時間の目安を出さない)
// 強さの計測で、初めに比べる相手にする 1 世代前と 2 世代前のモデル(id の配列。新しい順で、2 つに足りないこともある)。
// 世代 = 重み。同じ種類で、作成日時が 1 つ前と 2 つ前の重みを選び、足りなければほかの種類の、より古い重みで補う。
// 高速版は元の重みの世代に数え(同じ重みの高速版どうしは同じ世代)、相手にも、その世代のいちばん新しい高速版を選ぶ。無ければ元のモデル
const ZERO_MODEL = "plane-ver0_0_zero";   // 重みが全部 0(ランダム打ちと同じ)なので、世代に数えない
function previousGenerations(models, id) {
  const time = m => Date.parse(m.created) || 0, me = models.find(m => m.id === id);
  if (!me) return [];
  const root = models.find(m => m.id === me.fast?.base_id) ?? me;
  return models.filter(m => !m.fast && m.id !== root.id && m.id !== ZERO_MODEL && time(m) < time(root))
    .sort((a, b) => (b.type === root.type) - (a.type === root.type) || time(b) - time(a)).slice(0, 2)
    .map(g => (me.fast && models.filter(m => m.fast?.base_id === g.id).sort((a, b) => time(b) - time(a))[0] || g).id);
}
// 高速版を対局させるときの、読む手数の説明
const fastNotes = (models, ids, c) => ids.map(id => models.find(x => x.id === id)).filter(x => x?.fast)
  .map(x => `高速版の ${x.id} は、${fastRate(+x.fast.depth_plus, c.level)}で打ちます。${solverFrom(x.fast) ? `${solverFrom(x.fast)} 手目からは、探索器 v3 で勝敗が決まれば、それで手を選びます。` : ""}${c.solve} 手目の勝敗の判定はほかのモデルと同じです。${x.fast.preset === "exact" && !solverFrom(x.fast) ? "手を省かない設定なので、強さは元のモデルと同じです。" : ""}`).join("");
// 前回の強さの計測にかかった時間(所要時間の目安)
const lastRate = el => api("GET", "jobs").then(l => {
  const j = l.find(x => x.kind === "rate" && x.state === "completed");
  if (j) el.textContent = `前回(${rateWhat(j.settings)}、${(j.settings.rate_condition || STD_COND) === STD_COND ? "標準の条件" : fmtCond(j.settings.rate_condition)}、${j.threads} スレッド)は ${fmtDur(j.progress.elapsed)} かかりました。`;
}).catch(() => {});
function rateDialog(models, newId) {
  const box = $("#rate-box");
  const others = models.filter(x => x.id !== newId);
  const rid = id => models.find(x => x.id === id)?.rating_id ?? id;
  const std = parseCond(STD_COND), now = parseCond(COND);          // 初めは、一覧に表示中の条件
  const opens = RATINGS?.open_choices?.length ? RATINGS.open_choices : [{moves: std.moves, count: std.openings}];
  const openCount = m => opens.find(o => o.moves === m)?.count ?? (m === now.moves ? now.openings : NaN);
  const cores = ENV?.logical_cores || 8;
  const pick = (cls, label, list, cur, st, f) => `<label>${label} <select class="${cls}">${[...new Set([...list, cur])].sort((a, b) => a - b).map(x => `<option value="${x}" ${x === cur ? "selected" : ""}>${f(x)}${x === st ? "(標準)" : ""}</option>`).join("")}</select></label>`;
  box.innerHTML = `<div class="card dialog"><h3>強さを測る(レーティング計測): ${esc(newId)} <button type="button" class="close" aria-label="閉じる">×</button></h3>
    <h4>対局の条件</h4>
    <p>${pick("r-lv", "読む手数", RATE_LEVELS, now.level, std.level, x => `${x} 手読み`)}${pick("r-sv", "全読みを始める手", RATE_SOLVES, now.solve, std.solve, x => `${x} 手目`)}${pick("r-op", "定跡", opens.map(o => o.moves), now.moves, std.moves, x => `最初の ${x} 手(${fmtInt(openCount(x))} 通り)`)}<button type="button" class="r-std">標準に戻す</button></p>
    <p class="r-cond"></p><p class="r-new warn"></p>
    <details class="help"><summary>条件の選び方</summary><dl class="kv"><dt>読む手数</dt><dd>全読みを始める手より前に、両方のモデルが何手先まで読むか。1 局の時間のほとんどがこの読みなので、深くすると時間が大きく増え(標準の 8 手読みに比べて、10 手読みで約 7 倍、12 手読みで約 50 倍)、浅くすると早く終わります(6 手読みで約 1/6)。目安の数字はモデルの組によって変わります</dd>
      <dt>全読みを始める手</dt><dd>この手で勝敗を決めて対局を終えます。評価関数を使わない読み切りの探索器 v3 が、勝ち・引き分け・負けだけを終局まで読むので、判定は厳密です。かかる時間は、33〜43 手目のどれでもほとんど同じです。遅くすると、読み切る前の間違いが増えるので、強さの差は小さめに出ます</dd>
      <dt>定跡</dt><dd>最初の何手までの並びから対局を始めるか。その手数までの並び(回転・裏返しで同じになるものは 1 つにまとめたもの)を全部使います(${opens.map(o => `${o.moves} 手は ${fmtInt(o.count)} 通り`).join("、")})。手数が少ないほど局数が減って早く終わりますが、勝率の誤差が大きくなります</dd></dl></details>
    <h4>対局する組</h4>
    <p>比べる相手を 2 つまで選びます。初めは、1 世代前と 2 世代前のモデルです。</p>
    <p><label>比べる相手 1 <select class="r-p1"></select></label><label>比べる相手 2 <select class="r-p2"></select></label></p>
    <p>次の組を対局させ、勝敗から強さを計算します。上の組から順に始め、空いたスレッドは前の組の終わりを待たずに次の組へ進みます。</p>
    <ul class="r-pairs"></ul><p class="r-done warn"></p><p class="r-fast"></p>
    <p><b>標準の条件なら、2 組で数分です(8 スレッドのとき)。読む手数を深くすると、数時間かかることがあります。</b><span class="r-last"></span>途中で止めても続きから再開でき、すでに記録のある組は打ち直しません。</p>
    <p class="muted"><span class="r-rnd"></span>結果は Rating フォルダに記録されます。比べる相手は、強さの近いモデルにすると差が分かりやすくなります。</p>
    <label>スレッド数 <input class="r-th" type="number" min="1" max="${cores}" value="${cores}"></label>
    <span class="muted r-mem"></span> <button class="primary r-go">計測を開始</button></div>`;
  const q = s => box.querySelector(s);
  q(".close").onclick = () => (box.innerHTML = "");
  const mem = () => (q(".r-mem").textContent = `必要メモリの目安 約 ${fmtBytes(RATE_MEM(q(".r-th").value))}`);
  q(".r-th").oninput = mem; mem();
  // 選んでいる条件と、その条件で記録済みの組
  const sel = () => ({level: +q(".r-lv").value, solve: +q(".r-sv").value, moves: +q(".r-op").value, openings: openCount(+q(".r-op").value)});
  const condName = c => `L${c.level}_S${c.solve}_open${c.moves}-${c.openings}`;
  const rec = () => RATINGS?.by_condition[condName(sel())];
  const played = (a, b) => (rec()?.vs[rid(a)] || []).some(v => v.opponent === rid(b));
  const ranked = r => (r?.table || []).map(x => models.find(m => m.rating_id === x.model)?.id).filter(id => id && id !== newId);
  // 比べる相手の欄は 2 つ。値はモデルの名前、RND = ランダム打ち(読む手数で名前が変わる)、"" = なし(2 つ目だけ)
  const RND = "random", SEL = [".r-p1", ".r-p2"], prevGen = previousGenerations(models, newId);
  const chosen = [prevGen[0] ?? others[0]?.id ?? RND, prevGen[1] ?? ""];
  const oppId = v => v === RND ? `random${sel().level}` : v;   // 基準の相手も、同じ手数だけ読む
  const opps = () => chosen.filter(Boolean).map(oppId);
  function opponents() {
    const own = ranked(rec()), best = (own.length ? own : ranked(RATINGS?.by_condition[STD_COND]))[0];
    const label = id => [prevGen.includes(id) ? `${prevGen.indexOf(id) + 1} 世代前` : "", id === best ? (own.length ? "今いちばん強い" : "標準の条件でいちばん強い") : "", played(newId, oppId(id)) ? "対局済み" : ""].filter(Boolean).map(x => `(${x})`).join("");
    SEL.forEach((s, k) => {
      const opt = (v, text) => `<option value="${esc(v)}" ${v === chosen[k] ? "selected" : ""} ${v && v === chosen[1 - k] ? "disabled" : ""}>${esc(text)}</option>`;
      q(s).innerHTML = (k ? opt("", "なし(1 つ目だけと対局)") : "") + others.map(x => opt(x.id, x.id + label(x.id))).join("") + opt(RND, `${oppId(RND)}(ランダム打ち。弱いので、ふつうは選ばない)${label(RND)}`);
      q(s).value = chosen[k];
    });
  }
  function pairs() {
    const c = sel(), os = opps(), rnd = oppId(RND);
    q(".r-pairs").innerHTML = os.map(o => `<li>${esc(newId)} 対 ${esc(o)}${played(newId, o) ? ' <span class="muted">(記録済み。打ち直しません)</span>' : ""}</li>`).join("");
    // 対局でつながっていないモデルどうしの強さは比べられない
    const known = new Set((rec()?.table || []).map(x => x.model));
    q(".r-done").textContent = os.every(o => played(newId, o))
      ? "選んだ相手とはすべて記録済みなので、始めても新しく打つ対局はありません。強さをもっと正確にするには、まだ対局していない相手を選んでください。"
      : known.size && !known.has(rid(newId)) && !os.some(o => known.has(rid(o)))
        ? "選んだ相手は、どれもこの条件でまだ測っていません。このまま測ると、一覧のほかのモデルとは強さを比べられません。比べたいときは、強さが出ているモデルを 1 つは選んでください。" : "";
    q(".r-fast").textContent = fastNotes(models, [newId, ...os], c);
    q(".r-rnd").textContent = os.includes(rnd) ? `${rnd} = ${c.level} 手先まで読むが、勝ち負けが見えなければランダムに指す基準の相手。` : "";
  }
  function condChanged() {
    const c = sel(), isStd = condName(c) === STD_COND, err = n => (98 / Math.sqrt(2 * n)).toFixed(1);   // 勝率 50 % のときの 95 % の幅
    const one = rateCost(c) / rateCost(std), all = one * c.openings / std.openings, x = v => v >= 1 ? `${v.toFixed(1)} 倍` : v >= .095 ? `${+v.toPrecision(2)} 倍` : `1/${+(1 / v).toPrecision(v < .01 ? 1 : 2)} `;
    q(".r-cond").textContent = `1 組 ${fmtInt(2 * c.openings)} 局(最初の ${c.moves} 手の定跡 ${fmtInt(c.openings)} 通り × 先手と後手の入れ替え)。勝率の誤差はおよそ ±${err(c.openings)} %${isStd ? "" : `(標準は ±${err(std.openings)} %)`}です。`
      + (isStd || !(all > 0) ? "" : `かかる時間は、標準の約 ${x(all)}の見込みです(1 局あたり約 ${x(one).trim()})。`)
      + (c.solve > 35 ? "全読みが遅いので、一部の局で勝敗が標準と変わり、強さの差は小さめに出ます。" : "");
    q(".r-new").textContent = rec()?.table.length ? "" : "この条件で測った記録は、まだありません。強さは条件ごとに別の表になり、標準の条件の値とは比べられません。比べたいモデルは、この条件で測り直してください。結果は、一覧の上の「強さを測った対局の条件」でこの条件を選ぶと見られます。";
    q(".r-std").disabled = isStd;
    opponents(); pairs();
  }
  for (const s of [".r-lv", ".r-sv", ".r-op"]) q(s).onchange = condChanged;
  q(".r-std").onclick = () => { q(".r-lv").value = std.level; q(".r-sv").value = std.solve; q(".r-op").value = std.moves; condChanged(); };
  SEL.forEach((s, k) => { q(s).onchange = () => { chosen[k] = q(s).value; opponents(); pairs(); }; });
  condChanged();
  // 数時間かかる処理なので、前回の実績を目安として出す
  lastRate(q(".r-last"));
  q(".r-go").onclick = ev => busy(ev.currentTarget, async () => {
    const threads = +q(".r-th").value;
    if (!Number.isInteger(threads) || threads < 1 || threads > cores) { toast(`スレッド数は 1〜${cores} の整数で指定してください`); return; }
    try {
      if (!(await confirmStart(threads, RATE_MEM(threads)))) return;
      const c = sel();
      const r = await api("POST", "rate", {new: newId, prev: opps(), threads, level: c.level, solve_turn: c.solve, open_moves: c.moves});
      ok("強さの計測を開始しました"); location.hash = "#jobs/" + r.id;
    } catch (e) { toast(e.message); }
  });
  reveal(box); q(".r-p1").focus();
}

async function confirmStart(threads, mem) {
  const c = await api("POST", "check", {threads, mem});
  if (!c.warnings.length) return true;
  return confirm("注意:\n" + c.warnings.join("\n") + "\n\nこのまま開始しますか?");
}

// 系譜図: 教師データ(角の四角)→ 学習 → モデル(丸い四角)→ 自己対戦 → 教師データ
function drawLineage(el, models, datasets) {
  const nodes = new Map(), edges = [];
  const dsId = n => "d:" + n, mdId = n => "m:" + n;
  const modelIds = new Set(models.map(m => m.id));
  for (const m of models) {
    for (const n of new Set(dsNames(m))) {
      edges.push({from: dsId(n), to: mdId(m.id), manual: m.dataset_kind === "手入力", label: "学習"});
      nodes.set(mdId(m.id), {id: mdId(m.id), label: m.id, kind: "m"});
      nodes.set(dsId(n), {id: dsId(n), label: n || "(名前なし)", kind: "d"});
    }
  }
  for (const d of datasets) {
    const g = d.meta?.generator, man = d.meta?.manual || {};
    const srcs = g ? [g.first_model.id, g.second_model.id] : [man.first_model, man.second_model].filter(Boolean);
    for (const s of new Set(srcs)) {
      if (!modelIds.has(s) && !g) continue;
      edges.push({from: mdId(s), to: dsId(d.name), manual: !g, label: "自己対戦"});
      nodes.set(mdId(s), {id: mdId(s), label: s, kind: "m"});
      nodes.set(dsId(d.name), {id: dsId(d.name), label: d.name || "(名前なし)", kind: "d"});
    }
  }
  for (const m of models) if (m.fast && modelIds.has(m.fast.base_id)) {
    edges.push({from: mdId(m.fast.base_id), to: mdId(m.id), manual: false, label: "高速版"});
    for (const id of [m.fast.base_id, m.id]) nodes.set(mdId(id), {id: mdId(id), label: id, kind: "m"});
  }
  if (!edges.length) { el.innerHTML = '<p class="muted">まだ図にできる記録がありません。この画面でデータやモデルを作るか、各一覧の詳細で「学習に使った教師データ」「先手のモデル」を記入すると、どのデータからどのモデルができたかの図がここに出ます。</p>'; return; }
  // 層: 入ってくる辺の元の層 + 1(循環があっても 30 回で打ち切る)
  const layer = new Map([...nodes.keys()].map(k => [k, 0]));
  for (let it = 0; it < 30; it++) {
    let ch = false;
    for (const e of edges) if (layer.get(e.to) < layer.get(e.from) + 1) { layer.set(e.to, layer.get(e.from) + 1); ch = true; }
    if (!ch) break;
  }
  const cols = {};
  for (const [k, l] of layer) (cols[l] = cols[l] || []).push(k);
  const NW = 150, NH = 30, GX = 60, GY = 16;
  const pos = new Map();
  let maxRows = 0;
  Object.values(cols).forEach((ks, l) => { ks.sort(); ks.forEach((k, i) => pos.set(k, {x: 10 + l * (NW + GX), y: 10 + i * (NH + GY)})); maxRows = Math.max(maxRows, ks.length); });
  const W = 20 + (Object.keys(cols).length) * (NW + GX), H = 20 + maxRows * (NH + GY);
  let g = `<defs><marker id="arr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto"><path d="M0,0L10,5L0,10z" fill="var(--text-secondary)"/></marker></defs>`;
  for (const e of edges) {
    const a = pos.get(e.from), b = pos.get(e.to);
    const x1 = a.x + NW, y1 = a.y + NH / 2, x2 = b.x, y2 = b.y + NH / 2;
    g += `<path d="M${x1},${y1} C${x1 + GX / 2},${y1} ${x2 - GX / 2},${y2} ${x2},${y2}" fill="none" stroke="var(--text-secondary)" stroke-width="1.5" ${e.manual ? 'stroke-dasharray="4 3"' : ""} marker-end="url(#arr)"><title>${esc(e.label)}${e.manual ? "(手入力)" : ""}</title></path>`;
  }
  for (const [k, n] of nodes) {
    const p = pos.get(k);
    const fill = n.kind === "m" ? "var(--series-1)" : "var(--surface-1)", tc = n.kind === "m" ? "#fff" : "var(--text-primary)";
    g += `<g><title>${n.kind === "m" ? "モデル" : "教師データ"}: ${esc(n.label)}</title><rect x="${p.x}" y="${p.y}" width="${NW}" height="${NH}" rx="${n.kind === "m" ? 12 : 2}" fill="${fill}" stroke="var(--series-1)" stroke-width="1.5"/>
      <text x="${p.x + NW / 2}" y="${p.y + NH / 2 + 4}" text-anchor="middle" font-size="12" fill="${tc}">${esc(n.label.length > 22 ? n.label.slice(0, 21) + "…" : n.label)}</text></g>`;
  }
  el.innerHTML = `<div class="legend">四角 = 教師データ、青い丸四角 = モデル。矢印の先が、それを使って作ったもの(実線 = 自動の記録、点線 = 手入力)</div><div style="overflow:auto"><svg width="${W}" height="${H}">${g}</svg></div>`;
}

// ---------------------------------------------------------------- 3. モデル開発(学習)
const TYPE_INFO = {
  plane: {ext: ".bin", desc: "縦の面(10 面)ごとに、石の並び方 1 つ 1 つへ点数を付ける"},
  core: {ext: ".txt", desc: "alpha に、中央の核 2 マスの状態の点数を加えたもの"},
  alpha: {ext: ".txt", desc: "石の並びやリーチの位置など、29 個の特徴に点数を付ける"},
};
// 学習の設定: [画面の名前, 説明, 最小, 最大, 整数か]。範囲は学習プログラム(MachineLearning/main_gd_*.cpp)の検査に合わせる
const PARAM_INFO = {
  k_fold: ["交差検証の分割数", "試合をこの数の組に分け、1 組を確認用に回しながら、ちょうどよい反復回数を決める", 2, 255, true],
  fold_seed: ["組分けの乱数の種", "同じ値なら毎回同じ組分けになる", 0, 4294967295, true],
  init_range: ["初期値の範囲", "0 = 全部 0 から始める。r にすると −r〜r の乱数から始める", 0, 32767, true],
  init_seed: ["初期値の乱数の種", "初期値の範囲が 0 のときは関係ない", 0, 4294967295, true],
  lr: ["学習率", "1 回の更新で点数を動かす大きさの目安", 0, Infinity, false],
  beta1: ["Adam の β1", "更新方法(Adam)の係数。0 より大きく 1 未満", 0, 1, false],
  beta2: ["Adam の β2", "同上", 0, 1, false],
  eps: ["Adam の ε", "0 で割るのを防ぐ小さな値", 0, Infinity, false],
  max_iter: ["反復回数の上限", "交差検証の 1 回で、ここまで来たら打ち切る", 1, 100000000, true],
  patience: ["改善しないときの打ち切り", "確認用の損失がこの回数続けて良くならなければ止める", 1, 100000000, true],
  restart_fir: ["学習し直す回数の上限(先手用)", "初期値 1 つごとに、収束したあと続けて学習し直す最大の回数。良くならなくなればその前に終わる", 1, 1000000, true],
  restart_sec: ["学習し直す回数の上限(後手用)", "同上", 1, 1000000, true],
  trials: ["初期値を試す回数", "違う乱数の初期値からこの回数だけ学習し、一番良い結果を使う。多いほど時間がかかる", 1, 1024, true],
};
const PARAM_LABEL = Object.fromEntries(Object.entries(PARAM_INFO).map(([k, v]) => [k, v[0]]));
// 学習の設定 1 つを検査する。正しければ ""、違えば直し方
function paramError(k, value) {
  const [label, , lo, hi, int, incl] = PARAM_INFO[k] || [];   // incl: 小数の範囲に含める端("hi" = 上だけ、"both" = 両方)
  if (!label) return "";
  const v = value === "" ? NaN : Number(value);
  if (int ? Number.isInteger(v) && v >= lo && v <= hi : (v > lo || (incl === "both" && v === lo)) && (v < hi || (incl && v === hi))) return "";
  if (incl) return `「${label}」は ${incl === "both" ? `0〜${fmtInt(hi)} の数` : `0 より大きく ${fmtInt(hi)} 以下の数`}にしてください`;
  return `「${label}」は ${int ? `${fmtInt(lo)}〜${fmtInt(hi)} の整数` : hi === 1 ? "0 より大きく 1 より小さい数" : "0 より大きい数"}にしてください`;
}
const displayName = S => S.internal || (S.name || "").replace(/_/g, ".");   // 表示名を指定しなければモデル名から作る
async function pageTrain() {
  const main = $("#main");
  const live = navGuard();
  const folder = await getFolder();   // 一覧より先に読む(その間に変わっていたら、開始時にサーバーが止める)
  const [datasets, defs] = await Promise.all([api("GET", "datasets"), api("GET", "train/defaults")]);
  if (!live()) return;
  const good = datasets.filter(d => d.status === "正常").sort((a, b) => String(b.created).localeCompare(String(a.created)));   // 新しい順
  const cores = ENV?.logical_cores || 24;
  const S = store.get("trainForm", {type: "plane", threads: cores});
  // 前回の値が今は無い・範囲外なら、画面に見えている値に合わせる
  if (!TYPE_INFO[S.type] || !defs[S.type]) S.type = "plane";   // defs に無い = サーバーが古く、まだその種類を学習できない
  S.datasets = dsNames(S).filter(n => good.some(d => d.name === n));
  delete S.dataset;   // 1 つだけ選ぶ形だったころの保存値
  if (!S.datasets.length && good.length) S.datasets = [good[0].name];
  const picked = () => good.filter(d => S.datasets.includes(d.name));
  const pickedGames = () => picked().reduce((a, d) => a + d.games, 0);
  if (!(S.threads >= 1 && S.threads <= cores)) S.threads = cores;
  // 以前の画面が自動で入れた表示名は「指定なし」に戻す
  if (S.internal === (S.name || "").replace(/_/g, ".")) S.internal = "";
  let ids = new Set();   // 既にあるモデル(重複の注意に使う。一覧は裏で取る)
  api("GET", "models").then(l => { ids = new Set(l.map(m => m.id)); if (live()) drawFiles(); }).catch(() => {});
  const detOpen = {};    // 開いている折りたたみ(種類を変えても保つ)
  main.innerHTML = `<h2>モデル開発(学習)</h2><p class="lead">教師データから評価関数の重みを学習し、新しいモデルを 1 つ作ります。</p><div class="row"><div class="card grow" id="form"></div><div class="card grow" id="mon"><h3>実行中・直近の学習</h3><div id="monbody" class="muted">読み込み中…</div></div></div>`;
  const memOf = (t, g) => (t === "plane" ? 100 : 60) * 1024 ** 2 + g * (t === "core" ? 5332 : t === "alpha" ? 8276 : 2560);
  function drawForm() {
    const t = S.type, p = defs[t];
    const prm = {...(S.params?.[t] || {})};
    const all = (t === "plane") ? p : {trials: defs.trials_default, ...p};
    if (!(t === "plane")) prm.trials = S.trials || defs.trials_default;
    const field = ([k, v]) => { const I = PARAM_INFO[k] || [k, ""]; return `<label for="p-${k}">${esc(I[0])}</label><input id="p-${k}" type="number" step="any" data-p="${k}" data-def="${esc(v)}" value="${esc(prm[k] ?? v)}" aria-describedby="d-${k}"><span class="muted small" id="d-${k}">${esc(I[1])}</span>`; };
    const pf = Object.entries(all).map(field).join("");
    $("#form").innerHTML = `<h3>1. 評価関数の種類</h3>
      <div class="types">${Object.entries(TYPE_INFO).filter(([x]) => defs[x]).map(([x, i]) => `<label><input type="radio" name="ty" value="${x}" ${x === t ? "checked" : ""}> <b>${x}</b> <span class="muted">${esc(i.desc)}</span></label>`).join("")}</div>
      <h3>2. 教師データ</h3>
      ${good.length ? `<p class="muted">学習に使うデータを選びます。2 つ以上選ぶと、すべての試合を合わせて学習します(元のファイルは変わりません)</p>
        <div class="dslist" id="ds" role="group" aria-label="学習に使う教師データ">${good.map(d => `<label><input type="checkbox" value="${esc(d.name)}" ${S.datasets.includes(d.name) ? "checked" : ""}><span>${esc(d.name || "(名前なし)")}</span><span class="num">${fmtInt(d.games)} 試合</span><span class="muted small">${esc(fmtTime(d.created).slice(0, 10))}</span></label>`).join("")}</div>
        <p id="dssum"></p>`
        : '<p class="err">学習に使える(状態が「正常」の)教師データがありません。「データ一覧」で状態を確認してください。</p>'}
      <p class="err" id="limit"></p>
      <h3>3. モデル名</h3>
      <label>新しいモデルの名前 <input type="text" id="nm" value="${esc(S.name || "")}" placeholder="例: ver0_2" maxlength="60" required pattern="[A-Za-z0-9_]{1,60}" aria-describedby="nmhelp"></label> <span class="muted" id="nmhelp">半角の英数字と _ が使えます(60 文字まで)。この名前がファイル名になります</span>
      <p class="err" id="nmerr"></p>
      <div class="filebox" id="files"></div>
      <details data-det="inm" ${detOpen.inm || S.internal ? "open" : ""}><summary>対局画面での表示名を変える(任意)</summary>
        <label>表示名 <input type="text" id="inm" value="${esc(S.internal || "")}" aria-describedby="inmhelp"></label>
        <p class="muted" id="inmhelp">対局プログラムや Web 版の画面に、モデルの名前として出る文字です(Web 版に出すには、別にモデルの登録とビルドが必要です)。ファイル名や、この画面の一覧での名前は変わりません。空のままなら、モデル名の _ を . に変えたものになります(ver0_2 → ver0.2)。空白を除く半角の英数字・記号${(t === "plane") ? "で 31 文字まで" : ""}。</p></details>
      <h3>4. 学習の設定</h3>
      <details data-det="prm" ${detOpen.prm ? "open" : ""}><summary>細かい設定(<span id="prmsum"></span>)</summary>
        <div class="params" id="params">${pf}</div><p class="err" id="prmerr"></p><button type="button" id="resetp">既定値に戻す</button> <span class="muted">既定値と違う欄には色が付きます</span></details>
      <label>スレッド数 <input type="number" id="th" min="1" max="${cores}" value="${S.threads}"></label> <span class="muted">同時に計算する数(1〜${cores})。多いほど速いが、ほかの作業が重くなる</span>
      <p class="muted" id="memline"></p>
      <button class="primary" id="go" ${good.length ? "" : "disabled"}>学習を開始</button> <span id="fmsg"></span>`;
    main.querySelectorAll("#form details").forEach(d => d.ontoggle = () => (detOpen[d.dataset.det] = d.open));
    const refresh = () => {
      const g = pickedGames(), p = picked();
      if ($("#dssum")) $("#dssum").innerHTML = !p.length ? '<span class="err">1 つ以上選んでください</span>' : `選択中: <b>${esc(dsLabel({datasets: p}))}</b>(${p.length > 1 ? `${p.length} 個、合計 ` : ""}${fmtInt(g)} 試合)`;
      $("#memline").textContent = `必要メモリの目安 約 ${fmtBytes(memOf(S.type, g))}・実行中のほかの処理 ${ENV?.running_jobs ?? "?"} 件`;
      $("#limit").textContent = !(S.type === "plane") && g > 1000000 ? `core / alpha の学習に使えるのは合計 1,000,000 試合までです(今の選択は ${fmtInt(g)} 試合)` : "";
      let n = 0, bad = "";
      main.querySelectorAll("#params input").forEach(i => { const c = String(i.value) !== String(i.dataset.def); i.classList.toggle("changed", c); n += c;
        const e = paramError(i.dataset.p, i.value); i.classList.toggle("invalid", !!e); if (e && !bad) bad = e; });
      $("#prmerr").textContent = bad;
      $("#prmsum").textContent = n ? `${n} 項目を変更中` : "既定値のまま。ふつうは変えなくてよい";
      drawFiles();
    };
    refresh();
    main.querySelectorAll("input[name=ty]").forEach(r => r.onchange = () => { save(); S.type = r.value; store.set("trainForm", S); drawForm(); });
    // どの欄も入力のたびに保存する(右側のモニターを切り替えても消えない)
    $("#form").oninput = () => { save(); refresh(); if ($("#fmsg").className === "err") $("#fmsg").textContent = ""; };   // drawForm のたびに登録が増えないように、上書きで付ける
    $("#form").onchange = () => { save(); refresh(); };
    $("#resetp").onclick = () => { main.querySelectorAll("#params input").forEach(i => (i.value = i.dataset.def)); save(); refresh(); };
    $("#go").onclick = ev => busy(ev.currentTarget, start);
  }
  // モデル名から決まるもの(ファイル・一覧での名前・表示名)を、開始する前に見せる
  function drawFiles() {
    const el = $("#files"); if (!el) return;
    const nm = S.name || "", f = nm || "モデル名", id = `${S.type}-${f}`;
    const err = nm ? nameError() : "";
    $("#nmerr").textContent = err;
    $("#inm").placeholder = nm ? nm.replace(/_/g, ".") : "ver0.2";
    el.classList.toggle("bad", !!err);
    el.innerHTML = `<b>学習が終わると作られるファイル</b>${fileList([
      [`weights/${S.type}/${f}${TYPE_INFO[S.type].ext}`, "学習した重み(モデル本体)"],
      [`devui/meta/models/${id}.json`, "学習の設定と結果の記録"]])}
      <p class="muted">どちらもこのリポジトリのフォルダの中です</p>
      <p>一覧での名前: <b>${esc(id)}</b> / 対局画面での表示名: <b>${esc(nm || S.internal ? displayName(S) : "モデル名")}</b></p>`;
  }
  function nameError() {
    if (!NAME_RE.test(S.name || "")) return "モデル名は半角の英数字と _ で、1〜60 文字にしてください(. や - は使えません)";
    if (ids.has(`${S.type}-${S.name}`)) return `同じ名前のモデル ${S.type}-${S.name} がすでにあります。別の名前にしてください`;
    const inm = displayName(S);
    if (![...inm].every(c => c.charCodeAt(0) > 32 && c.charCodeAt(0) < 127)) return "表示名は、空白を除く半角の英数字・記号にしてください";
    if ((S.type === "plane") && inm.length > 31) return S.internal ? `${S.type} の表示名は 31 文字までです(今 ${inm.length} 文字)` : `${S.type} の表示名は 31 文字までです(今 ${inm.length} 文字)。モデル名を短くするか、「対局画面での表示名を変える」で短い表示名を入れてください`;
    return "";
  }
  function save() {
    if ($("#ds")) S.datasets = [...main.querySelectorAll("#ds input:checked")].map(i => i.value);
    S.name = ($("#nm")?.value || "").trim(); S.internal = ($("#inm")?.value || "").trim();
    S.threads = +($("#th")?.value || S.threads);
    S.params = S.params || {}; S.params[S.type] = {};
    main.querySelectorAll("#params input").forEach(i => { if (i.dataset.p === "trials") S.trials = +i.value; else S.params[S.type][i.dataset.p] = i.value; });
    store.set("trainForm", S);
  }
  // サーバーに送らなくても分かる誤りを先に知らせる
  function validate() {
    if (!picked().length) return "学習に使う教師データを 1 つ以上選んでください";
    const ne = S.name ? nameError() : "モデル名を入れてください";
    if (ne) return ne;
    if (!Number.isInteger(S.threads) || S.threads < 1 || S.threads > cores) return `スレッド数は 1〜${cores} の整数にしてください`;
    for (const i of main.querySelectorAll("#params input")) {
      const e = paramError(i.dataset.p, i.value);
      if (e) { i.closest("details").open = true; i.focus(); return e; }
    }
    if ($("#limit").textContent) return $("#limit").textContent;
    return "";
  }
  async function start() {
    save();
    const msg = $("#fmsg");
    const bad = validate();
    if (bad) { msg.className = "err"; msg.textContent = bad; return; }
    const body = {type: S.type, datasets: S.datasets, name: S.name, internal_name: displayName(S), threads: S.threads, trials: S.trials, params: S.params[S.type], teacher_dir: folder?.teacher_dir};
    const g = pickedGames();
    msg.className = "muted"; msg.textContent = "確認中…";
    try {
      if (!(await confirmStart(S.threads, memOf(S.type, g)))) { msg.textContent = ""; return; }
      msg.textContent = "開始しています…(初回はプログラムの準備に 1 分ほどかかります)";
      const r = await api("POST", "train", body);
      store.set("trainJob", r.id); msg.textContent = ""; ok(`学習を開始しました: ${S.type}-${S.name}`);
      $("#nm").value = $("#inm").value = ""; $("#form").dispatchEvent(new Event("input"));   // 次の学習で同じ名前を使わないように空にする
      mon.refresh();
    } catch (e) { msg.className = "err"; msg.textContent = e.message; }
  }
  const mon = jobMonitor($("#monbody"), "train", "trainJob", "まだ学習の実行はありません。左の欄から始めてください。", renderTrainHead, renderTrainBody);
  drawForm();
  every(3000, mon.refresh);
}

// 右側のモニター(学習・自己対戦で共通)。見出し(ジョブ選択・状態・ボタン)は状態が変わったときだけ描き直し、
// 進捗の部分だけを毎回更新する(選択欄が閉じたり、入力中の値が消えたりしないように)
function jobMonitor(el, kind, storeKey, emptyText, head, body) {
  const live = navGuard();
  let key = "", seq = 0;
  el.classList.remove("muted");
  el.innerHTML = `<div class="mon-head"></div><div class="mon-body"></div><p class="muted small mon-time"></p>`;
  const H = el.querySelector(".mon-head"), B = el.querySelector(".mon-body"), T = el.querySelector(".mon-time");
  async function refresh() {
    const me = ++seq;   // 表示する処理を選び直した後に、前の処理の応答が遅れて届いても使わない
    try {
      const list = (await api("GET", "jobs")).filter(j => j.kind === kind);
      if (!live() || me !== seq) return;
      const want = store.get(storeKey);
      const id = want && list.some(j => j.id === want) ? want : list[0]?.id;
      if (!id) { key = ""; H.innerHTML = `<p class="muted">${esc(emptyText)}</p>`; B.innerHTML = ""; T.textContent = ""; return; }
      const j = await api("GET", "jobs/" + id);
      if (!live() || me !== seq) return;
      // このジョブの状態が変わったときだけ見出しを描き直す(時間帯表の編集中の値を消さない)
      const k = [j.id, j.state, j.resumable, j.discarded].join("|");
      if (k !== key) {
        key = k;
        H.innerHTML = `<div><label>表示する処理 <select class="mon-sel">${list.map(x => `<option value="${esc(x.id)}" ${x.id === j.id ? "selected" : ""}>${esc(jobShort(x))}(${esc(stateLabel(x))})</option>`).join("")}</select></label> ${stateTag(j)}</div>`;
        head(H, j, refresh);
        H.querySelector(".mon-sel").onchange = ev => { store.set(storeKey, ev.target.value); key = ""; refresh(); };
      }
      const sel = H.querySelector(".mon-sel");
      const opts = list.map(x => `<option value="${esc(x.id)}" ${x.id === j.id ? "selected" : ""}>${esc(jobShort(x))}(${esc(stateLabel(x))})</option>`).join("");
      if (sel && document.activeElement !== sel && sel.dataset.opts !== opts) { sel.innerHTML = opts; sel.dataset.opts = opts; }
      body(B, j);
      T.textContent = `最終更新 ${new Date().toLocaleTimeString("ja-JP")}`; T.classList.remove("err");
    } catch (e) {
      if (!live() || me !== seq) return;
      T.textContent = `更新できません: ${e.message}(表示は古い可能性があります)`; T.classList.add("err");
    }
  }
  return {refresh};
}

// 実行 ID(20261215-215113_train_ver0_2)の代わりに見せる名前
const jobWhen = j => fmtTime(j.created).slice(5, 16).replace("-", "/");
const jobWhat = j => j.kind === "speed" ? `${j.name}(基準 ${j.settings.reference})` : j.kind === "rate" ? `${rateWhat(j.settings)}${(j.settings.rate_condition || STD_COND) === STD_COND ? "" : `(${fmtCond(j.settings.rate_condition)})`}` : j.kind === "train" ? j.settings.model_id : j.name;
const jobShort = j => `${jobWhat(j)} ${jobWhen(j)} 開始`;
const REASON_JA = {completed: "完了", stopped_graceful: "区切りで停止", killed: "即停止", error: "エラー終了",
  build_failed: "ビルド失敗", runner_lost: "異常終了(終わり方の記録なし)", finalize_failed: "完了後の記録に失敗"};
const STATE_LABEL = {running: "実行中", completed: "完了", stopped: "停止", error: "エラー", pending: "待機"};
function stateLabel(j) { return j.discarded ? "破棄済み" : STATE_LABEL[j.state] || j.state; }
function stateTag(j) {
  if (j.discarded) return `<span class="tag st-discarded">破棄済み</span>`;
  return `<span class="tag st-${j.state}">${stateLabel(j)}</span>${j.reason && j.state !== "completed" ? ` <span class="muted">${esc(j.reason_label)}</span>` : ""}`;
}

// 停止・再開・破棄(どの画面からでも同じ確認文・同じ通知)
const STOP_HELP = {
  train: "すぐに止めます。学習は途中から再開できません",
  selfplay: "区切りで停止 = 打っている局を終えてから止める / 即停止 = すぐ止める(打っている局は、再開したときに最初から打ち直す)。どちらも、あとで再開できます",
  rate: "すぐに止めます。あとで、続きの局から再開できます",
  speed: "すぐに止めます。速さの計測は途中から再開できません",
};
const KILL_NOTE = {
  train: "学習は再開できません(最初からやり直し)。",
  selfplay: "打っている局は、再開したときに最初から打ち直します。",
  rate: "あとで「再開」すると、続きの局から計測します。",
  speed: "速さの計測は再開できません(最初からやり直し)。",
};
async function jobAction(j, action, after) {
  const q = {
    graceful: ["打っている局を終えてから止めます。あとで「再開」できます。よろしいですか?", "区切りで停止するよう指示しました(打っている局が終わると止まります)"],
    kill: [`すぐに止めます。${KILL_NOTE[j.kind] || ""}よろしいですか?`, "停止しました"],
    resume: [null, "再開しました"],
    discard: ["この処理を破棄します。再開できなくなりますが、同じ名前を新しい処理で使えるようになります(ログは残ります)。よろしいですか?", "破棄しました。同じ名前を新しい処理で使えます"],
  }[action];
  if (q[0] && !confirm(q[0])) return;
  try {
    if (action === "graceful" || action === "kill") await api("POST", `jobs/${j.id}/stop`, {mode: action});
    else await api("POST", `jobs/${j.id}/${action}`, {});   // 本文が無いとサーバーが受け付けない(415)
    ok(q[1]);
  } catch (e) { toast(e.message); }
  if (after) await after();
}
// data-act="kill" などのボタンに jobAction をつなぐ。「一覧で見る」のリンクは、作ったものを選んだ状態で開く
function bindJobActions(root, j, after) {
  root.querySelectorAll("a[data-sel-model]").forEach(a => a.onclick = () => store.set("modelSel", a.dataset.selModel));
  root.querySelectorAll("a[data-sel-data]").forEach(a => a.onclick = () => store.set("dataSel", a.dataset.selData));
  root.querySelectorAll("button[data-act]").forEach(b => b.onclick = () => busy(b, () => jobAction(j, b.dataset.act, after)));
}

function renderTrainHead(H, j, refresh) {
  const s = j.settings;
  H.insertAdjacentHTML("beforeend", `<p>教師データ ${esc(dsDetail(s))} → モデル <b>${esc(s.model_id)}</b> <span class="muted">(${s.threads} スレッド${s.trials ? `・初期値を ${s.trials} 回試す` : ""})</span></p>
    <p>${j.state === "running" ? `<button class="danger" data-act="kill">即停止</button> <span class="muted">${STOP_HELP.train}</span>` : ""} ${j.state === "completed" ? `<a href="#models" data-sel-model="${esc(s.model_id)}">モデル一覧で見る</a>` : ""} <a href="#jobs/${esc(j.id)}">ログ・詳細</a></p>`);
  bindJobActions(H, j, refresh);
}
function renderTrainBody(el, j) {
  const p = j.progress, s = j.settings;
  if (el.querySelector(".chart:hover")) return;   // グラフの値を見ている間は描き直さない
  el.innerHTML = `<div class="bar"><div style="width:${(100 * (p.fraction || 0)).toFixed(1)}%"></div></div>
    <p class="big">${(s.type === "plane") ? `交差検証 ${p.cv_done ?? 0}/${p.cv_total ?? "?"} → 仕上げ ${p.final_done ?? 0}/2` : `${fmtInt(p.units_done)} / ${fmtInt(p.units_total)} 回`}</p>
    <p class="muted small">${(s.type === "plane") ? `交差検証(先手用・後手用 × ${s.params.k_fold} 分割)で反復回数を決めたあと、全試合を使って先手用と後手用を仕上げます` : `8 区分(先手用・後手用 × 手数の 4 区間)それぞれで、初期値を ${p.trials} 回試します`}</p>
    <p>経過 ${fmtDur(p.elapsed)}${j.state === "running" ? `・残り ${p.eta == null ? "計算中" : `約 ${fmtDur(p.eta)}`} <span class="muted">(ここまでの速さからの目安)</span>` : ""}</p><div class="tchart"></div>`;
  const C = el.querySelector(".tchart");
  if ((s.type === "plane") && p.cv) {
    const series = Object.entries(p.cv).map(([k, pts]) => ({group: SIDE_JA[k.split(".")[0]], name: `${SIDE_JA[k.split(".")[0]]} ${+k.split(".")[1] + 1} 回目`, color: k.startsWith("fir") ? "var(--series-1)" : "var(--series-2)", width: 1.5, opacity: 0.8, points: pts.map(x => [x[0], x[1]])}));
    C.innerHTML = "<h3>確認用の損失 <span class=\"muted\">(下がるほど良い。線 1 本が交差検証の 1 回)</span></h3>" + legend([{name: "先手用", color: "var(--series-1)"}, {name: "後手用", color: "var(--series-2)"}]) + '<div class="tc"></div>';
    lineChart(C.querySelector(".tc"), series, {xLabel: "反復回数", fmtY: v => v.toFixed(5)});
  } else if (p.buckets && p.buckets.length) {
    const b = p.buckets[p.buckets.length - 1];
    C.innerHTML = `<h3>${bucketName(b.s === 0 ? "fir" : "sec", b.b)}の損失 <span class="muted">(下がるほど良い。線 1 本が初期値 1 つ。8 区分の ${p.buckets.length} 番目、${b.done}/${b.trials} 回、ここまでの最良 ${b.best?.toFixed(3) ?? "—"})</span></h3><div class="tc"></div>
      <table data-cols="buckets"><thead><tr><th>区分</th><th class="num">終わった回数</th><th class="num">最良の損失</th></tr></thead><tbody>${p.buckets.map(x => `<tr><td>${bucketName(x.s === 0 ? "fir" : "sec", x.b)}</td><td class="num">${x.done}/${x.trials}</td><td class="num">${x.best?.toFixed(3) ?? "—"}</td></tr>`).join("")}</tbody></table>`;
    // 初期値ごとに 1 本の線にする(1 本につなぐと、次の初期値に移ったときに損失が上がって見える)
    const lines = new Map();
    b.conv.forEach((v, i) => { const t = b.conv_trial?.[i] ?? 0; if (!lines.has(t)) lines.set(t, []); const l = lines.get(t); l.push([l.length + 1, v]); });
    const many = lines.size > 8;
    lineChart(C.querySelector(".tc"), [...lines].map(([t, pts]) => ({name: b.conv_trial ? `初期値 ${t + 1}` : "損失", color: "var(--series-1)", opacity: many ? .4 : .75, width: 1.5, points: pts, noTip: many && Math.min(...pts.map(x => x[1])) > b.best})),
      {xLabel: "収束した回数", fmtY: v => v.toFixed(1)});
  }
}

// ---------------------------------------------------------------- 4. 教師データ作成(自己対戦)
const DEFAULT_STAGES = [[1, 7], [27, 15], [29, 33]];
const copy = x => JSON.parse(JSON.stringify(x));
// 読みの深さの段階表を検査する。{msg, bad: [[行, 列]...]}(サーバーの normalize_depth_stages と同じ決まり)
function checkStages(st) {
  if (st.length < 1 || st.length > 8) return {msg: "読みの深さの段階は 1〜8 個にしてください", bad: []};
  for (let i = 0; i < st.length; i++) {
    const [a, d] = st[i];
    if (!Number.isInteger(d) || d < 0 || d > 33) return {msg: `${i + 1} 段目: 深さは 0〜33 の整数にしてください`, bad: [[i, 1]]};
    if (!Number.isInteger(a) || a < 1 || a > 64) return {msg: `${i + 1} 段目: 開始手数は 1〜64 の整数にしてください`, bad: [[i, 0]]};
    if (i === 0 && a !== 1) return {msg: "最初の段階は 1 手目から始めてください", bad: [[0, 0]]};
    if (i > 0 && a <= st[i - 1][0]) return {msg: `${i + 1} 段目: 開始手数は前の段階(${st[i - 1][0]} 手目)より大きくしてください`, bad: [[i, 0]]};
  }
  return null;
}
const readCell = d => !Number.isInteger(d) || d < 0 || d > 33 ? "—" : d >= 33 ? "全読み(34 手)" : (d + 1) + " 手読み";
// 読みの深さの段階を編集する表。stages() の配列を書き換え、そのたびに changed() を呼ぶ。返り値 = 表を描き直す関数
function stageEditor(body, add, stages, changed) {
  const draw = () => {
    body.innerHTML = stages().map((s, i) => `<tr><td><input type="number" data-i="${i}" data-c="0" min="1" max="64" value="${s[0]}" ${i === 0 ? "disabled" : ""} aria-label="${i + 1} 段目の開始手数"></td>
      <td><input type="number" data-i="${i}" data-c="1" min="0" max="33" value="${s[1]}" aria-label="${i + 1} 段目の深さ"></td><td class="muted rd">${readCell(s[1])}</td>
      <td>${i > 0 ? `<button type="button" data-del="${i}">削除</button>` : ""}</td></tr>`).join("");
    // 入力中は表を描き直さない(Tab で次の欄へ進めるように)。読み手数の表示とエラーだけ更新する
    body.querySelectorAll("input").forEach(inp => inp.oninput = () => {
      const v = inp.value === "" ? NaN : Number(inp.value);
      stages()[+inp.dataset.i][+inp.dataset.c] = v;
      if (+inp.dataset.c === 1) inp.closest("tr").querySelector(".rd").textContent = readCell(v);
      changed();
    });
    body.querySelectorAll("button[data-del]").forEach(b => b.onclick = () => { stages().splice(+b.dataset.del, 1); draw(); changed(); });
    add.disabled = stages().length >= 8;
  };
  add.onclick = () => { const l = stages()[stages().length - 1]; stages().push([Math.min(64, (Number.isInteger(l[0]) ? l[0] : 1) + 2), Number.isInteger(l[1]) ? l[1] : 7]); draw(); changed(); };
  return draw;
}
// checkStages の結果に合わせて、間違っている欄に印を付ける
const markStages = (body, e) => body.querySelectorAll("input").forEach(i => i.classList.toggle("invalid", !!e && e.bad.some(([r, c]) => r === +i.dataset.i && c === +i.dataset.c)));
function checkSchedule(sch, max) {
  if (!Number.isInteger(sch.default) || sch.default < 1 || sch.default > max) return `ふだんのスレッド数は 1〜${max} の整数にしてください`;
  for (const [i, x] of sch.slots.entries()) {
    if (!x[0] || !x[1]) return `時間帯 ${i + 1}: 開始と終了の時刻を入れてください`;
    if (!Number.isInteger(x[2]) || x[2] < 0 || x[2] > max) return `時間帯 ${i + 1}: スレッド数は 0〜${max} の整数にしてください`;
  }
  return "";
}
async function pageSelfplay() {
  const main = $("#main");
  const live = navGuard();
  const [models, opens, folder] = await Promise.all([api("GET", "models"), api("GET", "openings"), getFolder()]);
  if (!live()) return;
  const S = store.get("spForm", null) || {model: models[0]?.id, openings: "4", passes: 32, stages: copy(DEFAULT_STAGES), random: 15, schedule: {default: 12, slots: []}, name: ""};
  // 前回の値が今は無い(消したモデルなど)なら、画面に見えている値に合わせる
  if (!models.some(m => m.id === S.model)) S.model = models[0]?.id;
  if (!opens.some(o => o.key === S.openings)) S.openings = opens[0]?.key;
  if (!Array.isArray(S.stages) || !S.stages.length) S.stages = copy(DEFAULT_STAGES);
  const max = ENV?.logical_cores || 24;
  const saveS = () => store.set("spForm", S);
  saveS();
  let names = new Set();   // 既にある教師データの名前(重複の注意に使う。一覧は裏で取る)
  api("GET", "datasets").then(l => { names = new Set(l.map(d => d.name)); if (live()) outp(); }).catch(() => {});
  main.innerHTML = `<h2>教師データ作成(自己対戦)</h2><p class="lead">モデルどうしを対局させて棋譜と評価値を記録し、学習に使う教師データを 1 組作ります。</p><div class="row"><div class="card grow" id="form"></div><div class="card grow" id="mon"><h3>実行中・直近の自己対戦</h3><div id="monbody" class="muted">読み込み中…</div></div></div>`;
  function total() { const o = opens.find(x => x.key === S.openings); return o ? o.count * S.passes : 0; }
  $("#form").innerHTML = `<h3>1. 対局させるモデル</h3>
    <label>先手と後手の両方に使うモデル <select id="md">${models.map(m => `<option value="${esc(m.id)}" ${m.id === S.model ? "selected" : ""}>${esc(m.id)}${m.fast ? "(高速版)" : ""}</option>`).join("")}</select></label>
    <div id="fastnote"></div>
    <h3>2. 試合数</h3>
    <fieldset class="plain"><legend>定跡</legend> ${opens.map(o => `<label><input type="radio" name="op" value="${o.key}" ${o.key === S.openings ? "checked" : ""}> 最初の ${o.label}(${fmtInt(o.count)} 通り)</label>`).join("")}</fieldset>
    <p class="muted">あらかじめ決めておく最初の数手。回転・反転したときや手順を入れ替えたときに同じになるものは、1 通りと数えています。全部の通りを同じ回数ずつ打ちます</p>
    <label>巡回数 <input type="number" id="ps" min="1" value="${S.passes}"></label> <span class="muted">全部の定跡を何回ずつ打つか</span>
    <p>総試合数 = 定跡の数 × 巡回数 = <b id="total"></b> 試合</p>
    <h3>3. 読みの深さ</h3><p class="muted">何手先まで読んで指すか。手数が進むほど深く読むように、段階に分けて決めます(深さ 7 = 8 手読み)</p>
    <table class="stages"><thead><tr><th>何手目から</th><th>深さ</th><th>読む手数</th><th></th></tr></thead><tbody id="stg"></tbody></table>
    <button id="addst">段階を追加</button> <button id="defst">既定の段階に戻す</button> <span class="muted">段階は 8 個まで。深さは 0〜33</span>
    <p class="err" id="stgerr"></p>
    <h3>4. ランダム性</h3><label><input type="number" id="rnd" min="0" max="100" value="${S.random}" aria-label="ランダム性(%)"> %</label> <span class="muted">1 手ごとに、この割合でランダムな手を指す(似た棋譜ばかりになるのを防ぐ)</span>
    <h3>5. スレッド数</h3><p class="muted">同時に打つ対局の数。時間帯ごとに変えられるので、昼は減らして夜に増やすこともできます</p><div id="sched"></div>
    <h3>6. データ名</h3><label>新しい教師データの名前 <input type="text" id="nm" value="${esc(S.name)}" placeholder="例: ver9_1" maxlength="60" required pattern="[A-Za-z0-9_]{1,60}"></label> <span class="muted">半角の英数字と _ が使えます(60 文字まで)。この名前がファイル名に入ります</span>
    <p class="err" id="outp"></p><div class="filebox" id="files"></div>
    <p id="est" class="muted"></p><button class="primary" id="go">生成を開始</button> <span id="fmsg"></span>`;
  function outp() {
    const el = $("#outp"); if (!el) return;
    const nm = S.name, f = nm || "データ名";
    el.textContent = !nm ? "" : !NAME_RE.test(nm) ? "データ名は半角の英数字と _ で、1〜60 文字にしてください(. や - は使えません)"
      : names.has(nm) ? `同じ名前の教師データ「${nm}」がすでにあります。別の名前にしてください` : "";
    $("#files").classList.toggle("bad", !!el.textContent);
    const dir = folder?.teacher_dir || "teacher";
    $("#files").innerHTML = `${folder && !folder.exists ? '<p class="err">教師データのフォルダが見つかりません。先に「データ一覧」でフォルダを選んでください</p>' : ""}<b>すべての対局が終わると作られるファイル</b>${fileList([
      [inFolder(dir, `record_${f}.csv`), "棋譜"], [inFolder(dir, `first_evaluate_${f}.csv`), "先手の評価値"], [inFolder(dir, `second_evaluate_${f}.csv`), "後手の評価値"],
      [`devui/meta/datasets/${f}.json`, "作成条件の記録"]])}<p class="muted">CSV の保存先は「データ一覧」の「教師データのフォルダ」で変えられます。devui はこのリポジトリのフォルダの中にあります。途中で止めている間は、CSV はまだ作られません</p>`;
  }
  const drawStages = stageEditor($("#stg"), $("#addst"), () => S.stages, () => { saveS(); stagesChanged(); });
  // 高速版を選んだときの説明と、推奨の段階にするボタン
  const modelFast = () => models.find(m => m.id === S.model)?.fast;
  function fastNote() {
    const f = modelFast(), el = $("#fastnote");
    if (!f) { el.innerHTML = ""; return; }
    const same = S.stages.map(x => x.join(":")).join(",") === f.stages;
    el.innerHTML = `<div class="filebox"><b>高速版</b>: ${esc(f.base_id)} と同じ重みで、読み方だけを変えて速くしたものです。${f.preset === "exact" ? "手は省かないので、値は厳密なままです。" : "評価値は厳密な読みと少し違います(勝敗を読み切る段階では同じ)。"}${solverFrom(f) ? `${solverFrom(f)} 手目からは、読み切りの探索器 v3 で勝敗が決まった手番に、評価値ではなく勝敗(確定値)を記録します。` : ""}
      <p>勧める読みの深さ: ${esc(fmtDepth(f.stages))} ${same ? '<span class="muted">(下の「読みの深さ」は、この段階になっています)</span>' : '<button type="button" id="faststg">この段階にする</button> <span class="warn">今の「読みの深さ」は、これと違います</span>'}</p></div>`;
    if (!same) $("#faststg").onclick = () => { S.stages = f.stages.split(",").map(x => x.split(":").map(Number)); saveS(); drawStages(); stagesChanged(); };
  }
  function stagesChanged() {
    fastNote();
    const e = checkStages(S.stages);
    $("#stgerr").textContent = e ? e.msg : "";
    markStages($("#stg"), e);
    estimate();
  }
  // 所要時間の目安。入力が落ち着いてから問い合わせ、古い応答は捨てる
  let estSeq = 0, estTimer = null, estErr = "";
  function estimate() {
    clearTimeout(estTimer);
    estTimer = setTimeout(async () => {
      const seq = ++estSeq;
      const local = checkStages(S.stages)?.msg || checkSchedule(S.schedule, max)
        || (!Number.isInteger(S.passes) || S.passes < 1 ? "巡回数は 1 以上の整数にしてください" : "")
        || (!Number.isInteger(S.random) || S.random < 0 || S.random > 100 ? "ランダム性は 0〜100 の整数にしてください" : "");
      if (local) { estErr = local; $("#est").innerHTML = `<span class="err">${esc(local)}</span>`; return; }
      const q = new URLSearchParams({model: S.model, depth: JSON.stringify(S.stages), random: S.random, schedule: JSON.stringify(S.schedule), games: total()});
      const e = await api("GET", "estimate/selfplay?" + q).catch(err => ({error: err.message}));
      if (seq !== estSeq || !live()) return;
      estErr = e.error || "";
      if (e.error) { $("#est").innerHTML = `<span class="err">${esc(e.error)}</span>`; return; }
      $("#est").textContent = (e.eta != null ? `所要時間の目安: 約 ${fmtDur(e.eta)}(同じ条件で作った過去 ${e.samples} 件の記録から。1 局に約 ${e.game_sec.toFixed(2)} 秒)` : "所要時間の目安: まだ出せません(同じ種類のモデル・深さ・ランダム性で作った記録がないため)")
        + ` / 必要メモリの目安: 約 ${fmtBytes(e.mem)}(1 スレッドあたり約 ${solverFrom(modelFast()) ? 165 : 130} MB)`;
    }, 300);
  }
  $("#md").onchange = () => { S.model = $("#md").value; saveS(); fastNote(); estimate(); };
  main.querySelectorAll("input[name=op]").forEach(r => r.onchange = () => { S.openings = r.value; saveS(); $("#total").textContent = fmtInt(total()); estimate(); });
  $("#ps").oninput = () => { S.passes = Number($("#ps").value); saveS(); $("#total").textContent = Number.isInteger(S.passes) && S.passes >= 1 ? fmtInt(total()) : "—"; estimate(); };
  $("#rnd").oninput = () => { S.random = $("#rnd").value === "" ? NaN : Number($("#rnd").value); saveS(); estimate(); };
  $("#nm").oninput = () => { S.name = $("#nm").value.trim(); saveS(); outp(); };
  $("#defst").onclick = () => { S.stages = copy(DEFAULT_STAGES); saveS(); drawStages(); stagesChanged(); };
  scheduleEditor($("#sched"), S.schedule, sch => { S.schedule = sch; saveS(); estimate(); }, {max});
  $("#go").onclick = ev => busy(ev.currentTarget, start);
  // 入力を直したら、前回の開始時のエラーは消す
  $("#form").addEventListener("input", () => { if ($("#fmsg").className === "err") $("#fmsg").textContent = ""; });
  $("#total").textContent = fmtInt(total());
  drawStages(); outp(); stagesChanged();

  async function start() {
    const msg = $("#fmsg");
    const bad = !models.length ? "モデルがありません" : !S.name ? "データ名を入れてください" : !NAME_RE.test(S.name) ? "データ名は半角の英数字と _ で、1〜60 文字にしてください"
      : names.has(S.name) ? `同じ名前の教師データ「${S.name}」がすでにあります` : estErr;
    if (bad) { msg.className = "err"; msg.textContent = bad; return; }
    const mt = Math.max(S.schedule.default, ...S.schedule.slots.map(x => x[2]));
    msg.className = "muted"; msg.textContent = "確認中…";
    try {
      if (!(await confirmStart(mt, playMem(mt, solverFrom(modelFast()))))) { msg.textContent = ""; return; }
      msg.textContent = "開始しています…(初回はプログラムの準備に 1 分ほどかかります)";
      const r = await api("POST", "selfplay", {model: S.model, openings: S.openings, passes: S.passes, depth_stages: S.stages, random: S.random, schedule: S.schedule, name: S.name, teacher_dir: folder?.teacher_dir});
      store.set("spJob", r.id); msg.textContent = ""; ok(`自己対戦を開始しました: ${S.name}`);
      $("#nm").value = S.name = ""; saveS(); outp();   // 次の生成で同じ名前を使わないように空にする
      mon.refresh();
    } catch (e) { msg.className = "err"; msg.textContent = e.message; }
  }
  const mon = jobMonitor($("#monbody"), "selfplay", "spJob", "まだ自己対戦の実行はありません。左の欄から始めてください。", renderSelfplayHead, (B, j) => (B.innerHTML = spLive(j)));
  every(2000, mon.refresh);
}

// 時間帯表の編集。sch = {default, slots: [[開始, 終了, n]]}。入力のたびに onChange(sch) を呼ぶ
function scheduleEditor(el, sch, onChange, opt = {}) {
  sch = copy(sch);
  const max = opt.max || ENV?.logical_cores || 24;
  const num = v => (v === "" ? NaN : Number(v));
  function draw() {
    el.innerHTML = `<label>ふだん <input type="number" class="sd" min="1" max="${max}" value="${sch.default}"> スレッド</label> <span class="muted">(1〜${max}。下の時間帯以外で使う数)</span>
      ${sch.slots.map((s, i) => `<div class="slot"><span><input type="time" data-i="${i}" data-c="0" value="${s[0]}" aria-label="時間帯 ${i + 1} の開始"> 〜 <input type="time" data-i="${i}" data-c="1" value="${s[1]}" aria-label="時間帯 ${i + 1} の終了"></span>
      <span>→ <input type="number" data-i="${i}" data-c="2" min="0" max="${max}" value="${s[2]}" aria-label="時間帯 ${i + 1} のスレッド数"> スレッド</span><button data-del="${i}">削除</button></div>`).join("")}
      <button class="sadd">時間帯を追加</button> <span class="muted">日付をまたいでも構いません(例 22:00〜07:00)。時間帯どうしは重ねられません。0 にすると、その間は止まります(打っている局は最後まで打つ)</span>
      <p class="err serr"></p>`;
    el.querySelector(".sd").oninput = ev => { sch.default = num(ev.target.value); changed(); };
    el.querySelectorAll("input[data-i]").forEach(inp => inp.oninput = () => { const s = sch.slots[+inp.dataset.i]; s[+inp.dataset.c] = +inp.dataset.c === 2 ? num(inp.value) : inp.value; changed(); });
    el.querySelectorAll("button[data-del]").forEach(b => b.onclick = () => { sch.slots.splice(+b.dataset.del, 1); draw(); changed(); });
    el.querySelector(".sadd").onclick = () => { sch.slots.push(["22:00", "07:00", Math.max(1, Math.floor((sch.default || 2) / 2))]); draw(); changed(); };
    el.querySelector(".serr").textContent = checkSchedule(sch, max);
  }
  function changed() { el.querySelector(".serr").textContent = checkSchedule(sch, max); onChange(copy(sch)); }
  draw();
}

function renderSelfplayHead(H, j, refresh) {
  const s = j.settings;
  H.insertAdjacentHTML("beforeend", `<p class="muted">${esc(s.model)} 同士・定跡 ${esc(fmtOpenings(s.openings, s.openings_count))} × ${fmtInt(s.passes)} 巡・${esc(fmtDepth(s.depth_stages))}・ランダム性 ${s.random_pct} %</p>
    ${j.state === "running" ? `<h3>スレッド数を変える <span class="muted">(開始時の最大 ${s.max_threads} まで)</span></h3><div class="sp-sch"></div>
      <p><button class="sp-apply" disabled>変更を反映</button> <button class="sp-undo" disabled>変更を取り消す</button> <span class="muted sp-dirty"></span></p>
      <p><button data-act="graceful">区切りで停止</button> <button class="danger" data-act="kill">即停止</button>
      <span class="muted">${STOP_HELP.selfplay}</span></p>` : ""}
    ${j.resumable ? `<p><button class="primary" data-act="resume">再開</button> <span class="muted">まだ終わっていない試合から続けます</span></p>` : ""}
    <p>${j.state === "completed" ? `<a href="#data" data-sel-data="${esc(j.name)}">データ一覧で見る</a> ` : ""}<a href="#jobs/${esc(j.id)}">ログ・詳細</a></p>`);
  bindJobActions(H, j, refresh);
  if (j.state !== "running") return;
  let cur = null;
  const q = c => H.querySelector(c);
  const edit = base => scheduleEditor(q(".sp-sch"), base, sch => {
    cur = sch;
    q(".sp-apply").disabled = !!checkSchedule(sch, s.max_threads); q(".sp-undo").disabled = false;
    q(".sp-dirty").textContent = "未反映の変更があります";
  }, {max: s.max_threads});
  edit(s.schedule);
  q(".sp-undo").onclick = () => { cur = null; edit(s.schedule); q(".sp-apply").disabled = q(".sp-undo").disabled = true; q(".sp-dirty").textContent = ""; };
  q(".sp-apply").onclick = ev => busy(ev.currentTarget, async () => {
    try {
      await api("POST", `jobs/${j.id}/schedule`, cur);
      s.schedule = cur; cur = null;
      q(".sp-undo").disabled = true; q(".sp-dirty").textContent = "";
      ok("反映しました(2 秒ほどで切り替わり始めます)");
    } catch (e) { toast(e.message); }
  }).then(() => { q(".sp-apply").disabled = !cur; });
}
// 秒数を読みやすく(1 局の時間用。短い局は小数まで出す)
const fmtGameSec = s => s == null ? "—" : s < 10 ? `${s.toFixed(1)} 秒` : s < 60 ? `${Math.floor(s)} 秒` : s < 3600 ? `${Math.floor(s / 60)} 分${s % 60 >= 1 ? ` ${Math.floor(s % 60)} 秒` : ""}` : `${Math.floor(s / 3600)} 時間 ${Math.floor(s / 60) % 60} 分`;
const WORKER_JA = {ok: "順調", long: "長い", stuck: "詰まりの疑い", idle: "休み"};
// スレッドごとの様子。詰まった対局は終わらず、直前の対局の時間には出ないので、今の対局の経過時間で判定する(判定は devui_lib/jobs.py の _workers)
function spWorkers(j) {
  if (j.state !== "running") return "";
  const w = j.progress.workers;
  if (!w) return '<h3>詰まりの確認</h3><p class="muted">この自己対戦は、この表示ができる前のプログラムで動いています(始めた直後も、数秒間はこの表示になります)。「即停止」してから「再開」すると表示されます。終わった対局は残ります</p>';
  const T = w.threads, busyT = T.filter(t => t.elapsed != null), n = l => T.filter(t => t.level === l).length;
  const top = busyT.length ? Math.max(...busyT.map(t => t.elapsed)) : null;
  const [head, note] = {
    ok: ["順調です", `${busyT.length} スレッドが対局中。今の対局でいちばん長いものは ${fmtGameSec(top)}`],
    long: [`長い対局があります(${n("long")} スレッド)`, `重い局面を読んでいるだけのことも多いので、しばらく待ってください。${fmtGameSec(w.stuck_sec)} を超えると「詰まりの疑い」になります`],
    stuck: [`詰まっている疑いがあります(${T.length} スレッドのうち ${n("stuck")})`, "そのスレッドは、対局が終わるまでほかの対局を打てません。「即停止」してから「再開」すると、その対局を最初から打ち直します。終わった対局は残ります"],
    idle: ["対局中のスレッドはありません", "スレッド数の設定が 0 の時間帯か、始まる前か、終わるところです"],
    unknown: ["様子が分かりません", `${fmtGameSec(w.age)}前から更新されていません。PC がスリープしていたか、プログラムが止まっている可能性があります`],
  }[w.level];
  return `<h3>詰まりの確認</h3><div class="health ${w.level}" role="status"><b>${head}</b><br><span>${note}</span></div>
    <table class="mini workers"><thead><tr><th>スレッド</th><th class="num">今の対局の経過</th><th class="num">直前の対局</th><th>状態</th></tr></thead><tbody>${T.map(t =>
      `<tr class="${t.level}"><td>${t.n}</td><td class="num"${t.game != null ? ` title="試合番号 ${t.game}"` : ""}>${fmtGameSec(t.elapsed)}</td><td class="num"${t.last_game != null ? ` title="試合番号 ${t.last_game}"` : ""}>${t.last_sec == null ? "—" : `${fmtGameSec(t.last_sec)}で終了`}</td><td>${WORKER_JA[t.level]}</td></tr>`).join("")}</tbody></table>
    <p class="muted small">今の対局が ${fmtGameSec(w.long_sec)} を超えると「長い」、${fmtGameSec(w.stuck_sec)} を超えると「詰まりの疑い」です(最近の対局の長さから決めています)</p>`;
}
function spLive(j) {
  const p = j.progress;
  return `<div class="bar"><div style="width:${(100 * (p.fraction || 0)).toFixed(2)}%"></div></div>
    <p class="big">完了 ${fmtInt(p.done)} / ${fmtInt(p.total)} 局(${pct(p.fraction)})</p>
    <p>先手勝ち ${fmtInt(p.white)} / 後手勝ち ${fmtInt(p.black)} / 引き分け ${fmtInt(p.draw)}</p>
    <p>経過 ${fmtDur(p.elapsed)}${j.state === "running" ? `・残り ${fmtEta(p)}` : ""} <span class="muted">${p.avg_game_sec ? `(これまでの全局の平均 ${p.avg_game_sec.toFixed(2)} 秒と、時間帯ごとのスレッド数からの目安${p.eta_lo != null ? "。かっこ内はおよそ 95 % で収まる幅" : ""})` : ""}</span></p>
    ${j.state === "running" ? `<p>スレッド数: 今 <b>${p.active ?? "—"}</b> / 設定 <b>${p.target ?? "—"}</b> <span class="muted">(減らしたときは、対局が終わったスレッドから止まります)</span></p>` : ""}${spWorkers(j)}`;
}

// ---------------------------------------------------------------- 5. 実行中の処理
// 設定を「項目: 値」の形で見せる(入れ子の値だけ JSON のまま)
const SETTING_LABEL = {
  new: "測るモデル", prev: "比べる相手", pairs: "対局する組", rate_condition: "対局の条件", threads: "スレッド数", limit: "使う定跡の数の上限",
  model: "モデル", model_base: "元のモデル", models: "測るモデル", reference: "基準のモデル", bench_games: "読み直す対局の数", condition: "計測の条件", model_path: "モデルのファイル", model_type: "モデルの種類", model_sha256: "モデルの照合値(sha256)",
  openings: "定跡ファイル", openings_count: "定跡の数", passes: "巡回数", total_games: "総試合数",
  depth_stages: "読みの深さ", random_pct: "ランダム性(%)", schedule: "スレッド数の設定", max_threads: "最大スレッド数",
  type: "種類", model_id: "作るモデル", stem: "モデル名(ファイル名)", internal_name: "対局画面での表示名", out: "作るファイル",
  dataset: "教師データ", datasets: "教師データ", games: "試合数", params: "学習の設定", trials: "初期値を試す回数", dataset_sha256: "教師データの照合値(sha256)",
};
const fmtSchedule = sch => `ふだん ${sch.default}` + (sch.slots || []).map(x => `、${x[0]}〜${x[1]} は ${x[2]}`).join("");
const fmtSetting = (k, v) => k === "prev" ? fmtPrev(v) : k === "pairs" ? v.map(p => p.join(" 対 ")).join("\n") : k === "rate_condition" ? fmtCond(v) + (v === STD_COND ? "(標準)" : "") : k === "models" ? v.map(x => `${x.id}: ${fmtDepth(x.depth_stages)}`).join("\n") : k === "condition" ? `対局の照合値 ${v.games_id}、CPU ${v.cpu}` : k === "datasets" ? v.map(x => `${x.name || "(名前なし)"}(${fmtInt(x.games)} 試合)`).join(" + ") : k === "depth_stages" ? fmtDepth(v) : k === "schedule" && v && typeof v === "object" ? fmtSchedule(v)
  : k === "params" && v && typeof v === "object" ? Object.entries(v).map(([a, b]) => `${PARAM_LABEL[a] || a} ${b}`).join("、")
  : v !== null && typeof v === "object" ? Object.entries(v).map(([a, b]) => `${a}: ${b}`).join("\n") : v;
function kvList(obj) {
  return Object.entries(obj || {}).filter(([k, v]) => v !== null && !(k === "limit" && !v)).map(([k, v]) => `<dt title="${esc(k)}">${esc(SETTING_LABEL[k] || k)}</dt><dd>${esc(fmtSetting(k, v))}</dd>`).join("");
}
async function pageJobs() {
  const main = $("#main");
  const live = navGuard();
  main.innerHTML = `<h2>実行中・最近の処理</h2><p class="lead">学習・教師データ作成・強さや速さの計測の進み具合です。ブラウザやサーバーを閉じても処理は続きます。行を選ぶと設定とログが下に出ます。</p><p class="muted small" id="jtime"></p><div class="card scroll"><table id="t" data-cols="jobs"></table></div><div id="detail"></div>`;
  let selId = location.hash.split("/")[1] || store.get("jobSel");
  if (selId) store.set("jobSel", selId);   // リンクから開いた処理も、次に開いたときの選択にする
  let logTail = 200, lastTable = "", lastHead = "", lastLog = null, forceLog = false;
  const LOG_MAX = 5000;
  function select(id) {
    if (id === selId) { reveal($("#detail")); return; }
    selId = id; store.set("jobSel", id); history.replaceState(null, "", "#jobs/" + id);
    logTail = 200; lastHead = ""; lastLog = null;
    markSelected($("#t"), id);
    tick().then(() => reveal($("#detail")));
  }
  async function tick() {
    try {
      const list = await api("GET", "jobs");
      if (!live()) return;
      const html = `<thead><tr><th>内容</th><th>種類</th><th>状態</th><th class="num">進捗</th><th class="num">スレッド</th><th>開始</th></tr></thead><tbody>` +
        (list.length ? "" : '<tr><td colspan="6" class="muted">まだ処理はありません。「モデル開発」「教師データ作成」「モデル一覧」から始めます。</td></tr>') +
        list.map(j => `<tr data-key="${esc(j.id)}" class="${j.id === selId ? "sel" : ""}${j.discarded ? " gone" : ""}"><td class="what" title="${esc(jobWhat(j))}\n実行 ID: ${esc(j.id)}">${esc(jobWhat(j))}</td><td>${esc(j.kind_label)}</td><td>${stateTag(j)}${j.progress.workers?.level === "stuck" ? ' <span class="tag st-error" title="「教師データ作成」の画面で、スレッドごとの様子を見られます">詰まりの疑い</span>' : ""}</td>
          <td class="num">${pct(j.progress.fraction)}</td><td class="num">${j.state === "running" && j.kind === "selfplay" ? `今 ${j.progress.active ?? "?"} / 設定 ${j.progress.target ?? "?"}` : j.state === "running" ? j.threads : '<span class="muted">—</span>'}</td><td>${esc(fmtTime(j.created))}</td></tr>`).join("") + "</tbody>";
      // 内容が変わったときだけ描き直す(行のフォーカスを保つ)
      if (html !== lastTable) {
        const focused = document.activeElement?.closest?.("#t tr")?.dataset.key;
        $("#t").innerHTML = html; lastTable = html;
        selectableRows($("#t"), select);
        if (focused) $(`#t tr[data-key="${CSS.escape(focused)}"]`)?.focus();
      }
      $("#jtime").textContent = `最終更新 ${new Date().toLocaleTimeString("ja-JP")}(3 秒ごとに更新)`; $("#jtime").classList.remove("err");
      if (!selId || !list.some(j => j.id === selId)) { $("#detail").innerHTML = ""; lastHead = ""; return; }
      const id = selId;
      const [j, log] = await Promise.all([api("GET", "jobs/" + id), api("GET", `jobs/${id}/log?tail=${logTail}`)]);
      if (!live() || id !== selId) return;
      drawDetail(j, log);
    } catch (e) {
      if (!live()) return;
      $("#jtime").textContent = `更新できません: ${e.message}(表示は古い可能性があります)`; $("#jtime").classList.add("err");
    }
  }
  function drawDetail(j, log) {
    if (log.text) log.text = log.text.replace(/\x1b\[[0-9;]*m/g, "");   // 端末用の色の指定を取り除く
    const ex = j.exit, atts = j.attempts || [];
    const exNow = ex && (!atts.length || ex.attempt === atts[atts.length - 1].n);   // 今の試行の終了記録だけを出す
    const head = `<div class="card"><h3>${esc(j.kind_label)}: ${esc(jobWhat(j))} ${stateTag(j)}</h3>
      <dl class="kv">${kvList(j.settings)}<dt>実行 ID</dt><dd>${esc(j.id)}(記録は devui/runs の同じ名前のフォルダ)</dd>
      <dt>開始と終了</dt><dd>${atts.map(a => `${atts.length > 1 ? `${a.n} 回目: ` : ""}${fmtTime(a.started)} 〜 ${a.ended ? fmtTime(a.ended) : "(実行中)"} ${a.reason ? "(" + (REASON_JA[a.reason] || a.reason) + (a.code != null ? "、終了コード " + a.code : "") + ")" : ""}`).map(esc).join("\n")}</dd>
      ${exNow ? `<dt>終了の理由</dt><dd>${esc(j.reason_label)}${ex.code != null ? `(終了コード ${ex.code})` : ""}${ex.message ? "\n" + esc(ex.message) : ""}</dd>` : ""}
      <dt>経過</dt><dd class="elapsed"></dd></dl>
      <p>${j.state === "running" ? `${j.kind === "selfplay" ? '<button data-act="graceful">区切りで停止</button> ' : ""}<button class="danger" data-act="kill">即停止</button> <span class="muted">${STOP_HELP[j.kind] || ""}</span>` : ""}
         ${j.kind === "speed" && j.state === "completed" ? '<a href="#models">モデル一覧で結果を見る</a>' : ""}
         ${j.resumable ? '<button class="primary" data-act="resume">再開</button>' : ""}
         ${j.state !== "running" && !j.discarded && !(j.state === "completed" && j.finalized) ? '<button data-act="discard">破棄する</button> <span class="muted">再開しない場合に押すと、同じ名前を新しい処理で使えるようになります</span>' : ""}</p>
      <h3>ログ <span class="muted small loginfo"></span> <button class="more">もっと前を見る</button></h3><pre class="log" tabindex="0"></pre></div>`;
    if (head !== lastHead) {
      $("#detail").innerHTML = head; lastHead = head; lastLog = null;
      bindJobActions($("#detail"), j, tick);
      $("#detail .more").onclick = ev => busy(ev.currentTarget, () => { logTail = Math.min(LOG_MAX, logTail * 5); forceLog = true; return tick(); });
    }
    $("#detail .elapsed").textContent = fmtDur(j.progress.elapsed) + (j.state === "running" && j.progress.eta != null ? `・残り ${j.kind === "selfplay" ? fmtEta(j.progress) : `約 ${fmtDur(j.progress.eta)}`}(ここまでの速さからの目安)` : "");
    const n = log.text ? log.text.split("\n").length : 0;
    $("#detail .loginfo").textContent = `末尾 ${fmtInt(n)} 行${n < logTail ? "(全部)" : logTail >= LOG_MAX ? `(画面に出すのは ${fmtInt(LOG_MAX)} 行まで。全体は下のファイルを開いてください)` : ""}${log.path ? "・" + log.path : ""}`;
    $("#detail .more").disabled = n < logTail || logTail >= LOG_MAX;
    // ログは内容が変わったときだけ書き換える。末尾を見ているときだけ追従し、選択中は触らない
    const pre = $("#detail pre");
    if (log.text === lastLog) return;
    const sel = getSelection();
    const force = forceLog;   // 「もっと前を見る」を押したときは、選択中・スクロール中でも書き換える
    if (!force && sel && !sel.isCollapsed && pre.contains(sel.anchorNode)) return;
    forceLog = false;
    const atEnd = lastLog === null || pre.scrollHeight - pre.scrollTop - pre.clientHeight < 24;
    // 上へ戻って読んでいる間は書き換えない(末尾 N 行の窓が動いて、見ている行が流れていくため)
    if (!atEnd && !force) { $("#detail .loginfo").textContent += "・上にスクロール中は更新を止めています(末尾まで戻ると再開)"; return; }
    const fromEnd = pre.scrollHeight - pre.scrollTop;   // 末尾からの距離を保つ(前に行が増えても同じ行を見続ける)
    pre.textContent = log.text || "(ログはまだありません)"; lastLog = log.text;
    pre.scrollTop = atEnd ? pre.scrollHeight : pre.scrollHeight - fromEnd;
  }
  every(3000, tick);
}

refreshEnv().finally(() => { setHeaderHeight(); route(); });
