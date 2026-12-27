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
  if (method === "POST" && ["train", "selfplay", "rate"].includes(path) && isStale(await api("GET", "env"))) { $("#stale").hidden = false; throw new Error(STALE_MSG); }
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
// core / alpha は「先手用・後手用 × 手数の 4 区間」の 8 区分を別々に学習する
const BUCKET_TURN = {fir: ["4〜17", "18〜31", "32〜45", "46〜59"], sec: ["5〜18", "19〜32", "33〜46", "47〜60"]};
const SIDE_JA = {fir: "先手用", sec: "後手用"};
const bucketName = (side, b) => `${SIDE_JA[side]} ${BUCKET_TURN[side][b]} 手目`;
// 学習時の損失。plane = {fir: {train, cv_val, ...}, sec: ...} / core・alpha = {"fir.bucket0": 値, ...}
function lossSummary(L) {
  if (L.fir || L.sec) return ["fir", "sec"].filter(k => L[k]).map(k => `${SIDE_JA[k]} ${(L[k].cv_val ?? L[k].train)?.toFixed(5) ?? "—"}`).join(" / ");
  return ["fir", "sec"].map(k => {
    const v = [0, 1, 2, 3].map(b => L[`${k}.bucket${b}`]);
    return `${SIDE_JA[k]} 計 ${v.some(x => x == null) ? "—" : fmtInt(Math.round(v.reduce((a, b) => a + b, 0)))}`;
  }).join(" / ");
}
function lossTable(L) {
  if (typeof L === "string") return esc(L);
  if (L.fir || L.sec) return `<table class="mini"><thead><tr><th></th><th class="num">確認用の損失</th><th class="num">(学習前)</th><th class="num">学習用の損失</th><th class="num">反復回数</th></tr></thead><tbody>${["fir", "sec"].filter(k => L[k]).map(k =>
    `<tr><td>${SIDE_JA[k]}</td><td class="num">${L[k].cv_val?.toFixed(5) ?? "—"}</td><td class="num">${L[k].cv_init?.toFixed(5) ?? "—"}</td><td class="num">${L[k].train?.toFixed(5) ?? "—"}</td><td class="num">${fmtInt(L[k].iters)}</td></tr>`).join("")}</tbody></table>
    <span class="muted small">1 局面あたりの値。小さいほど教師データに近い。確認用 = 学習に使わなかった試合で測った値の平均</span>`;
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
let ENV = null, RANKED = [];   // RANKED = 強さの順に並べたモデル(計測済みだけ)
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
    if (running) return;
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
    <div class="card scroll"><table id="t"></table></div><div id="detail"></div>`;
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
async function pageModels() {
  const main = $("#main");
  const live = navGuard();
  const [models, rt, datasets] = await Promise.all([api("GET", "models"), api("GET", "ratings"), api("GET", "datasets")]);
  if (!live()) return;
  main.innerHTML = `<h2>モデル一覧</h2><p class="lead">学習済みのモデル(評価関数の重みファイル)と、その強さの一覧です。行を選ぶと詳細が下に出ます。</p>
    <div class="card"><label>強さを測った対局の条件 <select id="cond"></select></label>
    <details class="help"><summary>表の見方</summary><dl class="kv"><dt>名前</dt><dd>「種類-ファイル名」です(plane-ver0_1 は weights/plane/ver0_1.bin)。release- で始まるものは、リリースしたモデルです(release-plane-Mercury は weights/release/plane/Mercury.bin)</dd>
      <dt>種類</dt><dd>${Object.entries(TYPE_INFO).map(([k, t]) => `${k} = ${t.desc}`).join("\n")}\nplane_US_stick = plane に、棒(縦に積む 4 マス)ごとの点数を足したもの(この画面では学習できません)</dd>
      <dt>強さ μ</dt><dd>対局の勝敗から計算した強さ(TrueSkill)。大きいほど強い</dd><dt>誤差 σ</dt><dd>強さの推定の不確かさ。対局を重ねるほど小さくなる</dd>
      <dt>控えめな強さ μ−3σ</dt><dd>誤差を差し引いた強さ。順位はこの値の大きい順です</dd><dt>Elo</dt><dd>別の方法で計算した参考値。random8 を 0 とする</dd>
      <dt>random8</dt><dd>比較の基準にする相手。8 手先まで読むが、勝ち負けが見えなければランダムに指す。モデル一覧には出ませんが順位には数えるので、順位の番号が飛ぶことがあります</dd>
      <dt>学習時の損失</dt><dd>自己対戦のときの評価値(探索の結果)を勝率に直したものとの、ずれの大きさ(交差エントロピー)。試合の勝敗とのずれではありません。小さいほど近い\nplane は 1 局面あたりの平均、core と alpha は全局面の合計(計)。種類や教師データが違うモデルどうしでは比べられません</dd></dl></details></div>
    <div class="card scroll"><table id="t"></table></div><div id="rate-box"></div><div id="detail"></div><div class="card"><h3>データとモデルのつながり</h3><div id="lineage"></div></div>`;
  const conds = rt.conditions;
  let cond = store.get("cond", conds[0]);
  if (!conds.includes(cond)) cond = conds[0];
  $("#cond").innerHTML = conds.map(c => `<option value="${esc(c)}" ${c === cond ? "selected" : ""}>${esc(fmtCond(c))}</option>`).join("") || "<option>(記録なし)</option>";
  $("#cond").onchange = () => { cond = $("#cond").value; store.set("cond", cond); drawTable(); };
  function lossCell(m) {
    if (!m.loss) return UNK;
    if (typeof m.loss === "string") return esc(m.loss) + kindTag(m.loss_kind);
    return esc(lossSummary(m.loss));   // 区分ごとの値は詳細に出す
  }
  let R;
  function drawTable() {
    R = rt.by_condition[cond] || {table: [], history: {}, vs: {}};
    const rank = Object.fromEntries(R.table.map((r, i) => [r.model, {...r, rank: i + 1}]));
    // 表示順: 計測済み(μ-3σ の大きい順)→ 未計測
    const sorted = models.slice().sort((a, b) => (rank[a.rating_id]?.rank ?? 1e9) - (rank[b.rating_id]?.rank ?? 1e9));
    RANKED = sorted.filter(m => rank[m.rating_id]).map(m => m.id);
    $("#t").innerHTML = `<thead><tr><th class="num">順位</th><th>名前</th><th>種類</th><th class="num">強さ μ</th><th class="num">誤差 σ</th><th class="num">控えめな<br>強さ μ−3σ</th><th class="num">Elo<br>(参考)</th><th class="num">対局数</th><th>学習に使った教師データ</th><th>作成日時</th><th>学習時の損失</th></tr></thead><tbody>` +
      (sorted.length ? "" : '<tr><td colspan="11" class="muted">weights フォルダにモデルがありません</td></tr>') +
      sorted.map(m => {
        const r = rank[m.rating_id];
        const rc = r ? `<td class="num">${r.rank}</td>` : "<td></td>";
        const rv = r ? `<td class="num">${r.mu.toFixed(2)}</td><td class="num">${r.sigma.toFixed(3)}</td><td class="num">${r.conservative.toFixed(2)}</td><td class="num">${r.elo.toFixed(0)}</td><td class="num">${fmtInt(r.games)}</td>`
          : `<td colspan="5" class="muted">未計測 <button data-rate="${esc(m.id)}">強さを測る…</button></td>`;
        return `<tr data-key="${esc(m.id)}" class="${m.id === store.get("modelSel") ? "sel" : ""}">${rc}<td>${esc(m.id)}${m.rating_id !== m.id ? ` <span class="kind">(強さの記録では ${esc(m.rating_id)})</span>` : ""}</td><td>${m.type}</td>${rv}
          <td>${dsNames(m).length ? esc(dsLabel(m)) + kindTag(m.dataset_kind) : UNK}</td><td>${esc(fmtTime(m.created))}${kindTag(m.created_kind)}</td><td>${lossCell(m)}</td></tr>`;
      }).join("") + "</tbody>";
    $("#t").querySelectorAll("button[data-rate]").forEach(b => b.onclick = () => rateDialog(models, b.dataset.rate));
    selectableRows($("#t"), key => select(key, true));
    select(store.get("modelSel"), false, true);
  }
  // 行を選ぶと、その詳細だけを描き直す(一覧の取り直しはしない)
  function select(key, byUser, force = false) {
    const m = models.find(x => x.id === key);
    markSelected($("#t"), m ? key : null);
    if (!m) { $("#detail").innerHTML = ""; return; }
    if (!force && $("#detail").dataset.id === key) { if (byUser) reveal($("#detail")); return; }
    store.set("modelSel", key);
    drawModelDetail(m, R, models, cond, () => { $("#detail").dataset.id = ""; route(); });
    $("#detail").dataset.id = key;
    if (byUser) reveal($("#detail"));
  }
  drawTable();
  drawLineage($("#lineage"), models, datasets);
}

function drawModelDetail(m, R, models, cond, reload) {
  const vs = R.vs[m.rating_id] || [];
  const wl = a => `${fmtInt(a[0])}-${fmtInt(a[1])}-${fmtInt(a[2])}`;
  const rate = (a, b) => { const n = a[0] + a[1] + a[2] + b[0] + b[1] + b[2]; return n ? (100 * (a[0] + b[0] + 0.5 * (a[2] + b[2])) / n).toFixed(2) + " %" : "—"; };
  const vsRows = vs.map(v => `<tr><td>${esc(v.opponent)}</td><td class="num">${wl([v.first[0] + v.second[0], v.first[1] + v.second[1], v.first[2] + v.second[2]])}</td><td class="num">${wl(v.first)}</td><td class="num">${wl(v.second)}</td><td class="num">${rate(v.first, v.second)}</td><td>${esc(fmtTime(v.completed))}</td></tr>`).join("");
  const tr = m.meta?.training;
  const man = m.meta?.manual || {};
  const f = (k, label, ph = "") => `<label>${label} <input type="text" data-k="${k}" value="${esc(man[k] || "")}" placeholder="${ph ? "例: " + esc(ph) : ""}" size="28"></label>`;
  $("#detail").innerHTML = `<div class="card"><h3>${esc(m.id)} <span class="muted">${esc(m.path)}</span></h3>
    <p class="muted">対局画面での表示名: ${esc(m.internal_name || "—")}</p>
    <div class="row"><div class="fit"><h3>相手ごとの勝敗 <span class="muted">(勝-負-引き分け。${esc(fmtCond(cond))})</span></h3>
      ${vs.length ? `<div class="tscroll"><table><thead><tr><th>相手</th><th class="num">合計</th><th class="num">先手のとき</th><th class="num">後手のとき</th><th class="num">勝率(引き分け = 0.5 勝)</th><th>記録日時</th></tr></thead><tbody>${vsRows}</tbody></table></div>` : '<p class="muted">この条件の対局はありません</p>'}
      </div><div class="fit"><h3>強さの推移 <span class="muted">(線 = 強さ μ、薄い帯 = 誤差の範囲 ±3σ)</span></h3><p class="muted small">計測のたびに全モデルの対局から計算し直すので、モデルが同じでも値は動きます</p><div id="hist"></div></div></div>
    <h3>学習の記録</h3><dl class="kv">${tr ? `<dt>教師データ</dt><dd>${esc(dsDetail(tr))}</dd>
      <dt>学習の設定</dt><dd>${esc(fmtSetting("params", tr.settings))}${tr.trials ? `、${PARAM_INFO.trials[0]} ${tr.trials}` : ""}</dd>` : ""}
      <dt>損失</dt><dd class="rich">${m.loss ? lossTable(m.loss) + kindTag(m.loss_kind) : UNK}</dd>
      ${tr ? `<dt>所要時間</dt><dd>${fmtDur(tr.elapsed_sec)}(${tr.threads} スレッド)</dd><dt>プログラム</dt><dd>${esc(tr.program)}</dd><dt>コードの版(git)</dt><dd>${esc(fmtGit(tr.git))}</dd><dt>ビルド設定</dt><dd>${esc(tr.build_flags)}</dd>` : ""}</dl>
      ${tr ? "" : '<p class="muted">この画面で学習したモデルではないため、設定などの記録はありません。分かる項目は下の欄に入力できます。</p>'}
    <h3>自分で記入する <span class="muted">(任意。記録がない項目を補うためのメモです。一覧には「手入力」と付けて表示し、モデルのファイルは変わりません)</span></h3><div id="manual">${f("created", "作成日時")}${f("dataset", "学習に使った教師データ(データ一覧の名前。2 つ以上は , で区切る)", "ver8_1, ver8_2")}${f("loss", "学習時の損失")}${f("note", "メモ")}
      <button id="save-manual">保存</button></div>
    <p><button id="rate-btn">このモデルの強さを測る…</button></p></div>`;
  const h = R.history[m.rating_id] || [];
  if (h.length) {
    const t = h.map(r => Date.parse(r.computed.replace(" ", "T")));
    lineChart($("#hist"), [{name: "μ", color: "var(--series-1)", points: h.map((r, i) => [t[i], r.mu]),
      band: h.map((r, i) => [t[i], r.mu - 3 * r.sigma, r.mu + 3 * r.sigma]), markers: true,
      extra: p => { const r = h[t.indexOf(p[0])]; return r ? `(σ ${r.sigma.toFixed(3)}、Elo ${r.elo.toFixed(0)}、${fmtInt(r.games)} 局)` : ""; }}],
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
}

// レーティング計測の設定欄。1 つだけ出す(別のモデルで開くと置き換える)
function rateDialog(models, newId) {
  const box = $("#rate-box");
  const others = models.filter(x => x.id !== newId);
  const best = RANKED.find(id => id !== newId);
  const lastPrev = others.some(x => x.id === store.get("ratePrev")) ? store.get("ratePrev") : best;
  const opts = others.map(x => `<option value="${esc(x.id)}" ${x.id === lastPrev ? "selected" : ""}>${esc(x.id)}${x.id === best ? "(今いちばん強い)" : ""}</option>`).join("");
  const cores = ENV?.logical_cores || 8;
  box.innerHTML = `<div class="card dialog"><h3>強さを測る(レーティング計測): ${esc(newId)} <button type="button" class="close" aria-label="閉じる">×</button></h3>
    <p>次の 3 組を対局させ、勝敗から強さを計算します。1 組 5,850 局(定跡 4 手の 2,925 通り × 先手と後手の入れ替え)を、8 手読み・35 手目から全読みで打ちます。上の組から順に始め、空いたスレッドは前の組の終わりを待たずに次の組へ進みます。</p>
    <ul class="r-pairs"></ul>
    <p><b>数時間以上かかることがあります。</b><span class="r-last"></span>途中で止めても続きから再開でき、すでに記録のある組は打ち直しません。</p>
    <p class="muted">random8 = 8 手先まで読むが、勝ち負けが見えなければランダムに指す基準の相手。結果は Rating フォルダに記録されます。比べる相手は、強さの近いモデルか、今いちばん強いモデルにすると差が分かりやすくなります。</p>
    <label>比べる相手のモデル <select class="r-prev">${opts}</select></label><label>スレッド数 <input class="r-th" type="number" min="1" max="${cores}" value="${cores}"></label>
    <span class="muted r-mem"></span> <button class="primary r-go">計測を開始</button></div>`;
  const q = s => box.querySelector(s);
  q(".close").onclick = () => (box.innerHTML = "");
  const mem = () => (q(".r-mem").textContent = `必要メモリの目安 約 ${fmtBytes(q(".r-th").value * 130 * 1024 ** 2)}`);
  q(".r-th").oninput = mem; mem();
  const pairs = () => (q(".r-pairs").innerHTML = [[newId, q(".r-prev").value || "—"], [newId, "random8"], [q(".r-prev").value || "—", "random8"]].map(([a, b]) => `<li>${esc(a)} 対 ${esc(b)}</li>`).join(""));
  q(".r-prev").onchange = () => { store.set("ratePrev", q(".r-prev").value); pairs(); };
  pairs();
  // 数時間かかる処理なので、前回の実績を目安として出す
  api("GET", "jobs").then(l => {
    const j = l.find(x => x.kind === "rate" && x.state === "completed"), el = q(".r-last");
    if (j && el) el.textContent = `前回(${j.settings.new} 対 ${j.settings.prev}、${j.threads} スレッド)は ${fmtDur(j.progress.elapsed)} かかりました。`;
  }).catch(() => {});
  q(".r-go").onclick = ev => busy(ev.currentTarget, async () => {
    const threads = +q(".r-th").value;
    if (!Number.isInteger(threads) || threads < 1 || threads > cores) { toast(`スレッド数は 1〜${cores} の整数で指定してください`); return; }
    if (!others.length) { toast("比べる相手のモデルがありません"); return; }
    try {
      if (!(await confirmStart(threads, threads * 130 * 1024 ** 2))) return;
      const r = await api("POST", "rate", {new: newId, prev: q(".r-prev").value, threads});
      ok("強さの計測を開始しました"); location.hash = "#jobs/" + r.id;
    } catch (e) { toast(e.message); }
  });
  reveal(box); q(".r-prev").focus();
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
  const [label, , lo, hi, int] = PARAM_INFO[k] || [];
  if (!label) return "";
  const v = value === "" ? NaN : Number(value);
  if (int ? Number.isInteger(v) && v >= lo && v <= hi : v > lo && v < hi) return "";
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
  if (!["plane", "core", "alpha"].includes(S.type)) S.type = "plane";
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
    const all = t === "plane" ? p : {trials: defs.trials_default, ...p};
    if (t !== "plane") prm.trials = S.trials || defs.trials_default;
    const pf = Object.entries(all).map(([k, v]) => { const I = PARAM_INFO[k] || [k, ""]; return `<label for="p-${k}">${esc(I[0])}</label><input id="p-${k}" type="number" step="any" data-p="${k}" data-def="${esc(v)}" value="${esc(prm[k] ?? v)}" aria-describedby="d-${k}"><span class="muted small" id="d-${k}">${esc(I[1])}</span>`; }).join("");
    $("#form").innerHTML = `<h3>1. 評価関数の種類</h3>
      <div class="types">${Object.entries(TYPE_INFO).map(([x, i]) => `<label><input type="radio" name="ty" value="${x}" ${x === t ? "checked" : ""}> <b>${x}</b> <span class="muted">${esc(i.desc)}</span></label>`).join("")}</div>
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
        <p class="muted" id="inmhelp">対局プログラムや Web 版の画面に、モデルの名前として出る文字です(Web 版に出すには、別にモデルの登録とビルドが必要です)。ファイル名や、この画面の一覧での名前は変わりません。空のままなら、モデル名の _ を . に変えたものになります(ver0_2 → ver0.2)。空白を除く半角の英数字・記号${t === "plane" ? "で 31 文字まで" : ""}。</p></details>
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
      $("#limit").textContent = S.type !== "plane" && g > 1000000 ? `core / alpha の学習に使えるのは合計 1,000,000 試合までです(今の選択は ${fmtInt(g)} 試合)` : "";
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
      <p class="muted">どちらも リポジトリのフォルダの中です</p>
      <p>一覧での名前: <b>${esc(id)}</b> / 対局画面での表示名: <b>${esc(nm || S.internal ? displayName(S) : "モデル名")}</b></p>`;
  }
  function nameError() {
    if (!NAME_RE.test(S.name || "")) return "モデル名は半角の英数字と _ で、1〜60 文字にしてください(. や - は使えません)";
    if (ids.has(`${S.type}-${S.name}`)) return `同じ名前のモデル ${S.type}-${S.name} がすでにあります。別の名前にしてください`;
    const inm = displayName(S);
    if (![...inm].every(c => c.charCodeAt(0) > 32 && c.charCodeAt(0) < 127)) return "表示名は、空白を除く半角の英数字・記号にしてください";
    if (S.type === "plane" && inm.length > 31) return S.internal ? `plane の表示名は 31 文字までです(今 ${inm.length} 文字)` : `plane の表示名は 31 文字までです(今 ${inm.length} 文字)。モデル名を短くするか、「対局画面での表示名を変える」で短い表示名を入れてください`;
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
const jobWhat = j => j.kind === "rate" ? `${j.settings.new} 対 ${j.settings.prev}` : j.kind === "train" ? j.settings.model_id : j.name;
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
};
const KILL_NOTE = {
  train: "学習は再開できません(最初からやり直し)。",
  selfplay: "打っている局は、再開したときに最初から打ち直します。",
  rate: "あとで「再開」すると、続きの局から計測します。",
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
    <p class="big">${s.type === "plane" ? `交差検証 ${p.cv_done ?? 0}/${p.cv_total ?? "?"} → 仕上げ ${p.final_done ?? 0}/2` : `${fmtInt(p.units_done)} / ${fmtInt(p.units_total)} 回`}</p>
    <p class="muted small">${s.type === "plane" ? `交差検証(先手用・後手用 × ${s.params.k_fold} 分割)で反復回数を決めたあと、全試合を使って先手用と後手用を仕上げます` : `8 区分(先手用・後手用 × 手数の 4 区間)それぞれで、初期値を ${p.trials} 回試します`}</p>
    <p>経過 ${fmtDur(p.elapsed)}${j.state === "running" ? `・残り ${p.eta == null ? "計算中" : `約 ${fmtDur(p.eta)}`} <span class="muted">(ここまでの速さからの目安)</span>` : ""}</p><div class="tchart"></div>`;
  const C = el.querySelector(".tchart");
  if (s.type === "plane" && p.cv) {
    const series = Object.entries(p.cv).map(([k, pts]) => ({group: SIDE_JA[k.split(".")[0]], name: `${SIDE_JA[k.split(".")[0]]} ${+k.split(".")[1] + 1} 回目`, color: k.startsWith("fir") ? "var(--series-1)" : "var(--series-2)", width: 1.5, opacity: 0.8, points: pts.map(x => [x[0], x[1]])}));
    C.innerHTML = "<h3>確認用の損失 <span class=\"muted\">(下がるほど良い。線 1 本が交差検証の 1 回)</span></h3>" + legend([{name: "先手用", color: "var(--series-1)"}, {name: "後手用", color: "var(--series-2)"}]) + '<div class="tc"></div>';
    lineChart(C.querySelector(".tc"), series, {xLabel: "反復回数", fmtY: v => v.toFixed(5)});
  } else if (p.buckets && p.buckets.length) {
    const b = p.buckets[p.buckets.length - 1];
    C.innerHTML = `<h3>${bucketName(b.s === 0 ? "fir" : "sec", b.b)}の損失 <span class="muted">(下がるほど良い。線 1 本が初期値 1 つ。8 区分の ${p.buckets.length} 番目、${b.done}/${b.trials} 回、ここまでの最良 ${b.best?.toFixed(3) ?? "—"})</span></h3><div class="tc"></div>
      <table><thead><tr><th>区分</th><th class="num">終わった回数</th><th class="num">最良の損失</th></tr></thead><tbody>${p.buckets.map(x => `<tr><td>${bucketName(x.s === 0 ? "fir" : "sec", x.b)}</td><td class="num">${x.done}/${x.trials}</td><td class="num">${x.best?.toFixed(3) ?? "—"}</td></tr>`).join("")}</tbody></table>`;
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
    <label>先手と後手の両方に使うモデル <select id="md">${models.map(m => `<option ${m.id === S.model ? "selected" : ""}>${esc(m.id)}</option>`).join("")}</select></label>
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
      [`devui/meta/datasets/${f}.json`, "作成条件の記録"]])}<p class="muted">CSV の保存先は「データ一覧」の「教師データのフォルダ」で変えられます。devui は リポジトリのフォルダの中にあります。途中で止めている間は、CSV はまだ作られません</p>`;
  }
  const readCell = d => !Number.isInteger(d) || d < 0 || d > 33 ? "—" : d >= 33 ? "全読み(34 手)" : (d + 1) + " 手読み";
  function drawStages() {
    $("#stg").innerHTML = S.stages.map((s, i) => `<tr><td><input type="number" data-i="${i}" data-c="0" min="1" max="64" value="${s[0]}" ${i === 0 ? "disabled" : ""} aria-label="${i + 1} 段目の開始手数"></td>
      <td><input type="number" data-i="${i}" data-c="1" min="0" max="33" value="${s[1]}" aria-label="${i + 1} 段目の深さ"></td><td class="muted rd">${readCell(s[1])}</td>
      <td>${i > 0 ? `<button data-del="${i}">削除</button>` : ""}</td></tr>`).join("");
    // 入力中は表を描き直さない(Tab で次の欄へ進めるように)。読み手数の表示とエラーだけ更新する
    $("#stg").querySelectorAll("input").forEach(inp => inp.oninput = () => {
      const v = inp.value === "" ? NaN : Number(inp.value);
      S.stages[+inp.dataset.i][+inp.dataset.c] = v;
      if (+inp.dataset.c === 1) inp.closest("tr").querySelector(".rd").textContent = readCell(v);
      saveS(); stagesChanged();
    });
    $("#stg").querySelectorAll("button[data-del]").forEach(b => b.onclick = () => { S.stages.splice(+b.dataset.del, 1); saveS(); drawStages(); stagesChanged(); });
    $("#addst").disabled = S.stages.length >= 8;
  }
  function stagesChanged() {
    const e = checkStages(S.stages);
    $("#stgerr").textContent = e ? e.msg : "";
    $("#stg").querySelectorAll("input").forEach(i => i.classList.toggle("invalid", !!e && e.bad.some(([r, c]) => r === +i.dataset.i && c === +i.dataset.c)));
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
        + ` / 必要メモリの目安: 約 ${fmtBytes(e.mem)}(1 スレッドあたり約 130 MB)`;
    }, 300);
  }
  $("#md").onchange = () => { S.model = $("#md").value; saveS(); estimate(); };
  main.querySelectorAll("input[name=op]").forEach(r => r.onchange = () => { S.openings = r.value; saveS(); $("#total").textContent = fmtInt(total()); estimate(); });
  $("#ps").oninput = () => { S.passes = Number($("#ps").value); saveS(); $("#total").textContent = Number.isInteger(S.passes) && S.passes >= 1 ? fmtInt(total()) : "—"; estimate(); };
  $("#rnd").oninput = () => { S.random = $("#rnd").value === "" ? NaN : Number($("#rnd").value); saveS(); estimate(); };
  $("#nm").oninput = () => { S.name = $("#nm").value.trim(); saveS(); outp(); };
  $("#addst").onclick = () => { const l = S.stages[S.stages.length - 1]; S.stages.push([Math.min(64, (Number.isInteger(l[0]) ? l[0] : 1) + 2), Number.isInteger(l[1]) ? l[1] : 7]); saveS(); drawStages(); stagesChanged(); };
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
      if (!(await confirmStart(mt, mt * 130 * 1024 ** 2))) { msg.textContent = ""; return; }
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
  new: "測るモデル", prev: "比べる相手", threads: "スレッド数", limit: "使う定跡の数の上限",
  model: "モデル", model_path: "モデルのファイル", model_type: "モデルの種類", model_sha256: "モデルの照合値(sha256)",
  openings: "定跡ファイル", openings_count: "定跡の数", passes: "巡回数", total_games: "総試合数",
  depth_stages: "読みの深さ", random_pct: "ランダム性(%)", schedule: "スレッド数の設定", max_threads: "最大スレッド数",
  type: "種類", model_id: "作るモデル", stem: "モデル名(ファイル名)", internal_name: "対局画面での表示名", out: "作るファイル",
  dataset: "教師データ", datasets: "教師データ", games: "試合数", params: "学習の設定", trials: "初期値を試す回数", dataset_sha256: "教師データの照合値(sha256)",
};
const fmtSchedule = sch => `ふだん ${sch.default}` + (sch.slots || []).map(x => `、${x[0]}〜${x[1]} は ${x[2]}`).join("");
const fmtSetting = (k, v) => k === "datasets" ? v.map(x => `${x.name || "(名前なし)"}(${fmtInt(x.games)} 試合)`).join(" + ") : k === "depth_stages" ? fmtDepth(v) : k === "schedule" && v && typeof v === "object" ? fmtSchedule(v)
  : k === "params" && v && typeof v === "object" ? Object.entries(v).map(([a, b]) => `${PARAM_LABEL[a] || a} ${b}`).join("、")
  : v !== null && typeof v === "object" ? Object.entries(v).map(([a, b]) => `${a}: ${b}`).join("\n") : v;
function kvList(obj) {
  return Object.entries(obj || {}).filter(([k, v]) => v !== null && !(k === "limit" && !v)).map(([k, v]) => `<dt title="${esc(k)}">${esc(SETTING_LABEL[k] || k)}</dt><dd>${esc(fmtSetting(k, v))}</dd>`).join("");
}
async function pageJobs() {
  const main = $("#main");
  const live = navGuard();
  main.innerHTML = `<h2>実行中・最近の処理</h2><p class="lead">学習・教師データ作成・強さの計測の進み具合です。ブラウザやサーバーを閉じても処理は続きます。行を選ぶと設定とログが下に出ます。</p><p class="muted small" id="jtime"></p><div class="card scroll"><table id="t"></table></div><div id="detail"></div>`;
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
        list.map(j => `<tr data-key="${esc(j.id)}" class="${j.id === selId ? "sel" : ""}${j.discarded ? " gone" : ""}"><td title="${esc(j.id)}">${esc(jobWhat(j))}</td><td>${esc(j.kind_label)}</td><td>${stateTag(j)}${j.progress.workers?.level === "stuck" ? ' <span class="tag st-error" title="「教師データ作成」の画面で、スレッドごとの様子を見られます">詰まりの疑い</span>' : ""}</td>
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
