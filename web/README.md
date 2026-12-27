# 立体四目並べ Web 版

既存の C++ 探索エンジン(`code/*.hpp`)を Emscripten で WebAssembly 化し、
Three.js の 3D UI から対局できるようにしたもの。**サーバ不要の静的サイト**。

設計: `docs/設計書/Web公開/implementation-plan-web-ui-3d.md`
実測: `docs/実行結果/benchmark-results-wasm.md`

**モデル選択と読み手数スケジュール**(2026-09-20 追加)
設計: `docs/設計書/Web公開/implementation-plan-model-select-and-custom-depth.md`
実測: `docs/実行結果/benchmark-results-web-model-select.md`

- **モデル** = (探索エンジン, 重みバージョン)の組。`weights/` をまるごと WASM に埋め込んでいる。

  | | 重み | 探索 |
  |---|---|---|
  | `alpha` | ver7.2(重みが組み込み) / ver8.1 / ver8.2 / ver8.2.5 | `main_alpha_pvs_eval_inc_tbl_id_w` 相当 |
  | `core` | ver1.0 | `main_core2` 相当 |
  | `plane` | Mercury / Mercury2 | `core` と同じ探索。評価は鉛直 10 面の面パターン表だけ |
  | `plane_US_stick` | Mercury3(**既定**) | `core` と同じ探索。評価は面パターン表に、棒(縦に積む 4 マス)ごとの点数を足したもの(`code/evaluate_stick.hpp`) |
  | `fast` | Venus | 高速版。Mercury2 と同じ重みで、見込みの薄い手を浅く読み(`code/forward_prune.hpp`)、27 手目からは読み切りの探索器(`code/solver/`)で勝敗を決める |

  `fast` は、枝刈りで軽くなる分だけ、表の読み手数より深く読む(Venus は +2 手。強さの計測と同じ設定)。画面の「次は n 手目 / N 手読み」には実際に読む手数が出る。
  読み切りの探索器は、最終盤の判定表を読み終えてから使う(作業用のメモリが足りないときは使わない)。表を読んだ後のエンジンのメモリは約 440 MB。
  全読みになる手番では、探索器が 20 億局面まで読む(ほかの手番は 10 万局面まで)。読み手数の表で 29 手目などから 30 手読みにすると、1 手に 1 分以上かかる局面がある。
  上限が 1 億だったときは、そこで決まらない局面で何時間もかかる読みに進み、画面が止まったままになっていた。難易度プリセットは全読みが 37 手目からなので、もともと上限に届かない。
  研究モードと研究盤の「検討」「棋譜解析」は「N 手読みちょうど」の値を出すので、枝刈りも探索器も使わない(値は Mercury2 と同じになる)。

  一覧は強い順に並び、既定はその先頭(いちばん強いモデル)。順番は `code/web/engine_api2.cpp` の `MODEL_BY_STRENGTH` で決める(根拠のレーティングもそこに書く)。
  ブラウザに設定が保存されている人は、保存されているモデルのまま。番号は保存された設定が使うので、モデルの並びの順番は変えない。

  重みを足すときは `weights/alpha/` などに置き、`code/web/engine_api2.cpp` の `MODELS[]` の末尾に 1 行足し、`MODEL_BY_STRENGTH` の強さの順の位置に番号を入れて再ビルドする。
  `plane` の重みはバイナリで、公開するファイル(`weights/release/plane/*.bin`)だけを `web/tools/build.ps1` の `--embed-file` に 1 行ずつ足す。
  `plane_US_stick` もバイナリで、`weights/release/plane_US_stick/*.stick` を同じように足す。
  `fast` は設定(`weights/release/fast/*.fast`)と同梱の重み(`.bin`)の 2 つを足す。
- **評価値**は画面上部に大きく出る(将棋中継の評価値表示と同じ読み方。黒視点)。
- **読み手数**: 「n 手目以降 N 手読み」を最大 8 行まで自由に指定できる。N は 2〜30 の偶数のみ
  (評価関数が偶数手読みを前提にしているため)。難易度プリセットを選ぶと表に流し込まれ、
  そこから編集すると「カスタム」に切り替わる。設定は localStorage に保存される。
- **中止ボタンは無い**。重い設定は 1 手に数分かかりページが応答しなくなるので、
  UI が事前に警告を出す(core と plane はしきい値が 1 段低い)。

**研究モード**(2026-09-20 追加)
設計: `docs/設計書/Web公開/implementation-plan-research-analysis.md`
実測: `docs/実行結果/benchmark-results-web-research.md`

画面上部の「研究モード」にチェックを入れると、対局ではなく**任意局面の形勢判断**ができる。

- **AI は自動で指さない**。白黒の両方を自分でクリックして、調べたい局面まで並べる。
  「一手戻す」は **1 手ずつ**(対局モードの「一手戻る」は AI 手 + 自分の手の 2 手戻し)。
- 「解析開始」で **8 手読みから 2 手ずつ深化**し、1 反復ごとに結果が届く。
  **読み手数に上限は無い**。終わるのは次の 3 つだけ:
  - 人が「停止」を押した
  - 空きマス数を超えた(= 全読み。これ以上深めても値は変わらない)
  - 勝敗を読み切った
- **上位 3 手**(1〜5 手に変更可)の評価値と黒勝率を出す。値は**厳密**で、
  盤面には 1 位 = 金 / 2 位 = 銀 / 3 位 = 銅のリングが出る。
- 評価値は**常に黒視点**。読み切ったときは数字ではなく「黒 必勝 / 白 必勝」と出る。

> **停止は反復の合間にしか効かない。** WASM の探索は同期実行で Worker を完全にブロックするため、
> 走っている反復が終わるまで停止ボタンは効かない。そのため「1 反復の上限」(**既定 10 分**)がある。
> 期限に達すると、そこまでの最善を「途中経過」として出して止まる。無制限も選べるが、
> 深い反復に入ると停止できない時間が青天井になる。

> 「毎回置換表をクリア」を外していると(既定)、前の深さの結果を使い回すので速い代わりに、
> 値は「N 手読みちょうど」ではなくなる。厳密な N 手読みの値が要るときはチェックを入れる。

補足(研究上の注意):

- **N は偶数のみ**。評価関数が偶数手読みを前提にしているため。
- **候補が絞られることがある**。自分に即勝ちがあれば探索せずその手を返し、
  相手にリーチがあれば候補は阻止手のみになる(エンジンの `move()` と同じ規則)。
  どちらも候補手カードに明記される。
- 研究モードを抜けて対局に戻るとき、**先後用の評価テーブルと置換表は元に戻される**ので、
  対局の強さに影響しない。

**研究盤**(`web/public/research/` → 公開 URL `/research/`)
将棋 GUI 風の研究用 GUI(2D / 3D 切替)。棋譜の分岐・検討・棋譜解析・評価値グラフ・分岐ツリー・対局(先後別モデル)・
棋譜の読み書きができる。同じ `yonmoku.wasm` を使う。詳細は [`docs/research.md`](docs/research.md)、
使い方マニュアル(PDF)は [`docs/research-gui-manual/`](../docs/research-gui-manual/)。

## 構成

```
web/
├── README.md               このファイル
├── package.json            Node からのテスト用({"type":"module"})
├── public/                 ★公開するファイル(Cloudflare Pages にはこのフォルダだけを deploy する)
│   ├── index.html          3D 対局版の UI
│   ├── style.css
│   ├── main.js             Three.js シーン + HUD(メインスレッド)
│   ├── worker.js           探索エンジンを動かす Web Worker
│   ├── endgame-table.js    最終盤の判定表を取得してエンジンに渡す(2 つの Worker が使う)
│   ├── endgame/            判定表(gzip、約 31 MB) ← 生成物(コミットする)
│   ├── _headers            Cloudflare Pages のキャッシュ設定(判定表だけ長期保存)
│   ├── yonmoku.js          Emscripten glue      ← 生成物(コミットする)
│   ├── yonmoku.wasm        エンジン本体          ← 生成物(コミットする。core 重みを埋め込み済み)
│   ├── vendor/             Three.js(CDN 依存を避けて同梱。研究盤の 3D 表示も共用)
│   └── research/           研究盤(docs/research.md)
├── tests/                  Node で動くテスト・ベンチ(公開しない)
│   ├── test_node.mjs
│   ├── test_worker.mjs
│   ├── test_research.mjs
│   ├── test_table.mjs
│   └── bench_fixed.mjs
├── tools/                  ビルド用(公開しない)
│   ├── build.ps1           WASM ビルドスクリプト(出力先は public/)
│   └── exports.json        WASM から公開する関数一覧
└── docs/
    └── research.md         研究盤の設計・機能の説明
```

エンジン側のソースは `code/web/engine_api2.cpp`(旧: `engine_api.cpp` / `engine_api_w.cpp` も比較用に残してある)。
探索・評価・盤面・置換表は **CLI 版と同一のヘッダをそのまま include** している。

- alpha は `main_alpha_pvs_eval_inc_tbl_id_w.cpp` と同じ `_w` 経路
  (非 `_w` の `evaluate_alpha_inc_tbl.hpp` は `flag_tbl[256]` が衝突して core と同居できない)
- core は `main_core2.cpp` と同じ `tt2` / `board_inc2` / `ai_player_pvs_inc_id2` / `evaluate_core2`
- 置換表は一律 22 bit(64 MB)。同時に生かすのは片方だけ
- **最終盤の定理**(`code/endgame_rules.hpp`): 45 手目以降、定理で勝敗が決まる局面を core の探索で打ち切る(plane も同じ探索なので効く)
- **最終盤の判定表**(57 手目以降の勝敗。値は Lean で検証済み): core か plane を使うときに、Worker が裏で
  `web/public/endgame/` の 2 ファイルを取得する。対局の画面では、最初の手が打たれたときか、そのモデルに替えたとき。画面を開いただけでは取得しない
  (ブラウザに保存されている設定が core のときは、開いたときに取得する)。alpha は使わない。
  届くまでと、取得に失敗したときは、表なしで動く。表が入るとエンジンのメモリは 128 → 233 MB。
  研究盤では、読み筋専用の Worker には読ませない。展開した表の置き場所は `weights/endgame/`(Git に無い)

## ローカルで動かす

```powershell
# 1. ビルド(emsdk が必要。既定は C:\emsdk)
powershell -ExecutionPolicy Bypass -File web\tools\build.ps1

# 2. 配信(file:// では ES module / Worker が動かないので HTTP で開くこと)
npx http-server web/public -p 8777 -c-1          # または python -m http.server 8777 --directory web/public
#   → http://127.0.0.1:8777/          3D 対局版
#   → http://127.0.0.1:8777/research/ 研究盤
```

`emsdk` の導入:

```powershell
git clone https://github.com/emscripten-core/emsdk.git C:\emsdk
C:\emsdk\emsdk.bat install latest
C:\emsdk\emsdk.bat activate latest
```

> `upstream\emscripten\` に `emcc.bat` などのラッパが無いとシステムライブラリのビルドで
> `FileNotFoundError [WinError 2]` が出る。作り方は設計書 §12.2 を参照。

> 同じ理由で `--embed-file`(core の重みを埋め込むのに使う)は
> `upstream\emscripten\tools\file_packager.bat` を要求する。無ければ `build.ps1` が自動生成する。

> `build.ps1` は **UTF-8 BOM 付き**で保存してある。**BOM を外さないこと。**
> BOM が無いと Windows PowerShell 5.1 は cp932 として読み、日本語が化けるうえ、
> **コメント行が `。` で終わると改行まで食われて次の行が丸ごと消える**
> (`$src = ...` が無効化され、原因の分からないビルド失敗になった)。

## テスト

| コマンド | 内容 |
|---|---|
| `node web/tests/test_node.mjs` | WASM の API 動作確認 + プロファイル別の速度 |
| `node web/tests/test_worker.mjs` | Worker のメッセージプロトコル(ブラウザ不要) |
| `node web/tests/test_research.mjs` | 研究盤(ルール・棋譜ツリー・読み書き・Worker プロトコル・Worker の作り直し) |
| `node web/tests/test_table.mjs` | 最終盤の判定表の読み込み・失敗時の動作・表あり/なしの勝敗の一致 |
| `node web/tests/bench_fixed.mjs` | native と同一局面での速度比較 |
| `node build/e2e/e2e.mjs` | 実ブラウザ E2E(描画・クリック着手・透視・undo・難易度) |
| `node build/e2e/e2e_endgame.mjs` | 実ブラウザ E2E(終局・勝利ライン・結果表示) |
| `node build/e2e/e2e_research.mjs` | 実ブラウザ E2E(研究モード・両色着手・反復深化・上位 3 手・停止) |

E2E は `build/e2e` で `npm i puppeteer-core` 済みであること、
および上記のローカルサーバが 8777 で動いていることが前提。

native 側:

```
g++ -std=c++17 -O2 -DBENCH -DYON_NO_MAIN -DYON_DEPTH_TARGET=yon_depth_target \
    code/web/engine_api.cpp code/web/test_engine_api.cpp -o build/test_api.exe
```

研究モードの API(`code/web/engine_api2.cpp`):

```
g++ -std=c++17 -O2 -DBENCH -DYON_NO_MAIN -DYON_DEPTH_TARGET=yon_depth_target \
    -DUSE_ENDGAME_R2=1 -DUSE_ENDGAME_CUT=1 \
    code/web/engine_api2.cpp code/web/test_engine_api2.cpp -o build/test_api2.exe
```

## デプロイ(Cloudflare Pages)

**公開先: https://yonmoku.pages.dev/** (2026-08-30 初回デプロイ済み)

生成物(`yonmoku.js` / `yonmoku.wasm`)を**コミットする**方針なので、Pages 側でのビルドは不要。

### 現在の方式: Wrangler の直接アップロード

```powershell
$env:CLOUDFLARE_ACCOUNT_ID = "<Cloudflare の Account ID>"   # dash.cloudflare.com の URL に含まれる 32 桁
npx wrangler pages deploy web/public --project-name yonmoku --branch main --commit-dirty=true
```

初回のみ `npx wrangler login`(既定ブラウザで OAuth 同意)と
`npx wrangler pages project create yonmoku --production-branch main` が必要。

> Cloudflare が `account:read` スコープを付けないことがあり、その場合 wrangler は
> アカウント ID を自動取得できない。上記のとおり `CLOUDFLARE_ACCOUNT_ID` を明示すること。

> `wrangler pages deploy` は `.assetsignore` を**解釈しない**。そのため公開するファイルだけを
> `web/public/` に置き、そこを deploy している(テスト・ビルドスクリプト・README は公開されない)。

### push で自動デプロイ(GitHub Actions)

`.github/workflows/deploy-pages.yml` が `main` への push を検知し、`web/**` が変わったときだけ
テスト(`tests/` の 3 本)を通してから `web/public/` を `wrangler pages deploy` する。

初回だけ以下の 2 つを登録する(認証情報なので手作業):

1. **Cloudflare API トークン**
   dash.cloudflare.com → 右上プロフィール → **API Tokens** → **Create Token** → **Create Custom Token**
   - Permissions: **Account** / **Cloudflare Pages** / **Edit**
   - Account Resources: 対象アカウント
2. **GitHub の Secrets**
   リポジトリ → Settings → Secrets and variables → **Actions** → New repository secret
   - `CLOUDFLARE_API_TOKEN` … 上で作ったトークン
   - `CLOUDFLARE_ACCOUNT_ID` … dash の URL に含まれる 32 桁

> Cloudflare Pages の **Git 連携(Connect to Git)は使えない**。Direct Upload で作ったプロジェクトは
> あとから Git 連携に切り替えられない仕様のため(切り替えるにはプロジェクトの作り直しが必要)。
> Actions 経由なら既存プロジェクトのまま、`yonmoku.pages.dev` の URL を維持できる。

### 公開後の確認

```
node build/e2e/e2e_prod.mjs   # e2e.mjs の URL を本番に差し替えたもの(build/ は .gitignore 済み)
```

## 既存 CLI との関係

`code/ai_player_pvs_inc_id.hpp` に `YON_DEPTH_TARGET` マクロ(既定値は従来式と同一)を
1 箇所だけ追加している。`-D` を与えない限り既存ビルドの挙動は変わらない
(8 局の着手列・ノード数が一致することを確認済み)。

```
g++ -std=c++17 -O2 -fopenmp code/main_alpha_pvs_eval_inc_tbl_id.cpp -o yonmoku_cli   # 従来どおり
g++ -std=c++17 -O2 -march=native -fopenmp code/main_core2.cpp -o main_core2          # 従来どおり
```

モデル選択・スケジュール対応でも `code/*.hpp` と `code/main_*.cpp` は**一切変更していない**
(`YON_DEPTH_TARGET` フックは `ai_player_pvs_inc_id.hpp` / `ai_player_pvs_inc_id2.hpp` の両方に
既にあるので追加不要だった)。
