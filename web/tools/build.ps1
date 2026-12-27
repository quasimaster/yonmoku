# 立体四目並べ Web 版 WASM ビルドスクリプト
#   使い方: powershell -ExecutionPolicy Bypass -File web\tools\build.ps1 [-EmsdkDir C:\emsdk] [-NoBench]
#
# 出力: web\public\yonmoku.js(ES module glue) と web\public\yonmoku.wasm
# 生成物は Git にコミットする(Cloudflare Pages 側でビルドしないため)。
#   設計: docs/設計書/Web公開/implementation-plan-web-ui-3d.md §6

param(
    [string]$EmsdkDir = "C:\emsdk",
    [switch]$NoBench                  # 指定すると -DBENCH を外す(ノード数計測を無効化)
)

$ErrorActionPreference = "Stop"
$repo = Split-Path -Parent (Split-Path -Parent $PSScriptRoot)   # web\tools\ の 2 つ上 = リポジトリのルート

# --- emsdk の場所を解決 ---
$emppPy  = Join-Path $EmsdkDir "upstream\emscripten\em++.py"
if (-not (Test-Path $emppPy)) {
    throw "em++ が見つかりません: $emppPy`n  emsdk を導入してください:`n    git clone https://github.com/emscripten-core/emsdk.git $EmsdkDir`n    $EmsdkDir\emsdk.bat install latest`n    $EmsdkDir\emsdk.bat activate latest"
}
$python = Get-ChildItem (Join-Path $EmsdkDir "python") -Directory | Select-Object -First 1
if ($null -eq $python) { throw "emsdk の python が見つかりません" }
$pythonExe = Join-Path $python.FullName "python.exe"
$env:EM_CONFIG = Join-Path $EmsdkDir ".emscripten"

# --- --embed-file に必要な file_packager の .bat ラッパ ---
#   em++ は tools\file_packager を拡張子なしで呼ぶので、Windows では .bat が要る
#   無いと "file_packager ... failed: [WinError 2]" でリンクが落ちる (設計書 §12.2 と同種)
#   ※ 本ファイルは UTF-8 BOM 付きで保存すること (BOM を外さないこと)
#      BOM が無いと Windows PowerShell 5.1 は cp932 として読み、日本語が化けるうえ
#      コメント行が「。」で終わると改行まで食われて次の行が丸ごと消える
$fpBat = Join-Path $EmsdkDir "upstream\emscripten\tools\file_packager.bat"
if (-not (Test-Path $fpBat)) {
    $wrapper = "@echo off`r`n`"$pythonExe`" `"%~dp0file_packager.py`" %*`r`n"
    Set-Content -Path $fpBat -Value $wrapper -Encoding ascii -NoNewline
    Write-Host "created $fpBat" -ForegroundColor Yellow
}

# --- ビルドフラグ ---
$defines = @(
    "-DUSE_ENDGAME_R2=1",              # 最終盤の段パリティ規則 R2
    "-DUSE_ENDGAME_CUT=1",             # 最終盤のゲート付き厳密打ち切り
    "-DYON_DEPTH_TARGET=yon_depth_target"   # ★難易度プロファイルで読み深さを差し替える
)
if (-not $NoBench) { $defines += "-DBENCH" }   # 探索ノード数の計測(実測でコストは誤差範囲)

$flags = @(
    "-std=c++17", "-O3", "-msimd128",
    # board.hpp の `b >> SIZE * SIZE + 1 & mask` は意図どおりの優先順位 (CLI ビルドでも同じ警告が出る)
    # ここだけ黙らせる。他の警告は見えるように残す (-w は使わない)
    "-Wno-shift-op-parentheses",
    # ★core の evaluate_alpha_inc_tbl_w2.hpp (USE_EVALSEL=1) が SSE2 を要求する
    #   付けると emcc が __SSE2__ を定義し <emmintrin.h> が wasm SIMD に写る
    #   使えない環境では代わりに -DUSE_EVALSEL=0 (評価値は同一で速度だけ低下)
    "-msse2",
    # ★読み切りの探索器 (code/solver/) は AVX2 と FMA の命令を使う。emcc が 128 ビットの wasm SIMD に置き換えるので ブラウザ側の条件は変わらない
    "-mavx2", "-mfma",
    # ★重みファイル。WASM はファイルを読めないので MEMFS に埋め込む (engine_api2.cpp の MODELS[])
    #   ディレクトリごと埋め込むので、weights/ に .txt を足せば再ビルドだけで選べるようになる
    #   (表示名とパスは engine_api2.cpp の MODELS[] に 1 行足すこと)
    "--embed-file", "weights/alpha@/weights/alpha",
    "--embed-file", "weights/core@/weights/core",
    # ★面パターン表の重み (バイナリ)  公開するモデルのファイルだけを埋め込む
    "--embed-file", "weights/release/plane/Mercury.bin@/weights/release/plane/Mercury.bin",
    "--embed-file", "weights/release/plane/Mercury2.bin@/weights/release/plane/Mercury2.bin",
    # ★面 + 棒の点数の重み (バイナリ)
    "--embed-file", "weights/release/plane_US_stick/Mercury3.stick@/weights/release/plane_US_stick/Mercury3.stick",
    # ★高速版  設定 (.fast) と 同梱の重み (.bin) の 2 つで 1 モデル
    "--embed-file", "weights/release/fast/Venus.fast@/weights/release/fast/Venus.fast",
    "--embed-file", "weights/release/fast/Venus.bin@/weights/release/fast/Venus.bin",
    # ★読み切りの探索器は再帰が深いので 既定 (64 KB) より広げる
    "-sSTACK_SIZE=4MB",
    "-sALLOW_MEMORY_GROWTH=1", "-sINITIAL_MEMORY=128MB", "-sMAXIMUM_MEMORY=512MB",
    "-sMODULARIZE=1", "-sEXPORT_ES6=1", "-sEXPORT_NAME=YonmokuModule",
    "-sENVIRONMENT=web,worker,node",
    "-sEXPORTED_RUNTIME_METHODS=cwrap,ccall,UTF8ToString,HEAP32,FS",
    "-sEXPORTED_FUNCTIONS=@web/tools/exports.json"
)

# ★モデル選択 (alpha / core) + 読み手数スケジュール版 (engine_api2)
$src = "code/web/engine_api2.cpp"
$out = "web/public/yonmoku.js"

Push-Location $repo
try {
    # ★最終盤の判定表 (weights/endgame は Git に無い)  無いときだけ作る。公開用の gzip はコミットする
    #   名前の末尾は元のファイルの sha256 の先頭 8 桁。表を変えたら web/public/endgame-table.js の名前も直すこと
    $gz = "import gzip,hashlib,os,sys;s,d=sys.argv[1:];b=open(s,'rb').read();h=hashlib.sha256(b).hexdigest()[:8];assert h in d,h;os.makedirs(os.path.dirname(d),exist_ok=True);open(d,'wb').write(gzip.compress(b,9,mtime=0))"
    foreach ($t in @(@("weights/endgame/atlas_e7.bin", "web/public/endgame/e7-9d80596f.bin.gz"),
                     @("weights/endgame/atlas_canonical_compact_e8.bin", "web/public/endgame/e8-29078062.bin.gz"))) {
        if (Test-Path $t[1]) { continue }
        & $pythonExe -c $gz $t[0] $t[1]
        if ($LASTEXITCODE -ne 0) { throw "判定表の圧縮に失敗しました: $($t[0])" }
        Write-Host "created $($t[1])" -ForegroundColor Yellow
    }

    Write-Host "building $out ..." -ForegroundColor Cyan
    & $pythonExe $emppPy @flags @defines $src -o $out
    if ($LASTEXITCODE -ne 0) { throw "em++ failed with exit code $LASTEXITCODE" }

    $wasm = Join-Path $repo "web\public\yonmoku.wasm"
    $js   = Join-Path $repo "web\public\yonmoku.js"
    Write-Host ("OK  yonmoku.wasm = {0:N0} bytes / yonmoku.js = {1:N0} bytes" -f `
        (Get-Item $wasm).Length, (Get-Item $js).Length) -ForegroundColor Green
    Write-Host "動作確認: node web\tests\test_node.mjs" -ForegroundColor DarkGray
}
finally { Pop-Location }
