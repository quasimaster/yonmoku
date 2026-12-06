# 研究盤 使い方マニュアル

`web/public/research/`(研究盤)の使い方を LaTeX で書いたもの。

| ファイル | 内容 |
|---|---|
| `manual.tex` | 本文(LuaLaTeX + luatexja / `ltjsarticle`) |
| `images/*.png` | 研究盤を実際に動かして撮ったスクリーンショット |
| `tools/shots.mjs` | スクリーンショットを撮り直すスクリプト(Puppeteer) |

## PDF を作る

TeX Live(`luatexja`・`tcolorbox`・`enumitem` などを含むもの)が必要。

```bash
cd docs/research-gui-manual
latexmk -lualatex manual.tex      # または lualatex manual.tex を 2 回
```

Ubuntu なら `sudo apt-get install texlive-luatex texlive-lang-japanese texlive-latex-extra latexmk` で揃う。

## スクリーンショットを撮り直す

研究盤を HTTP で配信した状態で(`npx http-server web/public -p 8777`)、Puppeteer で実行する。

```bash
npm i puppeteer
node docs/research-gui-manual/tools/shots.mjs docs/research-gui-manual/images
```

AI 同士の対局(6 手読み)→ 本譜の棋譜解析(10 手読み)→ 14 手目で検討・変化作成 → 3D 表示 の順に操作しながら撮る。
