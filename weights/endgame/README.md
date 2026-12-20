# 最終盤の判定表(57 手目以降 = 残り 8 マス以下)

自己対戦(`devui/cpp/selfplay.cpp`)が起動時に読む。2 つとも無いか sha256 が違うと、対局を始めずにエラーで止まる。
約 84 MB あるので、展開したファイルは Git に入れていない。最初に 1 回、リポジトリの直下で次を実行して作る。

```
python -c "import gzip; [open('weights/endgame/'+d,'wb').write(gzip.open('web/public/endgame/'+s).read()) for s,d in (('e7-9d80596f.bin.gz','atlas_e7.bin'),('e8-29078062.bin.gz','atlas_canonical_compact_e8.bin'))]"
```

| ファイル | sha256 |
|---|---|
| `atlas_e7.bin`(58〜65 手目) | `9d80596fa16650dffa53768166fe9bfcf46aa31c7a06229bb78d748092111786` |
| `atlas_canonical_compact_e8.bin`(57 手目) | `29078062f258e9b550b21675eff539061d8d4c5a7c22b165cf14a8c24a379fbd` |

Web 版は、gzip のまま `web/public/endgame/` を使う。表の値は Lean で検証済み。引き方は `code/endgame_table.hpp`。
