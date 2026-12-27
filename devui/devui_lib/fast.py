"""高速版(weights/fast/*.fast)の読み方の設定: 選べる設定の組(プリセット)と、入力の検査。

設定の形(画面と API の JSON)。使わない方法は None:
    lmr    [残り何手以上で, 先頭の何手より後を, 何手浅く]   見込みの薄い手を浅く読む
    cut    [残り何手以下で, 標準偏差の何倍]                 結果がほぼ見えた局面は読まない
    top    [残り何手以上で, 先頭の何手だけ]                 先頭の手だけを読む
    order  残り何手以上で                                   静的評価の良い順に並べてから読む
    solver 何手目から                                       勝ち・引き分け・負けを、読み切りの探索器 v3(code/solver/)で決める
    depth_plus  強さの計測(8 手読み)で何手深く読むか(負なら浅く)
    stages      教師データ作成で勧める段階表([[開始手数, 深さ], ...])
意味は code/forward_prune.hpp、範囲は code/fast_model.hpp の parse と同じ。
"""
OFF = "off"
DEFAULT = "rec"
_LMR, _CUT, _ORDER = [3, 4, 2], [4, 2.0], 3
_SAME = [[1, 7], [19, 9], [27, 11], [35, 13], [39, 27]]

PRESETS = [
    {"key": "rec", "label": "推奨",
     "desc": "見込みの薄い手を省いて浮いた時間の一部で、2 手深く読みます。どれだけ速く、強くなるかはモデルによるので、作ったあとに測ってください",
     "settings": {"lmr": _LMR, "cut": _CUT, "top": None, "order": _ORDER, "solver": 27, "depth_plus": 2,
                  "stages": [[1, 9], [19, 11], [27, 13], [35, 15], [39, 27]]}},
    {"key": "speed", "label": "速さ優先",
     "desc": "推奨と同じ省き方で、読む手数は元のモデルのままにします。3 つの中でいちばん速い代わりに、予測の精度は少し下がります",
     "settings": {"lmr": _LMR, "cut": _CUT, "top": None, "order": _ORDER, "solver": 33, "depth_plus": 0, "stages": _SAME}},
    {"key": "exact", "label": "厳密なまま",
     "desc": "手を省かず、教師データ作成で勝敗を読み切り始める手を 35 手目から 39 手目に遅らせるだけです。値は厳密なままで、強さも元のモデルと同じです。速くなる幅は、3 つの中でいちばん小さくなります",
     "settings": {"lmr": None, "cut": None, "top": None, "order": None, "solver": None, "depth_plus": 0, "stages": _SAME}},
]


class FastError(Exception):
    pass


def _ints(v, n, what):
    if not isinstance(v, list) or len(v) != n or any(isinstance(x, bool) or not isinstance(x, int) for x in v):
        raise FastError(f"「{what}」の欄は、すべて整数で入れてください")
    return v


def _range(x, lo, hi, what):
    if not lo <= x <= hi:
        raise FastError(f"{what}は {lo}〜{hi} にしてください")


def normalize(s, normalize_stages):
    """画面の設定を検査し、.fast ファイルと同じ書き方の辞書 {lmr, cut, top, order, solver, depth_plus, stages} にする。"""
    if not isinstance(s, dict):
        raise FastError("高速版の設定がありません")
    out = dict.fromkeys(("lmr", "cut", "top", "order"), OFF)
    if s.get("lmr") is not None:
        lv, mv, rd = _ints(s["lmr"], 3, "見込みの薄い手を浅く読む")
        _range(mv, 1, 15, "「浅く読む」の、通常の深さで読む手の数")
        if rd not in (2, 4, 6):
            raise FastError("「浅く読む」の浅くする手数は、2・4・6 のどれかにしてください")
        _range(lv, rd + 1, 30, f"「浅く読む」の残りの手数({rd} 手浅くする場合)")
        out["lmr"] = f"{lv} {mv} {rd}"
    if s.get("top") is not None:
        lv, mv = _ints(s["top"], 2, "先頭の手だけを読む")
        _range(mv, 1, 15, "「先頭の手だけを読む」の手の数")
        _range(lv, 1, 30, "「先頭の手だけを読む」の残りの手数")
        out["top"] = f"{lv} {mv}"
    if s.get("cut") is not None:
        v = s["cut"]
        if not isinstance(v, list) or len(v) != 2 or isinstance(v[1], bool) or not isinstance(v[1], (int, float)):
            raise FastError("「結果がほぼ見えた局面は読まない」の欄は、数値で入れてください")
        _ints(v[:1], 1, "結果がほぼ見えた局面は読まない")
        _range(v[0], 1, 6, "「結果がほぼ見えた局面は読まない」の残りの手数")
        _range(v[1], 0.5, 10, "「結果がほぼ見えた局面は読まない」の見込みの幅")
        out["cut"] = f"{v[0]} {round(v[1], 2):g}"
    if s.get("order") is not None:
        _ints([s["order"]], 1, "評価の良い順に並べてから読む")
        _range(s["order"], 1, 30, "「評価の良い順に並べてから読む」の残りの手数")
        out["order"] = str(s["order"])
    out["solver"] = OFF
    if s.get("solver") is not None:
        _ints([s["solver"]], 1, "勝敗を探索器で決める")
        _range(s["solver"], 20, 60, "「勝敗を探索器で決める」の、使い始める手")
        out["solver"] = f"v3 {s['solver']}"
    _ints([s.get("depth_plus")], 1, "強さの計測で読む深さ")
    if s["depth_plus"] not in range(-4, 9, 2):
        raise FastError("強さの計測で読む深さは、4〜16 手の偶数にしてください")
    out["depth_plus"] = str(s["depth_plus"])
    out["stages"] = normalize_stages(s.get("stages"))
    return out


def args(n):
    """make_fast.exe への引数。"""
    comma = lambda v: v.replace(" ", ",")
    return ["--lmr", comma(n["lmr"]), "--top", comma(n["top"]), "--cut", comma(n["cut"]), "--order", n["order"],
            "--solver", comma(n["solver"]), "--depth-plus", n["depth_plus"], "--stages", n["stages"]]


def solver_on(info):
    """読み切りの探索器を使う高速版か(info = .fast の中身。高速版でなければ None)。"""
    return bool(info) and (info.get("solver") or OFF) != OFF


def method_key(info):
    """1 局の計算時間が比べられるかの照合に使う、元のモデルの種類と省き方(段階表は別に比べる)。"""
    def g(k):
        v = info.get(k) or OFF
        try:
            return v if v == OFF else " ".join(f"{float(x):g}" for x in v.split())
        except ValueError:                        # 壊れたファイル。一覧は出せるように、そのまま返す
            return v
    key = [(info.get("base") or "").split("/")[0], g("lmr"), g("cut"), g("top"), g("order")]
    return "|".join(key + (["solver " + info["solver"]] if solver_on(info) else []))   # 使わないモデルの鍵は、探索器を足す前の記録と同じ


def preset_key(info, normalize_stages):
    """.fast の中身がどのプリセットと同じか(どれとも違えば "custom")。読み切りの探索器は、どのプリセットでも使う・使わないを選べるので比べない。"""
    info = {**info, "solver": OFF}
    for p in PRESETS:
        n = {**normalize(p["settings"], normalize_stages), "solver": OFF}
        if method_key({**n, "base": info.get("base")}) == method_key(info) and n["stages"] == info.get("stages") \
                and n["depth_plus"] == info.get("depth_plus"):
            return p["key"]
    return "custom"
