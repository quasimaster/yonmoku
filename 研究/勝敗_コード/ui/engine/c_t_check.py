# c_t_check.py -- c_t_outer が書く証明木(proof.proof / refutation.proof)の検査器。探索器(C++)のコードは使わずに書いた。
# 使い方: python c_t_check.py <proof> <res> [<res> ...]     終了コード 0 = 合格、2 = 不合格、3 = 入力の誤り
# GOAL notblack(黒勝ちでない): 黒番では黒の全合法手をたどる。黒の手で黒の 4 連ができれば不合格。白番では M 行の手を 1 つ打つ。
#                              白の 4 連か、盤が埋まれば終わり。葉(L 行)は、res に result=0 があることだけを信頼する。
# GOAL black(黒勝ち)         : 白番では白の全合法手をたどる。白の手で白の 4 連ができれば不合格。盤が埋まれば不合格。黒番では M 行の手。
#                              葉は result=1 を信頼する。(GOAL 行が無ければ black とみなす)
# 局面は、柱(0〜15)ごとに下から積んだ色の並び(16 個の文字列)で持つ。同じ局面の判定には盤の 8 個の対称を使う。
import sys
sys.setrecursionlimit(100000); sys.stdout.reconfigure(encoding='utf-8')

def lines():
    out = set()
    P = [(x, y, z) for x in range(4) for y in range(4) for z in range(4)]
    for p in P:
        for q in P:
            d = tuple(q[i] - p[i] for i in range(3))
            if max(map(abs, d)) != 3 or any(abs(t) not in (0, 3) for t in d): continue
            out.add(frozenset(tuple(p[i] + k * d[i] // 3 for i in range(3)) for k in range(4)))
    return [sorted(l) for l in out]
LINES = lines(); assert len(LINES) == 76
THRU = {}
for l in LINES:
    for (x, y, z) in l: THRU.setdefault((x + 4 * y, z), []).append([(a + 4 * b, c) for (a, b, c) in l])

def four(cols, c):
    """柱 c のいちばん上の石が 4 連を作っているか"""
    z = len(cols[c]) - 1; me = cols[c][z]
    return any(all(len(cols[q]) > h and cols[q][h] == me for q, h in l) for l in THRU[(c, z)])
def put(cols, c, me): return cols[:c] + (cols[c] + me,) + cols[c + 1:]
MAPS = []
for flip in (False, True):
    for sx in (False, True):
        for sy in (False, True):
            m = []
            for c in range(16):
                x, y = c % 4, c // 4
                if flip: x, y = y, x
                m.append((3 - x if sx else x) + 4 * (3 - y if sy else y))
            MAPS.append(m)
assert len({tuple(m) for m in MAPS}) == 8
def canon(cols): return min(tuple(cols[m[c]] for c in range(16)) for m in MAPS)
def play(seq):
    """手順を並べる。不正な手順や、途中で 4 連ができたあとに続く手順は None。戻り値 (柱の並び, 最後の手で 4 連か)"""
    cols = ('',) * 16; end = False
    for i, ch in enumerate(seq):
        c = '0123456789abcdef'.find(ch)
        if c < 0 or end or len(cols[c]) >= 4: return None
        cols = put(cols, c, 'BW'[i & 1]); end = four(cols, c)
    return cols, end

def main():
    if len(sys.argv) < 3: print('使い方: python c_t_check.py <proof> <res...>'); return 3
    root = None; goal = 'black'; L = {}; M = {}
    for ln in open(sys.argv[1], encoding='utf-8'):
        t = ln.split()
        if not t: continue
        s = lambda: '' if t[1] == '-' else t[1]
        if t[0] == 'ROOT': root = s()
        elif t[0] == 'GOAL': goal = t[1]
        elif t[0] in ('L', 'M'):
            p = play(s())
            if p is None or p[1]: print('不合格: 行が不正', ln.strip()); return 2
            if t[0] == 'L': L[canon(p[0])] = s()
            else: M[canon(p[0])] = (s(), t[2])
        else: print('不合格: 知らない行', ln.strip()); return 2
    if root is None or goal not in ('black', 'notblack') or play(root) is None or play(root)[1]: print('不合格: ROOT か GOAL が不正'); return 2
    val = {}
    for path in sys.argv[2:]:
        for ln in open(path, encoding='utf-8', errors='replace'):
            t = ln.split()
            if len(t) < 3 or t[0] != 'R' or t[2] not in ('0', '1'): continue
            p = play('' if t[1] == '-' else t[1])
            if p is None: continue
            k = canon(p[0])
            if val.setdefault(k, t[2]) != t[2]: print('不合格: 結果が食い違う局面', t[1]); return 2
    want = '1' if goal == 'black' else '0'; chooser = 0 if goal == 'black' else 1   # 手を選ぶ側(0 = 黒番の節点、1 = 白番の節点)
    good = set(); bad = []; leaves = {}; nodes = [0, 0]
    def walk(seq, cols):
        if bad: return
        k = canon(cols)
        if k in good: return
        n = len(seq)
        if n == 64:
            if goal == 'black': bad.append('盤が埋まった(引き分け) ' + seq)
            return
        if k in L:
            if val.get(k) != want: bad.append('葉に result=%s が無い %s' % (want, seq)); return
            leaves[k] = n; good.add(k); return
        nodes[n & 1] += 1; me = 'BW'[n & 1]
        if (n & 1) == chooser:
            if k not in M: bad.append('手も葉も無い ' + seq); return
            s, mv = M[k]; cc = play(s)[0]; c = '0123456789abcdef'.find(mv)
            if c < 0 or len(mv) != 1 or len(cc[c]) >= 4: bad.append('記録された手が不正 %s %s' % (s, mv)); return
            nx = put(cc, c, me)
            if not four(nx, c): walk(s + mv, nx)      # 4 連なら選ぶ側の勝ちで終わり
        else:
            for c in range(16):
                if len(cols[c]) >= 4: continue
                nx = put(cols, c, me)
                if four(nx, c): bad.append('相手(%s)の手 %x で 4 連 %s' % ('黒' if me == 'B' else '白', c, seq)); return
                walk(seq + '%x' % c, nx)
                if bad: return
        if not bad: good.add(k)
    walk(root, play(root)[0])
    d = {}
    for n in leaves.values(): d[n] = d.get(n, 0) + 1
    print('%s 根 %s(%d 石) 目標 %s: 黒番の節点 %d、白番の節点 %d、葉 %d(%s)' % ('不合格' if bad else '合格', root or '-', len(root), goal, nodes[0], nodes[1], len(leaves), ' '.join('%d石:%d' % x for x in sorted(d.items()))))
    for b in bad: print('  NG', b)
    return 2 if bad else 0
if __name__ == '__main__': sys.exit(main())
