# check_C.py -- 証明木(目標 black)の検査器。探索器(C++)とは別に書いた。
# 証明木(.proof)が「根の局面で黒が勝つ」ことを、葉(.res の result=1)を信頼したうえで示しているかを調べる。
#   黒番: 葉(L)なら .res に result=1 があること。そうでなければ記録された手(M)を 1 つ打つ。
#   白番: 黒が 4 連済みなら終わり。白に即 4 連の手があれば不合格。白の全合法手をたどる。
# 局面は (黒の集合, 白の集合) を D4 の 8 個の対称で最小化したものを鍵にする。
# 使い方: python check_C.py proof res [res ...]   葉の一覧を leaves_<根>.txt に書く(第 2 引数以降が .res)
import sys
sys.setrecursionlimit(10000)

def cell(x, y, z): return x + 4 * y + 16 * z
LINES = set()
for x in range(4):
    for y in range(4):
        for z in range(4):
            for d in [(a, b, c) for a in (-1, 0, 1) for b in (-1, 0, 1) for c in (-1, 0, 1) if (a, b, c) != (0, 0, 0)]:
                pts = [(x + i * d[0], y + i * d[1], z + i * d[2]) for i in range(4)]
                if all(0 <= p[0] < 4 and 0 <= p[1] < 4 and 0 <= p[2] < 4 for p in pts):
                    LINES.add(frozenset(cell(*p) for p in pts))
LINES = [sum(1 << q for q in l) for l in LINES]
assert len(LINES) == 76
def won(s): return any((s & l) == l for l in LINES)

# 柱の 8 個の対称(回転 4 × 鏡映 2)を、座標の写像として作る
def rot(c): x, y = c % 4, c // 4; return y + 4 * (3 - x)
def mir(c): x, y = c % 4, c // 4; return (3 - x) + 4 * y
PERMS = []
for m in (0, 1):
    for r in range(4):
        p = list(range(16))
        if m: p = [mir(c) for c in p]
        for _ in range(r): p = [rot(c) for c in p]
        PERMS.append(p)
assert len(set(tuple(p) for p in PERMS)) == 8

def play(seq):
    b = w = 0; h = [0] * 16
    for i, ch in enumerate(seq):
        c = int(ch, 16)
        if h[c] >= 4: return None
        bit = 1 << (c + 16 * h[c]); h[c] += 1
        if i & 1: w |= bit
        else: b |= bit
    return b, w, h
def tmask(s, p):
    r = 0
    while s:
        q = (s & -s).bit_length() - 1; s &= s - 1
        r |= 1 << (p[q & 15] + (q & ~15))
    return r
def key(b, w): return min((tmask(b, p), tmask(w, p)) for p in PERMS)
def keyseq(seq):
    st = play(seq); assert st is not None, seq
    return key(st[0], st[1])

proof = sys.argv[1]
RES1 = set()
for path in sys.argv[2:]:
    for line in open(path, encoding='utf-8', errors='replace'):
        t = line.split()
        if len(t) >= 3 and t[0].startswith('R') and t[2] == '1':
            if play(t[1]) is not None and all(ch in '0123456789abcdef' for ch in t[1]): RES1.add(keyseq(t[1]))
LEAF = set(); MOVE = {}; root = None
for line in open(proof, encoding='utf-8', errors='replace'):
    t = line.split()
    if len(t) >= 2 and t[0] == 'ROOT': root = '' if t[1] == '-' else t[1]
    elif len(t) >= 2 and t[0] == 'L': LEAF.add(keyseq(t[1]))
    elif len(t) >= 3 and t[0] == 'M': MOVE[keyseq('' if t[1] == '-' else t[1])] = ('' if t[1] == '-' else t[1], t[2][0])
assert root is not None

bad = []; seen = {}; leaves = {}; nB = 0
def black(seq):
    global nB
    b, w, h = play(seq); k = key(b, w)
    if k in seen: return seen[k]
    seen[k] = False  # 循環は起こらない(石が増える)が念のため
    assert len(seq) % 2 == 0
    if won(w) or won(b): bad.append(('黒番の時点で既に 4 連がある', seq)); return False
    if k in LEAF:
        if k not in RES1: bad.append(('葉に result=1 がない', seq)); return False
        leaves[k] = seq; seen[k] = True; return True
    if k not in MOVE: bad.append(('手も葉もない', seq)); return False
    nB += 1
    t, mv = MOVE[k]
    st = play(t); c = int(mv, 16)
    if st is None or key(st[0], st[1]) != k or st[2][c] >= 4: bad.append(('記録された手が不正', seq)); return False
    ok = white(t + mv); seen[k] = ok; return ok
def white(seq):
    b, w, h = play(seq)
    if won(b): return True
    if all(x == 4 for x in h): bad.append(('盤が埋まった', seq)); return False
    for c in range(16):
        if h[c] < 4 and won(w | 1 << (c + 16 * h[c])): bad.append(('白に即勝ちがある', seq, c)); return False
    ok = True
    for c in range(16):
        if h[c] < 4 and not black(seq + '0123456789abcdef'[c]): ok = False
    return ok

# 根までの手順そのものが合法(途中で 4 連が出来ていない)ことも見る
for i in range(len(root)):
    b, w, h = play(root[:i]); assert not won(b) and not won(w), '根までの途中に 4 連'
ok = (white(root) if len(root) % 2 else black(root)) and not bad
dist = {}
for k, s in leaves.items(): dist[len(s)] = dist.get(len(s), 0) + 1
print('%s: 根 %s(%d 石) %s  黒番の節点 %d、葉 %d、不合格 %d' % (proof, root or '-', len(root), '黒勝ち(葉を信頼)' if ok else '不合格', nB, len(leaves), len(bad)))
print('  葉の石数の分布:', ' '.join('%d:%d' % kv for kv in sorted(dist.items())))
for x in bad[:10]: print('  NG', x)
with open('leaves_%s.txt' % (root or 'root'), 'w') as f:
    for k, s in sorted(leaves.items(), key=lambda kv: -len(kv[1])): f.write(s + '\n')
sys.exit(0 if ok else 2)
