"""4×4×4 重力つき四目の盤。局面は (黒石の 64 ビット, 白石の 64 ビット)。マス = 柱 c + 16 × 段、柱 c = x + 4y。

黒が先手。鍵は「盤の 8 対称(回転 4 × 鏡映 2)で動かしたうちの最小」を 1 つの整数 (黒 << 64 | 白) にしたもの。
手順前後は石の集合が同じなので、自然に同じ鍵になる。
"""
HEX = "0123456789abcdef"
FULL = (1 << 64) - 1


def _lines():
    out = set()
    for q in range(64):
        x, y, z = q % 4, q // 4 % 4, q // 16
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                for dz in (-1, 0, 1):
                    if (dx, dy, dz) == (0, 0, 0):
                        continue
                    ps = [(x + i * dx, y + i * dy, z + i * dz) for i in range(4)]
                    if all(0 <= v < 4 for p in ps for v in p):
                        out.add(sum(1 << (a + 4 * b + 16 * c) for a, b, c in ps))
    return sorted(out)


LINES = _lines()
assert len(LINES) == 76
THRU = [[l for l in LINES if l >> q & 1] for q in range(64)]     # マスごとの筋


def _perms():
    out = []
    for m in (0, 1):
        for r in range(4):
            p = []
            for c in range(16):
                x, y = c % 4, c // 4
                if m:
                    x = 3 - x
                for _ in range(r):
                    x, y = y, 3 - x
                p.append(x + 4 * y)
            out.append(tuple(p))
    assert len(set(out)) == 8
    return out


PERMS = _perms()                                                # 元の柱 c → 動かした先の柱 PERMS[i][c]
INV = [tuple(p.index(c) for c in range(16)) for p in PERMS]


def _table(p):
    t = [0] * 65536
    for s in range(1, 65536):
        low = s & -s
        t[s] = t[s ^ low] | 1 << p[low.bit_length() - 1]
    return t


_T = [_table(p) for p in PERMS[1:]]


def tmask(s, i):
    """石の集合 s を対称 i で動かす。"""
    if i == 0:
        return s
    t = _T[i - 1]
    return t[s & 65535] | t[s >> 16 & 65535] << 16 | t[s >> 32 & 65535] << 32 | t[s >> 48] << 48


def canon(b, w):
    """(鍵, 使った対称の番号)。"""
    b0, b1, b2, b3 = b & 65535, b >> 16 & 65535, b >> 32 & 65535, b >> 48
    best, idx = b, [0]
    i = 1
    for t in _T:
        v = t[b0] | t[b1] << 16 | t[b2] << 32 | t[b3] << 48
        if v < best:
            best, idx = v, [i]
        elif v == best:
            idx.append(i)
        i += 1
    bw, bi = None, 0
    for i in idx:
        v = tmask(w, i)
        if bw is None or v < bw:
            bw, bi = v, i
    return best << 64 | bw, bi


def key(b, w):
    return canon(b, w)[0]


def blob(k):
    return k.to_bytes(16, "big")


def unblob(x):
    return int.from_bytes(x, "big")


def split(k):
    return k >> 64, k & FULL


def won(s):
    return any(s & l == l for l in LINES)


def makes4(s, q):
    """マス q に置いたあとの s に、q を通る 4 連があるか。"""
    for l in THRU[q]:
        if s & l == l:
            return True
    return False


class BadSeq(ValueError):
    pass


def play(seq):
    """手順 → (黒, 白)。不正なら BadSeq。途中で 4 連ができたあとの手も不正とする。"""
    b = w = 0
    h = [0] * 16
    over = False
    for i, ch in enumerate(seq):
        c = HEX.find(ch)
        if c < 0:
            raise BadSeq(f"{i + 1} 手目の「{ch}」は柱の番号(0〜9, a〜f)ではありません")
        if over:
            raise BadSeq(f"{i} 手目で 4 連ができているので、その先の手は打てません")
        if h[c] >= 4:
            raise BadSeq(f"{i + 1} 手目の柱 {ch} はもう 4 段埋まっています")
        q = c + 16 * h[c]
        h[c] += 1
        if i & 1:
            w |= 1 << q
            over = makes4(w, q)
        else:
            b |= 1 << q
            over = makes4(b, q)
    return b, w


def stones(b, w):
    return (b | w).bit_count()


def height(occ, c):
    n = 0
    while n < 4 and occ >> (c + 16 * n) & 1:
        n += 1
    return n


def children(b, w):
    """[(柱, 子の黒, 子の白, 終局の値)]。終局の値は 'B'/'W'/'D'/None。手番は石数の偶奇で決まる。"""
    occ = b | w
    n = occ.bit_count()
    out = []
    for c in range(16):
        q = c
        while q < 64 and occ >> q & 1:
            q += 16
        if q >= 64:
            continue
        if n & 1:
            nw = w | 1 << q
            out.append((c, b, nw, "W" if makes4(nw, q) else "D" if n == 63 else None))
        else:
            nb = b | 1 << q
            out.append((c, nb, w, "B" if makes4(nb, q) else None))
    return out


def preds(b, w):
    """1 手前の局面(最後に打った側の、柱のいちばん上の石を 1 つ取ったもの)。"""
    occ = b | w
    n = occ.bit_count()
    if n == 0:
        return
    last = w if n % 2 == 0 else b
    for c in range(16):
        q = c + 48
        while q >= 0 and not occ >> q & 1:
            q -= 16
        if q >= 0 and last >> q & 1:
            yield (b, w & ~(1 << q)) if n % 2 == 0 else (b & ~(1 << q), w)


def path(b0, w0, b1, w1):
    """局面 0 から局面 1 へ、重力と手番の交代を守って進む手順(柱の列)。無ければ None。

    局面 1 に 4 連が無い(または最後の 1 手でできた)ときに使う。途中の局面は局面 1 の部分集合なので、途中で 4 連はできない。"""
    if b0 & ~b1 or w0 & ~w1:
        return None
    occ0, occ1 = b0 | w0, b1 | w1
    n0, n1 = occ0.bit_count(), occ1.bit_count()
    if (b1.bit_count() - w1.bit_count()) not in (0, 1) or (b0.bit_count() - w0.bit_count()) not in (0, 1):
        return None
    fin = won(b1) or won(w1)
    cols = []
    for c in range(16):
        s = []
        for z in range(4):
            q = c + 16 * z
            if occ1 >> q & 1:
                if not occ0 >> q & 1:
                    s.append(0 if b1 >> q & 1 else 1)
        if s:
            cols.append((c, tuple(s)))
    h = [0] * len(cols)
    dead = set()
    out = []

    def go(n):
        if n == n1:
            return True
        st = tuple(h)
        if st in dead:
            return False
        if fin and n < n1:      # 終局の局面へは、最後の 1 手で 4 連ができる手順だけを認める
            bb, ww = _at(b0, w0, cols, h)
            if won(bb) or won(ww):
                dead.add(st)
                return False
        side = n & 1
        # 残りが多い柱から試すと、行き止まりに入りにくい
        for i in sorted(range(len(cols)), key=lambda i: h[i] - len(cols[i][1])):
            c, s = cols[i]
            if h[i] < len(s) and s[h[i]] == side:
                h[i] += 1
                out.append(HEX[c])
                if go(n + 1):
                    return True
                out.pop()
                h[i] -= 1
        dead.add(st)
        return False

    base = [height(occ0, c) for c, _ in cols]

    def _at(b, w, cols, h):
        for (c, s), k, z0 in zip(cols, h, base):
            for j in range(k):
                q = 1 << (c + 16 * (z0 + j))
                if s[j]:
                    w |= q
                else:
                    b |= q
        return b, w

    return "".join(out) if go(n0) else None


def map_move(c, i_from, i_to):
    """鍵への対称が i_from の向きで書いた柱 c を、i_to の向きの柱に直す。"""
    return INV[i_to][PERMS[i_from][c]]
