"""Certificates for Indecomposable generators in Laver tables.
Run python3 Laver_atom_checks.py without -O. Standard library only.
The product routines through quart() are shared with Laver_twin_checks.py.
No use of numerical products at level 2**32.
"""
from functools import lru_cache
import sys
import zlib

if not __debug__:
    raise RuntimeError('This verification requires assertions.')


def table(m):
    """Store each row once, starting at column 1, with zero last."""
    size = 1 << m
    rows = [None] * size
    rows[0] = list(range(1, size)) + [0]
    for a in range(size - 1, 0, -1):
        row = [(a + 1) % size]
        while row[-1]:
            p = rows[row[-1]]
            row.append(p[a % len(p)])
        assert len(row) & (len(row) - 1) == 0
        rows[a] = row
    return rows


def apply(rows, a, b):
    row = rows[a]
    return row[(b - 1) % len(row)]


def valuation(a, m):
    return (a & -a).bit_length() - 1 if a else m


def square_product(p):
    """Prepare A_(p^2) for p=4 or 16 using only the short rows.

    This finite check tries a single descending pass at full height and
    asserts each dependency as it goes.
    """
    m = p
    d = table(m)
    size = 1 << p
    mask = size - 1
    n = p * m
    full = (1 << n) - 1
    repeat = [sum((mask << p * i for i in range(m) if x >> i & 1)) for x in range(1 << m)]
    inverse = {v: i for i, v in enumerate(repeat)}
    short = [None] * size
    cap = [p * (len(row).bit_length() - 1) for row in d]

    @lru_cache(maxsize=100000)
    def repeated(a, x):
        """Compute F(a)*x by interpolation at the lowest mixed digit."""
        if not a:
            return x
        x &= (1 << cap[a]) - 1
        if x in inverse:
            return repeat[apply(d, a, inverse[x])]
        t = 0
        while (u := (x >> t & mask)) in (0, mask):
            t += p
        s = p * valuation(apply(d, a, 1 << (t // p)), m)
        assert s < n
        low = x & ((1 << t) - 1)
        endpoint = x - low + (mask - u << t)
        base = repeated(a, endpoint) - (mask - u << s)
        assert 0 < base <= full
        return base + (repeated(a, low) & ((1 << s) - 1))

    @lru_cache(maxsize=100000)
    def parts(a):
        if a in inverse:
            return (inverse[a], 0, 0, None)
        s = 0
        while (y := (a >> s & mask)) in (0, mask):
            s += p
        low = a & ((1 << s) - 1)
        return (inverse[low], s, y, a - low - (y << s) + (1 << s) - 1)

    def op(a, x):
        if not a or not x:
            return x
        if x == 1:
            return (a + 1) & full
        low, s, y, upper = parts(a)
        z = repeated(low, x)
        if not y or not z:
            return z
        if z <= 1 << s:
            return a - repeat[low] + z & full
        arg = (z - 1 >> s) + 1
        assert short[y] is not None
        w = apply(short, y, arg)
        return op(upper, w) - (1 << s) + 1 + (z - 1 & ((1 << s) - 1)) & full
    entries = 0
    for a in range(size - 2, 0, -1):
        q = a + 1
        row = [q]
        while q:
            nxt = op(q, a + 1)
            assert not nxt or q < nxt <= full
            q = nxt
            row.append(q)
        assert len(row) & (len(row) - 1) == 0 and len(row) <= 1 << p
        short[a] = row
        entries += len(row)
    print('Level', n, 'short row entries:', entries)
    assert entries == {16: 140, 256: 2650588}[n]
    repeated.cache_clear()
    parts.cache_clear()
    return (short, op)


def quart(p):
    """Products at level N using the square table at level P."""
    data, coarse = square_product(p)
    P = p * p
    N = P * P
    B = p * P
    D = 1 << p
    M = 1 << P
    d = D - 1
    m = M - 1
    Z = 1 << N
    mask = Z - 1
    T = Z - (1 << B)
    A = table(p)
    ranks = [0] + [p * (len(row).bit_length() - 1) for row in data[1:-1]]

    @lru_cache(maxsize=3500)
    def F(a, b):
        res = 0
        while a:
            u = a & -a
            res |= ((1 << b) - 1) << ((u.bit_length() - 1) * b)
            a -= u
        return res

    @lru_cache(maxsize=3500)
    def parts(a, b):
        """Split off the lowest mixed digit and compress the lower constant digits."""
        y = (1 << b) - 1
        k = s = 0
        while a:
            u = a & y
            if u == y:
                k |= 1 << (s // b)
            elif u:
                return (k, s, u, ((a - u) << s) + (1 << s) - 1)
            s += b
            a >>= b
        return (k, 0, 0, None)

    def G(c):
        return F(c, p) + (T if c >= d else 0)

    @lru_cache(maxsize=3500)
    def rep(k, x, b):
        """F_b(k)*x for b=P, or for b=p and k<D-1."""
        if not k or not x:
            return x
        if b == p:
            x &= (1 << ranks[k]) - 1
            if not x:
                return 0
        c, t, u, _ = parts(x, b)
        if not u:
            h = coarse(k, c)
            return G(h) if b == p else F(h, b)
        s = b * valuation(coarse(k, 1 << (t // b)), P)
        low = x & ((1 << t) - 1)
        if s >= N:
            return rep(k, low, b)
        ub = (1 << b) - 1
        endpoint = x - low + ((ub - u) << t)
        z = rep(k, endpoint, b)
        # Last step at a full P-bit digit.
        if b == p and s % P == 0 and (z >> s & m == m):
            X = x - low - (u << t)
            i = t // p
            if s == 0:
                r = len(A[k]).bit_length() - 1
                assert t == 0 and (X + D) % (1 << (r * p)) == 0
                late = X + D > 1 << (r * p)
                prev = (1 << r) - 2
            else:
                late = X > 0
                prev = (1 << i) - 1
            if not late:
                cprev = coarse(k, prev)
                if cprev < d:
                    if prev == 0:
                        assert t == 0
                        base = F(k, p) + 1
                    else:
                        assert cprev > k
                        base = rep(cprev, F(k, p) + 1, p)
                    return base + ((u - 1) << s) + (rep(k, low, b) & ((1 << s) - 1))
            assert z >= T
        z -= (ub - u) << s
        assert z > 0
        return z + (rep(k, low, b) & ((1 << s) - 1))
    done = [None] * D
    big = {}

    # Release any spare limbs even for small differences of large integers.
    def pack(v):
        a = v.to_bytes((v.bit_length() + 8) // 8, 'little', signed=True)
        return zlib.compress(a, 1) if len(a) > 128 else int.from_bytes(a, 'little', signed=True)

    def unpack(v):
        if type(v) == int:
            return v
        return int.from_bytes(zlib.decompress(v), 'little', signed=True)

    def lift(y, x):
        """A completed short row, with the formula for the three long rows."""
        if y not in big:
            assert done[y] is not None, ('dependency', y, cur)
            return unpack(apply(done, y, x)) & mask
        c = big[y]
        x &= m
        if not x:
            return 0
        h, t, u, _ = parts(x, p)
        if not u:
            return F(coarse(c, h), P)
        s = P * valuation(coarse(c, 1 << (t // p)), P)
        low = x & ((1 << t) - 1)
        if s == N:
            return lift(y, low)
        pre = x - low - ((u - 1) << t) - 1
        z = lift(y, pre)
        assert z & ((1 << (s + P)) - 1) == (1 << s) - 1, (y, c, t, s, u, hex(z)[:30])
        return z + 1 + ((data[y][u - 1] - 1) << s) + (lift(y, low) & ((1 << s) - 1))

    def short(y, x):
        if not y or not x:
            return x
        if x == 1:
            return y + 1
        if y == m - 1:
            return F(x & m, P)
        if y < d:
            return lift(y, x)
        return op(y, x, p)

    def op(a, x, b):
        """First split P-bit digits, then split each mixed label into p-bit digits."""
        if not a or not x:
            return x
        if x == 1:
            return (a + 1) & mask
        k, s, y, upper = parts(a, b)
        z = rep(k, x, b)
        if not y or not z:
            return z
        if z <= 1 << s:
            return a - F(k, b) + z
        j = (z - 1 >> s) + 1
        j = (j - 1) % (1 << b) + 1
        w = short(y, j) if b == P else lift(y, j)
        return op(upper, w, b) - (1 << s) + 1 + (z - 1 & ((1 << s) - 1)) & mask
    entries = 0
    for cur in range(d - 1, 0, -1):
        x = cur + 1
        row = [x]
        while x and len(row) < D:
            y = op(x, cur + 1, P)
            assert not y or x < y <= mask, (cur, len(row), hex(y)[:60])
            x = y
            v = x if x < Z // 2 else x - Z
            row.append(v)
        assert len(row) & (len(row) - 1) == 0 and (not x % M)
        if x:
            z = row[-2] & mask
            c, t, u, _ = parts(z, P)
            print('Long row', cur, 'coarse label', hex(c - 1), flush=True)
            assert row[:-2] == data[cur][:-2] and u == 0 and c % 2
            big[cur] = c - 1
            assert x == lift(cur, D)
        entries += len(row)
        done[cur] = list(map(pack, row))
        if not cur % 8192:
            print('Reached row', cur, flush=True)
    print('Stored entries', entries)
    assert entries == {4: 152, 16: 2720444}[p]
    assert big == ({14: 65520} if p == 4 else {65534: M - D, 65520: 65520, 14: M - 16})
    return (done, big, lift, op, coarse, data)


q, p, n, D = 16, 256, 65536, 65536
labels = range(1, D - 1)


def prepare():
    """Return A_p periods, A_n hits and selected small products in A_n."""
    _, _, lift, _, _, small = quart(q)
    direct = table(q)
    assert lift(9, 3) == (1<<n)-(1<<p)-2 and lift(10, 3) == (1<<n)-(1<<p)-1
    hits, edges = [[] for _ in range(D)], [[] for _ in range(D)]
    for a in labels:
        for i in range(p + 1):
            x = lift(a, 1 << i)
            if not x:
                break
            h = valuation(x, n)
            assert not hits[a] or hits[a][-1] < h
            assert h < q or not (h & (h-1)) or (h & (h-1)) in hits[a]
            hits[a].append(h)
        assert i == len(hits[a])
        for w in range(1, len(direct[a])):
            z = lift(a, w)
            if not z or z >= D - 1:
                break
            assert a < z
            edges[a].append((w, z))
    return small, hits, edges


def v(x):
    assert x > 0
    return (x & -x).bit_length() - 1


def scan(bounds, start=0):
    """A superset of the atoms, exact when the bounds are actual ranks."""
    keep = []
    for y in labels:
        if bounds[y] > start:
            keep.append(y)
            start = v(y)
    return keep


def small_audit():
    """Compare the classification and greedy factorization with actual images."""
    for m in range(2, 17):
        A = table(m)
        L = 1 << m
        cov = [False] * L
        last, depth = 0, [0] * L
        for a in range(1, L - 1):
            r = len(A[a]).bit_length() - 1
            new = not last or r > v(last)
            assert new == (not cov[a])
            if new:
                last = a
            b = a - last
            assert b < 1 << v(last) and apply(A, last, b+1) == a+1
            depth[a] = 1 + depth[b]
            assert depth[a] <= a.bit_count()
            for z in A[a][:-1]:
                cov[z-1] = True
    print("Checked classification directly at levels 2 to 16.")


def atomic_count(hits, width, raised=False):
    """Traverse pure prefixes, summarizing all intervening mixed blocks.
    raised applies the proved rank changes at the first additional level.
    """
    from bisect import bisect_left
    from functools import cache
    unit = 1 << width
    square = width**2
    cap = square**2

    def rank(a, e):
        return bisect_left(hits[a], e)

    @cache
    def block(s, e, cut, tail):
        total = 0
        for y in range(1, unit - 1):
            r = square if tail and y == unit-2 else s + rank(y, e)
            if raised:
                if e == cap and y in (13, 14, 65295, 65504, 65519):
                    r += 1
                if tail and y in (unit-16, unit-3, unit-2):
                    r += 1
            if r > cut:
                cut = s + v(y)
                total += 1
        return total, cut

    def visit(t, k, cut):
        if not t:
            if 0 < k < unit-1 and width*rank(k, square) > cut:
                return 1, width*v(k)
            return 0, cut
        j = t-1
        left, cut = visit(j, k, cut)
        l = k + (1 << j) - 1
        e = width*rank(l, square) if l else cap
        mid, cut = block(j*width, e, cut, j == 0 and l == unit-2)
        right, cut = visit(j, k+(1 << j), cut)
        return left + mid + right, cut

    total, cut = visit(width, 0, -1)
    print('Atoms for digit width',width,'at level',cap+int(raised),total,
          'with',block.cache_info().currsize,'distinct block scans')
    return total



def certificates(small, hits, edges):
    from bisect import bisect_left
    T, steps = [[] for _ in range(D)], [[] for _ in range(D)]
    for a in labels:
        row = small[a]
        T[a] = [valuation(row[(1 << i)-1], p) for i in range(len(row).bit_length()-1)]
        assert 1 <= len(T[a]) <= q and T[a] == [j for j in hits[a] if j < p]
        for w, z in enumerate(row, 1):
            if not z or z >= D-1:
                break
            assert a < z and w < D-1
            steps[a].append((w, z))
    heavy = {a for a in labels if len(T[a]) == q}
    assert {a for a in heavy if a % 2} == {15, 255}
    assert T[D-2][-1] == p-q
    triples = [(14, 1, 4), (240, 4, 8), (3840, 8, 12),
               (12288, 12, 14), (16384, 14, 15)]
    for w, alpha, beta in triples:
        assert v(w) == alpha and T[w][alpha] == beta and T[w][beta] == q
    for a in sorted(heavy - {D-2}):
        w, alpha, beta = next((w, al, b) for w, al, b in triples
                              if T[a][b] >= q and a < apply(small, a, w) < D-1)
        print("Digit transition", a, w, beta, apply(small, a, w))
    assert len(heavy) == 14

    def bounds(mode, k=0):
        W, E = (hits, edges) if mode == 'short' else (T, steps)
        U = [0] * D
        for y in reversed(labels):
            if k == y == D-2:
                U[y] = n
                continue
            r = len(W[y])
            b = r & -r
            if y % 2 or b != r:
                U[y] = r + b
            else:
                U[y] = next(d for d in [4, 16, 256, n] if d > r)
            for w, z in E[y]:
                for i, j in enumerate(W[w]):
                    if j >= U[y]:
                        break
                    if i < r:
                        h = W[y][i]
                        if k:
                            h = q*T[k][h//q] + h % q
                        if h < U[z]:
                            continue
                    U[y] = j
                    break
            assert r <= U[y] <= n
        return U

    for e in (16, 17, 20, 24, 32, 48, 64, 128, 256, 257, 65536):
        A = scan([bisect_left(H, e) for H in hits])
        print('Level', e, 'atoms in 1..65534', len(A))
        if e in (256, 257):
            assert (65312 in A) == (e == 257) and 256 not in hits[65312]
    assert max(i for i in range(65281, 65313) if 256 in hits[i]) >= 65295
    assert apply(small, 1, 2) == 12 and apply(small, 1, 3) % D == 14
    assert hits[1][:3] == [1,2,4] and hits[3][:2] == [2,3]
    assert [hits[13][i] for i in [0,1,4]] == [1,4,256]
    assert hits[65520][4] == 16 and hits[65520][16] == 256
    assert hits[14][:16] == [4*i for i in range(16)]
    assert hits[65534] == [16*i for i in range(256)]
    assert hits[12][4] == 256 and hits[13][3] == 64
    assert hits[65533][2] == 256 and hits[65295][:4] == [4,5,6,7]
    for a in [7,9,10,11]:
        assert hits[a][1] == (4 if a in [7,11] else 2)
        assert hits[a][2] == 256
    for a in [1,2,3]:
        assert hits[a][2] == 4
    assert hits[4][2] == 3 and hits[5][1] == hits[6][1] == 3
    U = bounds('short')
    raw = [y for y in labels if U[y] > len(hits[y])]
    assert raw == [1,2,3,4,5,6,7,9,10,11,12,13,14,65295,65504,65519,65533,65534]
    assert [y for y in scan(U) if U[y] > len(hits[y])] == [y for y in raw if y != 65519]
    print('Short rows with room to grow',[(y, len(hits[y]), U[y]) for y in raw])
    assert U[13] == U[65295] == 16 and U[65504] == 8
    assert all(U[a] <= 4 for a in range(16,65520) if 1 <= a%16 <= 14)
    for s in [4,8,12]:
        for H in range(0,D,1<<(s+4)):
            for y in range(1,15):
                assert U[H+((y+1)<<s)-1] <= 4
    V = bounds('mixed',D-2)
    print('Last digit bounds', V[D-15:D-1])
    assert all(V[y] <= 4 for y in range(D-15,D-2))
    assert all(V[y] <= q for y in range(1,D-16))
    for k in heavy:
        if k%2==0 and v(k)==1:
            assert k in (14,65534)
    assert T[14][1] == 4 and T[65534][1] == 16
    assert hits[3][:3] == [2,3,4]
    assert [apply(small, a, b) % D for a,b in [(3,3),(12,2),(1,3)]] == [12,14,14]
    assert apply(small,4,3) % 16 == 7
    assert all(U[i] <= 4 for i in range(65521,65533))
    assert all(U[i] <= 5 for i in range(65505,65520))
    assert hits[15][:8] == list(range(4,12))
    assert hits[13] == [4**i for i in range(8)]
    assert hits[65520][:16] == [16*(i//4)+i%4 for i in range(16)]
    assert {i: [h for h in T[i] if h>=16] for i in range(1,14) if T[i][-1]>=16} == {13:[16,64]}
    assert all(T[w][b] == 16 for w,a,b in triples)
    assert all(len(T[y]) <= 16 for y in labels)

    # Check the combinatorial conclusions of the symbolic formulas.
    M, m = 1 << p, n*n
    def A(i):
        return sum(((i>>(2*j)) % 4) * p**j for j in range(4))
    profiles = {
        13:[4**i for i in range(16)],
        14:[p*A(i//16)+4*(i%16) for i in range(256)],
        65295:hits[65295]+list(range(n,n+4)),
        65504:hits[65504]+[n],
        65519:hits[65519]+[n],
        M-16:[A(i) for i in range(256)],
        M-3:[1,p,n,p**3],
        M-2:[p*i for i in range(n)]
    }
    changed = {}
    for a, lst in profiles.items():
        assert lst == sorted(set(lst)) and lst[-1]<m
        if a < D-1:
            assert [x for x in lst if x<n] == hits[a]
        else:
            assert [x for x in lst if x<n] == (
                list(range(0,n,p)) if a==M-2 else [1,p] if a==M-3 else
                [q*T[D-2][x//q]+x%q for x in T[D-16]])
        changed[a] = {x for x in lst if x>=n}
        old_and_new = set(lst)
        assert all(not x&(x-1) or (x&(x-1)) in old_and_new for x in changed[a])
    assert list(map(len,changed.values())) == [8,192,4,1,1,240,2,65280]
    all_levels = set.union(*changed.values())
    four = {13,14,M-16,M-2}
    assert len(all_levels)==65691 and max(all_levels)==2**30
    assert set.union(*(changed[a] for a in four))==all_levels
    for a,h in [(M-2,n+4*p),(M-16,n+p+1),(14,n+4),(13,2**30)]:
        assert [y for y,S in changed.items() if h in S] == [a]
    print('Checked the eight lists, 65691 levels, four exclusive witnesses.')

    assert {13,14,65295,65504} <= set(scan(list(map(len,hits))))
    assert atomic_count(hits, 4) == len(scan([bisect_left(H,256) for H in hits])) == 36
    assert atomic_count(hits, 16) == 641
    assert atomic_count(hits, 16, True) == 642
    print("All finite certificates passed.")


if __name__ == "__main__":
    small_audit()
    certificates(*prepare())
