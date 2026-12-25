"""Certificates for Column fifteen and the diagonal in Laver tables.
Run python3 Laver_fifteen_checks.py without -O. Standard library only.
Includes the earlier finite certificate. The new calculations start at
digit_checks. No numerical tables above order 65536 or diagonal assumptions.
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



def digit_checks(small, hits, edges):
    """Only calls to the earlier finite input routines are needed."""
    T = [[h for h in row if h<p] for row in hits]
    U = [p]*D
    for y in reversed(labels):
        t = T[y]
        r = len(t)
        b = r & -r
        u = p
        if t[r-b]>=2:
            u = min(u, r+b)
        if (1<r<=4 and t[1]>=2) or 4<r<16:
            u = min(u, 16)
        for w,z in edges[y]:
            assert y<z<D-1 and 0<w<D-1
            for i,j in enumerate(T[w]):
                if j>=u:
                    break
                if i>=len(hits[y]) or hits[y][i]>=U[z]:
                    u = j
                    break
        U[y] = u
    m_ranks = list(map(len,hits))
    for y,r in [(13,16),(14,256),(65295,16),(65504,8),(65519,4)]:
        m_ranks[y] = r
    assert all(U[y]>=m_ranks[y] for y in labels)
    assert [y for y in labels if U[y]>m_ranks[y]]==[*range(1,8),9,10,11,12]
    assert U[13]==16 and max(U[65521:65534])==4
    print('Exceptions in the short-row scan:',[y for y in labels if U[y]>m_ranks[y]])
    for x in range(2,15):
        j = v(x)
        s = 4*j
        H = sum(15<<(4*k) for k in range(j+1,4) if (x>>k)&1)
        for d in range(1,15):
            label = H+((d+1)<<s)-1
            assert 0<label<D-1 and U[label]<=4
    assert T[12]==[0,1,4,5] and hits[12][4]==p
    assert T[1]==[1,2,4,8] and T[2]==[0,2,4,6] and T[3]==[2,3,4,5]
    assert hits[7][:3]==[3,4,p] and hits[11][:3]==[2,4,p]
    assert apply(small,1,2)==12 and apply(small,65534,65534)==(1<<p)-D
    direct=table(16)
    assert apply(direct,3,3)==12 and apply(direct,12,2)==14
    for y in range(1,13):
        assert len(T[y])<=4
    for y in sorted(a for a in labels if len(T[a])==16 and a!=65534):
        assert any(T[w][beta]==16 and T[y][beta]>=16 and
                   y<apply(small,y,w)<=(65520 if y<65520 else 65534)
                   for w,beta in [(14,4),(240,8),(3840,12),(12288,14),(16384,15)])
    assert [i for i in labels if len(T[i])==16 and i>65520]==[65534]
    print('Checked the carry bounds, the dense-digit transitions and small products.')
    # All eight lists on [n,m), hence the only residues needed at the next cut.
    A=lambda i: sum(((i>>(2*j))&3)*p**j for j in range(4))
    old=[4**i for i in range(8,16)]+[p*A(j)+4*u for j in range(4,16) for u in range(16)]
    old+=list(range(n,n+4))+[n,n]+[A(i) for i in range(16,256)]+[n,p**3]
    old+=[p*i for i in range(p,n)]
    assert max(x%p for x in old)==60
    assert len(set(old))==65691
    m=p**4
    # New targets. Membership in the very large box is tested, never enumerated.
    def in_box(x):
        return x>=m and all((not ((x>>j)&1)) or j//8 in (1,2,4,8)
                            for j in range(x.bit_length()))
    new12={sum(T[12][(i>>(2*j))&3]*p**T[12][j] for j in range(4))
           for i in range(16,256)}
    g={p**i for i in range(4,p)}
    assert len(new12)==240 and all(x>=m for x in new12)
    assert {x for x in g if in_box(x)}=={p**4,p**8}
    assert sum(map(in_box,new12))==12
    assert {x for x in g&new12 if not in_box(x)}=={p**5}
    assert sum(not in_box(x) for x in g|new12)==477
    assert all(x&(x-1)==0 or (x&(x-1))<m or x&(x-1) in new12 for x in new12)
    assert not in_box(p**4+1) and p**4+1 in new12
    assert p**4+p**2 not in new12 and in_box(p**4+p**2)
    assert p**6 not in new12 and not in_box(p**6)
    print('Union from the three formulas:',m-n+477)
    # Exhaustive direct checks of the one-point test in small orders.
    for base,e in [(2,2),(2,4),(4,2)]:
        cap=base**e
        r=table(cap)
        def act(a,j):
            return valuation(apply(r,a,1<<j),cap)
        s=e//2
        f=table(e)
        cases=passed=0
        for z in range(1<<cap):
            if not all(act(z,i)==base**i for i in range(e+1)):
                continue
            cases+=1
            test=act(apply(r,z,(1<<s)-1),base**s-1)==cap-base**s
            ok=True
            for k in range(1<<e):
                y=apply(r,z,k)
                E=[valuation(apply(f,k,1<<j),e) for j in range(e)]
                for i in range(cap):
                    expected=min(cap,sum(((i//base**j)%base)*base**E[j] for j in range(e)))
                    if act(y,i)!=expected:
                        ok=False
                        break
                if not ok:
                    break
            assert test==ok,(base,e,z)
            passed+=int(test)
        print('One-point criterion at base, exponent:',base,e,'passing/geometric:',passed,cases)
    r=table(8)
    assert [valuation(apply(r,33,1<<i),8) for i in range(4)]==[1,2,4,8]
    assert apply(r,34,8)==0
    assert [valuation(apply(direct,45,1<<i),16) for i in range(3)]==[1,4,16]
    assert apply(direct,46,4)==0
    print('Endpoint counterexamples confirmed.')
    assert apply(r,3,3)==12 and apply(r,12,3)==15
    for a,i,j,k in [(1,0,1,2),(3,0,2,4),(2,1,2,4),(14,1,4,16),
                    (12,2,4,p),(65520,4,16,p),(65534,1,16,p)]:
        assert hits[a][i]==j and hits[a][j]==k and v(a)==i,(a,hits[a][:17])
    assert [y for y in labels if m_ranks[y]==p]==[14,65520,65534]
    assert all(hits[y][16]==p for y in (14,65520,65534))
    assert hits[13][4]==p and T[32767]==[15,16]
    pairs=[(14,4,[14,65520],[65520,65534]),
           (240,8,[15,240,255,65280],[65280,65280,61440,65520]),
           (3840,12,[3840,61440],[61440,65280]),
           (12288,14,[8192,12288,49152],[61440,49152,61440]),
           (16384,15,[16384,32768],[32768,49152])]
    assert sorted(y for _,_,ys,_ in pairs for y in ys)==[a for a in labels if len(T[a])==16 and a!=65534]
    for w,i,ys,zs in pairs:
        assert T[w][i]==16
        for y,z in zip(ys,zs):
            assert apply(small,y,w)==z and T[y][i]>=16 and y<z<=65534
    print('Two-square triples, short exceptions, and exact transition table checked.')
    for cap in range(1,9):
        rows=table(cap)
        J=[[valuation(apply(rows,a,1<<i),cap) for i in range(cap+1)]
           for a in range(1<<cap)]
        for z,Z in enumerate(J):
            S=[apply(rows,z,(1<<i)-1) for i in range(cap)]
            for k,K in enumerate(J):
                Y=apply(rows,z,k)
                for i,h in enumerate(K):
                    if Z[h]==cap:
                        break
                    assert ((apply(rows,Y,S[i]+1)-1-S[h])% (1<<Z[h+1]))==0
    print('Transport identity verified through cap 8.')
    # New endpoint checks, to be inserted in digit_checks(small,hits,edges).
    assert T[11][1]==4 and T[3][1]==3
    assert hits[11][2]==256 and T[3][2]==4
    assert hits[14][16]==hits[65520][16]==hits[65534][16]==256
    small_four=table(16)
    for height,rows,expected in [(16,small_four,[1,2,3,4,8,12]),(256,small,[1,2,3,4,8,12,13])]:
        assert [i for i in range(1,14) if len(rows[i])==16]==expected
        for i in expected:
            b,beta=(4,3) if i in (4,8) else (1,2)
            assert valuation(apply(rows,b,1<<beta),height)==4
            assert valuation(apply(rows,i,1<<beta),height)>=4
            assert apply(rows,i,b)==i+b<=14
    print('Endpoint transitions and indexed actions checked.')


if __name__ == '__main__':
    small_audit()
    data=prepare()
    certificates(*data)
    digit_checks(*data)
