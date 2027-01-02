"""Finite verification for Dyadic twins and gaps in the rows of Laver tables.
Run with Python 3.10 or later, without -O. No external packages or inputs.
Use --small for just the scale 4 test. The default also verifies scale 16.
Use --audit for a separate comparison of two product algorithms in A_256.
Rows and columns are residues, with the zero entry last in stored periods.
All large integers are exact. No probabilistic comparisons are used.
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
    return (done, big, lift, op, coarse)


def verify(p):
    P = p * p
    B = p * P
    N = P * P
    D = 1 << p
    S, big, lift, op, coarse = quart(p)
    rows = {}
    for a in range(1, D - 1):
        rank = next((i for i in range(P + 1) if not lift(a, 1 << i))) if a in big else len(S[a]).bit_length() - 1
        h = tuple((valuation(lift(a, 1 << i), N) for i in range(rank)))
        assert all((x < y for x, y in zip(h, h[1:]))) and h[-1] < N
        assert not lift(a, 1 << rank)
        for j in h:
            if j >= p:
                assert not (j & (j - 1)) or (j & (j - 1)) in h, (a, j, h)
        rows[a] = h
    for n in sorted({P, B, N} | ({512, 1024, 2048} if p == 16 else set())):
        hits = [(a, i, x) for a, h in rows.items() for i, x in enumerate(h) if p <= x < n]
        print('cap, labels, hits, distinct (input,output) pairs:', n, len({a for a, i, x in hits}), len(hits), len({(i, x) for a, i, x in hits}))
    if p == 16:
        assert {a for a, h in rows.items() if h[-1] >= B} == {13, 65520, 65533}
        assert rows[13] == tuple((4 ** i for i in range(8)))
        assert rows[65533] == (1, 16, 256, 4096)
        f = lambda i: 16 * (i // 4) + i % 4
        assert rows[65520] == tuple((256 * f(i // 16) + f(i % 16) for i in range(P)))
        assert rows[14] == tuple((256 * (i // 16) + 4 * (i % 16) for i in range(64)))
        assert rows[65534] == tuple((16 * i for i in range(P)))
        print('Hits at 4096 and above:', [(a, sum((j >= B for j in rows[a]))) for a in (13, 65520, 65533)])
    if p == 4:
        direct = table(16)
        for a in range(1, D - 1):
            for j in range(1, (1 << len(rows[a])) + 1):
                assert lift(a, j) % 65536 == apply(direct, a, j)
    print('Verified scale', p, flush=True)
    return rows

def audit():
    """Compare the two paths to A_256. Sampling here is only an extra check."""
    from random import Random
    _, _, lift, product, _ = quart(4)
    direct, ordinary = square_product(16)
    for a in range(1, 15):
        for x in range(1, len(direct[a]) + 1):
            assert lift(a, x) == apply(direct, a, x)
    for k in range(1, 15):
        a = sum(15 << (4*i) for i in range(4) if k >> i & 1)
        for x in range(1, len(direct[a]) + 1):
            assert product(a, x, 16) == apply(direct, a, x)
    rng = Random(19)
    for j in range(16000):
        a = rng.getrandbits(256 if j % 2 else 16)
        x = rng.getrandbits(256)
        assert product(a, x, 16) == ordinary(a, x)
    print("Passed the scale 4 versus scale 16 product comparison at level 256.")


if __name__ == '__main__':
    if '--audit' in sys.argv:
        audit()
        sys.exit(0)
    A = table(4)
    for a in range(1, 4):
        hits = {valuation(y, 4) for y in A[a] if y}
        assert 3 not in hits or 2 in hits
    verify(4)
    if '--small' not in sys.argv:
        verify(16)
