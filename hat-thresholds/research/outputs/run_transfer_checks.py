"""Finite checks of the coupled payment construction.

Run with Python 3.10+ and no optional dependencies.
These checks verify combinatorial components, not the set-theoretic theorem.
"""
from collections import Counter
from itertools import product
from random import Random

checked = Counter()


def check_cube():
    patterns = ("000-", "001-", "01-0", "-101", "-111", "1-00", "10-1", "1-10")
    base = []
    for u in range(16):
        match = [j for j, pat in enumerate(patterns)
                 if all(x == '-' or x == y for x, y in zip(pat, format(u, '04b')))]
        assert len(match) == 1
        j = match[0]
        base.append((j, 15 ^ (1 << (3 - patterns[j].index('-')))))
    for dimension in (4, 16):
        def query(x):
            if dimension == 4:
                return base[x][1]
            children = [base[(x >> (4 * j)) & 15] for j in range(4)]
            outer = sum(((label >> 2) << j) for j, (label, _) in enumerate(children))
            return sum(mask << (4*j) for j, (_, mask) in enumerate(children)
                       if (base[outer][1] >> j) & 1)
        n = 1 << dimension
        masks = [query(x) for x in range(n)]
        assert {m.bit_count() for m in masks} == ({3} if dimension == 4 else {9})
        cells = Counter((m, x & m) for x, m in enumerate(masks))
        assert set(cells.values()) == {1 << (dimension - masks[0].bit_count())}
        for i in range(dimension):
            assert sum((m >> i) & 1 for m in masks)*dimension == n*masks[0].bit_count()
        todo, seen = [0], {0}
        while todo:
            x = todo.pop()
            for i in range(dimension):
                y = x ^ (1 << i)
                if masks[x] & (1 << i):
                    assert masks[y] & (1 << i)
                    if y not in seen:
                        seen.add(y)
                        todo.append(y)
                else:
                    assert masks[x] == masks[y]
                checked['query edges'] += 1
        assert len(seen) == n


def reflected_path(k):
    path = ['']
    for _ in range(k):
        path = [p + suffix for suffix in ('AA', 'A*', '**')
                for p in (path[::-1] if suffix == 'A*' else path)]
    return path


def check_status():
    names = {'AA': ('AA','A*','**'), 'BA': ('*A','BA'),
             'BB': ('B*','BB'), 'AB': ('*B','AB')}
    table = {s: w for w, cells in names.items() for s in cells}
    for k in range(1, 5):
        def choice(s):
            return ''.join(table[s[2*j:2*j+2]] for j in range(k))
        seen = Counter()
        path = reflected_path(k)
        edges = list(zip(path,path[1:]))
        for z in map(''.join, product('AB*', repeat=2*k)):
            w = choice(z)
            assert all(a == b or a == '*' for a, b in zip(z,w))
            if w == 'AA'*k:
                continue
            j = next(2*t for t in range(k) if w[2*t:2*t+2] != 'AA')
            a, b = names[w[j:j+2]]
            if z[j:j+2] == a:
                edges.append((z,z[:j]+b+z[j+2:]))
        slots = set()
        for z,t in edges:
            assert choice(z) == choice(t)
            i, = [i for i in range(len(z)) if z[i] != t[i]]
            assert {z[i],t[i]} == {'*',choice(z)[i]}
            slot = i,choice(z)[i],z[:i]+z[i+1:]
            assert slot not in slots
            slots.add(slot)
            seen.update((z,t))
            checked['status edges'] += 1
        assert len(seen) == 3**(2*k)
        assert {z for z in seen if seen[z] == 2} == set(path[1:-1])
        assert max(seen.values()) <= 2


def check_tables():
    for h in product(range(-3,4), repeat=4):
        d = -sum(h)
        if d <= 0:
            continue
        plus, minus = [[i for i,x in enumerate(h) for _ in range(max(0,s*x))]
                       for s in (1,-1)]
        l, b = 13, 3
        assert l*d >= b*len(h)
        rows = []
        for _ in range(l):
            r = min(d,len(plus))
            u, v = Counter(plus[:r]), Counter(minus[:r])
            plus, minus = plus[r:], minus[r:]
            pad = Counter(j % len(h) for j in range(d-r))
            for give in (v,u):
                rows.append([x + give[i] + pad[i] for i,x in enumerate(h)])
        assert not plus and len(minus) == d
        last = Counter(minus)
        rows.append([x+last[i] for i,x in enumerate(h)])
        edge = [0]*len(h)
        for row in rows:
            assert sum(row) == 0 and all(x>=y for x,y in zip(row,h))
            edge = [x-y for x,y in zip(row,edge)]
            assert sum(edge) == 0 and max(map(abs,edge)) <= 4*b
            checked['path tables'] += 1
        assert not any(edge)


def check_acceptance():
    for q in range(1,4):
        for n in range(1,5):
            for entries in product(range(1 << q), repeat=n):
                syndromes = [0] * q
                for i,e in enumerate(entries):
                    for j in range(q):
                        if e >> j & 1:
                            syndromes[j] ^= 2*i+1
                for b in range(1 << q):
                    accepting = []
                    for i,e in enumerate(entries):
                        a = all(s in (0,2*i+1) for s in syndromes)
                        own_view = [s ^ ((2*i+1) if e >> j & 1 else 0)
                                    for j,s in enumerate(syndromes)]
                        assert a == all(s in (0,2*i+1) for s in own_view)
                        if a and not b:
                            accepting.append(i)
                        inferred = sum((((b >> j) ^ s) & 1) << j for j,s in enumerate(own_view))
                        assert (inferred == e) == all((s&1)==(b>>j&1) for j,s in enumerate(syndromes))
                    if b or any(syndromes):
                        assert len(accepting) <= 1
                    else:
                        assert len(accepting) == n
                    checked['parity configurations'] += 1


def check_gate_tables():
    rng = Random(20261226)
    # One bank's conditional check with an artificially small gate group.
    z, p = 64, 3
    for _ in range(500):
        shift = rng.randrange(z)
        bit_offset = rng.randrange(2)
        costs = [Counter(rng.randrange(z) for _ in range(p)) for _ in range(3)]
        transfer = rng.randrange(-300,301)
        total = 0
        for bit in (0,1):
            for addr in range(z):
                marker = (bit ^ bit_offset) and ((addr ^ shift)<12*p)
                total += ((-1)**bit)*transfer + 2*(costs[0][addr]+costs[1+bit][addr])-marker
        assert total == -4*p
        checked['strict marker charges'] += 1


if __name__ == "__main__":
    check_cube()
    check_status()
    check_tables()
    check_acceptance()
    check_gate_tables()
    print("PASS", sum(checked.values()), dict(checked))
