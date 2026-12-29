"""Supplementary checks for §§10–11 and Appendix D. Standard Python only."""

from itertools import permutations, product


def require(ok, *context):
    if not ok:
        raise ValueError(context)


def nullity(matrix):
    """Gauss elimination over the field of three elements, square matrices."""
    n = len(matrix)
    rows = [[x % 3 for x in row] for row in matrix]
    rank = 0
    for j in range(n):
        k = next((i for i in range(rank, n) if rows[i][j]), None)
        if k is None:
            continue
        rows[rank], rows[k] = rows[k], rows[rank]
        inv = rows[rank][j]  # 1 and 2 are their own inverses
        pivot = [(x * inv) % 3 for x in rows[rank]]
        for i in range(rank + 1, n):
            a = rows[i][j]
            if a:
                rows[i] = [(x - a * y) % 3 for x, y in zip(rows[i], pivot)]
        rank += 1
    return n - rank


def eigenspaces(cycles):
    sigma = []
    for m in cycles:
        start = len(sigma)
        sigma.extend(start + (i + 1) % m for i in range(m))
    j = len(sigma)
    require(j % 3 == 0 and j >= 3 and min(cycles) > 0)
    # Basis e_i - e_last for 0 <= i < j-2 in the deleted permutation
    # module. Subtract the penultimate entry to remove the constant.
    def dim(perm, sign):
        def coeff(h, i):
            return int(perm[i] == h) - int(perm[-1] == h)
        return nullity([[coeff(h, i) - coeff(j-2, i) - sign * int(h == i)
                         for i in range(j-2)] for h in range(j-2)])
    return dim(sigma, 1), dim(sigma, -1), dim([sigma[i] for i in sigma], 1)


def cycles_test():
    cases = []
    for d in range(6, 37, 6):
        cases.extend([(1, d-1), (2, d-2), (1, 1, d-2), (1, 1, 1, d-3)])
    for s in range(9, 40, 6):
        cases.extend([(1, s-1), (1, 1, s-2)])
    for cycles in cases:
        plus = len(cycles) - 2
        minus = sum(m % 2 == 0 for m in cycles)
        got = eigenspaces(cycles)
        require(got == (plus, minus, plus + minus), cycles, got)
    # Without a fixed point or a cycle of length prime to 3, the
    # displacement by a constant need not vanish.
    require(eigenspaces((3, 3)) != (0, 0, 0))
    require(nullity([[1, 1], [1, -1]]) == 0)
    require(nullity([[1, 2], [2, 1]]) == 1)
    print("Branch permutation tests passed:", len(cases))
    print("Excluded type (3, 3) has nullities:", eigenspaces((3, 3)))


def transpose(m):
    return tuple(zip(*m))


def lift(a, b):
    if (sum(a) != sum(b) or min(a + b) < 0 or (a + b).count(0) < 2):
        raise ValueError("the adjusted margins violate the input conditions")
    if not sum(a):
        return ((0, 0, 0),) * 3
    if a.count(0) == 2:
        return tuple(b if x else (0, 0, 0) for x in a)
    if b.count(0) == 2:
        return transpose(lift(b, a))
    return tuple(tuple(-sum(a) if x == y == 0 else
                       x if y == 0 else y if x == 0 else 0
                       for y in b) for x in a)


def margins_test():
    perms = tuple(permutations(range(3)))
    tested = 0
    for t in product(range(5), repeat=6):
        a, b = t[:3], t[3:]
        if sum(a) != sum(b) or t.count(0) < 2:
            continue
        m = lift(a, b)
        require(tuple(map(sum, m)) == a and tuple(map(sum, transpose(m))) == b, t)
        require(lift(b, a) == transpose(m), t, "exchange")
        for p, q in product(perms, repeat=2):
            u, v = tuple(a[i] for i in p), tuple(b[j] for j in q)
            require(lift(u, v) == tuple(tuple(m[i][j] for j in q) for i in p),
                    t, p, q)
        tested += 1
    # The crossing can have negative valuation.
    require(lift((1, 1, 0), (1, 1, 0))[2][2] == -2)
    for a, b in [((1, 1, 1), (0, 1, 2)), ((0, 0, 1), (1, 1, 0)),
                 ((-1, 0, 1), (0, 0, 0))]:
        try:
            lift(a, b)
        except ValueError:
            continue
        raise AssertionError((a, b))
    print("Valuation lifts checked:", tested)
    print("Ordered row/column permutation tests:", tested * len(perms)**2)
    print("Rejected invalid margin pairs: 3")


if __name__ == "__main__":
    cycles_test()
    margins_test()
