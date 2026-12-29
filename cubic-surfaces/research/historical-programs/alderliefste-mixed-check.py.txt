"""Integer certificate for the mixed isogeny example. Python 3.10+, stdlib only.

See alderliefste-mixed-example.md for the mathematical implications.
No input, network, external libraries or writes. Run with assertions enabled.
"""
from math import isqrt

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

P, Q = 1783, 31
D = P * Q**2
R = 3 * P * Q  # square root of the conductor
K = 15
PREC = 10**14
TERMS = 20 << K


def norm(a, b, c):
    """Norm of a+b theta+c theta^2 for theta^3=8+10 theta-theta^2."""
    x, y, z = 8 * c, a + 10 * c, b - c
    u, v, w = 8 * (b - c), 10 * b - 2 * c, a - b + 11 * c
    return a * (y * w - v * z) - x * (b * w - v * c) + u * (b * z - y * c)


def arithmetic():
    assert D == 1713463 and D % 9 == 7 and R == 165819
    assert all(t % 3 == 1 and all(t % j for j in range(2, isqrt(t)+1))
               for t in (P, Q))
    assert pow(3, (P-1)//3, P) == pow(Q, (P-1)//3, P) == pow(P, (Q-1)//3, Q) == 1
    assert P + Q**2 == 14**3
    x, y = 56 * Q**2, 8 * Q**4 + 4 * D
    assert y*y == x**3 + 16 * D**2 and y - 4*D == Q*(2*Q)**3
    print("D =", D, "point =", (x,y), "conductor =", R*R)
    f = lambda t: t**3 + t**2 - 10*t - 8
    assert all(f(i) != 0 for i in range(-8,9))
    assert norm(-11,-5,1) == P and norm(-5,-5,-1) == Q
    roots = [t for t in range(P) if f(t) % P == 0]
    residues = [((t*t - 5*t - 11) * (-t*t - 5*t - 5)**2) % P for t in roots]
    assert roots == [492,1321,1752] and residues == [294,0,594]
    assert [pow(r, (P-1)//3, P) for r in residues] == [1,0,1]
    print("roots =", roots, "Z residues =", residues)


def direct_trace(p, c):
    count = 0
    for x in range(p):
        symbol = pow((x**3 + c) % p, (p-1)//2, p)
        count += -1 if symbol == p-1 else symbol
    return -count


def coefficients(limit):
    spf = list(range(limit + 1))
    for t in range(2, isqrt(limit) + 1):
        if spf[t] == t:
            for i in range(t*t, limit + 1, t):
                if spf[i] == i:
                    spf[i] = t
    # If ell = a^2 + 3b^2 is prime, the absolute trace for x^3+1 is 2a.
    # Check the representation is unique (up to these signs) over the whole range.
    base = [0] * (limit + 1)
    for b in range(1, isqrt(limit//3) + 1):
        for a in range(1, isqrt(limit-3*b*b) + 1):
            ell = a*a + 3*b*b
            if spf[ell] != ell:
                continue
            assert ell % 3 == 1 and base[ell] == 0
            base[ell] = 2*a if (2*a) % 3 == 2 else -2*a
            assert base[ell] % 3 == 2
    c = 16 * D**2
    an = [0] * (limit + 1)
    an[1] = 1
    for n in range(2, limit + 1):
        ell = spf[n]
        if R % ell == 0:  # additive bad primes
            continue
        if ell == n:
            if ell % 3 == 1:
                assert base[ell]
                if ell < 17:
                    an[ell] = direct_trace(ell, c)
                else:
                    t = base[ell] * pow(c, (ell-1)//6, ell) % ell
                    an[ell] = t if t <= ell//2 else t - ell
                assert an[ell]**2 <= 4*ell
                if ell < 1000:
                    assert base[ell] == direct_trace(ell, 1)
                    assert an[ell] == direct_trace(ell, c)
            # Cube bijection gives zero trace at good primes 2 mod 3.
        else:
            m = n // ell
            an[n] = an[ell]*an[m] - (ell*an[m//ell] if m % ell == 0 else 0)
    print("coefficients:", limit, "sum =", sum(an), "sum squares =", sum(x*x for x in an))
    return [0] + [(an[n]*PREC)//n for n in range(1, limit + 1)]


def positivity(coeff):
    # H(x) = sum_{n>=1} a_n x^(n-1)/n.
    # On [lo/den, hi/den] inside shell k, x <= 1 - 2^(-k).
    # After the first M coefficients the tail divided by x^M is >= -2*2^k.
    pieces = 0
    least = PREC
    depth = 0
    for k in range(1, K + 1):
        m = 20 << k
        stack = [(2**k - 2, 2**k - 1, 2**k, 0)]
        while stack:
            lo, hi, den, level = stack.pop()
            assert 0 <= lo < hi <= den and hi * 2**k <= den * (2**k - 1)
            bound = -(2 << k)*PREC
            for n in range(m, 0, -1):
                bound = coeff[n] + (bound * (lo if bound >= 0 else hi))//den
            if bound > 0:
                pieces += 1
                least = min(least, bound)
                depth = max(depth, level)
            else:
                if level >= 30:
                    raise RuntimeError((k, lo, hi, den, bound))
                stack.append((2*lo, lo+hi, 2*den, level+1))
                stack.append((lo+hi, 2*hi, 2*den, level+1))
    assert R < 6 * (2**K-1) and least > 0
    print("certified H on [0, 32767/32768], pieces =", pieces,
          "max subdivisions =", depth, "lower bound =", least, "/", PREC)


if __name__ == "__main__":
    arithmetic()
    positivity(coefficients(TERMS))
