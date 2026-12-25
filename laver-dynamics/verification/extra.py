"""Check the new corollaries from small tables and replay the optional long certificates."""
from pathlib import Path
from subprocess import PIPE, run
import sys
from itertools import product

src = Path(__file__).resolve().parents[1] / "research" / "fifteen"


def require(test):
    if not test:
        raise ValueError("finite comparison failed")


def table(m):
    n = 2**m
    rows = [list(range(n))] + [[0]*n for _ in range(1, n)]
    for a in reversed(range(1, n)):
        for j in range(1, n):
            rows[a][j] = rows[rows[a][j-1]][(a+1) % n]
    return rows


def finite():
    periods = [{0: 1}]
    for m in range(1, 11):
        rows = table(m)
        n = len(rows)
        periods.append([len(set(r)) for r in rows])
        # Twins §2. Larger dyadic p only arise at s=0, where B=1.
        for s in range(m+1):
            B = 1 << s
            for p in (1, 2, 4, 8, 16):
                if s % p:
                    continue
                for V in range(n):
                    if V % B:
                        require(rows[V][B % n] % (1 << min(m, s+p)) == 0)
                        continue
                    C = V+B-1
                    period = periods[m][C]
                    if period <= 1 << p:
                        require(periods[m][V] == B*period)
                        for w in range(period):
                            end = rows[C][(w+1) % n]
                            for j in range(1, B+1):
                                require(rows[V][(B*w+j) % n] == (end-B+j) % n)
        covered = set()
        last = 0
        for a in range(1, n-1):
            atom = a+1 not in covered
            require(atom == (periods[m][a] > (last & -last)))
            if atom:
                last = a
                if a > 1:
                    require((a-1 & -(a-1)) <= periods[m-1][1])
            require(rows[last][a-last+1] == a+1 and a-last < (last & -last))
            covered.update(rows[a])
        for a in range(1, n, 2):
            image = set(range(n))
            r = m
            for _ in range(4):
                image = {rows[a][x] for x in image}
                r = periods[r][a % (1 << r)].bit_length()-1
                require(len(image) == 1 << r)
        if m in (4, 5):
            # Small counterpart p=2, T=4, g=1.
            images = [set(range(n))]
            for _ in range(4):
                images.append({rows[1][x] for x in images[-1]})
            require(list(map(len, images)) == ([16,4,2,1,1] if m == 4 else [32,8,4,2,1]))
            require(images[3] == ({0} if m == 4 else {0,16}))
    print("Insertion, atoms, preceding-level certificate and power image sizes through level 10 OK")


def growth():
    # Count by inclusion/exclusion on the three digit boxes from Theorem 4.
    p = 256
    m = p**4
    A = {a+p*b+p**4*c+p**5*d for a,b,c,d in product((0,1,4,5), repeat=4) if c or d}
    G = {p**i for i in range(4,p)}

    def in_P(x):
        for pos in (8,4,2,1):
            digit, x = divmod(x,p**pos)
            if digit >= p:
                return False
        return x == 0

    require((len(A), len(G), len(A & G), sum(map(in_P, A)), sum(map(in_P, G)),
             sum(map(in_P, A & G))) == (240,252,2,12,2,1))
    require(m-p**2+len(A | G)-sum(map(in_P, A | G)) == 4294902237)
    print("Three digit formulas give 4,294,902,237 growth levels")


def replay():
    jobs = [("twin", "--audit"), ("twin",), ("atom",), ("fifteen",)]
    for name, *options in jobs:
        data = run([sys.executable, "-I", src/f"Laver_{name}_checks.py", *options],
                   check=True, stdout=PIPE).stdout
        if name == "fifteen":
            require(data == (src/"verification.txt").read_bytes())
        print(data.decode(), end="", flush=True)


if __name__ == "__main__":
    finite()
    growth()
    if "--long" in sys.argv:
        replay()
