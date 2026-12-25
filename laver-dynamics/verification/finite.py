"""Exact arithmetic and small examples. Run with Python 3 without dependencies."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import factorial

def check(condition):
    if not condition:
        raise ValueError("failed finite check")

def estimates():
    eps, u = Q(1, 2**15), Q(29, 100)
    check(Q(1,8)+Q(7,8)*Q(48,256) == Q(37,128))
    check(Q(37,128)+eps/u < u)
    bound = eps**7 + u**13/(1-eps/u**2)
    check(bound < Q(103,10**9) < Q(1,2**23))
    check(bound + Q(1,2**255) + Q(2,2**5461) < Q(105,10**9))
    # At d=256 the two induction terms are small. Test after taking
    # twelfth powers to avoid floating point. Also test the second ratio.
    d = 256
    check(2**(d*d+24) < 2**(12*(d-1)*(d//2-1)))
    check((8*Q(3,4)**(d-3))**12 * 2**(3*d) < 1)
    check(Q(3,4)**12*8 < 1)
    z = [Q(1)]
    for _ in range(4):
        z.append(Q(2,256)+(Q(1,8)+Q(1,256))*z[-1])
    check(z[4] < Q(1,100) and Q(19,256)+z[3]/8 < Q(8,100))
    short = 1 - eps - Q(65536 + 65535*31111 + 8416*4185, 2**32)
    check(short >= Q(51704,100000))
    check(short - Q(105,10**9) > Q(517,1000))
    low = (92*Q(34692,65536)+7*Q(135,256)+Q(7,8)*Q(135,256))/100
    low -= Q(6,65536) + Q(105,10**9)
    high = Q(555106,2**20)
    check(Q(52844,100000) < low < high < Q(52940,100000))
    # Exact bounds for the five successive low blocks. Variables are probabilities.
    N = 65536
    a, b = eps, Q(1)
    for _ in range(4):
        c = Q(19,256) + b/8 + a
        b = (511 + 7905*b)/N + a
        a += Q(1,N)
    fine = (34692 - 132*c - 4320*b)/N - a
    check(fine >= Q(52851015,10**8))
    check(fine - Q(514,2**256) >= Q(52851014,10**8))
    check(Q(52851014,10**8) - Q(105,10**9) > Q(52851,100000))
    cap = Q(N*34692 + 34714 + 21, N**2)
    check(fine < cap < Q(529366,10**6))
    print("Five steps and two-block upper bound", fine, cap)
    print("alpha256 upper", bound)
    print("period four lower", low, "upper", high)

def table(m):
    n = 2**m
    p = [list(range(n))]+[[0]*n for _ in range(1,n)]
    for a in reversed(range(1,n)):
        for j in range(1,n):
            p[a][j] = p[p[a][j-1]][(a+1)%n]
    for a,b,c in product(range(n),repeat=3):
        check(p[a][p[b][c]] == p[p[a][b]][p[a][c]])
    return p

def shelf(m,p):
    n = len(p)
    heights = []
    for row in p:
        s = set(range(n))
        h = 0
        while (image := {row[x] for x in s}) != s:
            check(image < s)
            s = image
            h += 1
        check(all(row[x] == x for x in s))
        heights.append(h)
    thresholds = [1,2,3,5]
    for a,h in enumerate(heights):
        for r,b in enumerate(thresholds):
            check((h>r) == (len(set(p[a-1])) >= 2**b))
    check(max(heights) == sum(b <= m for b in thresholds))
    if m in thresholds:
        check([a for a,h in enumerate(heights) if h == max(heights)] == [1])
    return max(heights)

def braid(m,p,d,width):
    n = len(p)
    def step(x,i):
        a,b=x[i:i+2]
        return x[:i]+(p[a][b],a)+x[i+2:]
    def twist(x):
        for _ in range(width):
            for i in range(width-1):
                x=step(x,i)
        return x
    def project(x):
        a=0
        for b in x:
            a=(p[a][(b+1)%n]-1)%n
        k=min(range(width),key=lambda i: (x[i]&-x[i]) or n)
        return tuple(a if i==k else 0 for i in range(width))
    @cache
    def longest(x):
        if 0 in x:
            return -1
        return 1+max(longest(step(x,i)) for i in range(width-1))
    tau = survival = 0
    for x in product(range(n),repeat=width):
        y=x
        for t in range(d+1):
            if sum(a!=0 for a in y)<=1:
                break
            y=twist(y)
        check(y==project(x) and twist(y)==y)
        tau=max(tau,t)
        survival=max(survival,longest(x))
    check((d+2)//2 <= tau <= d)
    check((width//2)*(d-1)<=survival<factorial(width)**(2*d))
    if width==2:
        check(survival<2*d)
    return tau,survival

if __name__=="__main__":
    estimates()
    print("m  period  d  (tau,T) by width starting at 2")
    for m in range(1,7):
        p=table(m)
        d=shelf(m,p)
        stats=[braid(m,p,d,w) for w in range(2,min(4,12//m)+1)]
        check(len({t for t,_ in stats})==1)
        print(m,len(set(p[1])),d,*stats)
