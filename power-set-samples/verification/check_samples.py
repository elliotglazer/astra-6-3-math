"""Finite calculations in papers I, III, IV, VI, VII and XI. Python 3 only."""
from itertools import product, combinations
from random import Random
from fractions import Fraction as Q
rng = Random(1729)

def selectors():
    count = 0
    for n in range(2,11):
        for a in range(1,n):
            for vals in product(range(2), repeat=n-1):
                bits = vals[:a] + (0,) + vals[a:]
                if not any(bits[:a]):
                    continue
                b = bits.index(1)
                C = [1-bits[y]+int(y>=a) for y in range(n)]
                score = [min(int(y>=x)+C[y] for y in range(n))-C[x]+3*int(x==a)
                         for x in range(n)]
                assert {i for i,t in enumerate(score) if t==max(score)}=={a,b}
                count += 1
    print("Two-point scores checked",count)

def products():
    count = 0
    for blocks in product(range(3),repeat=3):
        if len(set(blocks))==1:
            continue
        a,b,c = blocks
        n = range(6)
        region = lambda i,j:(i//2,j//2)
        for _ in range(100):
            h = [10**(i//2+1) for i in n]
            base = {(i,j):rng.randrange(4) if region(i,j) in [(a,b),(b,c)]
                    else 1 for i in n for j in n}
            def cost(i,j):
                if a==c:
                    return base[i,j]-10*int(i==j and i//2!=a)
                return base[i,j]+h[i]-h[j]
            for i,j in product(n,repeat=2):
                via = min(cost(i,k)+cost(k,j) for k in n)
                target = 0 if a==c else 10**(a+1)-10**(c+1)
                expected = region(i,j)==(a,c) and any(
                    k//2==b and base[i,k]+base[k,j]==0 for k in n)
                assert (via==target)==expected
                count+=1
    print("Entries of block products checked",count)

def rank(rows):
    A = [list(map(Q,r)) for r in rows]
    if not A: return 0
    row = 0
    for j in range(len(A[0])):
        k = next((i for i in range(row,len(A)) if A[i][j]),None)
        if k is None: continue
        A[row],A[k]=A[k],A[row]
        for i in range(row+1,len(A)):
            if A[i][j]:
                t=A[i][j]/A[row][j]
                A[i]=[x-t*y for x,y in zip(A[i],A[row])]
        row += 1
    return row

def prefixes():
    for a in range(1,16):
        # The new lower block has one coordinate. Expand it uniformly.
        cols=list(range(2*a+1))
        anchors=cols[:a]+cols[a+1:]
        rows={tuple(x<b for x in cols) for b in anchors}
        rows.update(tuple(x<=b for x in cols) for b in anchors)
        rows.update(tuple(x==b for x in cols) for b in anchors)
        assert len(rows)==4*a+1
        for b in anchors:
            r=[[1,*t] for t in rows if t[b]]
            assert rank(r)==len(r)
    print("Prefix and singleton families checked for a through 15")

def chains():
    for n in range(1,22):
        labels=range(n)
        for _ in range(16):
            M=[[(-rng.randrange(1,23) if i<=j else 0) for j in range(n-1)]+[1]
                for i in labels]
            assert rank(M)==n
    print("Triangular projection minors checked",21*16)

def sidon():
    count=0
    for k in [2,3,4]:
        for S in combinations(product([0,1],repeat=k),4):
            sums = set(tuple(i+j for i,j in zip(x,y)) for x,y in combinations(S,2))
            if len(sums)==6: continue
            rows=[]
            for x in S:
                for tail in range(2):
                    v=x+(tail,)
                    rows.append([1,*v,*[s*t for s,t in combinations(v,2)]])
            assert rank(rows)==7
            count+=1
    print("Lifted binary parallelograms of rank seven checked",count)

def diagonal():
    count=0
    for n in range(2,8):
        for f in product([0,1], repeat=n):
            if min(f)==max(f): continue
            for x,y in product(range(n),repeat=2):
                def val(t):
                    return min(-int(x==z)-int(y==z)+t*f[z]*(f[x]+f[y])
                               for z in range(n))
                assert 2*(val(1)-val(Q(3,4)))==int(x==y)*f[x]
                count+=1
    print("Block diagonal discounts checked",count)

if __name__=="__main__":
    selectors()
    products()
    prefixes()
    chains()
    sidon()
    diagonal()
