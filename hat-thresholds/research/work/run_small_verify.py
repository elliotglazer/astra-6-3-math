"""Independent exhaustive check of the finite protocols in run_small.md."""
from itertools import product, combinations
from math import comb
from fractions import Fraction
from collections import Counter

# A three-digit string ijt represents guessing t at positions i,j.
A="121 021 011 010 010 011 120 020"
B="350 011 130 251 141 341 051 011 231 240 020 121 031 040 150 451"
C="020 231 051 240 031 040 141 251 011 350 150 121 130 451 011 341"

def check_beta():
    vals=[]
    for t in range(8):
        L=1<<t
        K=max(k for k in range(2,L+2) if comb(k,2)<=L)
        p=Fraction(K*K//4,comb(K,2))
        vals.append(int(L*(1-p)/2))
    assert vals==[0,0,0,1,3,6,14,29]
    def complete(n):
        pairs=list(combinations(range(n),2))
        t={(i,j):(i<n//2<=j if n%2==0 else (i-j)%9 in {1,2,7,8}) for i,j in pairs}
        return min(sum(x[i]==x[j]==t[i,j] for i,j in pairs) for x in product(range(2),repeat=n))
    assert [complete(n) for n in (4,6,8,9,16)]==[1,3,6,8,28]
    print("Single-table sharp bounds",vals)

verts=range(8)
edges=[(x,y) for x,y in combinations(verts,2) if (x^y).bit_count()==1]
def subset(m):
    return [x for x in verts if (m>>x)&1]
subs=[subset(m) for m in range(256)]
internal=[sum(i in u and j in u for i,j in edges) for u in subs]

def rowsets(s):
    rows=[tuple(map(int,w)) for w in s.split()]
    assert all(i!=j and t in (0,1) for i,j,t in rows)
    n=max(max(i,j) for i,j,t in rows)+1
    return [[int(z[i]==z[j]==t) for i,j,t in rows] for z in product(range(2),repeat=n)]

def check_seven():
    arrays=[]
    for k,b in product(range(2),repeat=2):
        inside=[x for x in verts if (x>>k)&1==b]
        outside=[x for x in verts if x not in inside]
        labels=dict(zip(inside+outside,"010 011 020 021 120 121 121 120".split()))
        arrays.append(rowsets(" ".join(labels[x] for x in verts)))
    for k,u in enumerate(subs):
        low=sum(min(sum(row[x] for x in u) for row in a) for a in arrays)
        assert low>=internal[k]-len(u)
    print("Seven seats verified for all 256 cuts and all 8^4 colorings.")

def check_ten():
    arrA,arrB,arrC=map(rowsets,(A,B,C))
    assert tuple(map(len,[arrA,arrB,arrC]))==(8,64,64)
    need=[internal[k]-min(sum(a[x] for x in u) for a in arrA) for k,u in enumerate(subs)]
    # For U and a lower bound h, good[U,h] is the bitset of choices
    # of a fourth survivor rule with at least h hits in layer 0 on U.
    good=[[sum(1<<m for m in range(256) if (m&k).bit_count()>=h) for h in range(10)] for k in range(256)]
    reverse=[[sum(1<<m for m in range(256) if (~m&k).bit_count()>=h) for h in range(10)] for k in range(256)]
    freq=Counter()
    def sums(row):
        return [[sum(row[x+8*l] for x in u) for u in subs] for l in (0,1)]
    fifth=sums([x.bit_count()%2 for x in range(16)])
    for b,c in product(map(sums,arrB),map(sums,arrC)):
        avail=(1<<256)-1
        for l,acceptable in enumerate((good,reverse)):
            for k,h in enumerate(need):
                lower=h-b[l][k]-c[l][k]-fifth[l][k]
                if lower>0:
                    assert lower<=8
                    avail&=acceptable[k][lower]
        assert avail
        freq[avail.bit_count()]+=1
    print("Ten seats verified for all",sum(freq.values()),"pairs of B,C colorings.")
    print("Range of viable fourth-survivor rules",min(freq),max(freq))
    print("Pairs with a unique choice",freq[1])
if __name__=="__main__":
    check_beta()
    check_seven()
    check_ten()
