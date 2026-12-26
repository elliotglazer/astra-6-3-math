
# Three twin pairs suffice for the nomination rule

This optional simplification concerns the seven-packet rule in
[the combined manuscript](../run_coding_K2.tex).
It preserves the ordinary nomination and parity tables.
The main manuscript can use either construction.

Give each full cluster three twin pairs $A,B,C$. Its gate is
common to all six labels. Keep the same test for a candidate
$j$ in a cluster and use its filled list $L$. All details below
depend on $L$, which includes the acting seat in the position of
the candidate. They do not require that seat's sign.

## The rule

Sort the seats of the chosen cluster first in label order, then
the other singleton seats in label order, then the free seats
in physical order. Let $I$ be the inversion parity of this order
relative to physical order. Give $A,B$ side zero and $C$ side
one. Give seats in each of the other two lists the parity of
their one-based rank in that list as side. Let $D_0,D_1$ be the
XORs of the signs on the two sides, in bit notation.

Mark the six cluster seats. For each missing label $\ell$ insert
it alone into the list of other singleton labels at rank $r_\ell$.
Split this augmented list into groups of four starting at rank
one, allowing a short last group. Mark the seats of the other
members of the group containing $\ell$. Use the union $T$ of
all the marker sets. Write $F_{<v}$ for the number of free seats
strictly preceding $v$ in physical order. Put

$$
 R=\sum_\ell\left\lfloor\frac{r_\ell-1}2\right\rfloor
       +\sum_{v\in T}\left\lfloor\frac{F_{<v}}2\right\rfloor
       \pmod 2.
$$

The candidate $j$ nominates its twin bit $\alpha_j$ plus the
following offset in $\mathbb F_2$.

| Pair | Offset |
|---|---|
| $A$ | $I+D_1$ |
| $B$ | $R$ |
| $C$ | $I+R+D_0$ |

The indicated sign sums always omit the acting seat. At a
genuine complete cluster the offsets are common within each
pair. Hence exactly one member of each pair wins at any
total parity $P$. The XOR of the three winning twin bits is

$$
       3P+2I+2R+D_0+D_1=0\pmod 2.
$$

Two triples with this parity cannot be complements, so any two
programs have a common winning label in each common full cluster.

## A false candidate

Suppose $j$ was actually missing and compare its possible
fillings. As in the original argument set aside the boundedly
many free seats on doubletons. Make a fixed sorted list of the
actual profile with the other five cluster seats first, then
the other singletons and then the free seats. On a filling at a
seat $v$, only $v$ moves, to the fixed rank of $j$ in the first
group. Thus $I$ equals a constant plus the old rank of $v$
modulo two. In particular $I$ alternates in either moving list.

For $A$ compare pairs starting at an even rank. Moving $j$
between the two positions keeps their side assignments fixed,
as the other candidate position has even rank in the shortened
list. The two nominations therefore cancel in signed counts.
For $C$ compare pairs starting at an odd rank. The same argument
keeps the side assignments fixed with both positions on side
one. It remains to verify that $R$ is constant in these pairs
and balanced in groups of four for $B$.

On the free list discard groups interrupted by a nonmoving
marker. The singleton list, missing labels and the other markers
are fixed. Every other marker has the same number of preceding
free seats across such a group. The moving marker at old rank
$r$ has $r-1$ free seats before it. Hence $R$ on a group of
four starting at rank one modulo four has pattern $0,0,1,1$
up to a common bit. It is constant on each corresponding odd-start
pair. There are $O(H+1)$ interrupted groups.

On the other singleton list compare groups of four starting
at rank one modulo four. Exclude groups straddling block
boundaries or within eight ranks of any other missing label,
and exclude incomplete endpoints. There are $O(H+n)$ excluded
groups, with $n$ the fixed number of tournament blocks. The
free list is fixed. Replacing $i$ by $j$ makes $i$ missing
and gives it its former rank on reinsertion. All the other
missing-label ranks and their marked groups stay unchanged.
The markers for $i$ together with the moving candidate constitute
the entire group, so $T$ is fixed. This time the first sum
in $R$ gives the same pattern $0,0,1,1$ up to translation.
The two $C$ pairs and the $B$ quartet have the required
balances. The direct even-start pairing for $A$ needs only
the same exclusions at its own endpoints.

The proof applies on subintervals with bounded additional
endpoint error. In the support change, choose the original
even-start pairs for $A$, odd-start pairs for $C$ and quartets
for $B$. The union with the reflected groups still has size at
most eight. The number of full clusters available for the lower
estimates has only increased. The independent phases of the
stronger endpoint work with these smaller clusters as well.

One can also retain the original fourteen-label clusters. Treat
the four extra pairs like $B$ and mark all fourteen cluster seats.
The argument for the XOR of the first three winning bits still
uses all the signs, and the extra pairs use the same quartet
calculation as $B$. This keeps the original movable-list sizes.

As a check, a finite test with formal sign coefficients and
randomly ordered seats verified all 32,439 admissible comparisons
in 4,500 samples. The proof above is independent of sampling.

## Numerical checks for the stronger finite endpoint

```python
from itertools import combinations,product
# Four-seat witnesses, all tags containing common 0; arbitrary star and box restrictions.
w=0; tags=tuple(range(1,16,2)); tri=tuple(combinations(range(4),3))
for cfg in product(range(3),repeat=4):
    outside=sum(1<<i for i,c in enumerate(cfg) if c==1)
    bad=sum(1<<i for i,c in enumerate(cfg) if c==2)
    for cap in (0,1):
        ok=[(not (t&bad) and (t&outside).bit_count()<=cap) for t in range(16)]
        for a,b,c,d in product(tags,repeat=4):
            full=a|b|c|d
            if ok[full] or full.bit_count()<3:continue
            ts=(a,b,c,d)
            for i,t in enumerate(ts):
                if not ok[t]:continue
                assert any(i in J and not ok[z:=ts[J[0]]|ts[J[1]]|ts[J[2]]] and z.bit_count()>=3 for J in tri)
                w+=1
print('Mixed witness profiles',w)
# Validate preferred quota arithmetic on every singleton/missing/removed/repeated assignment at q=1,2, plus larger count abstractions.
s=0
for q in range(1,3):
    for status in product(range(4),repeat=4*q):
        removed=status.count(0); h=status.count(1); t=status.count(2); c=status.count(3)
        unpaired=sum(status[i]==2 and status[i^1]!=2 for i in range(len(status)))
        for b in range(removed//2+1):
            a=removed-2*b
            f=10+b+a+h+c
            base=(t-unpaired)//2
            r=h//2; extra=[0,0]
            if h%2 and (a+c>0 or unpaired<removed+h+c):r+=1
            elif h%2:
                j=status.index(1)^1
                assert status[j]==2
                extra[j%2]=1
                if not j%2:r+=1
            assert f+(base+extra[0])//2>=q+10+r
            assert f+(base+extra[1])//2>=q+10+h-r
            s+=1
print('Nominal quotas',s)
s=0
for q in range(1,24):
    for b in range(2*q+1):
        for a in range(4*q-2*b+1):
            tmax=4*q-2*b-a
            for h in range(tmax+1):
                for c in range(tmax-h+1):
                    t=tmax-h-c; f=10+b+a+h+c
                    unpaired=min(4*q-t,t)
                    base=(t-unpaired)//2
                    for bit in (0,1):
                        r=h//2; extra=[0,0]
                        if h%2 and (a+c>0 or unpaired<4*q-t):r+=1
                        elif h%2:
                            extra[bit]=1
                            r+=int(not bit)
                        assert f+(base+extra[0])//2>=q+10+r
                        assert f+(base+extra[1])//2>=q+10+h-r
                        s+=1
print('Larger worst-case counts',s)
```

## Reproducing the three-pair test

Run this second block separately with Python 3.10 or later. It represents every sign sum by a bit mask of its participating positions, so equality of masks checks equality for every underlying sign assignment.

```python
from random import Random
from bisect import bisect_left
rng=Random(1976243)
A,B,C=0,1,2
def packet(tags,missing):
    ix={x:i for i,x in enumerate(tags) if x>=0}
    s=sorted(x for x in ix if x>=6)
    f=[i for i,x in enumerate(tags) if x<0]
    group=[ix[x] for x in range(6)]
    order=group+[ix[x] for x in s]+f
    inv=sum(v<w for i,v in enumerate(order) for w in order[:i])&1
    side0=sum((1<<ix[x]) for x in range(4))
    side0+=sum(1<<ix[x] for x in s[1::2])
    side0+=sum(1<<v for v in f[1::2])
    side1=((1<<len(tags))-1)^side0
    marks=set(group)
    R=0
    for x in missing:
        assert x>=6
        a=bisect_left(s,x)
        R^=a//2
        u=s[:a]+[x]+s[a:]
        for y in u[a//4*4:a//4*4+4]:
            if y!=x:marks.add(ix[y])
    for t in marks:R^=bisect_left(f,t)//2
    R&=1
    answer=[(side1,inv),(0,R),(side0,inv^R)]
    assert sum(a[0] for a in answer)==(1<<len(tags))-1
    assert sum(a[1] for a in answer)%2==0
    return answer,marks
def balanced(words):
    assert len({x for x,y in words})==1
    assert sum(y for x,y in words)*2==len(words)
counts=[[0]*3 for _ in range(2)]
for test in range(4500):
    s=rng.randint(4,24)
    f=rng.randint(4,27)
    n=rng.randrange(6)
    allouts=list(range(6,6+s+n))
    ms=set(rng.sample(allouts,n))
    ss=sorted(set(allouts)-ms)
    j=test%6
    p=j//2
    tags=[x for x in range(6) if x!=j]+ss+[-1]*f
    rng.shuffle(tags)
    assert len(tags)==5+s+f
    for typ,seats in enumerate(([i for i,x in enumerate(tags) if x<0],
                               [tags.index(x) for x in ss])):
        size=4 if p==B else 2
        start=1 if p==A else 0
        step=4 if typ and p!=A else size
        for a in range(start,len(seats)-step+1,step):
            group=seats[a:a+step]
            if typ and p!=A and any(a-5<=bisect_left(ss,x)<=a+step+5 for x in ms):continue
            words=[]; stationary=None
            for v in group:
                orig=tags[v]
                tags[v]=j
                z,marks=packet(tags,ms|({orig} if orig>=0 else set()))
                tags[v]=orig
                if not typ and p!=A:
                    if stationary is None:stationary=marks-{v}
                    assert stationary==marks-{v}
                words.append(z[p])
            if stationary and any(min(group)<t<max(group) for t in stationary):continue
            for idx in range(0,step,size):
                balanced(words[idx:idx+size]);counts[typ][p]+=1
print('Uninterrupted groups with formal coefficients [F,S] x [A,B,C]',counts)
```
