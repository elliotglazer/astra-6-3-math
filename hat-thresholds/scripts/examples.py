"""Finite consistency checks for the two-guess manuscript.

Run with Python 3.10+ using python -I scripts/examples.py. These checks concern
finite identities and indexing, not the asymptotics or forcing proof.
"""
from collections import Counter
from itertools import product, combinations
from pathlib import Path
from functools import lru_cache
from random import Random
import re


def octet_table():
    text = (Path(__file__).resolve().parents[1] / "manuscript" / "hat-thresholds.tex").read_text(encoding="utf-8-sig")
    raw = re.search(r"\\begin\{verbatim\}\s*((?:[0123]{51}\s*){5})\\end\{verbatim\}",text)
    assert raw is not None
    tab=[0]+[int(bit) for bit in raw.group(1) if not bit.isspace()]
    assert len(tab)==256
    target=[[2,2,2,2],[1,2,2,2],[1,2,1,1],[1,1,1,1],[0,1,0,0]]+[[0]*4]*4
    for x in range(256):
        counts=Counter(tab[x]^tab[x|1<<i] for i in range(8) if not (x>>i)&1)
        assert all(counts[a]>=target[x.bit_count()][a] for a in range(4))
    assert all(sum(target[r])/4 >=2-r/2+r/64+1/8 for r in range(1,9))
    return 256


def children(x, v, replacement=()):
    return x[:v]+(replacement,)+x[v+1:]


def matching(x):
    used=set()
    matched=set()
    for v,edge in enumerate(x):
        if len(edge)==2 and used.isdisjoint(edge):
            matched.add(v)
            used.update(edge)
    return matched,used


def stats(x):
    matched,used=matching(x)
    count=Counter(y for edge in x for y in edge)
    privacy=[sum(count[y]==1 for y in edge) for edge in x]
    rec=tuple(edge if v in matched or not privacy[v] else () for v,edge in enumerate(x))
    assert matching(rec)==(matched,used)
    slots=Counter(y for edge in rec for y in edge)
    app={v for v in matched if all(slots[y]==1 for y in rec[v])}
    T={v for v in matched if sum(slots[y]==1 for y in rec[v])==1}
    assert set(count)-set(slots)=={y for v,edge in enumerate(x) if v not in matched for y in edge if count[y]==1}
    b0=sum(not privacy[v] for v in matched)
    b1=sum(privacy[v]==1 for v in matched)
    U=len(matched)-len(app)
    assert len(T)<=U<=b0+b1
    c=sum(y not in used and count[y]>1 for y in count)
    assert sum(k>1 for k in count.values())==2*b0+b1+c
    assert all(privacy[v]<=1 for v in range(len(x)) if v not in matched)
    return (matched, used, rec, privacy, b0, U, T, len(matched)-2*len(count))


def predicted(rec,v):
    temp=children(rec,v)
    fresh,_=matching(temp)
    freq=Counter(y for edge in temp for y in edge)
    return tuple(() if i not in fresh and any(freq[y]==1 for y in edge)
                    else edge for i,edge in enumerate(temp))


def check_graph(x, getstats=stats):
    match, used, rec, priv, b0, U, T, level=getstats(x)
    predictions={v:predicted(rec,v) for v in T}
    assert len(set(predictions.values()))==len(T)
    for v,view in predictions.items():
        assert sum(a!=b for a,b in zip(rec,view))<=2
        assert abs(len(getstats(view)[6])-len(T))<=10
    for v in range(len(x)):
        m2,w2,r2,p2,z2,u2,_,lev=getstats(children(x,v))
        assert len(used^w2)<=2 and abs(b0-z2)<=8
        if v not in match:
            assert m2==match
            if priv[v]:
                assert lev==level+2 and r2==rec and U==u2
            else:
                assert lev==level and abs(U-u2)<=6
        elif priv[v]==1:
            if lev==level+2:
                assert U==u2
            else:
                assert lev==level+1 and abs(U-u2)<=10 and v in T
                assert predictions[v]==r2
        elif priv[v]==2:
            assert lev==level+3
        else:
            assert abs(lev-level)<=1


def check_packets():
    wins=[]
    for total,side,d0,d1,w0,w1 in product((0,1), repeat=6):
        masks=((side^d0),(total^side^d1),d0,d1,w0,w1,w0^w1)
        row=tuple(total^m for m in masks)
        assert row[0]^row[1]^row[2]^row[3]==total
        assert row[4]^row[5]^row[6]==total
        wins.append(row)
    assert all(any(x==y for x,y in zip(a,b)) for a,b in product(wins,repeat=2))
    return len(wins)**2


def check_cofactor(x):
    def nomination(v):
        loc={}
        for w,y in enumerate(x):
            if y and w!=v:
                loc.setdefault(y,[]).append(w)
        order=[loc[y][0] for y in sorted(loc) if len(loc[y])==1]
        order.extend(w for y in sorted(loc) if len(loc[y])>=2 for w in loc[y][:2])
        ranked=set(order)
        order.extend(w for w in range(len(x)) if w!=v and w not in ranked)
        assert sorted(order)==[w for w in range(len(x)) if w!=v]
        parity=(1+v+sum(a>b for a,b in combinations(order,2)))%2
        return 1-2*parity
    freq=Counter(x)
    u=[nomination(v) for v in range(len(x))]
    for F in (True,False):
        assert abs(sum(u[v] for v,y in enumerate(x) if (not y or freq[y]>1)==F))<=1
    for y in set(x)-{0}:
        if freq[y]>1:
            slots=[v for v,z in enumerate(x) if y==z]
            assert u[slots[0]]==-u[slots[1]]


def check_stronger_endpoint():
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


def main():
    if not __debug__:
        raise SystemExit("Run without optimization so assertions remain enabled")
    print("Octet masks checked",octet_table())
    print("Pairs of packet tables checked",check_packets())
    cache=lru_cache(maxsize=32768)(stats)
    edges=[()]+[(i,) for i in range(4)]+list(combinations(range(4),2))
    count=0
    for x in product(edges,repeat=5):
        check_graph(x,cache)
        count+=1
    print("Exhaustive ordered graphs on 4 labels and 5 actors",count)
    rng=Random(673824219)
    for _ in range(10000):
        labels=range(rng.randrange(2,30))
        x=tuple(tuple(sorted(rng.sample(labels,rng.choice([0,1,2,2,2,2]))))
                 for i in range(rng.randrange(4,25)))
        check_graph(x)
    print("Larger random ordered graphs",10000)
    count=0
    for x in product(range(4),repeat=7):
        check_cofactor(x)
        count+=1
    print("Ordered lists checked for marker-pair balance",count)
    check_stronger_endpoint()

if __name__=="__main__":
    main()
