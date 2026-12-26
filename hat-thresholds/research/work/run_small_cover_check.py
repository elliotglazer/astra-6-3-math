"""Check every finite witness used in the seven-coordinate coloring lemma.
Usage: python work/run_small_cover_check.py
Only the Python standard library is required. A witness is a list of
(index, multiplicity) pairs. Indices 0..63 are even, 64..127 odd.
"""
from pathlib import Path
from itertools import combinations, combinations_with_replacement, permutations, product
from json import loads

# Each element of F has a unique representative with last bit zero.
# Its first six bits are encoded by the integer 0..63.
G=[1,2,4,8,16,32,63]
def ball(x):
    return {x}|{x^a for a in G}
def dist(x):
    return min(x.bit_count(),7-x.bit_count())
def actual(v):
    x=v%64
    return x if x.bit_count()%2==v//64 else x^127
def bits(s):
    return sum(1<<v for v in set(s))
def forbidden(even,odd):
    return bits(even) | (bits(odd)<<64)
def exceptions():
    normal=[{0,a,b,a^b} for a,b in combinations(G,2)]
    normal += [{0,a^b,a^c,b^c} for a,b,c in combinations(G,3)]
    return {tuple(sorted(v^t for v in s)) for s in normal for t in range(64)}
def symmetries(blocks):
    for pieces in product(*(permutations(b) for b in blocks)):
        images=[x for piece in pieces for x in piece]
        mapping=[0]
        for a in images[:6]:
            mapping += [x^a for x in mapping]
        assert mapping[G[-1]]==images[-1]
        yield mapping
def representatives(items,blocks):
    remaining=set(items)
    group=list(symmetries(blocks))
    while remaining:
        item=min(remaining)
        yield item
        for p in group:
            remaining.discard(tuple(sorted(p[x] for x in item)))

def regular_tests():
    # Coincident centers, then centers of distance three.
    for h in [0,7]:
        r=dist(h)
        blocks=[G[:r],G[r:]]
        for i,j in representatives(combinations_with_replacement(range(64),2),blocks):
            if h and (i^j)==h and min(dist(i),dist(j))<=1:
                continue
            yield forbidden(ball(0)|ball(h),ball(i)|ball(j))
    # Aligned pairs, distance two.
    yield forbidden(ball(0)|ball(3),ball(0)|ball(3))
def exceptional_tests():
    exc=exceptions()
    assert len(exc)==896
    # Translate the ordinary pair to the center zero in both layers.
    # Representatives of the exceptional set in the even layer under S_7.
    tests=[({0,1,2,3},2,[0,4,12]),({0,3,5,6},3,[0,8,24,56,120^127])]
    for canonical,k,offsets in tests:
        for r,d in enumerate(offsets):
            A={x^d for x in canonical}
            blocks=[G[:k],G[k:k+r],G[k+r:]]
            for (w,) in representatives(((x,) for x in range(64)),blocks):
                yield forbidden(A|ball(0),ball(w)|ball(0))
            for e in representatives(exc,blocks):
                yield forbidden(A|ball(0),set(e)|ball(0))

def verify(w):
    assert w and all(type(v)==int and type(c)==int and 0<=v<128 and c>0 for v,c in w)
    total=sum(c for _,c in w)
    for d in range(1,128):
        if d.bit_count() in (1,2):
            assert 2*sum(c for v,c in w if (actual(v)&d).bit_count()%2)==total
    return bits(v for v,_ in w)
def main():
    filename=Path(__file__).with_name("run_small_cover_witnesses.json")
    witnesses=[verify(w) for w in loads(filename.read_text())]
    regular=list(regular_tests())
    exceptional=list(exceptional_tests())
    assert len(regular)==119 and len(exceptional)==785
    for f in regular+exceptional:
        assert any(not f&w for w in witnesses)
    print(len(witnesses),"integer distributions checked")
    print(len(regular),"ordinary tests and",len(exceptional),"exceptional tests passed")
if __name__=="__main__":
    main()
