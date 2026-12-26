"""Check that compressed role records determine all signed row coefficients."""

from collections import Counter, defaultdict
from itertools import product

def profile(word, blocks, gate, hole=None):
    seats = [i for i in range(len(word)) if i != hole]
    count = Counter(word[i] for i in seats)
    is_single = lambda x: x and count[x] == 1
    singletons = [i for i in seats if is_single(word[i])]
    multiple = [i for i in seats if word[i] and not is_single(word[i])]
    blank = [i for i in seats if not word[i]]
    order = (sorted(singletons, key=lambda i: (blocks[i],gate[word[i]],word[i]))
           + sorted(multiple, key=lambda i: (word[i],blocks[i]))
           + sorted(blank, key=lambda i: blocks[i]))
    inv = sum(u>v for i,u in enumerate(order) for v in order[i+1:])%2
    singles = Counter((blocks[i],gate[word[i]]) for i in singletons)
    blanks = Counter(blocks[i] for i in blank)
    repeated = []
    for x in sorted(set(word[i] for i in multiple)):
        freqs = Counter(blocks[i] for i in multiple if word[i] == x)
        parities = tuple((g, freq, sum(blocks[j] == g and word[j] < x
                         and gate[word[j]] == gate[x] for j in singletons)%2)
                         for g,freq in sorted(freqs.items()))
        repeated.append((gate[x],parities))
    key = (tuple(sorted(singles.items())),tuple(sorted(blanks.items())),tuple(repeated))
    return key, inv

def classify(word,blocks,gate):
    raw, inv = profile(word,blocks,gate)
    coeff = defaultdict(int)
    count = Counter(word)
    for i,x in enumerate(word):
        tag = "b" if not x else "s"+str(gate[x]) if count[x]==1 else "d" if count[x]==2 else "r"
        key, adj = profile(word,blocks,gate,i)
        coeff[tag,blocks[i],key] += (-1)**(1+i+adj+inv)
    assert max(abs(w) for w in coeff.values()) <= 1, (word,blocks,gate,coeff)
    return raw, frozenset((k,v) for k,v in coeff.items() if v)

def check(blocks, gate):
    rows = {}
    n = 0
    for word in product(range(len(gate)), repeat=len(blocks)):
        raw, data = classify(word, blocks, gate)
        assert rows.setdefault(raw,data)==data, (word,blocks,gate,raw,data,rows[raw])
        n += 1
    print(f"OK {blocks} {gate} {n} lists, {len(rows)} records",flush=True)

if __name__=="__main__":
    for blocks in ([0,0,1,1,2,2], [0,0,1,1,1,2,2]):
        for gate in ([0,0,0,0,0], [0,0,1,0,1]):
            check(blocks,gate)
