// Run with node Check-two-guess-scores.js. No packages are required.
// Every mean is a dyadic rational. All integer numerators here fit in 32 bits.
'use strict';

const assert = (ok, msg) => { if (!ok) throw Error(msg); };
const sum = a => a.reduce((s,x) => s+x, 0);
const mean = a => sum(a)/a.length;
const meet = (a,b) => a.map((x,i) => Math.min(x,b[i]));
function includeMax(a,b) {
    for (let i=0; i<a.length; ++i) a[i]=Math.max(a[i],b[i]);
}

// Indices 0,...,n-1 are already named. Each new index is introduced
// at first use, with its literal normalized to 0 by a bit flip.
// Sort the two indices of each cylinder and then sort their index pairs.
// This loses no pattern. All old indices precede the new ones. Put the
// pair with lexicographically earlier old indices first, breaking a
// prefix tie by putting the pair with more old indices first. Order
// new indices by first appearance, using a shared new index first
// when the two pairs have the same old indices.
const cache = new Map();
function patterns(n) {
    if (cache.has(n)) return cache.get(n);
    const result = [], N=1<<n;
    function visit(ids, bits, m) {
        const i=ids.length;
        if (i<4) {
            for (let j=0; j<=m; ++j) {
                if (i%2 && j<=ids[i-1]) continue;
                if (i===2 && j<ids[0]) continue;
                if (i===3 && ids[2]===ids[0] && j<ids[1]) continue;
                for (let b=0; b<=(j<m ? 1 : 0); ++b)
                    visit([...ids,j], [...bits,b], Math.max(m,j+1));
            }
            return;
        }
        const [a,b,c,d]=ids, [u,v,w,z]=bits;
        const table=new Uint8Array(1<<m);
        const one=new Uint8Array(N), two=new Uint8Array(N), high=new Uint8Array(N);
        const unit=16>>(m-n);
        for (let x=0; x<table.length; ++x) {
            const f = (((x>>a)&1)===u && ((x>>b)&1)===v);
            const g = (((x>>c)&1)===w && ((x>>d)&1)===z);
            const value=Number(f)+Number(g), y=x%N;
            table[x]=value;
            if (value>=1) one[y]+=unit;
            if (value===2) two[y]+=unit;
            high[y]=Math.max(high[y],value);
        }
        assert(mean(table)===0.5,'score mean');
        result.push({m,table,one,two,high});
    }
    visit([],[],n);
    cache.set(n,result);
    return result;
}

// one and two store sixteen times the conditional probability of
// reaching each level, given the old bits. high is the maximum
// over the new bits. Repeat a table across additional coordinates.
const expand = (a,m) => Uint8Array.from({length:1<<m},(_,i)=>a[i%a.length]);
function overlap(p,h) {
    let s=0;
    for (let i=0; i<p.length; ++i) {
        if (p[i]>=1) s+=h.one[i];
        if (p[i]===2) s+=h.two[i];
    }
    return s/(16*p.length);
}

let pairs=0, thresholds=0, exceptions=0, triples=0;
const worst=new Map(), checked=new Map();
for (const f of patterns(0)) for (const g of patterns(f.m)) {
    const F=expand(f.table,g.m), G=g.table, L=meet(F,G), r=mean(L);
    if (r===0.5) continue;  // f and g are identical
    ++pairs;
    assert(r<=3/8,'distinct pair loss');
    if (2+4*r<5/2) continue;
    const groups=new Map();
    for (const h of patterns(g.m)) {
        if (overlap(F,h)<r || overlap(G,h)<r) continue;
        const t=overlap(L,h);
        if (!groups.has(t)) groups.set(t,[]);
        groups.get(t).push(h);
    }
    // In descending order Q includes all groups at or above t.
    const Q=new Uint8Array(L.length);
    for (const t of [...groups.keys()].sort((a,b)=>b-a)) {
        ++thresholds;
        for (const h of groups.get(t)) includeMax(Q,h.high);
        const q=mean(Q);
        if (q+4*t<5/2) continue;
        ++exceptions;
        const cutoff=(5/2-q)/4;
        for (const h of groups.get(t)) {
            ++triples;
            const P=meet(expand(L,h.m),h.table);
            assert(mean(P)===t,'triple minimum');
            const key=cutoff+'|'+P.join('');
            if (!checked.has(key)) {
                const R=new Uint8Array(P.length);
                for (const k of patterns(h.m))
                    if (overlap(P,k)>=cutoff) includeMax(R,k.high);
                checked.set(key,mean(R));
            }
            const bound=checked.get(key)+4*t;
            assert(bound<5/2,'second envelope');
            const row=[r,t,q,cutoff].join('  ');
            worst.set(row,Math.max(worst.get(row)||0,bound));
        }
    }
}
console.log({pairs,thresholds,exceptions,triples});
console.log('r  t  q  cutoff  largest second bound');
for (const [row,bound] of worst) console.log(row,' ',bound);
console.log('All checks passed.');

