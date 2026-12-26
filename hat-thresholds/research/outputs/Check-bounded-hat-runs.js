// Finite checks for Bounded-hat-runs.tex. Run with node Check-bounded-hat-runs.js.
// Exercises parity computations and the score accounting, without assuming
// a computable strategy witnessing a strict gain in the infinite game.
'use strict';
const assert = require('node:assert/strict');
const arr = (n, f) => Array.from({length:n}, (_, i) => f(i));
const sum = a => a.reduce((x,y) => x+y,0);
const xor = a => a.reduce((x,y) => x^y,0);
const bit = (x,j) => (x>>j)&1;
let seed = 20261226;
function random(n) {
    seed = (Math.imul(1664525,seed)+1013904223)>>>0;
    return Math.floor(seed/4294967296*n);
}
function trials(words,K) {
    return arr(K, j => xor(words.map((word,i) => (bit(word,0)^bit(word,j)) ? i+1 : 0)));
}
function readExcept(words,syn,i) {
    // Algebraically remove i for speed. Also checked with direct omission below.
    return syn.map((x,j) => x^((bit(words[i],0)^bit(words[i],j)) ? i+1 : 0));
}
function target(rest,i,K) {
    let result = 0;
    for (let k=1;k<K;k++) {
        if (rest[k]===i+1) result |= 1<<k;
        else if (rest[k]!==0) return null;
    }
    return result;
}
function score(x,z,beta,K,a,b) {
    const all=(1<<K)-1;
    return Number(x===(z^beta^(a?all:0))) + Number(z===(x^beta^(b?all:0)));
}
let parityCases = 0;
for (let K=2;K<=4;K++) {
    const q=1<<K;
    for (let t=0;t<q**3;t++) {
        const w=arr(3,i=>(t>>(i*K))&(q-1));
        const syn=trials(w,K), good=syn.every(x=>!x);
        let passes=0;
        for(let i=0;i<3;i++) {
            const rest=readExcept(w,syn,i);
            assert.deepEqual(rest,trials(w.map((x,r)=>r===i?0:x),K));
            const beta=target(rest,i,K);
            if (beta===null) continue;
            passes++;
            for (let x=0;x<q;x++) {
                const z=x^w[i];
                assert.equal(score(x,z,beta,K,0,1),Number(good));
                for(let b=0;b<=1;b++) {
                    assert.equal(score(x,z,beta,K,b,b),2*Number(good&&b===bit(w[i],0)));
                }
            }
        }
        assert(good ? passes===3 : passes<=1);
        parityCases++;
    }
}
function plan(F,c) {
    const M=F.length, used=arr(M,()=>arr(M,()=>0)), net=arr(M,()=>0);
    for (let s=0;s<M;s++) for (let t=0;t<M;t++) {
        const units=Math.max(0,Math.min(c-F[s]+net[s],F[t]-c-net[t]));
        used[s][t]=units;
        net[s]-=units;
        net[t]+=units;
        assert(units<=c);
    }
    assert(net.every((x,t)=>x>=F[t]-c));
    assert.equal(sum(net),0);
    return {net,used};
}
let transferCases=0;
function allTables(prefix,remaining) {
    if (prefix.length<4) {
        for(let x=0;x<=remaining;x++) allTables([...prefix,x],remaining-x);
        return;
    }
    const {net,used}=plan(prefix,2);
    for(let u=0;u<4;u++) for(let d=0;d<2;d++) {
        let receipt=0;
        for(let s=0;s<4;s++) for(let t=0;t<4;t++) if(used[s][t]) {
            const dir=s^t, y=u^(d?dir:0);
            if(y!==s && y!==t) continue;
            const guess=Number(y===s);
            receipt+=used[s][t]*(2*Number(guess===d)-1);
        }
        assert.equal(receipt,net[u]);
    }
    transferCases++;
}
allTables([],8);

// Combined tests use small abstract boxes. Assign one partner XOR word per
// entry per pair. Different entries can always use disjoint positions.
// Synthetic ordinary deficits are arbitrary inputs within the mean budget.
const M=4,p=2,c=3,roles=[];
for(let v=0;v<M;v++) for(let s=0;s<M;s++) for(let t=0;t<M;t++)
    if(t!==s) for(let j=1;j<=c;j++) roles.push({v,s,t,j,b:s^t});
const n=roles.length;
const totals={trials:0,winning:0,losing:0,spurious:0,missed:0,double:0};
function makeBox(K,win) {
    const numFalse=random(3);
    const entries=arr(numFalse+Number(win),k=>{
        const h=k<numFalse?random(n):-1;
        const w=arr(n,()=>random(2)*((1<<K)-1));
        for(let j=1;j<K;j++) {
            for(let r=0;r<4;r++) {
                // Three indices with zero XOR leave the syndrome unchanged.
                const a=1+random(63),b=64+random(64);
                for(const i of [a,b,a^b]) w[i-1]^=1<<j;
            }
        }
        if(h>=0) w[h]^=2;
        const syn=trials(w,K);
        assert.equal(syn.every(x=>!x),k===numFalse);
        const mask=xor(w.map((x,i)=>bit(x,0)*roles[i].b));
        return {w,syn,mask};
    });
    const trueIndex=entries.findIndex(e=>e.syn.every(x=>!x));
    const estimate=arr(n,i=>entries.findIndex(e=>target(readExcept(e.w,e.syn,i),i,K)!==null));
    assert(estimate.filter(v=>v!==trueIndex).length<=numFalse);
    totals[win?'winning':'losing']++;
    return {entries,trueIndex,estimate};
}
function makeSide(K) {
    const winners=1+random(3);
    const boxes=arr(p,i=>makeBox(K,!!bit(winners,i)));
    const first=boxes.find(b=>b.trueIndex!==-1);
    const index=first.entries[first.trueIndex].mask;
    const reserve=arr(M,()=>0);
    for(const box of boxes) box.estimate.forEach((v,i)=>{
        if(v!==box.trueIndex) reserve[roles[i].v]+=2;
    });
    const D=arr(M,()=>0), main=random(M);
    for(let i=0;i<M*c-sum(reserve);i++) D[random(3)?main:random(M)]++;
    const F=D.map((x,i)=>x+reserve[i]);
    return {boxes,index,D,F,plan:plan(F,c)};
}
function play(K,A,B) {
    let total=0, deficit=A.D[B.index];
    for(const box of A.boxes) for(let i=0;i<n;i++) {
        let points=deficit>0 ? 0 : 1;
        if (!points) deficit--;
        const {v,s,t,j,b}=roles[i];
        const idx=box.estimate[i];
        if(v===B.index && B.plan.used[s][t]>=j && idx!==-1) {
            const e=box.entries[idx];
            const y=e.mask^(bit(e.w[i],0)*b);
            const beta=target(readExcept(e.w,e.syn,i),i,K);
            assert(beta!==null);
            if(y===s || y===t) {
                const pred=Number(y===s),x=random(1<<K);
                points=score(x,x^e.w[i],beta,K,pred,pred);
                if(points===2) totals.double++;
                if(idx!==box.trueIndex) totals.spurious++;
            }
            if(idx!==box.trueIndex && box.trueIndex!==-1 &&
               box.entries[box.trueIndex].mask===t) totals.missed++;
        }
        total+=points;
    }
    assert(total>=p*n-A.F[B.index]+B.F[A.index]-p*c);
    return total;
}
for(let t=0;t<2000;t++) {
    const K=2+random(3), A=makeSide(K), B=makeSide(K);
    assert(play(K,A,B)+play(K,B,A)>=2*p*n-2*p*c);
    totals.trials++;
}
assert(totals.spurious && totals.missed && totals.double);
console.log({parityCases,transferCases,...totals});
