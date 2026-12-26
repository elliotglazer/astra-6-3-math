// No packages are needed. Run with Node.js.
'use strict';
function comb(n,k) {
    if (n<k || k<0) return 0n;
    let x=1n;
    for (let j=1;j<=k;j++) x=x*BigInt(n-j+1)/BigInt(j);
    return x;
}
const assert=(x,s)=>{if(!x) throw Error(s);};
const bounds=[0,0,0,39453,39148], ks=[15,5,3,2,2];
let maxima=[0,0], argmax=[0,0];
const powers=Array.from({length:81},(_,a)=>63n**BigInt(a)*64n**BigInt(80-a));
for(let t=0;t<=288;t++) {
    let A=[1n],D=1n;
    for(let i=0; i<5; i++) {
        const k=ks[i], B=Array(81).fill(0n);
        for(let j=0;j<=k;j++) {
            const coeff=comb(t,j)*comb(288-t,k-j);
            if (coeff===0n) continue;
            for(let a=0; a<A.length;a++) if(A[a]) {
                const p=Math.min(80,a+k*(k-1)/2-j*(k-j));
                B[p]+=coeff*A[a];
            }
        }
        A=B; D*=comb(288,k);
        assert(A.reduce((a,b)=>a+b,0n)===D,'probability total');
        if(bounds[i]) {
            const num=A.reduce((s,c,a)=>s+c*powers[a],0n);
            const den=D*64n**80n;
            assert(100000n*num<BigInt(bounds[i])*den,'moment');
            const ratio=Number((10n**13n)*num/den)/1e13;
            if(ratio>maxima[i-3]) {maxima[i-3]=ratio;argmax[i-3]=t;}
        }
    }
}
console.log({maxima,argmax});
assert(63n**1177n * 100000n**20n > 64n**1177n * 39582n**20n,'moment threshold');
assert(99695n**65536n * 2n**288n < 100000n**65536n, 'internal colors');
assert(99392n**65536n * 2n**576n < 100000n**65536n, 'external colors');
assert(39453n * 100000n < 39582n * 99695n, 'union bound internal');
assert(39453n * 39148n * 100000n**2n < 39582n**2n * 99392n**2n,'union bound external');
for(let s=0;s<=128;s++){
    let min=5*s;
    if(s<40) {
        for(let a=0;a<=s;a++) {
            const b=s-a;
            for(let e=0;e<=a*b;e++) {
                if(e*(e-a)<=2*a*b*(b-1) && e*(e-b)<=2*a*b*(a-1))
                    min=Math.min(min,5*s-e);
            }
        }
    } else min=Math.ceil(2*s*(1-s/256));
    assert(min-Math.min(3,s)>=Math.min(2*s,s+25,105),'large cut '+s);
    if(s>=3) {
        const bound=Math.max(5*s-Math.floor(s*s/4),Math.ceil(2*s*(1-s/256)));
        assert(bound>=Math.min(s+10,108),'small cut '+s);
    }
}
console.log('All moment and finite cut checks passed.');
