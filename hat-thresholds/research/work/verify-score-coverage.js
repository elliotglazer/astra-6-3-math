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
        result.push({m,table,one,two,high,ids,bits});
    }
    visit([],[],n);
    cache.set(n,result);
    return result;
}


const forms=[[0,1,2,3],[0,1,3,2],[1,0,2,3],[1,0,3,2],[2,3,0,1],[2,3,1,0],[3,2,0,1],[3,2,1,0]];
for(let n=0;n<=8;n++){
  let ids=new Set(patterns(n).map(p=>p.ids.join('.'))), normalized=new Set(patterns(n).map(p=>p.ids.join('.')+'#'+p.bits.join('.')));
  let total=0,max=n+4;
  for(let a=0;a<max;a++)for(let b=a+1;b<max;b++)for(let c=0;c<max;c++)for(let d=c+1;d<max;d++){
    let source=[a,b,c,d];
    for(let t=0;t<16;t++){
      total++;
      const matches=forms.some(q=>{
        let lengths=0, rep={}, flip={}, ans=[], bit=[];
        for(let k of q) {
          let id=source[k], sign=(t>>k)&1;
          if(id<n){ans.push(id);bit.push(sign);}
          else{
           if(rep[id]===undefined){rep[id]=n+lengths++;flip[id]=sign;}
           ans.push(rep[id]);bit.push(sign^flip[id]);
          }
        }
        return normalized.has(ans.join('.')+'#'+bit.join('.'));
      });
      assert(matches,'missing at '+[n,source,t]);
    }
  }
  console.log({n,total,forms:patterns(n).length});
}
