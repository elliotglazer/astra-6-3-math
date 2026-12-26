from run_small_essential import *
pats=set()
for m,n,k,examples in cores():
 if not examples or m!=6:continue
 e0=graphbase(n)[0]
 cores1={norm([e0[i] for i in g],[e0[i] for i in h],n) for g,h in examples}
 for g,h in cores1:
  e,cv,al=graphbase(n+4)
  c0=[e.index(i) for i in g]+[e.index(i)+len(e) for i in h]
  for extra in it.combinations_with_replacement(range(len(cv)),2):
   a0=c0+list(extra);a=[cv[i] for i in a0]
   essential=[]
   for i in range(8):
    b=0
    for j in range(8):
     if j!=i:b|=a[j]
    if b!=al: essential.append(i)
   if len(essential)>4: continue
   gg=[e[i] for i in a0 if i<len(e)];hh=[e[i-len(e)] for i in a0 if i>=len(e)]
   names=sorted({v for xy in gg+hh for v in xy})
   ng=[[names.index(v) for v in xy] for xy in gg]
   nh=[[names.index(v) for v in xy] for xy in hh]
   pats.add(norm(ng,nh,len(names)))
print(len(pats))
for g,h in sorted(pats):
 print(' '.join(''.join(map(str,e)) for e in g),' | ', ' '.join(''.join(map(str,e)) for e in h))
