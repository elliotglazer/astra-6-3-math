import itertools as it
E=list(it.combinations(range(5),2))
T=[(b-a)%5 in [1,4] for a,b in E]
H=[{i for i,(a,b) in enumerate(E) if (u>>a&1)==(u>>b&1)==T[i]} for u in range(32)]
B=[]
for v in range(5):
 B.append({i for i,(a,b) in enumerate(E) if v in (a,b) or T[E.index(tuple(sorted((a,v))))]==T[E.index(tuple(sorted((b,v))))]})
print(E,T,H,B)
for i,j in it.combinations(range(5),2):
 print('pair',i,j,'possible',[(E[p],p) for p in B[i]&B[j] if min(sum(len(h&b) for b in [B[i],B[j]])-(p in h) for h in H)>=2])
for i,j,k in it.combinations(range(5),3):
 for p,q,r in it.product(B[i]&B[j],B[j]&B[k],B[k]&B[i]):
  if len({p,q,r})<3:continue
  arcs=[(i,j,p),(j,k,q),(k,i,r)]
  M=[sum(len(h&B[a]) for a in [i,j,k])-len(h&{p,q,r}) for h in H]
  if min(M)<2:continue
  for a in range(3):
   for extra in range(10):
    if min(v+(extra in h) for v,h in zip(M,H))<3:continue
    if all(min(len(h&B[l])+len(h&B[m])-(t in h)+(extra in h and (a in [L,(L+1)%3])) for h in H)>=2 for L,(l,m,t) in enumerate(arcs)):
     print(i,j,k,p,q,r,a,extra); quit()
