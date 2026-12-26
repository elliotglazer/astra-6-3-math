import itertools as it
for m in range(6,9):
 for n in range(3,m):
  edges=list(it.combinations(range(n),2))
  full=(1<<n)-1
  cov=[sum(1<<x for x in range(1<<n) if (x>>a&1)==(x>>b&1)==t) for t in range(2) for a,b in edges]
  allv=(1<<(1<<n))-1
  def graphs(k):
   for g in it.combinations(range(len(edges)),k):
    if len({v for i in g for v in edges[i]})<n:continue
    y=0
    for i in g:y|=cov[i]
    yield g,y
  for k in range(2,m//2+1):
   gg=list(graphs(k));hh=list(graphs(m-k))
   def rev(y):return int(format(y,'0'+str(1<<n)+'b')[::-1],2)
   hh=[(g,rev(v)) for g,v in hh]
   examples=[]
   for g,y in gg:
    for h,z in hh:
     if y|z!=allv:continue
     a=[cov[i] for i in g]+[cov[i+len(edges)] for i in h]
     for i in range(m):
      b=0
      for j in range(m):
       if j!=i:b|=a[j]
      if b==allv:break
     else:examples.append((g,h))
   if examples:
    print(m,n,k,len(examples),[([edges[i] for i in g],[edges[i] for i in h]) for g,h in examples[:2]],flush=True)
