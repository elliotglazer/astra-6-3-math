import itertools as it,collections as c
def norm(g,h,n):
 return min(tuple(tuple(sorted(tuple(sorted((u[a],u[b]))) for a,b in m)) for m in t) for t in ((g,h),(h,g)) for u in it.permutations(range(n)))
def graphbase(n):
 edges=list(it.combinations(range(n),2))
 cov=[sum(1<<x for x in range(1<<n) if (x>>a&1)==(x>>b&1)==t) for t in range(2) for a,b in edges]
 return edges,cov,(1<<(1<<n))-1
def cores():
 for m in range(6,9):
  for n in range(3,m):
   edges,cov,allv=graphbase(n)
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
    yield m,n,k,examples
if __name__=='__main__':
 for m,n,k,examples in cores():
  if not examples: continue
  if m==8:continue
  cores1=set()
  e0=graphbase(n)[0]
  for g,h in examples:
   cores1.add(norm([e0[i] for i in g],[e0[i] for i in h],n))
  for g,h in cores1:
   e,cv,al=graphbase(n+2*(8-m))
   c0=[e.index(i) for i in g]+[e.index(i)+len(e) for i in h]
   data=c.Counter()
   ex={}
   for extra in it.combinations_with_replacement(range(len(cv)),8-m):
    a=c0+list(extra);a=[cv[i] for i in a]
    essential=[]
    for i in range(8):
     b=0
     for j in range(8):
      if j!=i:b|=a[j]
     if b!=al: essential.append(i)
    data[len(essential)]+=1
    ex.setdefault(len(essential),[(e[i%len(e)],i//len(e)) for i in extra])
   print(g,h,'essential',data,'minimum',ex[min(data)],flush=True)
