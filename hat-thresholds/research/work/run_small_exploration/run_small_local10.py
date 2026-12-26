import itertools as it,random as rr,functools as ft
rr.seed(812)
ALL=(1<<256)-1
U=[u for u in range(1,256)]
E=[(i,i|(1<<d)) for i in range(8) for d in range(3) if not i&(1<<d)]
N=[sum(u>>a&u>>b&1 for a,b in E) for u in range(256)]
P=[i.bit_count()%2 for i in range(8)]
par=sum(b<<i for i,b in enumerate(P))
def table(labels):
 n=1+max(max(a,b) for a,b,c in labels)
 words={sum(((s>>a&1)==(s>>b&1)==c)<<i for i,(a,b,c) in enumerate(labels)) for s in range(1<<n)}
 return sorted(w for w in words if not any(v!=w and (v&w)==v for v in words))
def small():
 t=[(i,j,a) for a in range(2) for i,j in it.combinations(range(3),2)]
 t.extend(rr.sample(t,2))
 rr.shuffle(t);return t
def large():
 t=[(i,j,int((j-i)%6 in [1,3,5])) for i,j in it.combinations(range(6),2)]
 t+=[rr.choice(t)];rr.shuffle(t)
 assert min(w.bit_count() for w in table(t))==3
 return t
CNT=[[ (u&v).bit_count() for v in range(256)] for u in range(256)]
GT=[[sum((1<<v) for v in range(256) if CNT[u][v]>=l) for l in range(10)] for u in range(256)]
def search(a,b,c):
 A=table(a);B=table(b);C=table(c)
 def thresholds(k,r):
  h=[N[u]-CNT[u][r]-min(CNT[u][aa] for aa in A) for u in range(256)]
  return sorted([(u,h[u]) for u in U if h[u]>0],key=lambda v:v[1],reverse=True)
 T=[thresholds(0,par^v) for v in (0,255)]
 @ft.cache
 def valid(b,c,k):
  out=ALL
  for u,t in T[k]:
   h=t-CNT[u][b]-CNT[u][c]
   if h>0:
    out&=GT[u][h]
    if not out:break
  return out
 def reverse(z):return int(format(z,'0256b')[::-1],2)
 @ft.cache
 def reversed_valid(b,c,k):return reverse(valid(b,c,k))
 success=0
 for bb,cc in it.product(B,C):
  for k in [0,1]:
   if not valid(bb&255,cc&255,k)&reversed_valid(bb>>8,cc>>8,1-k):return success,len(B)*len(C)*2
   success+=1
 return success,success
if __name__=='__main__':
 best=0
 for trial in range(10000):
  a=small();b=large();c=large()
  passed,total=search(a,b,c)
  if passed/total>best:
   best=passed/total
   print(trial,best,passed,total,a,b,c,flush=True)
   if passed==total:break
