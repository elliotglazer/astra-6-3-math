from z3 import *
from itertools import combinations,product
G=[1,2,4,8,16,32,63]
def ball(c):return {c}|{x^c for x in G}
def dist(c,d=0):return min((c^d).bit_count(),7-(c^d).bit_count())
Z=Solver(); R=[Real('x%d'%x) for x in range(128)]
Z.add(*[x>=0 for x in R]);Z.add(Sum(R)==1)
word=lambda x: (x&63)^(127 if ((x>>6)^((x&63).bit_count()%2)) else 0)
for D in range(1,128):
 if D.bit_count() in [1,2]:
  Z.add(Sum([v for x,v in enumerate(R) if (word(x)&D).bit_count()%2])*2==1)
def ok(C,E):return Z.check(*[R[x]==0 for x in C],*[R[x+64]==0 for x in E])==sat
if __name__=="__main__":
 from collections import Counter
 for e in [0,1,3,7]:
  A=ball(0)|ball(e)
  stats=Counter()
  proper=set()
  for i,j in combinations(range(64),2):
   U=tuple(sorted([(dist(x,0),dist(x,e)) for x in (i,j)]))
   T=(U,dist(i,j),dist(e^i^j))
   if T in proper:continue
   proper.add(T)
   if not ok(A,ball(i)|ball(j)):
    stats[dist(i,j)]+=1
    if True:print('BOTH',i,j,T,flush=True)
  print(e,stats,len(proper),flush=True)

