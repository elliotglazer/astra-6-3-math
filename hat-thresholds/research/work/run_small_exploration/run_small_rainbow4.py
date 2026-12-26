exec(open("work/run_small_rainbow.py").read().split("for d in range(7):")[0])
import itertools as it
G=[1,2,4,8,16,32,63]
S={frozenset([0]+G)}|{frozenset([0,a,b,a^b]) for a,b in it.combinations(G,2)}|{frozenset([0,a^b,a^c,b^c]) for a,b,c in it.combinations(G,3)}
S1={frozenset([x^t for x in s]) for s in S for t in range(64)}
print(len(S1),flush=True)
Z=Solver(); R=[Real('x%d'%x) for x in range(64)]
Z.add(*[x>=0 for x in R]);Z.add(Sum(R)==1)
for D in range(1,64):
 if D.bit_count() in [1,2,5,6]:
  Z.add(Sum([v for x,v in enumerate(R) if (x&D).bit_count()%2])*2==1)
def ok(C):return Z.check(*[R[x]==0 for x in C])==sat
for A in [{0,1,2,3},{0,3,5,6},ball(0)]:
 bad=[]
 for B in S1:
  if not ok(A|B):bad.append(B)
 print(A,len(bad),[i for i in range(64) if ball(i) in bad],flush=True)
 print([p for p in bad if len(p)<8][:5],flush=True)
