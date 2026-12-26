exec(open("work/run_small_rainbow.py").read().split("for d in range(7):")[0])
import itertools as it
for d in [1,3,4,6]:
 A=ball(0);B=ball((1<<d)-1)
 forbidden=A|B
 Z=Solver(); R=[Real('x%d'%x) for x in range(64)]
 Z.add(*[x>=0 for x in R]);Z.add(Sum(R)==1)
 for D in range(1,64):
  if D.bit_count() in [1,2]:
   Z.add(Sum([v for x,v in enumerate(R) if (x&D).bit_count()%2])*2==1)
 def ok(C):return Z.check(*[R[x]==0 for x in C])==sat
 for k in [0,1,2,3]:
  failures=[M for M in it.combinations(forbidden,k) if not ok(forbidden-set(M))]
  print(d,len(forbidden),k,len(failures),failures[:14],flush=True)
  if not failures:break
