from z3 import *
def ball(c,n=6): return {x for x in range(1<<n) if (x^c).bit_count() in (0,1,n)}
def feasible(C,n=6):
 s=Solver()
 R={x:Real('x%d'%x) for x in range(1<<n) if x not in C}
 s.add(*[x>=0 for x in R.values()]);s.add(Sum(list(R.values()))==1)
 for d in range(1,1<<n):
  if d.bit_count() in [1,2]:
   s.add(Sum([v for x,v in R.items() if (x&d).bit_count()%2])*2==1)
 ans=s.check()
 if ans==sat: return [(x,s.model()[v]) for x,v in R.items() if str(s.model()[v])!='0']
for d in range(7):
 print(d,feasible(ball(0)|ball((1<<d)-1)),flush=True)
