from z3 import *
import itertools as it
for n in [5,6,7,8]:
 e=list(it.combinations(range(n),2))
 s=Solver();s.set(timeout=10000)
 x={(a,b,t):Int('x%d_%d_%d'%(a,b,t)) for a,b in e for t in range(2)}
 s.add(*[And(u>=0,u<=16) for u in x.values()]);s.add(Sum(list(x.values()))==32)
 s.add(*[Sum([v for (a,b,t),v in x.items() if (u>>a&1)==(u>>b&1)==t])>=6 for u in range(1<<n)])
 d=[Sum([v for (a,b,t),v in x.items() if i in [a,b]]) for i in range(n)]
 s.add(*[a>=b for a,b in zip(d,d[1:])]);s.add(d[-1]>0)
 s.add(Sum([v for (a,b,t),v in x.items() if t])>=16)
 r=s.check()
 print(n,r,[(e,s.model()[v].as_long()) for e,v in x.items() if s.model()[v].as_long()] if r==sat else '',flush=True)
