from run_small_rainbow5 import *
import itertools as it
def forms():
 s0=[{0,a,b,a^b} for a,b in it.combinations(G,2)]+[{0,a^b,a^c,b^c} for a,b,c in it.combinations(G,3)]
 E={tuple(sorted(x^d for x in s)) for d in range(64) for s in s0}
 return E
def exreps():
 return [{x^d for x in [0,1,2,3]} for d in [0,4,12]]+[{x^d for x in [0,3,5,6]} for d in [0,8,24,56,120^127]]
def sym(groups):
 for seq in it.product(*(it.permutations(g) for g in groups)):
  imgs=[a for g in seq for a in g]
  p=[0]
  for a in imgs[:6]:p+=[x^a for x in p]
  yield p
def reps(items,groups):
 Y=set(items); P=list(sym(groups))
 while Y:
  u=min(Y);yield u
  for p in P:Y.discard(tuple(sorted(p[x] for x in u)))
def groups(sq,n):
 k=2 if sq else 3
 return [G[:k],G[k:k+n],G[k+n:]]
def etests():
 for i,A in enumerate(exreps()):
  gs=groups(i<3,i if i<3 else i-3)
  for (d,) in reps(((x,) for x in range(64)),gs):
   yield A,ball(d)
  for E in reps(forms(),gs):
   yield A,set(E)
if __name__=='__main__':
 N=0
 for A,E in etests():
  N+=1
  if not ok(A|ball(0),E|ball(0)):
   print('bad',A,E,flush=True)
  if N%100==0:print(N,flush=True)
 print('Total',N,flush=True)
