from run_small_rainbow8 import *
def rtests():
 for h in [0,7]:
  r=dist(h)
  for i,j in reps(it.combinations_with_replacement(range(64),2),[G[:r],G[r:]]):
   if h and i^j==h and min(dist(i),dist(j))<=1:continue
   yield ball(0)|ball(h),ball(i)|ball(j)
 yield ball(0)|ball(3),ball(0)|ball(3)
if __name__=="__main__":
 N=0
 for U,V in rtests():
  N+=1
  if not ok(U,V):print("bad",U,V,flush=True)
 print("total",N)
