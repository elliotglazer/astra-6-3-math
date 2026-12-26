from run_small_rainbow5 import *
from collections import Counter
for A in [{0,1,2,3},{0,3,5,6}]:
 bad=Counter()
 for c in range(64):
  for d in [c]+[c^x for x in G]+[c^3,c^5,c^7]:
   if not ok(A|ball(c),ball(d)|ball(c)):
    bad[dist(c,d),len(A&ball(c)),len(A&ball(d))]+=1
 print(A,bad,flush=True)
