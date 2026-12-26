"""Optional discovery script. The independent certificate checker requires no solver."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from run_small_cover_check import *
from z3 import *
from math import lcm
from json import dumps
from run_small_rainbow5 import Z,R,ok
tests=list(regular_tests())+list(exceptional_tests())
cert=[]
K=[]
for f in tests:
 if any(not f&w for w in K): continue
 assert Z.check(*[R[x]==0 for x in range(128) if f>>x&1])==sat
 model=Z.model()
 q=[model[x] for x in R]
 L=lcm(*(p.denominator_as_long() for p in q))
 out=[[i,p.numerator_as_long()*(L//p.denominator_as_long())] for i,p in enumerate(q) if p.numerator_as_long()]
 k=verify(out)
 assert not k&f
 K.append(k)
 cert.append(out)
live=set(range(len(cert)))
for i in range(len(cert)):
 if all(any(not f&K[j] for j in live if j!=i) for f in tests):
  live.remove(i)
print(len(cert),len(live))
Path(__file__).with_name("run_small_cover_witnesses.json").write_text("[\n"+",\n".join(dumps(cert[i],separators=(",",":")) for i in sorted(live))+"\n]\n")

