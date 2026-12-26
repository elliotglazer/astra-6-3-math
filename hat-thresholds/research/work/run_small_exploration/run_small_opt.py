from run_small_local10 import *
import math
def masks(arr):
 return [sum(1<<i for i,v in enumerate(arr) if v in m0) for m0 in []] if False else table(arr)
def big2():
 return [(i,j,int((j-i)%5 in [1,4])) for i,j in it.combinations(range(5),2)]+[(i,j,t) for i,j in it.combinations(range(3),2) for t in [0,1]]
def big3():
 return [(i,j,int((j-i)%6 in [1,3,5])) for i,j in it.combinations(range(6),2)]+[(0,2,0)]
def big4():
 return [(i,j,int((j-i)%6 in [1,5,3])) for i,j in it.combinations(range(6),2)]+[(0,1,1)]
def small2():
 return [(0,1,0),(0,2,0),(1,2,0),(0,1,1),(0,2,1),(1,2,1),(0,1,0),(0,1,1)]
def swap(row,i,j):
 return [w ^ (((w>>i^w>>j)&1)*((1<<i)+(1<<j))) for w in row]
def opt(a,ps,b,c,lim):
 A=table(a)
 T=[[ (u,h) for u in U if (h:=N[u]-CNT[u][r]-min(CNT[u][aa] for aa in A))>0][::-1] for r in ps]
 @ft.cache
 def valid(b,c,k):
  out=ALL
  for u,t in T[k]:
   h=t-CNT[u][b]-CNT[u][c]
   if h>0:
    out&=GT[u][min(9,h)]
    if not out:break
  return out if k==0 else int(format(out,'0256b')[::-1],2)
 def cost(B,C,cap):
  score=0
  for bb in B:
   b0=bb&255;b1=bb>>8
   for cc in C:
    if not (valid(b0,cc&255,0)&valid(b1,cc>>8,1)):
     score+=1
     if score>cap:return score
  return score
 rr.shuffle(b);rr.shuffle(c)
 W=[table(b),table(c)]
 Tn=len(W[0])*len(W[1])
 score=best=cost(*W,Tn)
 for it_ in range(lim):
  h=rr.randrange(2)
  i,j=rr.sample(range(16),2)
  old=W[h];W[h]=swap(W[h],i,j)
  temp=((1.-it_%lim/lim)**2*Tn*.006+.1)
  cap=score-math.log(rr.random())*temp
  new=cost(*W,cap)
  if new<=cap:
   R=[b,c][h]
   R[i],R[j]=R[j],R[i]
   score=new
   if score<best:
    best=score
    if not best:
     print('Success',it_,a,ps,b,c,flush=True)
     return 0
  else:W[h]=old
 return best
if __name__=='__main__':
 for count in range(300):
  a=small2();rr.shuffle(a)
  b=rr.choice([big2,big3,big4])(); c=rr.choice([big2,big3,big4])()
  s=rr.randrange(4)
  ps=([par,255-par] if s==0 else [0,255] if s==1 else [85,85] if s==2 else [15,240])
  best=opt(a,ps,b,c,3000)
  print(count,best,flush=True)
  if not best:break

