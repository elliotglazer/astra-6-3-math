import random,itertools,math
edges=list(itertools.combinations(range(4),2))
def solve(p,w,eps):
    mg=[]
    for v in range(1,4):
        L=[(p[i]+p[j]+w[i]+w[j],min(p[i],p[j])+w[i]+w[j]) for i,j in edges if i^j!=v]
        base=max(f-1 for f,t in L)
        c=sorted([t for f,t in L for _ in range(3)]+[f for f,t in L])
        cg=[base]+[max(base,z) for z in c]
        h=[]
        for i,x in enumerate(cg):
            while len(h)>=2 and (x-h[-1][1])*(h[-1][0]-h[-2][0]) <=(i-h[-1][0])*(h[-1][1]-h[-2][1]):
                h.pop()
            h.append((i,x))
        mg.append(h)
    inc=[]
    for h in mg:
        for (i,x),(j,y) in zip(h,h[1:]):
            inc.extend([(y-x)/(j-i)]*(j-i))
    val=(sum(h[0][1] for h in mg)+sum(sorted(inc)[:36]))/3-(sum(p)-1)/4-(.25+eps)*sum(w)
    return val,mg
for eps in [.1,.05,.01,0]:
    mn=9999
    for _ in range(40000):
        p=[random.choice([0,1,random.random()]) for i in range(4)]
        w=[random.choice([0,0,random.random(),random.random()/8]) for i in range(4)]
        a,mg=solve(p,w,eps)
        if a<mn:mn=a; arg=p,w,mg
    print(eps,mn,arg)
