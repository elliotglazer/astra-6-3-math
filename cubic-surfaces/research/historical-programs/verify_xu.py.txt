"""Arithmetic certificate for the reciprocal-twist calculation in xu-descent.pdf.
Python 3.10+ with the standard library. Run python -I -B verify_xu.py.
The checks use no input files, network calls or external libraries.
"""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

p, q = 1783, 31
D, d = p*q*q, p*p*q
assert D == 1713463 and d == 98551759 and D*d == (p*q)**3
assert all(all(r%i for i in range(2, isqrt(r)+1)) for r in (p,q,29,53,59))
assert (D%9, d%9) == (7,4)
assert pow(3,(p-1)//3,p) == 1 and p%9 == 1
assert sum(1 for x in range(7) for y in range(7) if (y*y+y-x**3)%7 == 0)+1 == 9

# E_u is y(y+u)=x^3. These are points on E_d, in the displayed order.
pts=[(F(-8055811526,164025),F(-80852854959368,66430125)),
(F(6304975945585,24088464),F(11043762205148164567,118226181312)),
(F(32842087471682102649,131312989619344),F(128142989898862527364546832621,1504740234890111332672))]
assert all(y*(y+d)==x**3 for x,y in pts)


def mod(f,r):
    return int(f.numerator*pow(f.denominator,-1,r))%r

assert (q**4)*(q**4+D) == (14*q*q)**3
rows = []
for l in (29,53,59):
    assert l%3 == 2 and 3*d%l
    a = pow(-pow(4,-1,l)*d*d,pow(3,-1,l-1),l)
    assert (4*a**3+d*d)%l == 0
    diffs = [(mod(x,l)-a)%l for x,y in pts]
    assert all(diffs) and all(y.denominator%l for x,y in pts)
    row = [int(pow(t,(l-1)//2,l)==l-1) for t in diffs]
    rows.append(row)
    print("prime, root, x-root, square-class bits:",l,a,diffs,row)
assert rows == [[1,1,0],[0,1,1],[1,0,0]]
assert {tuple(sum(t[j]*row[j] for j in range(3))%2 for row in rows)
        for t in [(i//4,(i//2)%2,i%2) for i in range(8)]} == {
        (i//4,(i//2)%2,i%2) for i in range(8)}

# The real cyclic cubic L, with w^3=w^2+594w+5283.
def poly(x):
    return x**3-x**2-594*x-5283

assert all(poly(j)%2 for j in (0,1))
a,b,c=-1,-594,-5283
disc=a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
assert disc==(3*p)**2
zero=(F(0),)*3
one=(F(1),F(0),F(0))
w=(F(0),F(1),F(0))

def add(*terms):
    return tuple(sum(t) for t in zip(*terms))

def scale(a,t):
    return tuple(a*i for i in t)

def mul(a,b):
    r=[F(0)]*5
    for i in range(3):
        for j in range(3):
            r[i+j]+=a[i]*b[j]
    for j in (4,3):
        for k,m in enumerate((5283,594,1)):
            r[j-3+k]+=m*r[j]
    return tuple(r[:3])

def elt(a,b,c,den=1):
    return F(a,den),F(b,den),F(c,den)

def ev(a,t):
    return add(scale(a[0],one),scale(a[1],t),scale(a[2],mul(t,t)))

s=elt(393,13,-1,3)
ss=elt(-390,-16,1,3)
assert ev(s,w)==s and ev(s,s)==ss and ev(s,ss)==w and s!=w
assert mul(mul(s,s),s)==add(mul(s,s),scale(594,s),scale(5283,one))

R=elt(6130,905,33)
Q=elt(-2033,-301,-11)
U=elt(5026554,153407,-11615,3)
Z=mul(mul(U,U),Q)

def invariants(a):
    b,c=ev(a,s),ev(a,ss)
    T=add(a,b,c)
    B=add(mul(a,b),mul(a,c),mul(b,c))
    N=mul(mul(a,b),c)
    assert all(t[1:]==zero[1:] and t[0].denominator==1 for t in (T,B,N))
    return tuple(int(t[0]) for t in (T,B,N))

assert invariants(R)==(58532,32605,3)
assert invariants(Q)==(-19479,-42750,q)
assert invariants(U)==(474278,-34609813,p)
assert invariants(Z)[2]==d
print("L: discriminant",disc,"norms", [invariants(t)[2] for t in (R,Q,U,Z)])

# Evaluate at a simple root of the cubic over each local field.
# First evaluate both other roots, losing at most one factor of 3.
def eval_mod(t,u,modulus):
    return sum(mod(a,modulus)*pow(u,i,modulus) for i,a in enumerate(t))%modulus

def residue_at_root(t,u,precision,modulus):
    # Denominator divides 3. At 3, retain enough precision for exact division.
    if precision%3:
        return eval_mod(t,u,modulus)
    assert precision%(3*modulus)==0
    scaled=scale(3,t)
    assert all(b.denominator==1 for b in scaled)
    val=eval_mod(scaled,u,3*modulus)
    assert val%3==0
    return val//3

for ell,root,precision,mid,last in ((3,46,81,27,9),(q,5,q,q,q)):
    assert poly(root)%precision==0 and (3*root**2-2*root-594)%ell
    roots=[residue_at_root(t,root,precision,mid) for t in (s,ss)]
    assert all(poly(t)%mid==0 for t in roots)
    rr=[residue_at_root(R,u,mid,last) for u in roots]
    zz=[residue_at_root(U,u,mid,last)**2*residue_at_root(Q,u,mid,last)%last for u in roots]
    print("prime, other roots, conjugates of R and Z:",ell,roots,rr,zz)
    if ell==3:
        assert (roots,rr,zz)==([3,6],[7,4],[1,1])
    else:
        assert (roots,rr,zz)==([10,17],[4,21],[17,14])
        assert zz[1]*pow(zz[0],-1,q)%q==q-1
        unit=rr[1]*pow(rr[0],-1,q)%q
        assert unit==13 and pow(unit,10,q)==5
        print("q-adic unit for h_R:",unit,"tenth power mod 31:",pow(unit,10,q))
print("All reciprocal points, square classes, cyclic cubic field identities and local residue tests pass.")

# Page 9. Check the symbol at all three primes in the cubic field.
# The roots are supplied, but are separately verified. The cubic is separable.
for r,roots,expected in (
        (288877,(40907,108373,139598),36417),
        (4332721,(1682550,2759318,4223575),1)):
    assert all(r%k for k in range(2,isqrt(r)+1))
    assert r%(9*p)==31
    assert pow(p,(r-1)//3,r)==pow(3,(r-1)//3,r)==1
    assert len(set(roots))==3 and all(poly(i)%r==0 for i in roots)
    values=[]
    for i in roots:
        j,k=eval_mod(s,i,r),eval_mod(ss,i,r)
        assert {i,j,k}==set(roots)
        b=eval_mod(R,k,r)*pow(eval_mod(R,j,r),-1,r)%r
        values.append(pow(b,(r-1)//3,r))
    assert values==[expected]*3
    print("prime-family example",r,"cubic residue values",values)
assert pow(q,594,p)==pow(p,10,q)==1
assert pow(3,10,q)==25
assert 162*(p-1)==288684
