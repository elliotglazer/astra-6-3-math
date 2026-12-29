> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Two prescribed first classes on many cubic twists

Fix a primitive cube root $\zeta_3$. Let $K=\mathbf Q(\zeta_3)$, $\chi$ its sign, $\lambda=\zeta_3^2-\zeta_3$, $E_t:Y^2=X^3+t^2$ and $T_t=(0,t)$. Fix a nonzero additive character $\delta:G_{\mathbf Q}\to\mathbf F_3$ cutting out a cyclic cubic field $J/\mathbf Q$ and a nonzero Kummer class $y=[u]\in\mathbf Q^\times/\mathbf Q^{\times3}$. Use the cocycle of a chosen $\sqrt[3]u$ with $\mu_3$ identified with $\mathbf F_3$ via $\zeta_3$. Their restrictions to $K$ are independent since the two signs differ. We seek ordered divisions satisfying
$$
       gQ=\chi(g)(Q+y(g)T_t),\qquad gR=R+\delta(g)T_t.              \tag{1}
$$
Then $\lambda Q$ is rational and $\lambda R$ is rational on the quadratic twist by $-3$.

**Claim.** The exact condition is $\delta\cup y=0$, equivalently $u\in N_{J/\mathbf Q}J^\times$ by the cyclic algebra norm criterion. In addition one may specify finitely many nonempty local open neighborhoods of pairs (1), allowing a different local twist at each place. Approximation uses one common local transport $(X,Y)\mapsto(c^2X,c^3Y)$, carrying $t$ to $c^3t$, for both divisions. For all sufficiently large $X$ there are
$$
                         \gg X^{1/3}/\log X
$$
**distinct positive cube-free integers** $X/2<m\le X$ for which (1) holds on $E_m$, with these approximations, rank at least two over $\mathbf Q$, and **at most four prime factors outside a fixed finite set**, counted with multiplicity. The fixed set depends only on the data. Every prime outside this set dividing $m$ exceeds $X^\epsilon$ for some fixed $\epsilon>0$, splits $J$ and makes $u$ a local cube.

One can also prescribe any fixed number $h$ of additional, distinct fresh prime factors of exponent one, each with a specified Frobenius conjugacy class in any fixed finite Galois extension containing $KJ(\sqrt[3]u)$. The class must act trivially on $J$ and fix a root of $x^3-u$. The same lower bound holds, with at most four further prime factors left uncontrolled. The implicit constant may depend on all prescriptions. By taking $X$ successively large we can keep the supports outside the fixed set pairwise disjoint.

## What comes from C18

`continuation/C18/paired-plane.tex` §1 (earlier snapshot) gives necessity, sufficiency, independent local approximation, and a homogeneous ternary degree-nine twist $t=\kappa H(\mathbf x)$ with $H$ integral, $\kappa\in\mathbf Q^\times$. Its nine distinct linear factors are one orbit on the labels $(i,j)$ under $(i,j)\mapsto(y(g)+\chi(g)i,j+\delta(g))$. Thus its linear-factor field is $M=J(\sqrt[3]u)$, of degree nine, with normal closure of degree eighteen since the $S_3$ splitting field of $x^3-u$ has no cyclic cubic quotient. The linear forms span three dimensions. In particular $H(\mathbf x)\ne0$ for every nonzero integral vector. The C18 blowup lemma also gives generic recovery of the projective parameter from the ordered pair up to transport. The additions below are the quantitative count, bounded support, optional Frobenius conditions and multiplicity bound. No Schinzel or finiteness assumption enters them.

Take a fixed finite set $S$ containing $2,3$, all specified primes, bad primes for the linear factors, and the supports of $\kappa,u$ and the relevant ramification. Enlarge it to include all small primes. In the parameter plane impose one progression, primitive at each prime of $S$, prescribing the desired neighborhoods and exact valuations of $H$ there. This follows by the C18 local openness and the Chinese remainder theorem, after taking primitive representatives. At infinity take a fixed open rectangular box $\mathcal B$ with closure avoiding $H=0$ and inside the desired real cone. Shrink it so generic recovery applies and the maximum of $|H|$ is less than twice the minimum. For $\mathbf x\in B\mathcal B$ in the progression write $N(\mathbf x)$ for $|H(\mathbf x)|$ with its fixed $S$-part removed. Thus $N\asymp B^9$. Normalizing $t$ to a positive cube-free integer costs at most a constant factor in this bound. Any fresh factor in that integer has valuation of $H$ prime to three. A Frobenius without a fixed label has all cycles of length divisible by three, so the norm valuation would be divisible by three. This proves the claimed splitting restrictions.

## 1. Level of distribution

For $\ell\notin S$ let $\rho(\ell^e)$ be the density of $\ell^e\mid H$ for $e=1,2$, extended multiplicatively. Let $a_\ell$ count the fixed labels. Then
$$
 \rho(\ell)=a_\ell/\ell+O(\ell^{-2}),\qquad \rho(\ell^2)\ll\ell^{-2}.
$$
Indeed the first condition is a union of at most nine linear subspaces of $\mathbf F_\ell^3$. A nonrational factor vanishing entails vanishing of two distinct conjugates. The square condition is a union of pairwise intersections modulo $\ell$ and individual rational linear conditions modulo $\ell^2$, since the factors are integral and unramified with distinct reductions. By [Garcia–Lee, Theorem 1 (B1–B2)](https://arxiv.org/pdf/2007.10313#page=2) for $M$, counting degree-one primes and absorbing higher degrees,
$$
      V(z)=\prod_{\ell<z,\ \ell\notin S}(1-\rho(\ell))
               =\frac{C}{\log z}(1+O(1/\log z)),\qquad C>0.
$$

Write $A=\operatorname{vol}(\mathcal B)B^3$ divided by the progression index. For moduli $d$ prime to $S$ with exponents at most two, the count with $d\mid N$ is $A\rho(d)+r_d$. For fixed $C_0$ and $D\le B^{2.97}$,
$$
 \sum_{\operatorname{rad}(d)\le D} C_0^{\omega(d)}|r_d|
 \ll_\epsilon B^\epsilon\big(D+BD^{2/3}+B^2D^{1/3}\big).            \tag{2}
$$
The sum here and below is restricted to those moduli. To verify (2), inclusion-exclusion gives $O(C_1^{\omega(d)})$ lattice cosets, with the fixed progression incorporated. For first minimum $l$ the error per coset is $O(1+B/l+B^2/l^2)$. If the third minimum exceeds the box diameter, the points lie in an affine plane and packing suffices, with the volume term bounded by Minkowski's second theorem. Otherwise a fundamental cell of diameter $O(\lambda_3)$ exists by taking a nearest-point domain and three independent vectors of length at most $\lambda_3$. Its boundary error is $O(B^2\lambda_3/\det\Lambda)\ll B^2/l^2$.

There are $O_\epsilon(DB^\epsilon)$ cosets with weights. Those with $l\le R\le D^{1/3}$ number $O_\epsilon(R^3B^\epsilon)$, since a shortest nonzero vector $\mathbf v$ forces $\operatorname{rad}(d)\mid H(\mathbf v)\ne0$. The divisor bound absorbs all choices and weights, as $|H(\mathbf v)|\ll R^9$. Dyadic summation up to $D^{1/3}$ and the trivial estimate beyond give (2). In particular this error saves a power of $B$.

## 2. Prescribing prime factors

For $h=0$ take $P=1$, $n=N$ and $A'=A$. Otherwise proceed as follows. Choose disjoint intervals $[B^{a_i},B^{b_i}]$ with $0<a_i<b_i$, $\sum_i b_i<0.01$. Let $P=\prod_i q_i$ with one prime in each interval of the specified Frobenius. Count pairs $(\mathbf x,P)$ with $P\mid N$, sieving $n=N/P$. Chebotarev and partial summation give $\sum_P\rho(P)\asymp1$, since $a_{q_i}\ge1$. This sequence has size $A'=A\sum_P\rho(P)$ and density $\rho(d)$ with power-saving total error for $\operatorname{rad}(d)\le B^{2.96}$ and square-free $d$. Indeed apply (2) to $Pd$ with bounded or divisor-sized multiplicity. The correction for $(P,d)>1$ costs $O(B^{3-\eta})$ for some $\eta>0$. For each shared prime it contains either $\rho(q_i^2)$ or $\rho(q_i)^2$, whose sum in its interval is $O(B^{-a_i})$, and all remaining Euler products cost powers of $\log B$. The same argument applies to moduli $d$ containing one square of a prime larger than all $q_i$, with other primes of exponent one. Densities at primes in $S$ are set to zero.

## 3. Four remaining factors

Set $c=2.96$, $a=c/4=0.74$, $b=3a=2.22$, $z=B^a$. Keep $n$ free of primes below $z$. This ensures that each prescribed prime occurs just once. Discard $n$ divisible by $p^2$ for $z\le p<B^b$. This costs $o(B^3/\log B)$ by (2) and $\sum_{p\ge z}\rho(p^2)\ll1/z$. On the remaining terms use
$$
 W(n)=0.9-\sum_{\substack{p\mid n\\z\le p<B^b}}
                    (1-\log p/(b\log B)).
$$
Positive weight implies $\Omega(n)\le4$, since the sum is at least $\Omega(n)-\log n/(b\log B)$ and $5-9/b>0.9$.

Apply the [linear sieve, Lemma 2.5 and equations (2.4)–(2.5)](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/weighted-sieves-with-switching/986429394BA969687D48224E177E2F1C) at level $B^c$ to the first term and at level $B^c/p$ to the terms divisible by $p$. Pad the sequences by zeros up to $x=B^{10}$ and take $g(d)=d\rho(d)$ on square-free moduli in that lemma. The liminf of the sum of weights divided by $A'V(z)$ is at least
$$
 \frac{2e^\gamma a}{c}\left(0.9\log3-
   \int_a^b \frac{c(1-t/b)}{t(c-t)}\,dt\right)
 =\frac{2e^\gamma a}{c}(0.9-2/3)\log3>0.
$$
Indeed the lower sieve argument is four and each upper argument lies in $[1,3]$. For precision, partition $[a,b]$ into finitely many small intervals $[v,w)$ and for the upper estimate sieve the aggregate sequence of $n/p$ with $p\mid n$ in that interval, using level $B^{c-w}$ and weight bounded by $1-v/b$. Division by $p\ge z$ leaves the small-prime test unchanged. Section 2 applied to $pd$ gives the required aggregate error, with the same negligible correction for $p\mid d$. Here $p\mid d$ costs $O(\sum_{p\ge z}p^{-2})$ times the size and powers of $\log B$. The main density factor of this interval tends to $\int_v^w dt/t$ by Mertens. Refine the partition before taking $B$ large, retaining the strict positive margin. Thus $\gg B^3/\log B$ vectors survive. Each $P$ is determined by its vector since the other factors exceed the prescribed intervals. Primitivity away from $S$ fails on $O(\sum_{\ell\ge z,\ \ell\ll B}(B/\ell)^3)=o(B^3/\log B)$ vectors. A smaller common divisor is impossible by homogeneity and exact exponents at the prescribed primes.

## 4. Counting distinct twists

Transport both $\lambda Q,\lambda R$ to $E_m(K)$ for the normalized parameter. Their coordinates have logarithmic heights $O(\log B)$ by the fixed rational formulas over a fixed number field, including transport whose scaling parameter has cube $m/(\kappa H)$. A given pair determines only boundedly many primitive vectors by generic recovery, the finite choices of first divisions and the two signs of a primitive representative.

The ranks of $E_m(K)$ are bounded uniformly here. The first Kummer image in $K^\times/K^{\times3}$ is supported at primes over $6m$, of bounded number, and $K$ has class number one. The free Mordell–Weil group is a module over the Eisenstein integers, with one dimension modulo $\lambda$ per free Eisenstein generator. Torsion is uniformly bounded as well, for example by transport to $E_1$ over extensions of degree at most six over $\mathbf Q$ and Northcott's theorem.

For a nontorsion point $P$ put $v=X(P)^3/m^2$. Each prime dividing cube-free $m$ has nonzero valuation in $v$ at every place above it. Hence $h(v)\ge\tfrac12\log\operatorname{rad}(m)$ by adding the heights of $v$ and $1/v$. Duplication acts by $v\mapsto v(v-8)^3/(64(v+1)^3)$, so $6\widehat h(P)=h(v)+O(1)$ with an absolute error, by iterating this fixed degree-four map. If $m$ has any fresh factor, $\log\operatorname{rad}(m)\gg\log B$. Thus packing in the canonical height lattice bounds the number of points of the required height by a constant. The finitely many $m$ supported only at $S$ give at most polylogarithmically many pairs by the same lattice count on fixed curves. Removing them leaves $\gg B^3/\log B$ distinct twists.

We can even take $N$ cube-free. If $p^3\mid N$, exact exponents at the prescribed primes and the square exclusion force $p\ge B^b$. Then $m\ll B^{9-3b}=B^{2.34}$, giving negligibly few distinct twists. On the remainder $m$ is a fixed positive multiple of $N$. The chosen ratio of extrema in the box lets us put $X/2<m\le X$ by taking $B$ a fixed multiple of $X^{1/9}$.

Finally the first images of $\lambda Q,\lambda R$ and $T_m$ are independent over $K$. The first two are the independent fixed characters and the last is $[1/(2m)]$ up to convention, by the function $Y-m$ at $T_m$. A fresh factor detects just the last class. Torsion contributes one dimension, and the free Eisenstein rank over $K$ equals the rational rank since $\lambda$ exchanges conjugation signs. This proves rank at least two. The argument leaves the Frobenius and effects on other Selmer groups of up to four primes unresolved. In particular it gives no conclusion that the threefold gauges close on these twists.

## 5. Specialization to 1783

In the notation of [the explicit note](../antecedents/analytic_rank_twists.md), there are unconditionally $\gg X^{1/3}/\log X$ distinct cube-free $X/2<r\le X$ with
$$
       r\equiv31\bmod 9p,\qquad \Omega(r)\le4,\qquad p=1783,
$$
giving both stated genuine characters on $y(y+p^2r)=x^3$. Here the count of four includes **all** prime factors of $r$.

Indeed replace $1+Hns$ in §1 there by $z=x_0+x_1s+x_2s^2$, and $m_0$ by $M N_{\mathbf Q(s)/\mathbf Q}(z)$. Sieve the integral form $G=pc^3-b^3$. Its factors come from the three differences $Q_i z_i^3-Q_j z_j^3$, hence are distinct and span three dimensions. Their transitivity follows also by restricting to the proved irreducible polynomial $F(n)$. At every excluded prime except $r_0$ impose a sufficiently close congruence to $(1,0,0)$. At $r_0$ use $(1,H,0)$ since $F(1)$ is a unit there. Thus the fixed part of $G$ is exactly $729p$, and $G/(729p)\equiv31\bmod 9p$. Take the real box near $(1,0,0)$.

The point and character calculations in §§1–2 there are unchanged, since $z^3$ cancels in the character quotient. For bounded multiplicity before normalization the two points recover $b,c,b',c'$ generically. The linear system $ab-m_0b'=pc^2$, $ac-m_0c'=b^2$ has determinant $-G/m_0$, so it recovers $a,m_0$ and hence $z$ up to finitely many choices. Scaling the twist by a cube scales these four coefficients together, so this recovery still determines the projective parameter after normalization. Apply §§1–4 above, using $Y=y+p^2r/2$ to compare the two curve models. The single-prime corank and reciprocal assertions of the explicit note do not follow for composite $r$.
