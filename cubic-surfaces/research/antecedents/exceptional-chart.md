> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# What is required at the exceptional slope

29 December 2026. Conditional algebra for the metacyclic argument, not a new arithmetic conclusion.

## 1. Blowup and horizontal controls

Put $O=\mathbb Z_3[\zeta_3]$, $\lambda=\zeta_3-\zeta_3^{-1}$, $D=x-1$, $r=1+3^a$, and $\sigma D=(1+D)^r-1$. Write $Z=\lambda/D$. Over a nonzero closed point $Z=\alpha$ of the exceptional line use the completed regular ring $D Z=\lambda$ with maximal ideal $(D,Z-\hat\alpha)$ over an unramified extension. Here $\sigma Z=ZD/\sigma D$, and $\sigma Z-Z$ is divisible by $D^{2a}$. Indeed $i-1\ge2v_3(i)$ and $v_3\binom{3^a}i\ge a-v_3(i)$. The operators $V=(h-1)/D^c$ for fixed $c<2a$ are integral on high scalar specializations with Hilbert gauge $u=\sigma(v)/v$, since there the displacement raises order by at least $3^a-1$.

A nondegenerate symmetric tensor $B$ on a finite free stable module satisfying $B=U\,\sigma(B) U^t$ with $U$ invertible has stable determinant divisor. After removing powers of $D$ it cannot vanish at $\alpha\notin\{0,\pm1\}$. Indeed preparation in $Z-\hat\alpha$ gives a nonempty finite set of characteristic-zero roots, all of valuation $v_\lambda(D)=1$. A finite orbit forces $1+D$ to be a 3-power root of unity, necessarily a primitive cube root at this valuation. Then $(\zeta_3^{\pm1}-1)/\lambda$ reduces to a unit in $\mathbb F_3$. This test applies to a genuine stable summand. A contraction alone need not have stable divisor.

## 2. Two risks with the small-slope branch

If, after rescaling $h-1=DT$, the leading obstruction is $\mu(T,Z)=T A(Z)$ near $T=0$ with $A(\alpha)=0$, then companion roots at other slopes and failure of finiteness must be checked. For example the commutative equation $V(D^2 V^2-(Z-\hat\alpha))=0$ for $V=(h-1)/D^2$ comes from the monic equation $U(U^2-(Z-\hat\alpha))=0$ for $U=h-1$, but the rescaled relation becomes zero on the $V$-line at the closed point. If a cleared homogeneous determinant has $m(DT,D,Z)=D^q A(Z)T P(T,Z)+O(D^{q+1})$ with $P$ polynomial and regular in $Z$ there, then every coefficient at degree $q$ vanishes at $\alpha$, including the top power of $T$. An exclusion of $T$ tending to infinity cannot assume that coefficient stays a unit at $\alpha$.

Even a scalar equation can obscure this issue. With $f=Z-\hat\alpha$, over the chart at $Z=0$ the square root $u^2=f/\sigma f$, $u\equiv1\bmod D$, gives the formal tensor relation $f=u^2\sigma f$. This gauge cannot extend as a unit near $\alpha$ because the quotient has a pole on the displaced divisor. Thus control along the high torsion roots in the first chart by itself cannot justify the second chart.


## 3. An independent lower bound on the number of long blocks from the scalar weights

Let $k$ be a finite field of characteristic three. Fix $Q=3^a$ with $a\ge1$ and put $\sigma(1+D)=(1+D)^{1+Q}$. Suppose the finite $k[[D]]$-module $M$ has a semilinear endomorphism $H$ and $s$ surjective $k[[D]]$-linear maps
$$
 f_i:M\longrightarrow k[[D]]/(D^{e_i}),\qquad
 f_iH=(\sigma D/D)^{d_i}\sigma f_i .
$$
It suffices that the displayed identities hold to these precisions. Multiplication of the $f_i$ by units allows for arbitrary integral unit changes of Hilbert gauge. Suppose the integers $d_i$ have distinct reductions modulo $N=3^\nu$. Put
$$
 C=Q\,2\nu N/3-(N-1).
$$
If $\min e_i>C+L$, then $M$ has at least $s$ elementary divisors of length strictly greater than $L$.

Indeed extend the constant field, with $\sigma$ trivial on constants, so that a single $v$ has every $f_i(v)=a_i(D)$ a unit. This is possible by avoiding finitely many hyperplanes. Suppose fewer long summands occur. Lift the matrix of all $f_i$ on their cyclic generators arbitrarily to the DVR. There is a primitive linear combination of its rows equal to zero. On the generators of the short summands all the entries already have order at least $e_i-L$. Hence for primitive coefficients $b_i(D)$ we have $\sum b_i f_i(w)=0\bmod D^{C+1}$ on all of $M$.

Test $w=H^j v$ for $0\le j<N$. Telescoping the gauges, this says that
$$
 P(z)=\sum b_i(D)(1+z)^{d_i}a_i(D(1+z))
$$
vanishes modulo $D^{C+1}$ at $z_j=(\sigma^j D-D)/D$. These arguments have positive order, and
$$
 \operatorname{ord}_D(z_i-z_j)=Q\,3^{v_3(i-j)}-1\qquad(i\ne j).
$$
Indeed the 3-valuation of $(1+Q)^{|i-j|}-1$ is $a+v_3(i-j)$ by the binomial theorem, and the lowest order of $(1+D)^u-1$ in characteristic three is $3^{v_3(u)}$. The row sum of the displayed distance orders equals $C$, since exactly $2N/3^{t+1}$ other indices have $v_3(i-j)=t$ for $0\le t<\nu$.

Take the remainder of $P$ modulo the distinguished polynomial $\prod_j(z-z_j)$. Lagrange interpolation loses at most $C$ digits, so the remainder vanishes modulo $D$. Consequently $\sum b_i(0)a_i(0)(1+z)^{d_i}=0\bmod z^N$. But distinct powers modulo $N$ are linearly independent in $k[z]/z^N$, using $(1+z)^N=1$ and the triangular monomial basis. This is a contradiction.

In particular, if $p=3^c$, $m_i=p3^i$, $e_i=Qm_i/3$ and $d_i=(p+1)3^i/2-2$ for $1\le i\le s$, one may take $\nu=s$ since $v_3(d_i+2)=i$. It suffices that $p>2s3^s/3+L/Q$. The assertion concerns the number of long blocks, independently of ranks in other variables. Applying this result to the proposed arithmetic requires simultaneous scalar specializations and a uniform upper bound on the number of long blocks.


## 4. A single moving place forces p long blocks, with control through several layers

This is the one-sign counterpart to [scalar_h3.md §62](scalar_h3.md). It uses the mixed derivative and the one-place scalar calculations from [exchange_deep.md §§98,100,102](../alternative-endpoints/exchange_deep.md). It does not apply in the double symmetry where that derivative vanishes. The number of levels needed for the conclusion is linear in the rank sought. Only the top projection from §102 is needed. All conclusions are conditional on the indicated scalar data and do not assume nongenuineness of the mark.

### 4.1. Precisions and valuations

Fix powers of three $p\ge9$, $Q\ge27$. At a level $t=3^{i-1}$ put
$$
    m=3pt,\qquad e=Qpt,\qquad s=3t(p+1)/2 .
$$
In $\Gamma=\mathbf Z_3[x]$ with $x$ a primitive $(3e)$-th root of unity, put $D=x-1$, $v(D)=1$, $v(\lambda)=e$. Write $\sigma x=x^{1+Q}$ and $N=H-1$ with $H=\xi^{-1}\sigma\xi$, $v(\xi)=s-2$.
Let $W=\xi w,\ V=\xi v_F$, with $w$ the integral moving inertia of valuation two, $v_F$ the adjusted Frobenius reading and $v(V)\ge s$. Assume (332) and the consequence of the top projection in §102
$$
  (\sigma^p-1)W=(\zeta-1)V,\quad v(\zeta-1)=e,\quad
                     v(T_t V)=s+(Q-2)t .
$$
Here $T_u$ selects powers divisible by $u$ and $u\mid3t$. The last equality comes from applying $\sigma-1$ to $B_t$ there as $2s/t-1\equiv-1\bmod3$. For $1\le l\le p-2$ we claim
$$
     v(N^l w)= 2+((l+1)Q-c_l)t,\qquad
     c_l=\begin{cases}3& l\text{ even},\\2& l\text{ odd}.\end{cases}       \tag{R1}
$$
For the last column we only need
$$
     2+(pQ-Q/3-1)t\le v(N^{p-1}w)\le 1+(pQ-2)t.                         \tag{R2}
$$

Decompose into $T_{3t}$ and the pairs $x^{au}\mathbf Z_3[x^{3u}]$ for $u\mid t$, $a=1,2$. The latter are stable under $\sigma$. Projection to an individual block loses at most $3u-1$ digits. Indeed the bases $(x-1)^j$ and $x^j$ for $0\le j<3u$ differ by a unit triangular transformation over $\mathbf Z_3[x^{3u}]$, and valuations in the first basis cannot tie. On each such block $\sigma^p-1$ raises the valuation of every nonzero element by exactly $Qpu$. Its multiplier on $x^{au}$ has difference from one of valuation $Qpu$ by lifting the exponent. The action on the coefficient ring is trivial or its difference from one raises valuation by at least $3u(Qp-1)$, by expansion in $x^{3u}-1$ over $\mathbf Z_3$. The corresponding assertions hold for $\sigma-1$ with $Q$ in place of $Qp$.

For $u=t$ the coefficient ring is fixed by $\sigma^p$, and $T_{3t}V=0$. As $(s+(Q-2)t)/t$ is one modulo three, the two $V$ blocks have valuation $s+(Q-3)t$, their leading terms canceling. Indeed the coefficient valuations are multiples of $3t$, and cancellation of the leading terms of $x^t$ and $x^{2t}$ times such coefficients raises valuation by exactly $t$. The two $W$ blocks have the same valuations as the respective $V$ blocks and now equal leading terms, since the scalars of $\sigma^p-1$ are $\zeta_0-1,\zeta_0^2-1$ for a primitive cube root $\zeta_0$. After $l$ differences by $\sigma-1$ the leading multipliers agree for even $l$ and are opposite for odd $l$. The exact valuation of the sum of those two images is therefore
$$
                   s+((l+1)Q-c_l)t.
$$
Here the bound for the coefficients of $x^{3t}$ ensures that no additional leading term appears in the iteration.

The $T_{3t}$ component after the differences has valuation at least $s-3t+3lt(Q-1)$, strictly greater. For $u<t$ each of the two individual blocks has valuation at least
$$
                  e+s-3u-(p-l)Qu
$$
after the differences, using the bound on $V$ and the two jump formulas. For $l\le p-2$ this is strictly greater than the top-pair value since $u\le t/3$. For $l=p-1$ it gives the lower bound after removing the gauge. The top-pair valuation before removing the gauge in this last case is $e+s-3t$. All terms from $u<t$ disappear under $T_t$. This projection loses at most $t-1$ digits, so the full valuation before removing the gauge is at most $e+s-2t-1$. This proves (R1)–(R2).

### 4.2. Consequence for a common lattice

Suppose the readings come from a common $O[[D]]$-module $\mathcal M$ mapping to the scalar lattices. It suffices that elements $w_l$ map to the readings $N^l w$ with the asserted valuations for $0\le l<p$. Choose $p$ levels with $t\ge L+2$. Then every linear combination
$$
                   \sum_{0\le l<p} b_l w_l,\qquad b_l\in O[[D]]
$$
whose coefficients are primitive (some $b_l$ is a unit) has nonzero image in at least one row modulo $D^{e-L}$. Indeed compare $v_D\bar b_l+v(N^l w)$ with $\bar b_l$ the reduction modulo $\lambda$. The minimum is below $e-L$ by (R1)–(R2). All pairwise differences of the column valuations, later minus earlier, increase strictly with $t$. For the last column use the lower slope $pQ-Q/3-1$, upper slope $pQ-2$, and the separation factor at least three. Thus the largest active index at a tie must drop at the next row. There are at most $p-1$ ties. The row with unique minimum gives the claim.

Consequently $\mathcal M/\lambda$ has at least $p$ elementary divisors longer than $L$ if finite over the residual power-series ring. Otherwise lift the matrix of the $p$ columns on the long summands arbitrarily to that ring, take a primitive kernel vector and apply the assertion to the element killed by $D^L$ modulo $\lambda$. This is the last step of [scalar_h3.md §62](scalar_h3.md).

Use $a$ batches of $p$ levels with $\min t$ of each higher batch exceeding $L+2+a\max e$ of all lower batches. If $\sum b_l w_l$ has zero projections modulo $\lambda^a$, the highest batch gives $\bar b_l$ divisible by $D^{\min t-1}$ for every $l$ by the same unique minimum. Subtract lifts of these terms, which vanish on all lower batches modulo $\lambda^a$, and repeat after dividing by $\lambda$. This gives $b_l\in(\lambda^a,D^L)$ if every level has $t\ge L+2$. The assertion concerns actual projections. This alone does not rule out denominators in a presentation after taking a limit.
