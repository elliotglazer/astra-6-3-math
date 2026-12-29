> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# The possible residual fixed spaces in the pencil approach

29 December 2026. Assume everywhere local solubility and the independent
S₃ of the pencil labels. Use the three A₂ coordinates of e8-affine §71.
Take a Sylow 3-subgroup P of the surface splitting image over K. A point
over the fixed field of P then suffices by prime-to-three descent, assuming
[K:Q] prime to three. Conjugate P into the rotation and cycle group
$k^3\rtimes\langle\tau\rangle$, $k=\mathbf F_3$. Put $J=P\cap k^3$.
Taking S₃ invariants identifies $T=M^{G_K}$ with a subspace of $U^P$
containing $kH$ where $U=H^\perp\subset\operatorname{Pic}(\bar X)/3$.

## 1. Eliminating small support

If P consists of rotations with support of size at most two, move the missing
coordinate last by a cycle. The other two rotations preserve the six pairwise
skew exceptional lines, permuting the two triples in e8-affine §6.1.
Their simultaneous contraction descends over the fixed field to a form of the
plane. This form has local points everywhere, so splits by Brauer–Hasse–Noether.
The open over which the contraction is an isomorphism has a point.

If P projects nontrivially to the cycle and J=0, an element $g_w\tau$
of P has $w$ of sum zero by cubing, so is rotation-conjugate to $\tau$.
There is again a stable set of six skew lines. To see this in the positive
root space, let $u_a$ ($a=0,1,2$) be the rotated minimal weights of a
nonzero discriminant coset of A₂; their scalar products are $2/3$ at
equal indices and $-1/3$ otherwise. Use the orientations yielding the
degree-one coset. The projections of the lines off $H/3$ are the 27
cyclic shifts of $(u_a,-u_b,0)$ for all a,b. Indeed these weights are
in the specified coset by diagonal gluing, have norm $4/3$, and give
integral classes of degree one and square minus one. Such a class is a
line by surface Riemann–Roch and ampleness. Take the two cyclic orbits
of $(u_0,-u_1,0)$ and $(u_0,-u_2,0)$. Two distinct entries in these
orbits have scalar product $1/3$, both when their zero slots agree and
when they differ. Thus their line intersection number is zero.

In all remaining cases J has full support, since a nonzero rotation
subgroup stable by the cycle has full support.

## 2. Fixed torsion

Let $p=(\zeta-\zeta^{-1})/2$ and $\delta=(1,1,1)$. In
$U=L/p^2L$ with $L=O^3+O p^{-1}\delta$ write
$v=p^{-1}a\delta+b+p c$ with $a\in k,\ b\in k^3,\ c\in k^3/k\delta$,
using integer lifts. Fixity under any nonzero rotation forces $a=0$.
With $a=0$, fixity under J is exactly
$s\odot b\in k\delta$ for all $s\in J$. By full support, either $b=0$
or all its entries are nonzero. The latter requires $J=k s$ and $b$
proportional to s. Thus the entire fixed space is totally isotropic:
its pairing is $2b\cdot b'$ and $s\cdot s=0$ in the latter case.
For pure rotations the fixed dimension is 3 if $\dim J=1$, otherwise 2.

When there is also $g_w\tau$, the b digit must be fixed by the cycle,
and $(1-\tau)c=w\odot b\bmod k\delta$. The kernel on c has dimension
one, necessarily the line $kH$. A nonzero b works precisely for
$J=k\delta$ and $\sum w_i=0$, when it contributes one dimension.
Thus, without assuming any sign distribution, $1\le\dim T\le3$.
