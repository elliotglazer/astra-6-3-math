> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Compact version of the two-coordinate test

29 Dec UTC. Further variant of decision-product §§13–16 and e8-parity §§62–63. Algebra only. No claim of success of the arithmetic hypotheses.

Let $O$ be a complete DVR of characteristic zero with finite residue field $k$ of characteristic three, uniformizer $\lambda$. Take free finite $O$-lattices $\Lambda_j$ with commuting actions of $G_j=C_{3^j}^2$. Let $R=O[[x,y]]$, $x=g_1-1,y=g_2-1$, transpose action on $L_j=\Lambda_j^\vee$. Suppose:
1. $\dim_k(\Lambda_j/\lambda)^{G_j}$ bounded, so we can take a fixed number $m$ of generators of $L_j$.
2. A full rectangle of character pairs occurs rationally, with sets of complete cyclotomic factors of cardinalities tending to infinity in each variable. Only the property that every $p$ annihilating $L_j$ has $p(\lambda u,\lambda v)\equiv0\bmod\lambda^{e_j}$ for $e_j\to\infty$ is needed. It follows by division as in e8-parity §62.
3. $f_j$ is one generator in a minimal generating set, kills $\Lambda_j^{G_j}$, and $\lambda^b H^1(G_j,\Lambda_j)=0$ uniformly. In fact any row among a bounded list, and the weaker bound that $f_j$ on invariant vectors modulo $\lambda^B$ is zero modulo $\lambda^{B-b}$, suffice.

After restriction to a subsequence the kernels $N_j$ of $R^m\to L_j$ converge to a closed submodule $N$: take the eventual fixed images at every finite power of $(\lambda,x,y)$ by diagonalization, then the inverse limit. At each finite power the limit image is exactly the stabilized image by compactness. Put $A=O[[u,v]]$, $\psi(x)=\lambda u,\psi(y)=\lambda v$ and $M=A^m/A\psi(N)$. The submodules $A\psi(N_j)$ and $A\psi(N)$ have the same images modulo every fixed power of $\lambda$ for all sufficiently large $j$. In particular the condition in 2 forces every $m$-row determinant to vanish in the limit, so $\operatorname{rank}_A M\ge1$.

Let $f$ be the first coordinate in $M$. Then $M/Af$ has support at some height-one prime $Q\ne(\lambda)$. Otherwise $M$ has rank one and $f$ is a basis over the fraction field. Its normalized coordinate functional takes $M$ into $A_{(Q)}$ for every height-one prime $Q\ne(\lambda)$. By unique factorization and finite generation, multiplying it by some $\lambda^c$ gives a functional to $A$ taking $f$ to $\lambda^c$. Specialize at zero modulo $\lambda^B$ for $B>b+c$. On $N_j$ this gives an approximate functional killing $x,y$ and all relations, violating 3. No rate of convergence is needed.

Choose a height-one irreducible divisor $p$ of $\overline Q$ in $k[[u,v]]$. The normalization of the one-dimensional excellent domain $(A/Q)_{(\lambda,p)}$ localized at a maximal ideal gives a coefficient DVR $\mathcal D$ above $\lambda$, possibly ramified, with residue field finite over $\operatorname{Frac}(k[[u,v]]/p)$. A nonzero functional to the field of fractions of $A/Q$ vanishing on $f$ can be scaled to take values in $\mathcal D$ with at least one generator value a unit. Thus one obtains simultaneous eigenvectors with **any fixed precision** $\lambda^B$, over $\mathcal D$ and with $f_j$ zero, for all sufficiently large $j$ in the subsequence. They have eigenvalues $1+\lambda u,1+\lambda v$. The residue field is the fraction field of a formal curve, and the residual coordinate vector can be scaled to be regular and primitive at its closed point. No regularity of the higher coefficients there follows. The equations in e8-parity §63 survive ramification when interpreted at the corresponding $\lambda$-graded layers. Care is needed with any conjugation of the coefficient ring: the two factors of a pairing may instead be scalar-extended separately.

If the residual marked reading is absent, one can omit 3 and obtain the same statement with $f$ omitted, taking any height-one $Q$ in the support. When $M$ is rank one the test amounts to excluding divisors of the normalized marked reading, not just showing that reading is nonzero generically. In particular a forced zero at $u=v=0$ on an analytic continuation of a genuine old point is a serious obstacle.

## 2. Unscaled limit and exact reciprocity on the x axis

Conditional comparison toward [level_nine_points-product §19](../alternative-endpoints/level_nine_points-product.md) and [scalar_geometric_escape §80.6](scalar_geometric_escape.md). Write $G=C_n^2$, $L/K$ the varying Galois extension, $E=L^{g_x}$, $n=3^j$. Put $B=\ker(N_x:\Lambda\to\Lambda)$ in the free point lattice. Take bounded lists $Q_x,Q_y$ of good tame supports, full inertia in one coordinate, other tower split there. Split old controls including primes above three. Torsion upstairs is old. Suppose $\dim(\Lambda/\lambda)^G$ and the exponent of $H^1(G,\Lambda)$ bounded. Then $B/\lambda\subseteq\Lambda/\lambda$ gives bounded generating number on $M_j=B^\vee$. A row $f_j$ coming from a functional on $\Lambda$ killing all old points satisfies $\lambda^b f_j\in (x,y)M_j$ for fixed $b$. Indeed on an invariant modulo any $\lambda^a$ the $\lambda^b$ multiple lifts to an actual invariant by the cohomology hypothesis. Now use finite free duality and separation.

If a rational rectangle is present away from the x axis, the compact limit on a bounded list of generators including $f_j$ works as in §1 **over $R=O[[x,y]]$ itself**. Full rank minors tend to zero $(\lambda,x,y)$-adically by rectangle division. The limit $M$ has positive rank with $\lambda^b f\in(x,y)M$. There is a horizontal height-one $Q$ in the support of $M/Rf$ by §1. For a prime factor $p$ of its reduction, $(M/Rf)\otimes\operatorname{Frac}(k[[x,y]]/p)$ is nonzero. Some nonzero dual vector lifts through every fixed precision over the DVR in §1. At least one variable $x,y$ is now a unit there. Pass actual relations to the limit **before** localization. Tensoring any finite $M_j$ directly with that residue field gives zero.

### 2.1. An exact row

Choose $Q_j$ a completed point over $E$. For each x-place $q$ choose a place above it, a tame lift $I_q$ mapping to $g_x^{a_q}$ with unit $a_q$, and Frobenius acting trivially on $L$. For $P\in B$ choose a lift and put $P^\ast=(g_y-1)\widetilde P$. This map is integral, equivariant and $N_x P^\ast=0$ exactly, because old torsion is fixed. Pick a linear system of compatible divisions of these points on the free lattice. Write
$$
 X(\sigma)(P)=\sigma\operatorname{div}((\sigma^{-1}P)^\ast)
                   -\operatorname{div}(P^\ast)
$$
using this system on both inputs. This is a genuine cocycle on $T\otimes M_j$ with action $\rho(\sigma)\otimes g^{-\Theta(\sigma)}$.

At $q$ it is the differential of a rational local primitive $V_q$, whose reduction modulo integral lattice is the primary reduction of $P^\ast$ up to sign. This follows by subtracting the unique compatible divisions of the non-primary part at this good place. Thus
$$
 X(I_q)= (g_x^{-a_q}-1)V_q,\qquad X(F_q)=(\rho(F_q)-1)V_q.
$$
Write $W_{q,i}$ for a Frobenius Kummer representative of $g_y^i Q_j$ in the dual lattice via the polarization. Pair using the inverse different, linear on the first input. Use the local reciprocity normalization in choosing tame generators. Then
$$
 \sum_{q\in Q_x}\sum_{i=0}^{n-1}a_q
       \langle V_q(g_y^i P),W_{q,i}\rangle\in O.                 \tag{OC1}
$$
Indeed the cocycle on $\operatorname{Gal}(L/E)$ sending $g_x$ to $P^\ast$ inflates to a global Weil–Châtelet class. At each x-place its inertia is $a_q$ times the primary reduction of $P^\ast$, since inertia fixes the reduction. Its local pairing with $Q_j$ uses exactly this reading against the Frobenius Kummer of $Q_j$. At y-places the extension splits and at unramified good places the class vanishes by the unramified norm theorem. The chosen translates index all x-places over $E$. Thus global reciprocity proves (OC1).

Apply $(g_x^{-1}-1)$ to the integral functional (OC1). The divided polynomial $(g_x^{-a_q}-1)/(g_x^{-1}-1)$ is a unit of augmentation $a_q$. The result is the exact integral relation
$$
 \sum_{q\in Q_x}\Big\langle X(I_q),
                   \sum_{i=0}^{n-1}(1+y)^i W_{q,i}\Big\rangle
                         \in x M_j .                              \tag{OC2}
$$
The inverse orbit convention changes the indicated powers consistently. After taking a subsequence for the finitely many components and the quotient on the right, this is a relation on $M$. At $p=x$ it gives a residue-field equation with no loss for a bounded-order initial monomial in the y-profile. This includes **all** x-primes. One must still check independence from the residual reciprocity equations. No claim of such independence.


### 2.2. Residual passage

Let $S=k'[[z]]$ be the normalization of $p=0$ in the special fiber, with $x,y\in zS$ the two images, and $m$ the smaller of their orders. Given a dual vector over the fraction field killing $f$, scale to $S$ with some unit coordinate. For each fixed $N$ and all large $j$ it defines
$$
 P_j(z)\in (B_j/\lambda)\otimes_k S/z^N,\qquad
 (g_i-1)P_j=\mathbf t_i P_j,\qquad f_j(P_j)=0,\qquad P_j(0)\ne0,
$$
with $(\mathbf t_1,\mathbf t_2)=(x,y)$. Indeed presentation relations mod $(\lambda,x,y)^N$ have stabilized, so the vector defines a functional on $M_j$ to $S/z^N$. Its coefficients on the finite free dual yield the assertion. No bound on the stabilization rate is used.

Take $g_i$ with $\operatorname{ord}_z \mathbf t_i=m$, and use $P^\ast=(g_i-1)\widetilde P$ in §2.1. Evaluation of the exact cocycle gives a cocycle $C_j$ over $K$ with coefficients $M_{\rm ar}=T/\lambda$ extended to $S/z^N$ and action
$$
 (1+x)^{-\Theta_x}(1+y)^{-\Theta_y}\rho .
$$
Its restriction to $L_j$ has ordinary untwisted coefficients and represents the Kummer of $P^\ast_j(z)$ even with torsion. Modulo genuine torsion Kummers this is the Kummer of $\mathbf t_i P_j(z)$, with order exactly $m$ if $N>m$ because $B_j$ is saturated. If a total shallow inertia generator detects all old torsion and acts trivially on the corresponding local primary group killed by $\lambda$, the restriction vanishes even before removing torsion through order $m-1$: a torsion error in $(g_i-1)\widetilde P$ there has zero local reading. Otherwise keep the torsion correction explicit. Good unramified places and split controls give respectively the unramified and coefficientwise ordinary Kummer conditions.

At a completely x-ramified, y-split prime with $\rho(F)-1$ divisible by $\lambda^{2j+1}$ on a direct summand of $T$, $C_j(F)$ is zero on that summand. Indeed $N_xP^\ast=0$ implies $nV_q$ is integral by trivial inertia on the primary reduction. This applies at every slope. At shallow split total primes, the exact identity
$$
       (g^{-a}-1)X(F)=(\rho(F)-1)X(I)
$$
forces $C_j(F)=0$ through $N-\operatorname{ord}_z(\mathbf t_i)$ terms when the inertia axis $i$ is active, $a$ a unit and $\rho(F)\equiv1\bmod\lambda$. No regularity of higher $\lambda$-digits along a formal branch is needed.

At depth exactly $2j$, with $\rho(F)-1=\lambda^{2j}B_F$, put $A_n=(N_x-n)/x$. Then $X(F)=-(-1)^j A_n B_F xV_q$ where $xV_q$ is integral by inertia. This uses $N_x M_j=0$ also on the rational dual. Modulo $\lambda$ the factor $A_n=x^{n-2}$ removes the term through any fixed $N$ for large $j$.

Below order $m$, if the torsion correction vanishes, the base classes are inflations $a_x T_0+a_y T_0$ where $T_0=M_{\rm ar}^{G_K}=M_{\rm ar}^{G_{L_j}}$ by inertia. The tangent direction is removable by Laurent coboundaries: if $(x,y)=z^m(s,t)+O(z^{m+1})$, the differential of an element of $T_0$ divided by $z^m$ is regular with leading term $-(s a_x+t a_y)$ times that element. It restricts to zero upstairs, working at a few more digits before division. A transverse inflation is an additional case, read on a commutator as in opposite_selmer.


## 3. A limitation of a first-order pencil on A′

Use [e8-affine §70](e8-affine.md), with $k=\mathbf F_3$, $P$ the line image, $S_3$ independent on labels, $U=P_0$, $R=M/U$, $V=A'[\lambda]$, $Z=U^*$, $T'=Z^P$, $t=\dim T'$. Work over $K$ containing $\mu_3$. The shear gives $V^{G_K}=0$ and $(V^*)^{G_K}=T'$. If $P$ fixes no degree-one class in the surface Picard space modulo three, then $t^*(H)=0$ for every $t^*\in T'$. Indeed represent it by $z\in \operatorname{Pic}/3$, so $gz-z=c(g)H$; preservation of $z^2$ forces $2c(g)z\cdot H=0$. Nonzero degree would force $z$ invariant.

Let $\mathcal W,\mathcal W^*$ be Selmer spaces on $V,V^*$ with ordinary first conditions at controls, unramified elsewhere except at new good tame sites where Frobenius-zero replaces unramified in both. Then
$$
                  \dim\mathcal W^*=\dim\mathcal W+t .
$$
This follows by Poitou–Tate. Local conditions have dimension $\dim H^0$ at finite places away from three, since unramified coinvariants and invariants have equal dimension and tame inertia with zero Frobenius is fixed by Frobenius. At places over three the local logarithm adds $4[K_v:\mathbf Q_3]$ from the determinant of $\lambda$ with square $-3$ in dimension eight. Complex places cancel these contributions.

The map $F:V\to V^*$ induced by $\psi:A'\to A$ followed by its dual via the polarization is $V\to U\to Z\to V^*$ via the intersection pairing on $U$ up to a unit. It preserves the local conditions. Write $K_0=\ker(F:\mathcal W\to\mathcal W^*)$, $k_0=\dim K_0$. It contains the mark $\eta'$ since its image in $H^1(Z)$ is the coboundary of $\bar\ell$. The $U$-projection of any element of $K_0$ is represented by $d\ell$ times a scalar plus $\gamma H$ for a scalar character $\gamma$. Indeed $(U^\perp)^{S_3}$ is spanned by $H$, so a class of $Z$ that dies in $H^1(V^*)$ can only be a multiple of the connecting class of $H$. Its restriction to the shear kernel reads $b^\top H$ as $b\in\operatorname{Hom}(U,R)$ varies. If it comes from $U$, the reading must annihilate $H\in U$. Some $b$ gives $(b^\top H)(H)\ne0$, excluding this connecting class. Thus the $Z$-image is zero before inclusion into $V^*$. Gauge its coboundary in $Z$ using $\operatorname{Pic}/3=U+k\ell$ as vector spaces to obtain the assertion.

Let $a,b$ be independent residual characters, split at the controls and fully ramified on disjoint sets, each split on the other's set. For $K_{00}\subset K_0$ take the classes admitting a representative with $U$-projection $\gamma H$. It has codimension at most one in $K_0$. The first angular derivative on $K_{00}$ annihilates
$$
                       F(\mathcal W)+aT'+bT'.
$$
For the first term use functoriality of the connecting map for scalar deformation via $F$, with pure conditions at every active site. For the other terms take the displayed representative: it has zero contraction against each $t^*\in T'$ as a cochain. Hence the global triple cup with $a$ and $bt^*$ vanishes literally. The local corrections vanish since one scalar is zero at each support and elsewhere the controls split or the cochains are unramified. With the same scalar twice the dual scalar torsion lifts by the binomial second digit, so gives zero as well. This uses pure local deformations with tower Frobenius zero and disjoint splitting on decomposition groups.

If $\mathcal W$ is entirely strict at the new sites then $F(\mathcal W)$ is disjoint from $aT'+bT'$ by inertia. The latter sum has dimension $2t$, so the derivative target on $K_{00}$ has dimension at most $k_0-t$ and the kernel there has dimension at least $t-1$. If the derivative kills $\eta'$ as well, its kernel on $\mathcal W$ has dimension at least $t$: the mark is outside $K_{00}$ since $P$ fixes no degree-one class even modulo $H$ (same norm argument as above). Thus for $t>1$ a rank-one first test with prescribed strict marked radical needs to address this loss. No conclusion about higher derivatives or non-strict primal rows is implied.
