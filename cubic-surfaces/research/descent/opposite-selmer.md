> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Opposite scalar Selmer profiles in the A case

Research note, 26 December 2026. References of the form C14/… refer to `continuation/` in the earlier working archive. The scalar coordinates are those of `paper/aone.tex`. The two-sign example and filtration are in `xu-descent.tex` in the earlier collection.

## 1. Scope

For the rational line group $A$ with the ordered diagonal model, the obstruction in `aone:mixed` survives any bounded amount of abstract Selmer data if one still has two unverified genuine additive directions in a candidate solution. Section 2 gives the precise algebraic assertion. It places no restriction on methods using additional geometric or arithmetic information.

Sections 3–8 give a **conditional different case**. Suppose the line group retains the involution $s=-(12)$ as well as $A$, with its quadratic character $\nu$ independent of the cyclotomic sign $\chi$. This separates $\alpha$ and $\beta$ before taking the scalar first group. We give a simultaneous linear construction, a proposed arithmetic realization using the two-sign switches of C23/nu.md, and explicit local and global hypotheses. No such involution is produced for a surface whose full rational line group is $A$. No general realization of the proposed signed graph on rational surfaces is claimed.

## 2. An obstruction at every prescribed finite depth

### The local obstruction to dropping beta

In the original unsigned case, under the rational ordered inertia and comparison hypotheses of C14/scalar-audit.md §3, each local comparison already puts $\beta$ into the additive scalar first condition. The fixed products $b\cup\alpha$ and $\rho\cup\beta$ vanish locally by the tame inertia calculation and reciprocity at the unique rational place over three. The middle differential and scalar duality then give $\tau\cup\beta=0$. Away from three either $\beta$ is proportional to $\alpha$ or it is unramified and forces the scalar unramified when nonzero. At three write $\beta=c\alpha+u$ with $u$ unramified. If $u\ne0$, its annihilation of $\tau$ forces a unit coefficient, and the unit scalar condition contains the unramified line. The argument descends from the sign field. In that setting an alternative choice of relaxed global subspace cannot leave $A_E=\langle\alpha\rangle$.

### Signed parity at every layer

Let $R=\mathbf Z_3[\zeta_3]$, $\lambda=\zeta_3-\zeta_3^2$, $\lambda^2=-3$. Write $D=X\oplus Y$ for a finite three-primary obstruction group with semilinear involution, orthogonal signs, a perfect alternating pairing on each sign and $\lambda^\dagger=-\lambda$. Let $S_j$ be the $\lambda^j$ Selmer groups over the sign field, $W_j$ their reduction images in $S_1$, and $J$ the image of points at the first level. The Kummer sequences give
$$
 W_j/J \simeq D[\lambda]\cap \lambda^{j-1}D.
$$
The **total** dimension of this quotient is even for every $j$. In fact its order is $|\lambda^{j-1}D|/|\lambda^jD|$. For an even exponent $2a$ the image has square order by the paired elementary divisors of $X,Y$ under $3^a$. For an odd exponent the two maps on opposite signs are negative adjoints, hence have equal image orders. This proves the assertion. In particular one unwitnessed dimension in total after subtracting known point classes suffices for genuineness.

### An explicit replacement lemma

Fix $N\ge1$. Suppose two signed, independent free Mordell–Weil generators in a proposed solution have first classes that are still **unwitnessed** by any arithmetic point input. Take them independent modulo the other protected point classes. In the abstract Selmer towers, one can replace their contributions through level $N$ by a finite obstruction block. This retains the groups, inclusions, reductions, signs and restrictions of the alternating pairing through that level. It also retains the induced higher lift tests whose inputs and outputs only use those levels. The two first classes in the new model are nongenuine.

Here is the precise splitting used in this assertion. Write $M$ for the free completed point lattice and $F=\operatorname{Frac}R$. The direct limit of the Kummer sequences under inclusions contains the divisible point submodule $M\otimes_R(F/R)$. Over a discrete valuation ring it is injective, and averaging a retraction over the two signs gives an equivariant one. A signed lift of the free lattice through point torsion is obtained by freeness and the same averaging. Composing the map from $S_j$ to the direct limit with the retraction gives a projection onto $M/\lambda^j M$, with the sign shifted by $(-1)^j$ since the inclusion into the divisible module is $x\mapsto x/\lambda^j$. These projections commute with inclusions and reductions, since reduction acts by multiplication by $\lambda$ in the direct limit. Thus the free towers split off in the abstract module calculation. Torsion classes need no change.

Let $J_2$ be the standard alternating matrix in dimension two. The replacement blocks are as follows. The first sign is $X$, the other $Y$, and $\lambda_X,\lambda_Y$ map to the opposite sign.

* Two first classes of sign $+$ use
  $$
   X=(\mathbf Z/3^{N+1})^2,\qquad Y=(\mathbf Z/3^N)^2,\qquad
   \lambda_X=\text{reduction},\qquad \lambda_Y=-3 .
  $$
  Use the forms $J_2/3^{N+1}$ and $J_2/3^N$ modulo one. This is $(R/\lambda^L)^2$ with $L=2N+1$, generated by the two $X$ basis vectors. For two first classes of sign $-$ exchange the signs.
* One of each sign uses $X=Y=(\mathbf Z/3^N)^2$ with forms $J_2/3^N,-J_2/3^N$ and
  $$
   \lambda_X=\operatorname{diag}(1,-3),\qquad
   \lambda_Y=\operatorname{diag}(-3,1).
  $$
  This is $(R/\lambda^L)^2$ with $L=2N$. Generators $e_2$ in $Y$ and $e_1$ in $X$ have bottom signs $+$ and $-$ respectively.

In both cases the compositions are $-3$ and the maps are negative adjoints, by substitution. Put $D'$ equal to the replacement block. In each coordinate identify the old point tower with $D'[\lambda^j]$ for $j\le N$ by
$$
                   x\bmod\lambda^j\longmapsto\lambda^{L-j}x.
$$
This respects signs by the stated choices of generators. The inclusion multiplies by $\lambda$ on the point side and is the ordinary inclusion on the finite side. Reduction is ordinary reduction on the point side and multiplication by $\lambda$ on the finite side. Finally $D'[\lambda^N]\subseteq\lambda^N D'$ since $L\ge 2N$, so the pairing vanishes on every pair of these low-level contributions. Orthogonal direct sum leaves the other blocks unchanged.

This gives a formal countermodel even in the presence of additional independently specified opposite classes, provided the two free directions being replaced are still unconstrained as above. It does not assert equality of actual Galois cochains, local Kummer maps, regulators or point witnesses, or realizability by a pair of curves. The first example with $N=1$ is the $(\mathbf Z/9)^2,(\mathbf Z/3)^2$ example of C14 and C15. The explicit arithmetic examples of `xu-descent.tex` supply separate evidence at low precision.

One alternative from C14/opposite.md §4 is $A_E=\langle\alpha,\beta\rangle$, $B_E=\langle\tau,y,z\rangle$ with $\alpha$ ordered, zero primary on $y,z$, zero secondary on $(\beta,y)$ and nonzero secondary on $(\beta,z)$. The two nonzero secondary partners exhaust the possible finite first kernels by parity, leaving $y$ genuine. This would leave only the genuine $\alpha$ and the free bottom $f\beta$ correction in the scalar second-letter ambiguity. C18/secondary.md §§1–3 isolates the unresolved quadratic twist dependence and explains why changing $y$ to $y+cz$ after the fact costs a new threefold first row. The replacement lemma does not refute such a prescription of a nonzero secondary entry.

## 3. Retaining a scalar involution

In `definitepair:model` the signed transposition $s=-(12)$ preserves the line labels and fixes $\ell_{12}(0,0)$. On the coordinates of `aone:action` it acts by $-I$ on both planes and $+1$ on the middle $e=e_1-e_2$. Indeed it negates $z,u,h-z,u+e_1+e_2$ and fixes $e$. Conjugation sends the rotation vector $\alpha e-\beta u$ to $-\alpha e-\beta u$. The displayed mark of `aone:action` is equivariant for this operation, so it extends with value zero at $s$. Equality of classes can be checked on the subgroup of index two by restriction and corestriction.

Assume this signed action lifts to the actual scalar lattice, graph of lengths $(2,2)$, metric, first digits and mark of `aone.tex`, with a degree-prime-to-three working field $k$ over which the two quadratic signs $\chi,\nu$ are independent. Use the first modules in the two grades
$$
 E_A=\nu,\qquad E_B=\chi\nu,\qquad
 P_B=\chi\oplus\nu^{\oplus2},\qquad
 P_A=1\oplus(\chi\nu)^{\oplus2}.
$$
These are the signs of C13/direct.md §1, with only one projected rotation character. The data have types
$$
 \alpha:\nu,\quad \beta:1,\quad y,b:\chi\nu,\quad
 \tau,\rho,\sigma=\tau+\rho:\chi.
$$
All cocycle computations can be made after restriction to the field of both signs and divided by the relevant local degree in the invariant sums. The scalar has no first-kernel torsion contribution on either side. The only global torsion row of the threefold is $t_e=(\sigma,-G^{-1}f\alpha)$ in grade $B$. Write $G_\alpha=(0,g\alpha)$. We take the diagonal metric to have unit reduction on the stated axes.

The matching formulas, with $\tau'$ the final scalar digit, remain
$$
 \begin{aligned}
 H&=-g\alpha+\lambda(fy-gY)+\lambda^2(fZ-gW),\\
 P_3&=(\lambda\beta+\lambda^2m,\ H-\lambda^2G^{-1}\eta_d),\\
 dY&=-\tau'\cup\alpha,\qquad dZ=-\tau'\cup y,\\
 dm&=C_0-\tau'\cup\beta,\qquad
 C_0=-\rho\cup\beta+b\cup\alpha+\alpha\cup y.
 \end{aligned}
$$
Here $Y$ has type $\chi\nu$, $Z$ type $\nu$ and $m$ type $\chi$. The sign on $\beta$ places it outside the scalar group under consideration. Its middle test remains necessary.

## 4. A simultaneous linear construction

Use the recorded local sums $U_1,U_\nu$ of the ordinary and $\nu$-valued degree-one spaces, with Tate dual sums $U_1^*,U_\nu^*$ of types $\chi,\chi\nu$. Assume the two relaxed global images $H_i,J_i$ are injective on the recorded set and $J_i=H_i^\perp$, as in C23/nu.md §1. The desired movements of these images are addressed below. Write $\mathcal F=\langle f,g\rangle$, $D\subset U_\nu$ for the scalar condition and $L\subset U_1^*\oplus\mathcal F U_\nu$ for the threefold grade-$B$ condition. Put
$$
 \begin{aligned}
 E_0&=\{m:(m,0)\in L\},\quad \Pi=\pi_{\mathcal F}L,\quad
 \Xi=\{v:(0,v)\in L\},\\
 T&=\pi_e L,\quad G_0=\pi_e(L\cap(U_1^*\oplus\mathcal F D)),\\
 P&=(\Pi+\mathcal F D)/\mathcal F D,\quad p=\dim P,\quad
 z=\dim\big(\mathcal F D/(\Pi\cap\mathcal F D)\big).
 \end{aligned}
$$
The middle of a lift of a plane vector is defined modulo $E_0$. Assume $\Xi\subseteq\mathcal F D$. The induced map $P\to T/G_0$ is an isomorphism. Surjectivity follows from projection, and for injectivity subtract a lift with the same middle and plane in $\mathcal F D$.

Assume the following simultaneous local data on one preliminary scalar.

* The mark has actual local comparisons through the required precision as above, with $\alpha\in D$, a specified $0\ne y\in D^\perp$, and both $t_e,G_\alpha$ locally present. At split-$\chi$ places with $\alpha=0$ and $y\ne0$ take $Y=0$, or assume the common frame adjustment of §7 is locally permitted. Assume $\beta\cup\alpha=0$ locally everywhere. This follows at split-sign sites where both belong to the same first scalar space. At auxiliary sites below $\beta=0$.
* We have $\sigma\in G_0\setminus E_0$, $\tau\notin T$, and $\beta$ kills $G_0$. Orthogonality of $\beta$ with $\tau,\rho$ and of $\alpha$ with $b$ is required in the global sums, as follows by reciprocity for these fixed characters. If $b\ne0$ require $b\notin D^\perp$. Split direct sites with $\alpha=\beta=0$, $\tau$ ramified, $y=0$ and $\rho$ or $b$ unramified nonzero provide the latter two transversality conditions. Require the relevant nonzero independent characters for these uses.
* The two readings $fy,gy$ on $P$ have rank $q=2$ or $1$, with $gy$ nonzero. They are well defined since $y$ annihilates $D$. Put $P_0=\ker(fy,gy)$. Initially take $z=0$. The extension to $z=1$ is below. Require $\beta$ to read nontrivially on $P_0$ through the middle isomorphism.
* Use global indices $d_E=\dim A_E-\dim B_E=0$ and $d_B=\dim B_P-\dim A_P=2$ if $q=2$, or $0$ if $q=1$. The latter variant requires the extra private-pair hypotheses of §6.

Choose $H_\nu$ as $\langle\alpha\rangle$ plus a section over $\ker y\subset U_\nu/D$, so $\dim H_\nu=\dim U_\nu-\dim D$ as required. The section can be made to annihilate $b$ by adding vectors of $D$ since $b|_D\ne0$ when present. Consequently
$$
                  A_E=\langle\alpha\rangle,\qquad B_E=\langle y\rangle .
$$
The plane intersection $\Pi\cap\mathcal F H_\nu$ maps onto $P_0$ with kernel $\mathcal F\langle\alpha\rangle$ when $z=0$.

For $z=1$ assume a single missing coordinate on a direct $f$ or $g$ donor with $\alpha=\beta=y=0$. For each input in $P_0$ take both section lifts. Their difference from any lift in $\Pi$, modulo $\Pi\cap\mathcal F D$, is a linear map to the one-dimensional missing space. Require a choice of section making this map onto, with $\beta$ still nonzero on the kernel $K_0$. For $z=0$ write $K_0=P_0$. The plane intersection now has image $K_0$ of dimension $p-q-z$ with the same kernel. A sufficient construction uses a difference on two additional identical active copies of §5. Their two projected scalar coordinates are the same scalar input up to nonzero factors. Prescribe the donor coordinate of its section to hit the missing axis, and zero on the separate $\beta$ witness. A separate direct $D$-coordinate pays any $b$ constraint without affecting the donor. The coordinates are independent by disjoint support.

On the ordinary side
$$
 \dim H_1=\dim E_0+p-z-d_B,\qquad
 \mathcal U=H_1\cap E_0^\perp .
$$
Indeed $\dim L=\dim E_0+2\dim D+p-z$ and $d_B=\dim L-\dim H_1-2(\dim U_\nu-\dim H_\nu)$. Start $\mathcal U$ with $\beta$ and complete its restriction on $K_0$ to a dual basis by tests killing $G_0$. Extend the tests from $T$ to annihilate $\tau$, possible since $\tau\notin T$. They then kill $\rho=\sigma-\tau$ as well. If $q=1$ add one private $\mu$ killing $T,\tau$, independent by its direct coordinates. This gives exactly $\dim H_1-\dim E_0$ tests in both cases. Complete $H_1$ by lifting a basis of $E_0^*$ while killing $\tau,\rho$, possible since $\langle\tau,\rho\rangle\cap E_0=0$. Thus $J_1\cap E_0=0$.

A plane vector in $\Pi\cap\mathcal F H_\nu$ lifts globally precisely when the middle cost vanishes on $\mathcal U$, since $\mathcal U^\perp=J_1+E_0$. The tests kill every nonzero input in $K_0$, and all remaining planes lift uniquely by the two specified rows. Hence in both cases
$$
                       B_P=\langle t_e,G_\alpha\rangle.
$$
When $q=2$ the index gives $A_P=0$. When $q=1$ write $f y+c g y$ for the unique relation, normalized using $gy\ne0$. Then
$$
           A_P=\langle v=(0,(f+cg)y),\ (\mu,0)\rangle .
$$
The first row annihilates $\Pi$, since the relation holds on $P$ and $y$ kills $D$. The second annihilates $T$. Independence and the index prove equality.

## 5. Two local choices at an active place

Use the split rank-one tame place of C29/exceptional.md §1. Here $\alpha=\rho=\tau=0$, $\beta\ne0$ is unramified, and the inertia image has isotropic generator $z_*=(z_e,z_f,z_g)$ with all entries units. The first condition is $z_*^\perp$ on the unramified line plus $z_*$ on the ramified line. Thus $E_0=0$, $G_0$ is the unramified line, the extra plane input has direction $(z_f,z_g)$, and $\beta$ detects its ramified middle.

On one copy take $y=-(z_e/z_f)\beta$ and $Y=W=0$. This supplies a nonzero $gy$ reading. On a second copy take $y=0$, $Y=(z_e/z_g)\beta$ and $Z=W=0$. Its projected input lies in $P_0$ and supplies the $\beta$ witness. Both local Kummer towers are obtained in that reference by choosing an integral vector fixed by inertia and applying the rational inverse of Frobenius minus one. The second choice is also available with the first division over $\alpha=0$ ordered to give the designated $Y$.

A split tame coupled place with $\alpha$ ramified gives $\sigma\notin E_0$ by the ramified middle relation. If $y$ is nonzero there, it supplies a nonzero $fy$ reading with zero $gy$ reading, hence $q=2$. Where the two sign choices of C29/tame.md are available the formula $y(I)/t=r-b(I)/t$, $r=\beta(I)/\alpha(I)$, permits this whenever $r\ne0$ or $b(I)\ne0$. These are sufficient local witnesses. The unsigned argument of C29/independence.md that two **ordinary rational** cubic characters cannot both be unramified outside three cannot simply be reused for $\alpha$ of type $\nu$.

## 6. Proposed arithmetic realization and the beta test

The following steps assume the class-group, approximation, Chebotarev, local torsion, duality and finite cochain hypotheses of the cited arguments. All fresh sites are good and away from three before changing the scalar. Throughout, $\tau,\rho$ have their required independence by a direct place with $\tau$ ramified and $\rho$ unramified nonzero.

**First choose the $\nu$ graph.** Use C23/nu.md §1 with $\alpha$ retained in the $\nu$ group, $b$ retained in the $\chi\nu$ group and $\beta,\rho$ retained on the ordinary pair. At the split switch prime the ordinary additive evaluation is zero and the new $\nu$ evaluation kills $\alpha$. Thus both line characters vanish. At the correcting prime of signs $(\chi,\nu)=(+,-)$ one prescribes $\beta=0$ and takes the pure involution $s$. The same determinant-one calculation there freezes the ordinary pair. Each new split site has the three common lines, and on each $\nu$-negative correcting site the scalar and plane cohomologies vanish. The first set of choices globalizes the desired local values of $y$. Where a new local $y$ is a multiple of the common scalar line, use the corresponding divided $f$ torsion with its actual middle correction and $Y=W=0$. These sites do not add projected inputs or missing coordinates.

**An auxiliary switch with prescribed $y$ change.** The test for $\beta$ uses $z_\beta=-\beta^2/2$, $d\Theta_\beta=\beta\cup C_0$ and the sum of invariants of
$$
  \Theta_\beta+z_\beta\cup\tau+\beta\cup\big(m_v-(\tau\beta)\big).
$$
Choose $d\kappa_0=\beta\cup\alpha$ over the old set, possible by local exactness and degree-two injection. Its coefficient is $\nu$. Choose a prime $r$ split in both signs killing the full old ordinary and $\nu$ additive spaces and $\rho,b$, with $\tau(r)=y(r)=1$. The nonzero $y$ and $b$ are independent when $b\ne0$ by the $D$ restriction. Poitou–Tate gives a $\chi$ switch $\xi_r$ and a $\chi\nu$ character $W_r^*$, each of residue one at $r$, zero at the old places, unramified elsewhere.

Use a second prime $t$ with signs $(+,-)$ and pure line involution, zero old ordinary additive readings, $\tau(t)=\rho(t)=0$, $\xi_r(t)=1$. As in C23/nu.md §1 equations (2)–(3), prescribe the unramified reading $\xi_t(r)=l$ of a $\chi$ switch at $t$, zero at the old places. The extra reading is paid by the ordinary additive character privately ramified at $r$ in the Poitou–Tate test. Set $\tau'=\tau+\xi_r+\xi_t$ and choose $l$ so that
$$
                     \tau'_r=(W_r^*)_r+y_r .
$$
Here the previous $y_r$ is a nonzero unramified character. The ordinary additive residues $a,d$ at $r,t$ obey $(1+l)a-d=0$ and $-la+d=0$. Hence both vanish, and the dual ordinary image is unchanged with injective localization. At $t$ both $\nu$-pair groups vanish. At $r$, pairing a new $\nu$ additive class against $W_r^*$ forces residue zero, because the two local lines of $\tau'$ and $W_r^*$ are distinct. The old $\nu$ additive classes all satisfy the new conditions. On the dual side a new class zero at the old set is a multiple of $W_r^*$ and hence zero, by the same distinctness. Thus the first spaces on the recorded set are unchanged, and $y'=y+W_r^*$ is the continuation. New local comparisons use the $f$ torsion at $r$ and zero at $t$.

Now $C_0$ changes by $\alpha\cup W_r^*$, so update $\Theta_\beta$ by $\kappa_0\cup W_r^*$. The old comparison is unchanged in compatible coordinates over the sign field. At $t$ the new term vanishes on the sign extension, and $\beta$ vanishes at both sites. At $r$ the change in the invariant sum is a fixed unit times $\kappa_0(r)$. Before realizing $r$, a positive commutator dual to $\beta,\alpha$ sets this reading arbitrarily by the differential of $\kappa_0$. It preserves all elementary data and the line readings. This pays the beta test. Rename the continued characters.

**Extra private sites for $q=1$.** Now freeze $y$. Choose an old primitive $d\kappa_1=\alpha\cup y$ of type $\chi$ by local scalar duality. Insert two direct split sites in succession by the same $r,t$ construction, this time taking $y(r)=b(r)=0$, $\tau(r)=\rho(r)=1$ before the switch. Require again zero old ordinary and $\nu$ additive readings. Use the freedom in $l$ to make $\tau'_r$ independent of $(W_r^*)_r$. The ordinary residue determinant stays nonzero also for the middle, because $\sigma(r)=2$ before switching. The character $y$ remains literal. The new local $\sigma,\tau$ lines differ, and the mark can use all zero comparisons. Set $\mu$ to opposite normalized multiples of the two $\sigma$ lines, zero elsewhere on the recorded set, so that it kills $T,\tau,\rho$. The normalizations use the nonzero local pairings of $\rho$ against $\tau$. Its pairing with $\kappa_1$ on these two sites can be made nonzero by prescribing their readings independently with the positive commutator dual to $\alpha,y$. The adjustment leaves the elementary evaluations unchanged.

**Choose the ordinary graph last.** Put all the new sites into the recorded set. Use `grassmann:formula` with signs $(+,-)$ at every exchange place, retaining $\beta$ and $\rho$. Killing $\beta$ is essential here since it is an ordinary quotient of the line group. An arbitrary ordinary evaluation killing $\beta$ and a compatible $\chi$ evaluation can be taken on the pure involution since the remaining line coordinate has type $\nu$. The $\nu$ pair is invisible at these primes. In the private variant require the representatives also to have $\alpha=y=\kappa_1=0$. This is possible by the distinct signs on the elementary coordinates and the commutator just used, which does not affect the ordinary, $\chi$ or privately ramified additive readings. The ordinary graph thus gives the requested global $\mu$ when needed. Every later change preserves the beta gauge since $y$ is fixed and $\beta$ is zero at the new sites.

For the private variant use a global second trial over $v$ of the form
$$
               (\lambda\kappa_1,(f+cg)(y+\lambda Z)).
$$
The differential is correct by the first action on the threefold, with the metric normalization of §3. Here $Z$ is the actual second letter on the final scalar. Against $(\mu,0)$ only the middle matters. At the two private sites $y=0$ and the local $Z$ lies on the common scalar plane lines, so one can take zero local second middle. At ordinary exchange sites $\kappa_1$ has zero reading and plane cohomology vanishes. At final sites $\mu$ vanishes. Hence the primary entry is a unit times the designated private difference. This is the only primary entry needed on this two-dimensional $A_P$.

## 7. Terminal operation and the local gauges

Use the nonnormal cubic $L_\alpha$ defined by the affine action $j\mapsto\alpha+\nu j$, ordering the first division of the $\alpha$ point as in C23/nu.md §2 and `middleaxis:ordered`. The model has $Y_0^2=X_0^3+D_0t^2$, $D_0\in-3d_\nu k^{\times2}$ for $d_\nu$ representing $\nu$, and the scalar is obtained from a trace-zero vector by $t=-D_0\operatorname{Nm}(w)/2$. Assume the ordered norm prime input of `normprimes:product` with the required approximations and simultaneous Frobenius data.

At $o,p,q'$ take the signs $(+,-)$ of C23/nu.md §§3–4 and the ordinary controls of `frozen:split`. Here $q'$ denotes a terminal prime, distinct from the rank $q$. Use an order-two lift at $o$. At $p,q'$ kill all old ordinary additive readings, in particular $\beta$ and the middle tests. At $p$ detect $\tau$ while killing $\rho$. Require the old $\chi$ readings zero at $q'$ and the mutually compatible private $X_o,Y_o$ readings of that lemma. In $G_{L_\alpha}$ take representatives with $\alpha=0$, so their line component is pure $s$. The only ordinary order-three line quotient is $\beta$. Its required total is zero by the same reciprocity against the parameter ratio minus $Y_o$ as for the other ordinary additive characters. There is no Heisenberg center to prescribe. Both sign totals are available by the base scalings of C23/nu.md §4. The remaining $\chi$ readings can be corrected by commutators with a sign lift in $G_{L_\alpha}$. All later changes below belong to the commutator subgroup over $L_\alpha$.

At such good sites the $\nu,\chi\nu$ cohomologies vanish at the first level and hence through every scalar length by the exact filtration. The middle conditions are the ordinary $\tau'+\rho$ lines. The threefold and scalar first groups persist by the ordinary frozen lemma and vanishing on the other pair. Compute local cochain invariants by restriction to the quadratic sign extension and division by two. All unramified $\nu,\chi\nu$ characters vanish there, and the mark is zero on the pure involution. Thus the fresh sites need no new prescribed scalar third digit.

The ordered $\alpha$ exhausts $A_E$. On the finite scalar obstruction group the first kernel in the opposite grade has dimension at most one. Since the first kernel on $A_E$ is zero, the opposite kernel equals the entire opposite three-torsion and has even dimension. It vanishes. Thus $y$ is genuine on this very twist. This is the one-dimensional parity argument.

**Matching $Z$.** The order fixes $Y$ and gives the required $W$ up to the usual local multiple of $\tau$ on the split sign field. Assume this ambiguity is harmless by local $g\tau$ purity or by the sign projection. In particular at the active copies $\tau=0$. The actual second $Z$ above $y$ differs from a prescribed local one by a scalar first class. Use the closed expression of `aone:gauge`
$$
 \Theta+z_0\cup\tau'
 +\mu\cup(m-(\tau'\beta))
 +a\cup(Y-(\tau'\alpha))
 +b'\cup(Z-(\tau'y)),
 \qquad
 dz_0=\mu\cup\beta+a\cup\alpha+b'\cup y,\quad
 d\Theta=\mu\cup C_0 .
$$
The coefficients of $\mu,a,b'$ are $1,\nu,\chi\nu$ respectively. The primitive $z_0$ has trivial coefficient.

First take $\mu=\Theta=0$. Use a basis of all tuples of local $b'$ cosets modulo $D^\perp$ annihilating the global $\alpha$ and also annihilating $y_v$ locally at split-$\chi$ sites where $\alpha_v=0$. They lift by Poitou–Tate, since $A_E$ consists of $\alpha$ alone. Their global lifts are independent modulo $\langle y\rangle$. At remaining split-$\chi$ sites choose $a_v$ to cancel the invariant of $b'_v\cup y_v$ against $\alpha_v$. At nonsplit-$\chi$ sites degree two in the trivial coefficient vanishes. A split pivot with $\alpha=0,y\ne0$ pays the sole global obstruction $y$ to lifting $a$ modulo $D$. A good split pivot with these readings may be recorded in advance by independence of the signs. The degree-two injection supplies $z_0$.

At the terminal representatives only $z_0\cup\tau'$ contributes. Its reading is $z_0(F^2)/2$ times the common residue factor, as in C23/nu.md §3. The factors of its differential vanish on the square, ensuring conjugacy invariance for the given representatives. Commute duals of the independent $b'$ and $y$ on the positive kernel of $\alpha$. Their signs differ from that of $\alpha$, so they retain independence there. These commutators vary the readings independently, preserving the abelian totals. The change doubles on squaring the representative since the coefficient of $z_0$ is trivial. Impose zero on the sums for the proposed local values.

Subtract the global reciprocity identity for the genuine cochains. The common annihilator is exactly a global multiple of $\alpha$ plus allowed local multiples of $y_v$ at the qualified split sites. Remove the former by a genuine point adjustment. At the latter sites apply a common change of frame $1+c\lambda$ to both lifts. It preserves $Y,W$ since $\alpha=Y=0$ there, and shifts $m$ by $c\beta$ as required. In the original unsigned positive-index construction this calculation leaves the whole scalar additive space, possibly including a forbidden $\gamma$. There is only $\alpha$ here.

**Matching $m$.** For $\mu=\beta$ the test has been paid by §6. For each other basis test in $\mathcal U$ set $b'=0$. At a split-$\chi$ place with $\alpha=0$ the divided local comparison has first row $(\beta,fy-gY)$, with its plane in $\mathcal F D$ since the two grades identify there. Hence $\beta_v\in G_{0,v}$, and $\mu_v\cup\beta_v$ has zero invariant since all chosen tests kill $G_0$ place by place. Elsewhere at split-$\chi$ places choose $a_v$ to cancel that invariant against $\alpha_v$. Use the same pivot to pay $y$, and choose $z_0,\Theta$ on the old set by the usual degree-two injection and degree-three vanishing. Positive commutators dual to $\mu$ modulo $\beta$ and to $\beta$ belong to the commutator subgroup over $L_\alpha$. They set these readings independently while preserving the $Z$ gauges. These choices and those of the preceding paragraph are made **before** the one terminal prime operation. Reciprocity and the ordinary middle Poitou–Tate test now give a global $m$ realizing the required local comparisons modulo the pure middle. This constructs $P_3$.

**Stopping.** Assume finiteness of the three-primary obstruction groups of both threefold grades on the final twist. The grade-$A$ primary radical on the obstruction group is zero, either because $A_P=0$ or by the private nonsingular entry in §6. With $K_i=D_i[\lambda]$ and $R_A=K_A\cap\lambda D_B$, one has $\dim D_B[3]=\dim K_B+\dim R_A$. Here $\dim K_B\le1$ since $t_e$ is genuine. Thus $D_B=0$ by alternating parity. Every grade-$B$ three-letter Selmer lift is genuine, with no fourth comparison required. Recombination and the Fano descent still require the exact integral graph and mark identifications in the paper.

## 8. Index schedules, checks and remaining gaps

With the signed modules of §3, the global invariant contributions to $(d_E,d_B)$ are $(0,-1)$. In a totally imaginary field of degree $N$ prime to three, if the original local packages split in both signs then the local contributions above three cancel the corresponding complex degrees by self-duality. Split tame sites cost zero. The following numerical schedules assume the local inputs cited, including the existence of compatible split packages and the degree conditions to realize one field disjoint from the fixed data.

* At a prime ramified in $\nu$ with rational residue characteristic $p\equiv-1\bmod3$, the toggle of C13/direct.md §3.1 gives $(0,+1)$ or $(0,0)$ after killing the cubic data by an odd-degree extension. Take four equal-degree odd copies, just one ramified scalar. Pad with split packages to a common degree divisible by four and prime to three. This gives $(0,0)$ in total. For rank two add one good $(\chi,\nu)=(-,-)$ increment $(+1,+3)$ and one $(-,+)$ decrement $(-1,-1)$, giving $(0,2)$. For rank one omit both.
* If $\nu$ splits at three and the ordered local donors are available, use two odd completions there as in C18/auxiliary.md §1. Take one with excess $-1$, degree $m=9$ or $27$ and scalar index $j$, and one neutral completion of `alocal:donors` with degree $27l$ for a large odd $l$ divisible by three. The latter has adjusted scalar contribution $l/2$. Choose $l$ modulo the needed power of two so that the sum of degrees fits the split packages. Then initially $d_E=j-m/2+l/2>0$, $d_B-d_E=-2$. Use two good $(-,-)$ increments for rank two or one such increment for rank one. Then use enough equal decrements to set $d_E=0$. A single raw missing $f$ or $g$ dimension at the first completion is handled by the section condition of §4. At this donor the mark and $y$ are zero, the ordered scalar $W$ ambiguity vanishes by the sign projection, and the $Z$ gauge applies.

At any new increment or decrement take the pure line involution or identity as appropriate, killing $\beta$ and the fixed cubic data after splitting signs. The initial scalar ray correction has an ordinary line constraint $\beta$, so one needs the imposed scalar prescriptions to have zero total pairing with $\beta$. Local annihilation by $\tau$ at the retained old sites and $\beta=0$ at the new ones suffice. The independence of the remaining characters and the required direct comparisons must be checked in each application.

I checked the finite block formulas in §2 in memory for $N=1,\ldots,8$. I also checked the rank-two linear construction by direct intersections in 15 finite models, with two coupled summands, three to seven active summands, three direct summands and either no donor or one missing $f$ or $g$ coordinate. The dimensions were $(\dim A_E,\dim B_E,\dim B_P,\dim A_P)=(1,1,2,0)$ with $\dim\mathcal U=p-2-z$. These tests concern linear algebra only.

The genuine open inputs include realization of this extra sign on an actual ordered lattice, the old local comparison and transversality hypotheses, existence of a suitable active place and a nonzero middle cost for $f\alpha$, the simultaneous arithmetic prime and switching hypotheses, and final finiteness. The index calculations are candidate schedules subject to those inputs. For the original full rational $A$ case, the conditional paired-point route in C14/branch-field.md §§1–7 and C15/paired.md §5 uses two genuine scalar points on a common twist and extra prime-value hypotheses. The independent-sign proposal here neither proves nor removes those hypotheses for that case.
