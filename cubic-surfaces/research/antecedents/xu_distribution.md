> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 10–278*

## 1. Setup over a single ground field

Let $K/\mathbb Q$ have degree prime to three and contain $\mu_3$, which may be adjoined at cost at most two. Fix a twist $A=J_{t_0}$ with $\eta\in\operatorname{Sel}_{\pi}(A/K)$, using [the full Fano module](../reductions/mastergeo.tex). Here $\sigma$ is the deck generator, $\pi=\sigma-1$, $\pi^2=-3\sigma$, and $M=A[\pi]$. A further Kummer character $\phi$ changes the action by $\sigma^\phi$. All sign conventions can instead be reversed together. This is the initial first local condition only. One can use the zero-quotient construction in [local-uniform.md](../termination/local-uniform.md) wherever its initial hypotheses have been established. No higher marked lift is assumed.

Identify $\mu_3$ additively with $\mathbf F_3$. The principal polarization and $\pi^\dagger=-\sigma^{-1}\pi$ give a perfect symmetric pairing $\beta$ on $M$ with values in $\mu_3$. The same first Kummer subspace serves for both duals since the two isogenies differ by a unit automorphism. The first Cassels–Tate pairing $C_A$ is the one associated with
$$
 0\longrightarrow M\longrightarrow A[\pi^2]\xrightarrow{\pi}M\longrightarrow0 .
$$
It is alternating under the principal polarization, since it is the pairing of the images in the ordinary Tate–Shafarevich group at the odd prime three. Its left radical consists of the classes lifting to the second Selmer group. See [Morgan–Smith, Definition 3.2 and §6.1](https://arxiv.org/pdf/2103.08530#page=12).

### The first pairing under an extra twist

Take a finite list of first Selmer cocycles $a,b,\ldots$ with values in $M$. Their paired cups vanish in $H^2(K,\mu_3)$ by local isotropy and Brauer reciprocity. Choose normalized continuous cochains
$$
 d z_{ab}=\beta(a\cup b).
$$
All relevant finite-valued cochains factor through finite quotients. Enlarge a fixed finite set $S$ containing the places at three, the places of bad reduction and all initial scalar ramification to include their ramification. We can also impose any fixed finite set of old local scalar conditions. Let $\phi$ be trivial at $S$. At every new ramified prime $v$, suppose the decomposition group acts trivially on $M$ and the selected cocycles vanish there literally. Then these classes remain in the first Selmer group of $A_\phi$. At other good places the unramified condition is unchanged. Up to a common choice of sign we have
$$
 C_{A_\phi}(a,b)-C_A(a,b)
    =\sum_{v\text{ new}}\operatorname{inv}_v(\phi_v\cup z_{ab,v}).
 \tag{1}
$$

Indeed lift $a$ as a cochain $f$ in $A[\pi^2]$ with $\pi f=a$, and choose local Kummer cocycle lifts $f_v$ of $a$. In the finite-module pairing a global primitive $h$ satisfies $dh=\beta(df\cup b)$ with coefficients in $\overline K^\times$. The local expression is $\beta((f-f_v)\cup b)-h$. The same cochain $f$ in the new module satisfies $d_\phi f=df+\phi\cup a$. Thus one takes $h_\phi=h-\phi\cup z_{ab}$. At old places choose the same local lift. At the new primes $b_v=0$. Elsewhere the difference is unramified, using unramified local lifts, and has zero invariant. This proves (1), including if the original lift had no global cocycle representative. The new restriction of each $z_{ab}$ is a character since both inputs vanish. In particular splitting the common finite field for these cochains preserves the entire displayed matrix.

## 2. Adding independent rows and selecting their pairings

**Proposition.** Fix any subspace $P\subseteq\operatorname{Sel}_\pi(A/K)$, including the entire old space if desired. For any $r\ge1$, any bilinear form on $P\times\mathbf F_3^r$ and any alternating form on $\mathbf F_3^r$, one scalar change, trivial at the old controls, gives an injection
$$
   P\oplus\mathbf F_3^r\ \longrightarrow\ \operatorname{Sel}_\pi(A_{\rm new}/K)
$$
identical on $P$, with the old pairing unchanged and the two other blocks equal to the prescribed forms. New ramification can be required to split in any initially fixed finite Galois extension.

### Independent full-image cocycles

Fix a finite Galois field $H/K$ splitting $A[\pi^2]$, the old cocycles and their $z_{ab}$, and containing any prescribed splitting field. Write $\Gamma=\operatorname{Gal}(H/K)$. Include all its ramification in the controls. The following paired-prime argument is a simpler variant of [the paired-prime construction](../reductions/affineswitch.tex). It requires no distribution statement about the diagonal residue symbols.

For each desired row $j$ and each basis vector $m$ of $M$ reserve a pair of primes of $H$ with principal generators $\alpha_i,\alpha_l$, above distinct completely split primes of $K$, also avoiding all previous rational residue characteristics. Arrange each generator to be a local cube over the old controls. Write $[x]_w$ for the unramified cubic Kummer reading of a unit at $w$, with the same Frobenius convention throughout. For a candidate generator of $w_i$ set
$$
 u_i(\gamma)=[\gamma\alpha_i]_{w_i},\qquad \gamma\ne1.
$$
The vector is symmetric under $\gamma\mapsto\gamma^{-1}$. This follows by reciprocity on $(\alpha_i,\gamma\alpha_i)$, with only $w_i,\gamma w_i$ contributing. Likewise two candidates at distinct base primes satisfy
$$
 [\gamma\alpha_l]_{w_i}=[\gamma^{-1}\alpha_i]_{w_l}.
$$
Choose candidates successively, requiring $[\gamma\alpha_l]_{w_i}=u_i(\gamma)$ for all earlier candidates for this pair and all $\gamma\ne1$. Require zero readings against every conjugate of primes already retained for other pairs, including $\gamma=1$ there. These are residue prescriptions on the new generator at distinct old primes. To realize them, take a ray class of a principal ideal with a generator in the prescribed unit classes and congruent to one at old controls. Choose a degree-one prime in this class by Chebotarev, then adjust its generator by the ray principal element. Because $H/K$ is Galois and the prime has absolute residue degree one, it lies over a split prime. After more candidates than possible vectors, keep a pair with $u_i=u_l$.

For such a pair put $\delta_{jm}=\alpha_i/\alpha_l$. At either chosen prime, every nonidentity conjugate of this ratio is a local cube by the equal readings. At every other retained prime all its conjugates are local cubes. Take
$$
 u=\prod_{j,m}N_{H/K}\delta_{jm},\qquad
 b_j=\sum_m\operatorname{Cor}_{H/K}(\kappa_{\delta_{jm}}\,m)\in H^1(K,M),
$$
where $\kappa$ is the cubic Kummer character. At a new base prime in row $j$ with label $m$, the restriction of $b_j$ is $\kappa_u m$ in the chosen orientation, and all other rows are zero. This follows by summing the conjugates in the local corestriction at a split prime. There is no factor $[H:K]$. Since the original $\pi^2$-torsion is split there, $\kappa_u m$ is a local Kummer on the new twist, obtained by dividing $m$ by $\pi$ and using the new action. At the controls the new classes are zero and elsewhere they are unramified. Thus $b_1,\ldots,b_r$ are Selmer classes on $A_{\kappa_u}$, while $P$ and its old pairings survive by (1). In particular
$$
   (b_1,\ldots,b_r)|_{G_H}:G_H\twoheadrightarrow M^r                 \tag{2}
$$
by the inertia values. This implies the required independence from $P$.

### A single prime for the remaining matrix

Use cocycles and $z_{ab}$ on this new twist for the enlarged list. Retain the old primitives for $P\times P$. Enlarge the old controls to include all present ramification. For $a\in P$ and $b=b_j$ consider the linear action on $\mathbf F_3\oplus M$
$$
 g(c,x)=\bigl(c-\beta(a(g),\rho(g)x),\ \rho(g)x\bigr),
$$
where $\rho$ acts on $M$. Then $(z_{ab},b)$ is a cocycle for this action by its differential. Use primitives linear in $a$. For $h\in G_H$ the action is trivial. For the commutator $[g,h]=ghg^{-1}h^{-1}$ the value of the cocycle is exactly
$$
  \bigl(-\beta(a(g),\rho(g)b(h)),\ (\rho(g)-1)b(h)\bigr).
$$
The commutator lies in $G_H$, so its readings add on products of these commutators. Moreover the old primitives vanish there.

Use (2) to make $b(h)$ any $x$ in just one row. Among sums with $\sum(\rho(g)-1)x=0$ the first coordinates span $P^\vee$. Indeed if $a\in P$ annihilated all such sums, the linear function $-\beta(a(g),\rho(g)x)$ on the direct sum of the input copies of $M$ would factor through $\sum(\rho(g)-1)x$. Extending the resulting functional to $M$ and using the perfect invariant pairing would make $a$ a coboundary. Thus every cross column can be assigned with total new cocycle reading zero. To correct the new-new block, take brackets of elements of $G_H$ with arbitrary $M^r$ readings. The primitive for $b_i,b_j$ on such a bracket is, up to sign,
$$
 \beta(b_i(h),b_j(h'))-\beta(b_i(h'),b_j(h)).
$$
This changes any single off-diagonal entry and leaves the cross columns and cocycles fixed. This proves that the product $g_*$ of the selected commutators can be given exactly the desired changes, with $\rho(g_*)=1$ and all displayed cocycles zero there.

Take a fresh prime with this Frobenius in the common finite quotient. Impose also triviality in the ray class field modulo cubes at all current controls. The conditions are compatible since $g_*$ is a product of commutators. The ray condition gives a scalar $u'$ locally a cube at the controls, of valuation one modulo three at the fresh prime and zero modulo three elsewhere. Indeed the class of the prime is a cube in the ray group, so correct its ideal by an ideal cube and take a ray generator. On the fresh decomposition group each primitive is unramified, and its cup with $\kappa_{u'}$ reads its Frobenius value up to a fixed nonzero normalization. Choosing the changes in that normalization gives the claimed matrix by (1). Conjugating $g_*$ does not change these readings since the relevant actions and cocycles are trivial at $g_*$. The final twist parameter is $t_0 u u'$.

**Consequence.** For $\eta\ne0$, one can give $\eta$ a nonzero pairing on a twist with every old local scalar preserved. Every such twist has a non-genuine mark. Conversely one can set every pairing against the new chosen rows to zero. This does not annul pairings with unlisted classes. In the construction, the individual sources for a row can themselves give further classes. No assertion of an exact new Selmer dimension follows from (2).


## 3. A prime variation retaining the matrix

Reset $A=J_t$ to any of the current twists, and $H/K$ to a finite Galois field splitting every displayed cocycle and cup primitive, the residual representation, and any other fixed data. Include all bad primes, all primes above three, all present scalar support and all fixed ramification in $S$. Decompose $A$ in the isogeny category with the deck action. Let $A_i$ be one representative of each distinct simple object for deck-commuting morphisms over $K$. No integral splitting at three is used. For real $h>0$ write
$$
 D_i(h,s)=h\,\frac{L'(A_{i,s}/K,1+h)}{L(A_{i,s}/K,1+h)},
$$
where $s$ is the extra cubic scalar and the prime denotes differentiation in the complex variable of $L$. At fixed $s$, the limit as $h\downarrow0$ is the ordinary nonnegative rank, by VII, the leading coefficient theorem (earlier note `7.tex#L155`). On components it is the corresponding representation multiplicity by VIII, the Artin twist theorem (earlier note `8.tex#L183`).

**Simultaneous shifted prescription.** Let $c_1,\ldots,c_l$ be distinct positive reals. Give arbitrary real targets $y_{ij}$ and tolerance $\epsilon>0$. For every sufficiently small fixed $h>0$, there is an extra scalar $s$ such that
$$
                 |D_i(c_jh,s)-y_{ij}|<\epsilon
                 \quad\text{for every }i,j.
                 \tag{3}
$$
The scalar is locally a cube on $S$, supported modulo cubes on just one additional prime splitting in $H/K$. Every previously displayed first class and pairing is unchanged. The new prime may be required to avoid any fixed finite set.

This is an existence assertion conditional on the prime estimates of VII. In particular it applies after deliberately arranging a nonzero pairing with the mark.

### The probability space and character tests

Use prime ideals $w$ of $H$ of absolute degree one with norm in $[Q,2Q]$, away from $S$. Give $w$ weight $(\log Nw)/Q$ times a fixed nonnegative smooth bump in $\log(Nw/Q)$ supported in the interior of the interval, taken nonzero. For each $w$ count, with that weight, every $\alpha\in H^\times/H^{\times3}$ locally trivial over $S$, having valuation one modulo three at $w$ and zero modulo three at every other prime. Normalize the resulting finite sum to mass one. Set $s=N_{H/K}\alpha$. Its extra ramification is at the single prime below $w$, which splits completely in $H/K$. By (1) it has precisely the required preservation properties.

For any fixed integer $a$ and fixed $B>0$, at any at most $a$ distinct primes $v\notin S$ of $K$ of norms $\le(\log Q)^B$, the unramified local cubic values of $s$ are jointly uniform up to error $O_{a,B,S,H}(Q^{-1/3})$ for each pattern. The constants here and below can depend on the fixed data. I give details because a qualitative Chebotarev theorem for each fixed list would not suffice.

Let $T$ be the places of $H$ over $S$ and the selected primes. The map
$$
 H^\times/H^{\times3}\longrightarrow
 \bigoplus_{z\in T} H_z^\times/H_z^{\times3}\ \oplus\
 \bigoplus_{z\notin T}\mathbf F_3
$$
uses local classes on $T$ and valuations elsewhere. Its kernel has bounded order, being contained in the group of classes with all valuations zero modulo three, an extension of a subgroup of the 3-torsion of the class group by units modulo cubes. Its cokernel is the idèle class group modulo cubes and the local units outside $T$, by weak approximation or the idèle description directly. This has bounded order for bounded $|T|$, via the ordinary class group and the bounded local unit quotients. It corresponds to an abelian extension of exponent three ramified only at $T$. Prescribing all local unit classes on the additional primes gives an admissible global $\alpha$ precisely when the prime $w$ has the specified inverse image in this quotient, with the same kernel multiplicity for every allowed pattern.

For that abelian quotient use the smooth Fourier estimate in VII, uniform estimate for twists of bounded order and inversion (earlier note `7.tex#L8044`), in particular lines 8196–8220. The base field is $H$ and the underlying test is the constant one. Every nontrivial character has no Tate constituent. The product of omitted rational primes has logarithm $O_{a,B}(\log\log Q)$ up to fixed data. The smooth error is $O(Q^{-1/2+\varepsilon'})$ for each nontrivial Fourier coefficient. Places of residue degree greater than one contribute $O_H(Q^{-1/2}\log Q)$ and can be dropped. The trivial coefficient stays bounded below by the prime ideal theorem, hence the probability space is nonempty for large $Q$. The common multiplicities and the common trivial coefficient cancel in the normalized comparison. Finally the norm on units in each unramified local extension is onto, including when its degree is divisible by three. The norm maps over distinct base primes use disjoint factors, proving the assertion.

### Passing from bounded tests to fixed shifted moments

For a good $v\notin S$ put $q=Nv$. Let $V_i^\pm$ be the two eigenspaces of $\sigma$ on a rational Tate module of $A_i$ after adjoining $\zeta_3$ to the coefficients. Use a fixed auxiliary prime away from three and omit its places in $S$. The eigenvalues on these pieces have modulus $\sqrt q$. Their traces are complex conjugate. Indeed the traces of $\sigma^a\operatorname{Frob}_v^b$ on the whole module are rational integers, as traces of endomorphisms of the good abelian variety, and the projections use the two conjugate characters of $\mu_3$. Their Frobenius polynomials are integral over $\mathbb Q(\zeta_3)$ by the same projection and integrality of the roots. Put
$$
 u_{i,v,m}=q^{-m/2}\operatorname{tr}(\operatorname{Frob}_v^m\mid V_i^+).
$$
Use the inverse cubic convention if necessary. For $v$ outside the new support the local contribution at $1+h$ is
$$
 -h\log q \sum_{m\ge1} q^{-m(1/2+h)}
       \bigl(u_{i,v,m}\xi_v^m+\overline{u_{i,v,m}}\xi_v^{-m}\bigr),
 \tag{4}
$$
where $\xi_v$ is the cubic reading of $s$ at $v$. At the single new ramified prime the good original module has no invariants after twisting, so its contribution vanishes.

For any fixed finite set of positive shifts, all joint moments as $Q\to\infty$ coincide in the limit with the moments of (4) summed with **independent uniform** cubic readings outside $S$ and the fixed old factors on $S$. The $m\ge2$ series is absolutely convergent for each such shift. For $m=1$, use the uniform bounded-order twist lemma of VII (earlier note `7.tex#L8044`) with $W=V_i^\pm$, of weight one and without a Tate summand even after twisting. At scale $X$, a smooth dyadic block of (4) is bounded by
$$
                O_h(X^{-h+\varepsilon'})
                \quad\text{when }\log R\le X^\beta.
$$
Indeed the weight in that lemma is $\log q/q$ times the normalized trace. Multiply by $X^{1/2-h}$ and incorporate the fixed function $e^{(1/2-h)\log(q/X)}$ in the bump. Take $\varepsilon'$ smaller than half the least shift. The new ramification involves only one underlying rational prime and $\log R=O(\log Q)$. If the lemma omits all places over that rational prime, the remaining unramified places above it cost $O_{K,h}((\log Q)Q^{-1/2-h})$. Choose a sufficiently large fixed $B$. The smooth dyadic tail past $(\log Q)^B$ tends uniformly to zero on this family. At fixed twist the smooth sum represents the actual logarithmic derivative, by the Euler product in its absolute range and locally uniform continuation, as in VII, from cancellation to nonvanishing (earlier note `7.tex#L1490`). Equivalently, for locally uniform convergence use the lemma on a fixed compact family of smooth tests. The pointwise bounds extend to such a family by the uniform boundedness principle with the twist fixed.

For the remaining finite sum, expand any fixed mixed moment of order $a$. It uses at most $a$ distinct primes in each term. The total error from the preceding pattern estimate is $Q^{-1/3}(\log Q)^{O_{a,B}(1)}$. In the independent model the $m=1$ terms are centered and square summable, and have tails tending to zero in every fixed moment by independence and bounded summands. The same gives bounded moments of the finite sums. Thus the uniform tail estimate suffices also after raising to powers, by Hölder's inequality. This proves the asserted moment transfer. The independent model at fixed shifts has exponential moments of every real linear combination by the bounded independent summand estimate, so the joint laws converge as well.

### The noncommuting limits

Let $d_{ii'}=\dim_{\mathbb Q}\operatorname{Hom}_{K,\sigma}^0(A_i,A_{i'})$. This is diagonal with strictly positive diagonal entries on the chosen list. In the independent model the $m=2$ terms are centered because the characters have order three. Their total variance is $O(h^2)$ by square summability. All $m\ge3$ and the finitely many old factors contribute $O(h)$ in absolute value. For $m=1$ the local covariance before weighting is
$$
 a_{ii',v}=u_{i,v,1}\overline{u_{i',v,1}}+
                 \overline{u_{i,v,1}}u_{i',v,1}.
$$
For real $z>0$ near zero one has
$$
  \sum_{v\notin S} a_{ii',v}q^{-1-z}
      = d_{ii'}\log(1/z)+f_{ii'}(z)
$$
with $f_{ii'}$ analytic at zero. Apply VII, Pole and Tate multiplicity (earlier note `7.tex#L6023`) to the weight-two tensor $V_i^+\otimes V_{i'}^-\oplus V_i^-\otimes V_{i'}^+$. The terms with exponent at least two are analytic here. A deck-invariant polarization identifies the Tate multiplicity with the dimension of the deck-commuting homomorphisms by Faltings, as in VII, Prime moments (earlier note `7.tex#L7637`). This argument keeps both conjugate pieces, even when there are geometric homomorphisms that do not commute with the deck action.

Differentiate twice and use $z=(c_j+c_k)h$. The limiting covariance matrix in the order $Q\to\infty$ first and then $h\downarrow0$ is
$$
 \boxed{\quad d_{ii'}\frac{c_jc_k}{(c_j+c_k)^2}.\quad}                \tag{5}
$$
The mean tends to zero. The sum of absolute third moments of the independent first-power terms is $O(h^3\sum_v(\log q)^3q^{-3/2})=O(h^3)$. The characteristic function expansion therefore gives the centered Gaussian limit for every real linear combination. The matrix in (5) is positive definite. In each block it is a positive multiple of the Gram matrix of the functions $c_j e^{-c_j x}$ with measure $x\,dx$ on $x>0$. The functions are linearly independent. Every open box of targets has positive Gaussian measure. The two successive limit statements now prove the finite existence assertion (3), without any diagonal rate.

In the reverse order, holding $Q$ fixed first, VII gives only nonnegative integral ranks in each coordinate, constant across the different $c_j$. In particular no limit in that order can assign positive mass to a box of strictly negative coordinates. This proves that the exchange of limits fails. Even arbitrarily many fixed simultaneous readings near the center can be prescribed to imitate a chosen rank vector on a twist with a certified nonzero obstruction against the mark.


## 4. Bounding the whole second-lift space

Here is a strengthening of §2 in which one controls the omitted rows. Retain the field $K$ containing $\mu_3$ and assume the image $\rho(G_K)$ on $M$ is a three-group. This can always be secured beforehand by taking the field of a Sylow three-subgroup, of degree prime to three. This can change Selmer dimensions, so compute the old space over the actual new ground field.

Let $P=\operatorname{Sel}_\pi(A/K)$ be the **entire** initial space, let $d=\dim M$, let $\mathcal A\subseteq\operatorname{End}_{\mathbf F_3}(M)$ be the span of the residual Galois image, and write $a(g)$ for the evaluation on a chosen linear set of cocycle representatives of $P$. Thus $a(g)\in\operatorname{Hom}(P,M)$. Define
$$
 \mathscr W=\left\{\sum_j U_j a(g_j)\ :\
       U_j\in\mathcal A,\quad\sum_j U_j(\rho(g_j)-1)=0\right\}.
 \tag{6}
$$
All sums are finite. Changing representatives does not change (6). This space is computed on a finite group. For a subspace $\mathscr V\subseteq\operatorname{Hom}(P,M)$ let $\mathcal B(\mathscr V)$ be the span of
$$
   B_{X,Y}(a,b)=\beta(Xa,Yb)-\beta(Ya,Xb),
                  \qquad X,Y\in\mathscr V .
$$

**First bound.** For any $\Omega\in\mathcal B(\mathscr W)$ there is one scalar change preserving all original first Selmer classes and their original pairings, with
$$
    \dim\operatorname{rad} C_{\rm new}
                  \ \le\ d+\operatorname{corank}(C_A+\Omega).
    \tag{7}
$$
Here $C_A+\Omega$ is the Schur complement after eliminating new rows. It need not equal the pairing restricted to $P$, and (7) alone does not put the literal mark in the radical.

**Bound preserving a second marked lift.** Suppose $\eta\in P$ has a second Selmer lift on $A$. Take $L/K$ finite Galois splitting $A[\pi^2]$, the cocycle $\eta$ and that lifted cocycle, and any initial fixed data to be split. Define
$$
 \mathscr W_L=\operatorname{span}\{U a(g):U\in\mathcal A,\ g\in G_L\}
      \ \subseteq\mathscr W .
$$
Then for any $\Omega\in\mathcal B(\mathscr W_L)$ there is a twist on which the literal mark still has a second lift and
$$
   \dim\operatorname{rad} C_{\rm new}
           \ \le\ k_\eta+\operatorname{corank}(C_A+\Omega).
   \tag{8}
$$
One may always use $k_\eta=d$. A smaller finite choice is as follows. In $\mathbf F_3[\operatorname{Gal}(L/K)]$ choose any element $D$ fixed by inversion, of augmentation zero, annihilating some vector $(1,w)$ of the affine representation
$$
   \widetilde\rho(g)(c,x)=(c,\rho(g)x+c\eta(g)).
$$
Take $k_\eta=\dim\ker \rho(D)$ and minimize over such $D$ if desired. Zero is allowed. In (7) and (8), the torsion Kummer space on the final twist has dimension $\dim M^{G_K}$ and is disjoint from the original $P$, since the original classes are unramified at all the fresh primes and each nonzero new torsion Kummer has nonzero inertia there. Every prime of fresh support is split in the original residual data. All assertions use the full first module.

### Exact first Selmer growth from paired primes

Choose $H$ as in §2 splitting all of $P$ and its cup primitives, and also $A[\pi^3]$. For (8) include $L$. Prepare $N$ pairs as in §2 with the extra prescription below. For each pair retain the entire copy
$$
 b_i(x)=\operatorname{Cor}_{H/K}(\kappa_{\delta_i}\,x),
           \qquad x\in M,
$$
with $\delta_i$ the ratio of its two generators. Set $\phi=\kappa_{\prod_i N_{H/K}\delta_i}$. At a candidate prime let $U=\sum_{\gamma\ne1}u_i(\gamma)\gamma$ in the group algebra. In prescribing the later cross reading against this candidate, prescribe the identity coefficient $\tau$ as well so that $\operatorname{aug}(U)+\tau\ne0$. Reciprocity retains this after matching the two candidates. As before all cross readings between different retained pairs are zero.

Then the first Selmer space on $A_\phi$ is exactly
$$
                         P\oplus M^N .                            \tag{9}
$$
To check this, subtract the individual prime sources with coefficients the residues of any proposed class. They have zero localization at the old controls and are unramified away from their own primes. The remainder is an old Selmer class, necessarily zero locally on all selected primes since $H$ splits those cocycles. At the two new primes of a pair the Frobenius matrix of the two sources is
$$
 \begin{pmatrix}
  \rho(U)+c_1 I & \rho(U)+\tau I\\
  \rho(U)+\tau I & \rho(U)+c_2 I
 \end{pmatrix},
$$
with the two unspecified diagonal scalar readings depending on Frobenius lifts. The local Kummer image is $\phi_v M$. Indeed the twisted local three-primary torsion is precisely $M$ by good reduction before twisting and inertia acting by $\sigma^{\pm1}$, and the original $\pi^2$-torsion is split. Local points modulo $\pi$ are supplied by this primary torsion. The Frobenius graph for residues $x_1,x_2$ therefore requires
$$
                      (\rho(U)+\tau I)(x_1+x_2)=0.
$$
The matrix is invertible since the augmentation ideal of a finite three-group over $\mathbf F_3$ is nilpotent, applied after projecting the group ring to the actual residual image. Thus the residues are opposite and give exactly one copy per pair as claimed.

### The old to new columns

Write $b_i(x)(g)=B_i(g)x$ with $B_i(g)\in\mathcal A$. This follows by taking the corestriction on the cochain level, using the same coset representatives for every $x$. It gives $B_i(gh)=B_i(g)+\rho(g)B_i(h)$. Inertia at the distinguished prime has reading $I$ and at its conjugates the readings are $\rho(\gamma)$ over $G_H$. Hence the joint reading of $(B_i)_i$ on $G_H$ fills $\mathcal A^N$.

In fact the cross pairing between $P$ and every $b_i(M)$ at this stage is zero. For a fixed $a\in P$ use the extension with action
$$
       g(c,x)=(c-\beta(a(g),\rho(g)x),\rho(g)x).
$$
Corestrict the Kummer character of $\delta_i$ times $(0,x)$ from $H$. The second coordinate is $b_i(x)$ and the first is a primitive $z$ of $\beta(a\cup b_i(x))$. At either prime of the pair the only nonzero contribution on the split decomposition group is from the identity orientation, so $z=0$ there. It vanishes at every other fresh prime as well. A primitive of the reversed cup is $-z-\beta(a(g),b_i(x)(g))$ by the pointwise product rule. It too vanishes at the new primes. For the Cassels–Tate calculation take $b_i(x)$ as the first argument. Lift it by the old global cocycle $f_i(x)=\operatorname{Cor}(\kappa_{\delta_i}\,\widetilde x)$ with $\pi\widetilde x=x$ in $A[\pi^2]$. On the new twist its differential is $\phi\cup b_i(x)$, so the global primitive is minus $\phi$ cupped with the reversed primitive. At the old controls $\phi=0$ and $f_i(x)$ is locally a coboundary. At the fresh primes $a$ and the reversed primitive are zero. Everywhere else all terms are unramified. This proves the vanishing.

For a further scalar change as in (1), use products of commutators $[g,h]$ with $h\in G_H$. As in §2 require total packet reading zero. The possible cross columns are exactly
$$
    (a,x)\longmapsto\beta(Xa,x),\qquad X\in\mathscr W,
$$
independently for each packet. In fact one term contributes $-\beta(a(g),\rho(g)U x)$, where $U=B_i(h)$, with constraint $\sum(\rho(g)-1)U=0$. Moving the operators to the other slot replaces this by $U^\dagger a(g^{-1})$ and gives the constraint in (6), since $\rho(g)^\dagger=\rho(g^{-1})$. Taking $g\in G_L$ suffices for every $X\in\mathscr W_L$. Such commutators are trivial on $H$, and in the second case lie in the commutator subgroup of $G_L$.

### The matrix between packets

Every block of the pairing on the new copies of $M$ is of the form $(x,y)\mapsto\beta(x,U y)$ with $U\in\mathcal A$, even before the final adjustment. To see this use $f_i(x)$ as above. The cochain $\beta(b_i(x)\cup b_j(y))$ has values as a bilinear function of $x,y$ in the indicated subspace of forms, since $\mathcal A$ is closed under adjoint. Its global primitive can be taken in the same subspace by linear projection. The corresponding global primitive in the Cassels–Tate calculation is minus $\phi$ cupped with it. At the old controls the lift $f_i$ is locally trivial. At good unramified places the lift difference can be taken unramified, so only the global primitive can contribute. At a fresh prime of packet $i$ one has $f_i(x)=\phi_v\widetilde x$ on the decomposition group. A local Kummer lift from dividing $x$ by $\pi^2$ differs from this by $\binom{\phi_v}{2}x$, since $A[\pi^3]$ was split there. All other packets are zero there. Thus the remaining local terms use a scalar multiple of $\beta$, proving the assertion.

Brackets inside $G_H$ now allow correction of all these blocks. The choices for $B_i(h)$ and $B_j(h')$ yield the forms with coefficients $U^\dagger V$ between distinct packets and $U^\dagger V-V^\dagger U$ within one packet. Taking $U=I$ gives the entire algebra between distinct packets and its entire skew-adjoint part on each diagonal, since two is invertible. These changes preserve the already chosen cross columns and the old matrix.

### Elimination and the last support

Write $\Omega$ as a sum of $B_{X,Y}$ and take $N$ even, with two packets per summand, allowing unused pairs. Give these two columns the values $X,Y$, with signs adjusted if needed, and give their internal alternating block off-diagonal entries $\beta,-\beta$ and zero diagonal. Set the other internal couplings to zero. Elementary elimination of this nonsingular block adds the specified $\Omega$ to the old form. For (7), the last prime in §2 realizes all changes at once. Every class in (9) survives with the prescribed matrix. A new Selmer class with zero residue at the last prime comes from (9), so at most $d$ dimensions have been added. For a bilinear form on a space and a subspace of codimension $k$, the radical dimension on the whole space is at most the radical dimension on the subspace plus $k$. This proves (7).

For (8), let $g_*$ be the desired product of commutators in $G_L$. Take two last primes split in $L$ with the same prescribed Frobenius $g_*$ on the finite cochains, choosing its reading to be half the desired change. Work with principal generators over $L$ locally cubes at all old controls including the packet primes. The Frobenius prescription over $L$ is compatible with every ray requirement since $g_*$ is in the commutator subgroup of $G_L$. Impose the prescription simultaneously with selecting and matching candidates, as follows.

Use the **product** of the two generators in place of their ratio. For the common self vector $U$ in the group ring of $\operatorname{Gal}(L/K)$ prescribe the within-pair cross vector
$$
                       -U+D+\tau I
$$
where $I$ here denotes the identity group element. At each earlier candidate one knows its self vector, so this prescription can be made before the final matching. The symmetry of $D$ ensures reciprocity. Choose $\tau$ so the augmentation of $U-\tau I$ is nonzero. The same graph calculation as for (9) gives $\rho(D)$ on the equal-residue summand and $2\rho(U-\tau I)-\rho(D)$ on the opposite-residue summand. The latter is invertible by its augmentation. The original $\pi^2$-torsion for this step, that of $A_\phi$, is split here since $g_*$ acts trivially on $A[\pi^2]$ and kills the scalar character $\phi$. Every class in (9) is zero on both new decomposition groups by the construction of $g_*$. The same residue subtraction thus adds exactly $k_\eta$ dimensions. Equation (1) realizes the prescribed pairings on (9).

It remains to check the literal second lift. For a scalar change $\psi$ from a norm generator $\delta$ over a field splitting $\eta,M$, corestrict $\kappa_\delta(1,w)$ in the affine module of $\widetilde\rho$, writing the result as $(\psi,U')$. If $f$ lifts $\eta$ to the second layer, replace $f$ by
$$
                   f+\psi(g)\eta(g)-U'(g).
$$
Indeed $dU'=-\eta\cup\psi$ and the correction has differential $-\psi\cup\eta$. At old controls the corestriction is locally a coboundary and $\psi=0$. The second component is therefore a coboundary plus a scalar multiple of the first local Kummer $\eta$, permissible in the bottom layer. Away from the support and controls use unramified lifts. For the original packets use $w=0$ and the split field $H$. Their cross cancellations give $U'=0$ at the packet primes. On $G_L$ the resulting lifted cocycle restricts to an additive map because $\rho,\eta$ and the original second action are trivial there and the correction is in the bottom layer. Thus it vanishes on $g_*$. For the last pair use the chosen $(1,w)$ over $L$. The common sum of self and cross in each row is $D$ up to a scalar identity, hence $U'=\psi w$ on both local decomposition groups by the annihilation condition. The local correction $-\psi w$ is a coboundary in the new second module, by dividing $w$ once by $\pi$ in the previously split second module. This proves the lift assertion and (8).
