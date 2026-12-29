> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Uniform marked lifting over the common radical field

Research note for the termination question. The surface is an arbitrary smooth cubic $X/\mathbf Q$. This argument uses the geometric mark of the cyclic cubic threefold. It imposes no hypothesis on the group of the lines, the endomorphism algebra, the number of active factors, or parity.

**Conclusion.** There is a uniform two-way comparison with a single compact abelian pro-three group. The forward direction loses one digit. The converse loses two digits and recovers the generator of the mark explicitly. The second digit already records the moving scalar character up to a finite ambiguity, even allowing the quadratic working field to vary. A compactness argument confined to finitely many such readings works. The natural common group has infinitely many independent readings even after requiring lifts at every depth and local triviality everywhere, if equivariance is imposed only on their reductions. Equivariance on all digits is the essential extra restriction. I do not prove that it gives a terminating negative test.

The setup follows `paper/mastergeo.tex` and `paper/mastersetup.tex` in the research tree. The fixed-twist conclusion uses the same finiteness premise as `continuation/C19/effective.md`. The arguments about simultaneous restrictions and their arithmetic size below do not use that premise.

## 1. One ground group for the quadratic fields

Write $J=J_1$, $\sigma$ for the deck action, $\lambda=\sigma^2-\sigma$, so $\lambda^2=-3$ and $\sigma\equiv 1+\lambda\bmod\lambda^2$. Let $\chi$ be the mod-three cyclotomic sign, $T=T_3(J)\chi$, $T_m=T/\lambda^m$, and $M=T_1$. The action $R$ on $T$ is semilinear for the sign. For $H=\mathbf Q$ or a quadratic field and $t\in H^\times$, write
$$
 R_t(g)=\sigma^{x_t(g)}R(g),\qquad
 \zeta^{x_t(g)}=g(t^{1/3})/t^{1/3},\qquad g\in G_H.
$$
Use $T_m(t)$ for this action. Multiplication by $\lambda$ maps $T_m(t)\chi$ to $T_m(t)$. Over a field containing $\mu_3$ the sign disappears.

Fix the actual residual cocycle $\eta(g)=gL_0-L_0$ in $M$, using Albanese differences of branch lines. It factors through a fixed finite Galois extension and its image in $H^1(H,J_t)$ is the class of the Fano Albanese torsor. A **lift of length $m$** means a Selmer class for $T_m(t)$ with first projection $[\eta]$. These are the ordinary isogeny Kummer conditions. A representative can be made literally equal to $\eta$ modulo $\lambda$ by a coboundary. A point of the torsor gives such lifts for every $m$. Indeed a global first Kummer class has a point on the target of the first isogeny, which is also the target at every length. Conversely, at a fixed $(H,t)$, arbitrary lengths suffice under three-primary finiteness. For example lengths $2r+1$ have kernel in $J_t$ and the map to length one is $[-3]^r$ on that source, so the torsor class belongs to $3^r\Sha(J_t/H)$ for every $r$. At fixed $(H,t)$ the finite Selmer sets also give an inverse-limit lift by the finite intersection property. This argument does not assert surjectivity of Selmer transition maps.

Put
$$
 F=\mathbf Q(\sqrt{\mathbf Q^\times}),\quad G=G_F,\quad
 A=\{a\in G:R(a)=1,\ \eta(a)=0\},\quad
 E=F(J[3^\infty],\text{field of }(R\bmod\lambda,\eta),
                  \sqrt[3]{F^\times}),\quad N=G_E .
$$
The finite field in this formula is the fixed field of the kernel of the residual affine representation. All fields are in a chosen algebraic closure. Both $A$ and $N$ are normal in $G_{\mathbf Q}$. Indeed the conditions on $A$ are restrictions of a linear and an affine kernel. The field $F$ contains every allowed $H$ and $\mu_3$. The extension $F/H$ is pro-two. Restriction to $G$ is injective on first cohomology of the finite three-primary modules, with image the pro-two invariants, by inflation-restriction and averaging. This also holds for the local subgroups, since each completion of $F$ lies in the finite multiquadratic extension of $\mathbf Q_p$. If $[\eta]=0$ over $G$, it is already zero over $\mathbf Q$, so the torsor is trivial. Assume below that $[\eta]\ne0$ over $G$.

Write
$$
 \Gamma=G/N,\qquad C=A/N,\qquad
 N=A\cap\bigcap_{x\in H^1(G,\mathbf F_3)}\ker x .
$$
The last identity is Kummer theory. Thus $C$ is central in $\Gamma$ and elementary abelian. In particular $[a,g]=aga^{-1}g^{-1}$ belongs to $N$ for $a\in A$, $g\in G$. The quotient $G/A$ is topologically finitely generated. Its image sits in the product of the compact linear image of $R$ and the finite residual affine image, and a closed subgroup of a compact $3$-adic linear group is topologically finitely generated. One direct proof for the linear part uses the successive images of the subgroups congruent to $1$ modulo $3^r$, $r\ge1$, in the additive matrix space modulo three. These images increase under cubing and stabilize. Lifts of bases through stabilization generate a dense subgroup in the first congruence subgroup by successive approximation. The remaining quotient is finite.

Consequently the kernel of
$$
 H^1(G,\mathbf F_3)\longrightarrow\operatorname{Hom}_{\rm cont}(C,\mathbf F_3)
 \tag{1}
$$
is finite. The map here means restriction to $A$ followed by passage to $C$. We identify a cube class over $F$ with a character using $\zeta$. The restriction of $x_t$ to $G$ is such a character, independent of the chosen radical. The resulting character determines $t$ modulo cubes in a given $H$, since passage to $F/H$ is injective on cube classes.

If the **same** class in $F^\times/F^{\times3}$ occurs over two distinct quadratic fields, it comes from $\mathbf Q$. In fact the subgroups fixing those fields generate $\operatorname{Gal}(F/\mathbf Q)$ and the invariant cube classes descend by pro-two averaging in $H^1(-,\mu_3)$. For a rational representative of the class, a marked Selmer lift over a quadratic field descends to a marked lift over $\mathbf Q$ by corestriction divided by two. Corestriction preserves the local Kummer images by the norm, and it sends the restricted mark to twice the mark. Changing a twist representative by a cube uses the geometric identification preserving the branch lines. It follows that finitely many values on $C$ reduce the search for unbounded lengths to finitely many actual pairs $(H,t)$, allowing rational representatives. This argument includes the characters coming from class groups of varying quadratic fields.

## 2. The generator is recovered by a commutator

Let $Y$ be the maximal abelian pro-three quotient of $N$ on which every decomposition subgroup at every finite place away from three vanishes. This uses all conjugates of such subgroups. We write $Y^{\mathrm{loc}}$ for the further quotient killing the groups over three as well. Conjugation on either quotient factors through $G_{\mathbf Q}/N$.

For a $G$-equivariant continuous homomorphism $d_1:Y\to M$ define
$$
 \Theta(d_1)(a)=\big[g\longmapsto d_1([a,g])\big]\in H^1(G,M)
 \quad (a\in A).
 \tag{2}
$$
We evaluate a map on $N$ by first taking its indicated quotient. The identity $[a,gg']=[a,g]g[a,g']g^{-1}$ proves the cocycle identity. The identity for $[aa',g]$ gives additivity in $a$ because $A$ acts trivially on $M$. For $a\in N$ the cocycle is $(1-\bar R(g))d_1(a)$, a coboundary. Thus (2) is a homomorphism on $C$. With $H^1$ discrete it is continuous by continuity on the compact product $A\times G$, which gives local constancy in $a$ uniformly in $g$.

Let $f$ be a marked Selmer cocycle of length $m+1$ with $m\ge1$. Since $N$ acts trivially on the entire twisted lattice and $\eta|_N=0$,
$$
 d=\lambda^{-1}f|_N:Y\longrightarrow T_m(t)\chi
 \tag{3}
$$
is a $G_H$-equivariant continuous homomorphism. Division by $\lambda$ here means the inverse of the inclusion of the shorter module. At a finite place away from three a local Kummer class is represented by division of a three-primary torsion point. Indeed local points have an open pro-residue-characteristic subgroup and the Kummer quotient is three-primary. The division points of a torsion representative can be taken in the full three-primary torsion, on which $N$ acts trivially. Thus $f$ vanishes on the indicated decomposition subgroups, even after a change by a coboundary. This proves factorization through $Y$.

For $a\in A$, $g\in G$ the linear actions $R_t(a)$ and $R_t(g)$ commute. Evaluating the affine cocycle on $ag=[a,g]ga$ gives
$$
 d([a,g])=(1-R_t(g))\,f(a)/\lambda
           +\frac{\sigma^{x_t(a)}-1}{\lambda} f(g)
            \pmod{\lambda^m}.
 \tag{4}
$$
The first division makes sense since $\eta(a)=0$. In particular
$$
 \boxed{\ \Theta(d\bmod\lambda)(a)=x_t(a)[\eta]\quad(a\in C).\ }
 \tag{5}
$$
The first summand in (4) is precisely the possible change of centre at the moving place. It drops out in cohomology. The second summand survives with its full coefficient since $[\eta]\ne0$. Restricting just the first digit to $N$ would lose the generator entirely. Equations (1) and (5) recover the scalar character up to a finite ambiguity from the next digit. This uses the original lattice simultaneously on all factors. Separate choices of characters on isogeny factors do not give (4) for a single $R_t$.

## 3. Converse with bounded loss

Choose a fixed finite set $S$ of rational primes containing $2,3$, the bad reduction of $J$ and the ramification of the residual affine field. To state a local condition over $F$, use the finite multiquadratic local extension inside each $\overline{\mathbf Q}_p$. Equivalently restrict to $G\cap D$ for a decomposition group $D$ of $G_H$. Require the condition for all conjugate choices above $S$.

Call $(H,t,d)$ admissible at length $m$ if

* $x_t|_C\ne0$ and $d:Y\to T_m(t)\chi$ is a continuous $G_H$-equivariant homomorphism.
* Equation (5) holds for $d$.
* For some $a\in A$ with $x_t(a)=1$, the following class over $G$ has the local Kummer condition over $S$,
$$
 u^{-1}\big[g\longmapsto d([a,g])\big],\qquad u=(\sigma-1)/\lambda .
 \tag{6}
$$

Here $u$ is an integral unit congruent to one modulo $\lambda$. Over $G$ the sign is trivial and $u$ commutes with the action. The cochain in (6) is a cocycle by the same calculation as in (2). The local condition in the definition tests (6) itself. Local triviality of $d$ on $N$ alone would not justify that condition.

**Comparison.** A marked lift at length $m+1$ with $x_t|_C\ne0$ gives admissible data at $m$. Conversely admissible data at $m\ge3$ give a marked lift for the **same** pair $(H,t)$ at length $m-2$.

The forward implication follows from (3) and (4). In fact (6) is the reduction of $[f]|_G$ for every allowed $a$.

For the converse, denote (6) by $b$. Its reduction is $[\eta]|_G$ by (5). On $N$ we have the literal restriction
$$
 b(n)=u^{-1}(\sigma-1)d(n)=\lambda d(n).
$$
This restriction is $G_H$-equivariant because of the sign in the target of $d$. Average $b$ over $G_H/G$ in cohomology. The orbit is finite by continuity of a finite-valued cocycle on a compact group and uniform continuity of conjugation. Averaging through a finite two-group is therefore defined. It preserves the restriction to $N$, the residual class and the local Kummer conditions over $S$. By inflation-restriction it gives $[f]\in H^1(H,T_m(t))$ with $[f]\bmod\lambda=[\eta]$. Its local Kummer conditions at the old places descend, since local restriction followed by corestriction is multiplication by a power of two. On $N$ every representative equals $\lambda d$.

Let $v$ of $H$ be above $p\notin S$ and write $I_v$ for inertia. For every $\tau\in I_v$ we have $\tau^6\in N$. Indeed $\tau^2\in G$ by the exponent of the multiquadratic group, its linear and residual affine actions are trivial by the choice of $S$, and cubing kills every Kummer character on $G$. Hence $f(\tau^6)=0$.

* If the scalar twist is unramified at $v$, inertia acts trivially and $6f(\tau)=0$. Thus $f$ becomes unramified at length $m-2$, the good-reduction Kummer condition.
* Otherwise the scalar inertia has order three. Its kernel on inertia acts trivially and its cocycle value is zero. To see this, the restriction to that kernel is additive, kills wild inertia and all prime-to-three tame factors, and vanishes on the cubes of the pro-three tame factor by the equation for sixth powers and invertibility of two. Choose a tame generator $\tau$ acting as $\sigma$. The residual mark is unramified, hence $f(\tau)\in\lambda T_m$. Subtract a local coboundary to make $f(\tau)=0$, possible since $\sigma-1=u\lambda$. The adjusted cocycle vanishes on inertia, so all its values are inertia invariant. Such values are killed by $\lambda$, hence vanish after one further projection. The local class is therefore zero at length $m-1$.

At the archimedean places the groups in question vanish. This proves the comparison. In particular there is no unaccounted local loss proportional to the size or the number of the moving primes.

## 4. An arithmetic obstruction to finite generation

Even a strong relaxation of admissibility has infinitely many independent readings. For every $X$ with $[\eta]\ne0$ the group
$$
 \operatorname{Hom}_{\Gamma,\mathrm{cont}}(Y^{\mathrm{loc}},M)
$$
contains $d_q$ with $\Theta(d_q)=x_q|_C[\eta]$ for infinitely many independent rational prime classes $q$. Each $d_q$ lifts as a continuous homomorphism into the whole Tate lattice with all local restrictions zero. In this assertion equivariance is required at the residual level only.

### Constructing the residual maps

Let $K=\mathbf Q(\mu_3)$ and let $L/\mathbf Q$ be a finite Galois extension containing $K$ and splitting both $M$ and the cocycle $\eta$. Form the extension $V=M\oplus\mathbf F_3$ with action
$$
 g(m,r)=(\bar R(g)m+r\eta(g),r).
$$
Over $K$ the sign is trivial. Choose a rational prime $q\notin S$ splitting completely in $L$ with a prime $\mathfrak q$ over $q$ generated by $\pi$ congruent to one at a sufficiently high modulus over three. Such primes exist by taking complete splitting in the normal closure of the ray class field of $L$ for this modulus. In particular $\pi$ is locally a cube everywhere over three. We use the finite field $L$ only in constructing cochains, and do not need $L\subset E$. For convenience take $L$ to be exactly $K$ times the residual affine field, so it is contained in $E$.

Write $v=(0,1)$. With Kummer characters in $\mu_3$ identified by $\zeta$, take
$$
 (c,x)=\operatorname{Cor}_{L/\mathbf Q}(\kappa_\pi v)
      \ \in H^1(\mathbf Q,V\otimes\chi)
$$
and choose a cocycle representative. The last projection is the Kummer class of $\operatorname N_{L/\mathbf Q}\pi=\pm q$. On $G$ it is literally $x_q$ since coboundaries in the sign line vanish there. On $G$ put $b(g)=x(g)\eta(g)-c(g)$. The crossed cocycle equation gives
$$
 b(gh)=b(g)+\bar R(g)b(h)+x(g)\bar R(g)\eta(h).
 \tag{7}
$$
Indeed in $c(gh)$ the extra term is $x(h)\eta(g)$, which cancels. On $N$ the map $b$ is $-c$, a $G$-equivariant homomorphism. The restriction of the corestriction to $G_L$ is the sum of its conjugates. Consequently its restriction to $N$ is a finite sum of fixed vectors times Kummer characters of conjugates of $\pi$.

For every rational prime $p\ne3$ the local algebraic union of $E$ at $p$ contains all the three-power roots of unity, by the Weil pairing on $J[3^\infty]$. Over a finite local subfield containing $\mu_3$ this supplies the unramified $\mathbf Z_3$-extension, since the positive residue cardinality has infinite order in $\mathbf Z_3^\times$. Every local unit has all its three-power roots in that union. This follows by lifting roots in the residue field through the unramified extensions of three-power degree and applying Hensel's lemma. At $q$ each conjugate of $\pi$ is a unit or $q$ times a unit since $q$ splits completely in $L$, and $\sqrt[3]q$ is in $E$. At the other primes away from three all conjugates are units. At three the ray condition applies. Hence $b|_N$ factors through $Y^{\mathrm{loc}}$.

Apply (7) to $ag=[a,g]ga$ for $a\in A$. With $d_q=b|_N$ this gives
$$
 d_q([a,g])=(1-\bar R(g))b(a)+x_q(a)\eta(g).
$$
This is (5). To check independence, take a pro-three tame inertia generator at $q$. It lies in $A$ by good reduction, unramified residual data and the pro-two quotient defining $F$. Its reading on $x_q$ is nonzero, and its reading on every other $x_{q'}$ is zero. A lift of the tame pro-three generator to the pro-three Sylow of inertia suffices. Thus the $d_q$ are independent.

### Lifting every locally trivial character without equivariance

Here is a direct proof of the claimed lifting assertion, including the possibility of new primes in the correction step. The field $E$ contains $\mu_{3^\infty}$ and $\sqrt[3]p$ for every rational prime $p$. Choose a compatible system of roots of unity. A continuous character $N\to\mathbf Z/3^r$ killing all decomposition groups is represented by $\alpha\in E^\times$ modulo $3^r$-th powers. Local triviality means that $\alpha$ is a $3^r$-th power in each local algebraic union. This is the union of the corresponding finite completions in an algebraic closure of the local field, equivalently the fixed field of the local intersection with $N$.

Start with a finite subfield containing $\alpha$ and let $P$ consist of three and the rational primes in the support of $\alpha$. Enlarge to a finite $D\subset E$ in which $\alpha$ is a local $3^r$-th power at every place over $P$. For each prime of $E$ over $P$ a root occurs at some finite layer, and the same holds on the resulting open set of primes above the finite place. The inverse limit of the finite sets of primes is compact, so finitely many such layers suffice. We can include $\mu_{3^{r+1}}$ in $D$.

Choose $z\in D^\times$ by weak approximation so that

* $\alpha z^{3^r}$ is a $3^{r+1}$-st power at the places over $P$, by approximating inverses of local $3^r$-th roots of $\alpha$,
* $z$ is a unit at each prime over the rational primes ramifying in $D/\mathbf Q$ outside $P$.

Openness of the local power subgroups gives the first condition. At the second set $\alpha z^{3^r}$ is a unit and hence has the required roots locally in $E$. Elsewhere $p$ is unramified in $D$, and $z$ is a power of $p$ times a local unit. Its cube root is in the local union because $\sqrt[3]p\in E$. Thus $\alpha z^{3^r}$ is locally a $3^{r+1}$-st power everywhere and gives the desired lift. Iterating yields a continuous $\mathbf Z_3$-valued lift. Apply this coordinatewise, using a $\mathbf Z_3$-basis of $T$ compatible modulo three with the quotient $T\to M$.

This proves infinite dimension even in the reductions of fully liftable, everywhere locally trivial homomorphisms. In particular $Y^{\mathrm{loc}}$ and $Y$ are not topologically finitely generated modules over $\mathbf Z_3[[\Gamma]]$. The values on finitely many module generators would give only finitely many equivariant maps to the finite module $M$. Nor does enlarging the acting group to $G_{\mathbf Q}/N$ repair this argument. The residual maps above are equivariant over $\mathbf Q$ with target $M\chi$, as follows from their description by $-c|_N$. The sign makes no difference on $G$.

## 5. Arithmetic size even with full equivariance on a soluble surface

When $X(\mathbf Q)\ne\varnothing$ and $[\eta]\ne0$, the actual admissible families from global points have infinitely many independent scalar readings at every length. Here only the elementary geometric part of the construction in `continuation/C19/bounded-support.md` is needed. We give the argument to show precisely which primes can move.

Use the classical unirationality theorem for a smooth cubic surface with a rational point over a characteristic-zero field. Let $Z$ be a dominant rational parametrization by affine space. Compose two independent copies of $Z$ with the secant map. The resulting parametrization has a smooth geometric preimage of every geometric point $z\in X$. In fact the smooth locus of $Z$ covers a nonempty open. For a general $x$ there and $y$ the third point of $xz$, we also have $y$ in that open because projection from $z$ gives a birational third-point involution. Choose $x$ off the lines, and $x,y,z$ distinct. With $x$ fixed the third-point involution is an isomorphism near $y$ onto a neighborhood of $z$, since the secant formula and its inverse are defined there. This proves the smooth preimage claim.

Choose $z$ general on a geometric line $\ell$ on $X$. There are two distinct tangent directions at $z$ with triple contact, counting $\ell$ itself. Indeed the tangent planes along $\ell$ are given by the two normal quadratic derivatives without a common zero, hence the tangent-plane map has degree two and nonzero derivative generically. Thus the second fundamental form has a nonzero mixed term with the line direction. In the étale sheet of triple contacts near $(z,\ell)$ write the restriction of the cubic along the contact line as $c\,w^3$, where $w$ vanishes at the contact point. The scalar $c$ is a local parameter transverse to the locus of contained lines. To check this, the four coefficients of the restricted cubic in a local frame are étale coordinates on the Grassmannian at $\ell$. The derivative kernel is $H^0(\ell,N_{\ell/X})=0$ since the normal bundle is $\mathcal O(-1)$. Adjoining a coordinate for the contact point and imposing the equality with $c\,w^3$ therefore leaves that coordinate and $c$ as local parameters. On the other sheet the scalar is nonzero, since a general point of $\ell$ lies on no other line. These assertions persist after pullback at the smooth preimage just constructed.

Take a finite Galois extension over which this configuration and the chosen smooth preimage are defined. At any completely split prime $q$ away from a fixed finite set, in the chosen local sheet one can vary the parameters so $v_q(c)=1$ and the other scalar is a unit. This follows by reducing the smooth coordinates and lifting, or varying the parameter with unit derivative modulo $q^2$. The two distinct directions persist by Hensel's lemma. Approximate the parameters by rational numbers in that open neighborhood. The contact direction on the chosen local sheet is defined over a field $H$ of degree at most two with the chosen embedding in $\mathbf Q_q$. With any $H$-rational frame, the class $t$ of its scalar has valuation one modulo three at this embedding, because frame changes multiply the scalar by a cube. The equation $F_X=t z^3$ has an $H$-line by taking the last coordinate to be the linear form $w$. Thus the marked class is globally Kummer and has compatible lifts of all lengths.

Choose successive $q$ avoiding all earlier supports. A pro-three inertia element at the chosen extension of $q$ lies in $A$, reads the new scalar nontrivially and annihilates each earlier scalar. This gives independent $x_t|_C$. It follows that a universal finite-dimensional bound on (5) for actual witnesses would already be false on every soluble surface with nontrivial residual mark. Any such bound for the negative search would need to use failure of solubility in an essential way.

## 6. What compactness really gives

Suppose there are admissible witnesses of unbounded lengths.

**A positive-measure test.** If one can select a sequence of witnesses of lengths tending to infinity whose readings (5) are pointwise eventually constant at every element of a measurable subset of $C$ of positive Haar measure, a fixed pair admits arbitrary lengths. To prove this, write $x_j$ for the readings with $[\eta]$ suppressed. The given set is covered by the countably many closed subgroups
$$
 B_n=\bigcap_{j\ge n}\ker(x_j-x_n).
$$
One has positive measure, hence finite index. All tail differences then factor through the finite group $C/B_n$. Apply (1), the descent in Section 1 and the comparison in Section 3. The same conclusion holds if the span of the readings along an unbounded subsequence is finite dimensional. In particular a compact family of continuous readings for the topology of pointwise convergence would be enough. Indeed there are only countably many readings coming from the allowed pairs. A countable family can be separated by countably many evaluations, making a compact such family metrizable. An infinite compact metrizable family would give a sequence of distinct readings converging pointwise, impossible by the argument just given.

**A limit test allowing varying quadratic fields.** Restrict actual marked lifts with lengths tending to infinity to $G$, normalized to reduce literally to $\eta$. The same discussion applies to lifts recovered by Section 3. Form a pointwise ultralimit along a nonprincipal ultrafilter of the scalar characters $x_j$ and of the reductions of the cocycles at every finite length. The limits give an abstract character $x$ and a map $f:G\to T$ satisfying
$$
 f(gh)=f(g)+\sigma^{x(g)}R(g)f(h),\qquad f\bmod\lambda=\eta .
 \tag{8}
$$
This passage can equally be made by compactness of the product of the finite coordinate sets. If $f$ is Haar measurable, this limit gives genuine lifts of every length for one pair $(H,t)$.

To see this, fix $s\in G$ with $\eta(s)\ne0$. Modulo $\lambda^2$,
$$
 f(gs)-f(g)-R(g)f(s)=\lambda x(g)\bar R(g)\eta(s).
 \tag{9}
$$
Thus $x$ is measurable. Every measurable homomorphism from a compact group to a finite group is continuous, since its measurable finite-index kernel has positive measure and is open by the difference-set theorem. Apply this to $x$ and the affine homomorphism in (8) at each finite length. It proves continuity of $f$.

For the descent of $x$ use the action on $H^1(G,\mu_3)$, including the cyclotomic sign. Each $x_j$ has orbit of size at most two under $\operatorname{Gal}(F/\mathbf Q)$. The same is true of the limit, since three distinct translates can be distinguished by finitely many arguments. A continuous $x$ has open stabilizer by compactness and continuity of conjugation. Its fixed field $H$ has degree at most two. Kummer theory and pro-two descent give $t\in H^\times$ representing $x$.

At each fixed place of $F$ and fixed length there are only finitely many local scalar characters and cocycles. Indeed the local field is finite over $\mathbf Q_p$, the local cube classes are finite, the cohomology of a finite module is finite and there are finitely many coboundaries. Therefore the limiting local pair is one of the local pairs occurring at that length and obeys the Kummer condition. This is valid at every place separately, including all the conjugate choices. A change of cube root at the local identification preserves the Kummer subgroup. Average $[f\bmod\lambda^m]$ over $G_H/G$ as in Section 3 and descend at every $m$. This gives the asserted fixed pair.

**Why local continuity does not supply the hypothesis.** For the sequence of genuine witnesses from Section 5 the restriction of $x$ to $A$ in any nonprincipal ultralimit is discontinuous. The independent readings on $C$ define a continuous surjection $C\to\prod_{i\ge1}\mathbf F_3$, by surjectivity of every finite projection and compactness. The ultralimit functional on this product kills the dense direct sum and takes value one on the constant sequence of ones. It is discontinuous, and the surjection is a quotient map. Thus (9) forbids measurable $f$, although all its local restrictions at every finite length are continuous Kummer cocycles. This is a failure of the proposed automatic regularity argument on actual arithmetic data. It does not exclude other choices of witnesses giving a measurable limit.

## 7. Remaining arithmetic and algorithmic gap

For the geometric application use the implication from a trivial Fano Albanese torsor to a point on $X$ over $H$ in `paper/mastergeo.tex` and then quadratic descent by the third point of a secant. The forward implication from a rational point to a pair with $x_t|_C\ne0$ was proved in Section 5. Granting that geometric input and the indicated fixed-twist three-primary finiteness, for $[\eta]\ne0$ we obtain the following equivalent existence statements.

1. $X(\mathbf Q)\ne\varnothing$.
2. There are admissible data of unbounded lengths along a sequence satisfying the positive-measure test.
3. There is a sequence of marked lifts of unbounded lengths with a measurable pointwise ultralimit of their normalized restrictions to $G$.

For the implications from 1 use a single genuine compatible system. For the reverse implications use Sections 1, 3 and 6. A common residual character on $C$ along a subsequence suffices. The character need not be the trivial one. The finitely many character classes invisible on $C$ in (1) cause no theoretical loss in passing to the nonzero case, by the construction from a rational point.

The following quantifier is still missing. If admissible data occur at every length, must there exist a sequence as in 2 or 3? Equivalently, assuming the fixed-twist and geometric inputs, could an insoluble surface have nonempty admissible sets at every length, with each fixed character on $C$ eventually absent? Any such failure must have infinite-dimensional span of the readings at **every** length, since the sets project down and a finite span gives a finite set of characters. Section 4 excludes a finite-generation argument using the common locally trivial group with unrestricted higher lifts. Section 5 excludes any bound on this span independent of solubility even with the full equivariance condition. Neither proves existence of the hypothetical failure on an insoluble surface.

There is also a separate effectiveness issue. Even proving absence at some finite length on every insoluble input would require a method to certify emptiness at that length over **all** $(H,t)$, or another effective negative certificate. The spaces in Section 3 are defined over an infinite field, and (1) is a mathematical finiteness statement about the kernel. No algorithm for the moving-character emptiness test follows. A bound only on the number of moving primes would not repair the compactness argument, since their locations and the character evaluations can still vary. No uniform stopping theorem for arbitrary smooth cubic surfaces is established here.
