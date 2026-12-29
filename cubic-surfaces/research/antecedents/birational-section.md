> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# What a birational section would decide for a cubic surface

Research note, 29 December 2026. The statements about sections below are conditional on the indicated mathematical conjectures. The references to [the section theorem at 9924a353](https://github.com/constantterm/gln/blob/9924a353/Results/Main.lean#L234-L278) identify the claim under consideration. This is neither a check of the Lean development nor an assertion of its mathematical correctness.

There are three different issues.

* The birational section conjecture for the projective line over $\mathbf Q$ alone gives a section **criterion** for rational points on any smooth projective geometrically integral variety over $\mathbf Q$. A short proof using a real ordering is given below.
* On a locally soluble diagonal cubic one already has a birational splitting continuous on every finitely generated closed subgroup of the ground Galois group, under the finite-index lemma specified in §3. Even the simultaneous version of that form of continuity misses the essential global issue. A power map on the projective line illustrates why a finite target group does not give a finite set of possible ground fields.
* There is a precise conditional reduction to controlling ramification at **one fixed cubic Kummer cover**. The function is universal on $\mathbf P^3$, independent of the cubic surface. A computable bound for one suitable point would suffice. The corresponding bound for all points is false on every soluble smooth cubic surface. The one-point bound remains open here.

## 1. From the projective line to all projective varieties over the rationals

Write $G_L$ for the absolute Galois group of a field $L$. The proper section conjecture in the question concerns smooth proper geometrically connected curves of genus at least two. The separate [birational assertion](https://github.com/constantterm/gln/blob/9924a353/Challenge.lean#L35083-L35104) concerns smooth proper geometrically connected curves without that genus restriction. Its usual formulation is described in [Koenigsmann, *On the Section Conjecture in anabelian geometry*](https://arxiv.org/abs/math/0305226). Use just the following input.

> For any continuous section of $G_{\mathbf Q(T)}\to G_{\mathbf Q}$ its image stabilizes a prolongation of the place of some $a\in\mathbf P^1(\mathbf Q)$.

**Proposition.** Under this input, if $X\subseteq\mathbf P^n_{\mathbf Q}$ is smooth, projective and geometrically integral, then
$$
       X(\mathbf Q)\ne\varnothing
         \quad\Longleftrightarrow\quad
       G_{\mathbf Q(X)}\longrightarrow G_{\mathbf Q}
                           \text{ admits a continuous section}.       \tag{1}
$$

A smooth rational point gives a section in characteristic zero over any ground field $k$. For instance the completed local ring at the point is $k[[t_1,\ldots,t_d]]$. Embed $k(X)$ into an iterated Laurent series field and use the coefficient sections at each step. In one variable the separable closure is the union of the Puiseux fields $k'((t^{1/m}))$ with $k'/k$ finite separable inside $\bar k$ and all $m\ge1$, using compatible roots. This is the tame complete discrete valuation field description in residue characteristic zero. Let $G_k$ act on coefficients and fix the roots. Each algebraic element has open stabilizer. Restriction to the algebraic closure of $k(X)$ in the chosen closure gives the desired section.

Conversely put $L=\mathbf Q(X)$ and choose a section $s$. Choose complex conjugation $c\in G_{\mathbf Q}$. The involution $s(c)$ has fixed field in $\bar L$ real closed by the [Artin–Schreier theorem](https://kconrad.math.uconn.edu/blurbs/galoistheory/artinschreier.pdf). Use its ordering on $L$. For a nonconstant $f\in L$, the algebraic closure of $\mathbf Q(f)$ in $\bar L$ is stable under $s(G_{\mathbf Q})$, so restriction gives a continuous birational section for the line. Write $a_f$ for its rational centre from the input.

If $a_f$ is finite then $f-a_f$ is infinitesimal in the chosen ordering. In fact, for every positive rational square $r$, both $r\pm(f-a_f)$ have square roots in the henselization at that prolongation, by simple-root lifting from the residue field. The henselization is fixed by the decomposition group, so both square roots belong to the real closed field above. Equivalently the decomposition group fixes the unique square root reducing to the chosen positive rational square root of $r$. This proves $|f-a_f|<r$. If $a_f=\infty$ the same argument applied at that place to $1/f$ gives $|f|>N$ for every positive integer $N$.

Write the generic point in homogeneous coordinates in $L$. Choose a coordinate of largest absolute value in this ordering and divide all the coordinates by it. Every ratio is bounded by one, so the infinite case is excluded. A constant ratio belongs to $\mathbf Q$ by geometric integrality. Thus all normalized coordinates differ by infinitesimals from rational numbers, with one coordinate exactly one. Substitution in each homogeneous defining polynomial shows that its rational value on these rational numbers is infinitesimal, hence zero. They give the required point. This proves (1).

This proof of the implication only uses rational centres for the line and one common ordering. It does not identify the entire section with a specified higher-dimensional valuation.

## 2. The effectivity issue

For a proper hyperbolic curve $C/k$ over a number field, the proper section conjecture has a useful algorithmic consequence. The same argument works with a compact closed effectively specified local constraint at finitely many places, provided failure of the local condition for each finite twist is semidecidable. We spell out the case with only nonarchimedean constraints over a totally imaginary field, as used below. See [Harari and Stix, *Descent obstruction and fundamental exact sequence*](https://arxiv.org/abs/1005.1302) for the relation between finite descent and sections.

For each finite quotient $D$ of $\pi_1(C)$ use the corresponding finite étale torsor under a constant group. The cover is allowed to have a nontrivial constant field. Let $\Delta$ be the quotient of $D$ by the image of the geometric fundamental group. The cover has constant Galois extension with group $\Delta$. Test continuous lifts $G_k\to D$ of this particular constant quotient, requiring local points whose fibre actions match the lift. Equivalently one takes the corresponding twists of the finite cover, retaining the specified component over the identity embedding of its constant field. At a local point the required agreement is up to conjugacy by the geometric image. This is exactly the choice of a point in the finite fibre with prescribed embedding on constants. It can be tested by rational points of the descended finite cover with that marking.

For a fixed quotient only finitely many lifts need testing. Spread out the curve and cover to a proper model and a finite étale morphism away from a computable finite set of places. At every other place a local point extends to the valuation ring, and the fibre action must be unramified. Thus each everywhere locally admissible lift has splitting field of degree at most $|D|$ unramified outside this set. Effective Hermite–Minkowski enumeration gives a finite list. One can enumerate the quotient covers themselves by finite algebraic data for connected finite étale Galois covers, including covers obtained by extending constants. Local failure at a finite place for a proper twist is detected by congruences on a projective integral model. In the application below the added condition is also an existence condition on a compact space defined by polynomial equations over local integer rings, so the same search detects its failure.

If every finite test succeeds, take the inverse system over all such quotients, ordered by common refinement. Keep the lift and the local points of $C$ witnessing the local condition. For each quotient this is a compact space, since the admissible lift list is finite, the local point spaces are compact, and matching the fibre of a finite étale map is locally constant. The natural projections respect these conditions, and any finitely many conditions are met at a common refinement. Compactness gives a continuous global section and local points realizing its local conjugacy classes. For the conjugators one can also take the limit, since the geometric fundamental group is compact. The action on $G_k$ is exactly the identity by the constant quotients.

The proper section conjecture gives a global point. At a finite place its image is the specified local point. Indeed the difference of two local points inducing the same section has zero Kummer classes in the Jacobian at every finite level, by pulling back division covers along the Abel map based at one point. The intersection of the multiples of the local Jacobian group is zero, by its open finite-index subgroup isomorphic to a finite product of $\mathbf Z_p$ and the finite quotient. The Abel map is injective. Conversely a rational point with the required local condition passes all tests. Thus in the negative case some finite test fails, and in the positive case one can search directly. This requires no effective enumeration of the entire set of rational points.

For a smooth cubic surface the geometric étale fundamental group is trivial, since over the algebraic closure the surface is a blowup of the plane in six points. The proper fundamental group supplies no such detection. The birational group is quite different, but the key ramification step above no longer holds for its quotients.

Already take the fixed finite Galois extension
$$
             \mathbf Q(T)(\zeta_3,\sqrt[3]T)/\mathbf Q(T).
$$
At a rational prime $p>3$ take a section over $T=p$ using the smooth point construction in §1. The induced finite representation has splitting field $\mathbf Q(\zeta_3,\sqrt[3]p)$, ramified at $p$ by Eisenstein. This follows by specializing a finite étale cover near $T=p$, so no choice of a coefficient lift can remove that ramification. Consequently no finite list of finite quotients of $G_{\mathbf Q}$ suffices to factor all point sections projected to this **one** finite target. The statement does not preclude making a special choice of one point.

## 3. Abstract sections continuous on all small closed subgroups

A profinite group is called small here if it has only finitely many continuous homomorphisms to each fixed finite group. Finitely generated profinite groups are small, as are the absolute Galois groups of nonarchimedean local fields of characteristic zero by local finiteness of extensions of bounded degree. Closed joins of finitely many small subgroups are small, since a continuous homomorphism is determined by all these restrictions. Open subgroups of a small profinite group are small as well. Indeed a finite-index subgroup has only finitely many open subgroups of any fixed index, by applying the coset permutation actions in the original group. This gives finiteness of kernels and then of maps to each finite group.

**Lemma.** Suppose $V/k$ is smooth and geometrically integral and that for each small closed $H\subseteq G_k$ one has
$$
                           V(\bar k^H)\ne\varnothing .               \tag{2}
$$
Then $G_{k(V)}\to G_k$ has an abstract group section whose restriction to **every** small closed subgroup is continuous.

Indeed for such an $H$, write $L=\bar k^H$. The smooth point construction gives a continuous section over $H=G_L$, since $L(V)/k(V)$ is algebraic. The space of continuous sections over $H$ is compact. It is a closed set of compatible tuples in the product of the finite sets of continuous homomorphisms to finite quotients of $G_{k(V)}$. Take a product of these compact spaces for all $H$, imposing agreement on restriction. The conditions have the finite intersection property by taking a section over the closed join of the finitely many groups in question. Thus they hold simultaneously. Every one or two elements belong to a finitely generated closed subgroup, so the compatible tuple defines a single group homomorphism. Its restriction to each $H$ has the required continuity.

For a locally soluble diagonal cubic over $\mathbf Q$ condition (2) on finitely generated groups follows directly from [Bourgain and Larsen, Theorem 1](https://arxiv.org/pdf/1404.2849#page=2). Their finite-index theorem also explains the version with small groups. In general over a number field $k$ containing $\mu_3$ use the number-field finite-index assertion (51) in [xu_tower_orbit, §§28–31](xu_tower_orbit.md). We state this dependency explicitly, since the cited Bourgain–Larsen theorem is over the rationals. If $C$ is an everywhere locally soluble diagonal cubic, the image of
$$
     k^\times \longrightarrow H^1(H,\mu_3),\qquad
                           d\longmapsto [d]|_H
$$
is finite for small $H$. Here cohomology uses continuous cocycles. Give the kernel as the finite-index constraint on the three variables of the linear equation in (51). The three variables then admit cube roots in $\bar k^H$ and the adjusted coefficients differ by cubes in $k$, giving (2). Over $\mathbf Q$ itself the same argument uses the kernel of the map to $(\bar{\mathbf Q}^H)^\times/(\bar{\mathbf Q}^H)^{\times3}$, finite-index by smallness and Kummer theory with the cyclotomic action. Rational local points imply the closure conditions of the rational finite-index theorem because the kernel contains rational cubes and smooth local points may be moved off the coordinate axes.

For the surface application suppose there is a finite extension $k/\mathbf Q$ of degree prime to three containing $\mu_3$ and a locally soluble diagonal cubic mapping to $X_k$. On the Brauer–Manin branch this is the geometric input of [twist_point_seed, §§9–10](twist_point_seed.md), with [xu_tower_orbit, §169](xu_tower_orbit.md) a variant for noncyclic surfaces. Under the finite-index assertion just specified, (2) then holds for $X$ **over the original $\mathbf Q$**. In fact for a small $H\subset G_{\mathbf Q}$ put $L=\bar{\mathbf Q}^H$. The finite étale algebra $L\otimes_{\mathbf Q}k$ has a factor $L'$ of degree prime to three over $L$. The group $G_{L'}$ is open in $H$, hence small. Using the corresponding embedding of $k$, the previous argument gives a point of $X$ over $L'$. The [cubic-surface degree theorem of Alexeev and Schreieder](https://arxiv.org/abs/2609.15930) gives a point over $L$. This proves the assertion.

There is no compactness contradiction with (1). On the hypotheses just described the abstract section exists independently of the desired global point. Any proof of a negative answer via (1) would have to see more than simultaneous continuity on all these subgroups. In particular this is a statement about pointwise equations and subgroup restrictions. It says nothing about existence of a continuous lift of $G_k$ to each prescribed finite target.

For clarity, continuity on every small subgroup can be strictly weaker even for a single finite target and a trivial restriction at **every** local decomposition group. Take a number field $k$ containing $\mu_3$ and let $B$ be the maximal elementary abelian cubic quotient of $G_k$. It is topologically a countably infinite product of copies of $\mathbf F_3$ by Kummer theory. The images of all local decomposition groups span only a countable abstract subspace because each image is finite, there are countably many places and conjugates have the same image. Choose a nonzero abstract linear functional on $B$ vanishing on that span, using an algebraic basis. The resulting map on $G_k$ is discontinuous by Chebotarev. Yet on any small subgroup the continuous map into $B$ has finite image, since the coordinate characters there range over a finite set. So the abstract functional is continuous on each such subgroup. In particular testing triviality on every inertia group pointwise is not the same as factoring a continuous map through the quotient by their closed normal closure.

## 4. A single conductor bound that would suffice

Here is a different application using only the proper section conjecture for a family of genus-two curves over **one fixed number field**. It isolates a single uniform missing estimate. No section computation in a varying field is required.

Let $\theta=\zeta_9$, $F=\mathbf Q(\theta)$, and let $v$ be the place over 2. This prime is inert since 2 has order six modulo nine. In particular the power basis of length six of $F/\mathbf Q$ is also a basis of $F_v/\mathbf Q_2$. On $\mathbf P^3_F$ use
$$
  P_x(T)=x_0+x_1T+x_2T^2+x_3T^3,\qquad
  s(x)=\theta+\frac{P'_x(\theta)}{P_x(\theta)},\qquad
  u(x)=f(s(x)),\quad f(T)=T(T-1)(T-2)^2 .                            \tag{3}
$$
Both $s$ and $u$ are fixed functions independent of the surface.

For $x\in\mathbf P^3(\mathbf Q_2)$, the denominator in (3) is nonzero. No value of $s$ is in $\{0,1,2\}$, since $P'_x(T)+(T-a)P_x(T)$ has degree at most four and is nonzero by its leading term for any such $a$. The map $s$ on these local points is injective. Indeed equality for two points makes $P'_xP_y-P'_yP_x$ vanish at $\theta$ and hence identically, since its degree is less than six. In characteristic zero the ratio is constant.

More importantly, for $x\in \mathbf P^3(\mathbf Q_2)$ one has
$$
                          s(x)\in F\quad\Longrightarrow\quad
                                      x\in\mathbf P^3(\mathbf Q).     \tag{4}
$$
For $a=s(x)\in F$ the equation $P'_x(\theta)+(\theta-a)P_x(\theta)=0$ is a system of rational linear equations in the power basis. Its kernel over $\mathbf Q_2$ has dimension one by injectivity. Rank does not change by scalar extension, so this line has a rational generator. Thus (4) holds also for points of any closed subvariety defined over $\mathbf Q$.

**Conditional criterion.** Assume the proper section conjecture for the smooth projective normalizations of the curves
$$
                    C_d:\quad d z^3=f(T),\qquad d\in F^\times .       \tag{5}
$$
Then a terminating decision procedure for $X(\mathbf Q)\ne\varnothing$ on smooth cubic surfaces is equivalent to the following assertion.

> From the equation of $X$ one can compute a finite set $S_X$ of primes of $F$ such that whenever $X(\mathbf Q)\ne\varnothing$, at least one $x\in X(\mathbf Q)$ has $\operatorname{ord}_{\mathfrak p}u(x)\equiv0\bmod3$ at all $\mathfrak p\notin S_X$.

It is equivalent to bound the largest norm of such a bad prime. Include the primes over three freely, so this is a ramification bound for one cubic Kummer character. The field $F$ here is used to encode a point. No descent from points of degree divisible by three is being asserted.

The necessity follows by deciding first and in the positive case enumerating a point and factoring its value. For sufficiency, compute representatives for the finite group of classes $d$ modulo cubes unramified in the indicated sense outside $S_X$. This is the usual number-field calculation using $S_X$-units and the three-torsion of the $S_X$-class group. The four branch points of (5) are $0,1,2,\infty$, each totally ramified. Riemann–Hurwitz gives genus two.

For each representative use the proper finite descent test of §2 with the extra condition at $v$ that the local $T$-coordinate belong to $s(X(\mathbf Q_2))$. This is compact and closed in $\mathbf P^1(F_v)$. Failure of the local condition on a given twist of any finite cover is detected by finite congruences. One introduces primitive $\mathbf Z_2$-coordinates for $x$, imposes the equation of $X$ and cross-multiplies the equality $T=s(x)$ in homogeneous coordinates, using the power basis at $v$. The denominator has no zero on the primitive tuples. One can test the joint system by compactness of the projective local models.

A point supplied by the promised bound gives an $F$-point on one of (5) satisfying the condition, so its tests cannot fail. If any one twist passes every finite test, §2 gives an $F$-point of (5) whose local coordinate is $s(x)$ for some $x\in X(\mathbf Q_2)$. By (4) this is a rational point on $X$. In particular in the negative case all finitely many representatives fail at finite stages. Run those negative searches in parallel with enumeration on $X$. This proves the criterion.

The same construction actually works for arbitrary closed subvarieties of $\mathbf P^3$ over $\mathbf Q$. This explains why a general procedure for obtaining the missing bound should not be inferred from the one-dimensionality of (5).

## 5. What rational surface geometry gives for this bound

For the single function (3) a bound covering **all** rational points is impossible on every soluble smooth cubic surface. In fact any finite set of excluded primes can be avoided by a new prime of ramification on a rational point, even in any prescribed Zariski dense open.

To see this take a dominant rational parametrization of $X$ over $\mathbf Q$ by the plane, available by [Segre's theorem as recalled in Kollár, *Unirationality of cubic hypersurfaces*](https://arxiv.org/abs/math/0005146). The function $s$ is nonconstant on $X_F$, since the two independent linear forms in its presentation have nonconstant ratio on a nondegenerate cubic surface. The pulled-back $u$ cannot be a cube over $\overline{\mathbf Q}$ on the parameter plane. Otherwise the nonconstant $s$ and its cube-root lift would yield a nonconstant rational map from the plane to the genus-two curve (5) with $d=1$. Restrict to a general line on which the map is nonconstant, which is impossible by Riemann–Hurwitz. Hence some irreducible geometric divisor has order prime to three in the pullback of $u$. This follows also directly by unique factorization of a rational function on the plane.

Choose a smooth point on that divisor away from all the others over a finite extension of $F$. Spread out the divisor, local order and point, and take large rational primes split completely in a Galois closure of that extension. At one completion the divisor is then smooth with a rational residue point, and the other factors of the pullback are units there in local equations. Take a parameter point at valuation-one distance from the divisor by smoothness and one further congruence. Rational parameter points satisfying these congruences can avoid every prescribed proper algebraic exceptional set. Their images give the claimed rational points on $X$, since the order of $u$ at the chosen place is the indicated order on the divisor. This argument also permits any finite list of simultaneous new primes of this kind by weak approximation.

Thus the usual rational parametrizations spread ramification over arbitrarily many primes. A successful use of §4 would have to select a point with controlled support. The argument above neither rules out such a point nor constructs it with a bound independent of finding it.

## 6. Automorphy and the marked class

The [automorphic Riemann hypothesis statement](https://github.com/constantterm/gln/blob/9924a353/Results/Main.lean#L132-L153) and functorial products must also be distinguished from a simultaneous nonvanishing theorem. In unitary normalization the centre itself lies on the allowed line of zeroes. Root number $-1$ for a self-dual factor can even force a zero there. Passing to an isobaric direct sum adds orders at the centre. A bound showing that this sum is strictly below the number of prescribed vanishing conditions would be extra input, with control of conductors and of the number of constituents. The formal location statement alone supplies no such strict bound.

In addition the sought conclusion is an integral Kummer condition at three. In the indicated BSD framework, rank zero on a twist with a mark outside the torsion Kummer image precludes its genuineness. A positive rational rank need not identify which first classes are genuine. The norm test in [xu_tower_orbit, §§174–176](xu_tower_orbit.md) is a specific obstruction. If any old dual partner pairing nontrivially with the mark remains a norm over a splitting field of a proposed twist, then that twist cannot realize the mark. There are unramified families of arbitrary rank over moving fields with this preservation simultaneously for all old classes, including genuine point norms. An analytic approach must remove the actual integral obstruction or lead to different geometry such as a bound in §4. These observations do not exclude a new proof using further consequences of automorphy.

## 7. Every individual finite problem already lifts over a fixed Sylow subgroup

The next observation does not require the section conjecture, the diagonal construction or the finite-index theorem. Let $k$ be a number field and $X/k$ smooth, projective and geometrically integral, with
$$
                           X(\mathbf A_k)^{\operatorname{Br} X}\ne\varnothing .
$$
Let $P\subset G_k$ be any fixed pro-three Sylow subgroup. For each finite Galois extension $E/k(X)$ set
$$
 D=\operatorname{Gal}(E/k(X)),\quad k_\Delta=E\cap\bar k,\quad
 \Delta=\operatorname{Gal}(k_\Delta/k),\qquad N=\ker(D\to\Delta).
$$

**Proposition.** There is a continuous homomorphism $P\to D$ lifting the restriction of $G_k\to\Delta$. One can solve any finite diagram of such problems simultaneously with compatible lifts. If $N$ admits a $D$-stable normal series with cyclic factors, there is even a continuous lift $G_k\to D$. In particular this holds for $D$ a three-group.

Here a lift need not be surjective. Compatibility for a finite diagram means that the maps between targets are the given quotient maps from the field inclusions. For the Sylow statement we can take the compositum before solving. For the statement over $G_k$ we require the series condition on the composite problem.

**Proof.** Embed $D$ into $\mathrm{SL}_n(k)$ with $n\ge 2$, for instance by the regular representation with an extra inverse determinant character. Give $\mathrm{SL}_n\times\operatorname{Spec} k_\Delta$ the right action of $D$ by right multiplication on the first factor and precomposition of embeddings with the image in $\Delta$ on the second. The quotient
$$
                       V=(\mathrm{SL}_n\times\operatorname{Spec} k_\Delta)/D
$$
is a homogeneous space under left $\mathrm{SL}_n$, with geometric stabilizer $N$. The outer Galois action on the stabilizer is the one induced by conjugation through the lifts in $D$ of the action on $k_\Delta$.

For any extension $K/k$ with a chosen embedding of the constants into a separable closure, $V(K)$ is nonempty exactly when $G_K\to\Delta$ lifts continuously to $D$. Indeed a representative of an invariant orbit can be chosen of the form $(g,\iota)$ with the chosen embedding $\iota$ on constants. Then $\sigma(g)=g d_\sigma$, with $d_\sigma$ uniquely determined and projecting to $\iota^{-1}\sigma\iota$ on $k_\Delta$. This is the required homomorphism. Conversely given the lift, Hilbert 90 for $\mathrm{SL}_n$ gives $g$, producing an invariant orbit. For $K=k(X)$ the original quotient supplies the lift.

Take a smooth projective compactification $\bar V$. The rational map $X\dashrightarrow V$ yields a morphism $X'\to\bar V$ from a smooth projective modification of $X$ by resolution in characteristic zero. Every local point lifts to $X'$. Indeed the image on local points is closed by properness and contains a dense set by smoothness and the existence of an open isomorphism locus. Birational invariance of the Brauer group on smooth proper varieties and functoriality thus give an adelic point orthogonal to $\operatorname{Br}\bar V$. We may take its component at any one specified finite place in $V$ by a local perturbation on $X'$ into the open locus. Here one may use finiteness of $\operatorname{Br}X'/\operatorname{Br}_0 X'$ for cubic surfaces. In general use finiteness of $\operatorname{Br}\bar V/\operatorname{Br}_0\bar V$ since $\bar V$ is geometrically unirational in characteristic zero, and perturb on $\bar V$.

By [Harpaz and Wittenberg, Théorème A and the moving argument in its corollary](https://arxiv.org/pdf/1802.09605#page=3), there is a zero-cycle of degree one on $V$. Hence some $K/k$ of degree prime to three has $V(K)\ne\varnothing$. The group $P$ fixes a coset in $G_k/G_K$, since this finite set has size prime to three. Choose the associated embedding of $K$ in $\bar k$. Now $P\subset G_K$, and we can restrict the continuous lift supplied by the point on $V$.

Under the series condition [Théorème B of the same paper](https://arxiv.org/pdf/1802.09605#page=3) instead supplies a rational point in $V$ by approximation at the chosen finite place. When $D$ is a three-group, any nonzero normal subgroup $N$ meets the centre nontrivially by the class equation for the conjugation action. Choose there a subgroup of order three and proceed by induction on the quotient. This proves the proposition.

If $N$ is a three-group but $\Delta$ is arbitrary, there is a useful intermediate statement. Take $k_0=k_\Delta^{\Delta_3}$ for the image $\Delta_3$ of $P$. The problem over $k_0$ has total group the preimage of $\Delta_3$, a three-group. The adelic Brauer–Manin condition persists by corestriction, so the stronger lift exists on the whole $G_{k_0}$. For three-group targets one can also impose the local conjugacy classes at any prescribed finite set of places coming from an adelic family on $X'$ as above with images in $V$. Indeed the finite étale $D$-torsor defining the quotient has locally constant fibre classes and Théorème B gives simultaneous approximation.

**Failure of a compactness inference.** The proposition supplies a lift for each target, with no compatibility with a previously chosen lift. The issue remains visible on $P$. Over $k$ containing $\mu_3$, use the single target of the cover $z^3=T$ of the line. The specializations at infinitely many distinct rational primes unramified in $k$ give independent cubic characters of $G_k$ by valuations. They remain independent on $P$, since a pro-three Sylow maps onto every elementary abelian cubic quotient. Thus even for this fixed target the possible continuous lifts on $P$ form an infinite set. In fact this space of continuous homomorphisms to $\mathbf F_3$ is not closed for pointwise convergence. Map $P$ onto the product of these countably many copies of $\mathbf F_3$, and choose a discontinuous linear functional on the product vanishing on the direct sum. Its pullback is discontinuous because the surjection is a quotient map. On every finite set of arguments it agrees with a finite linear combination of coordinates, as the coordinates span the dual of any finite-dimensional subspace on restriction.

Consequently a finite unsolvable embedding problem of the displayed form cannot furnish a negative certificate on the Sylow subgroup in the Brauer–Manin case. A criterion requiring local geometric lifts at **all** places, or coherent choices through an infinite tower with actual continuity, would ask more. This argument does not rule out either of those criteria.

## 8. A smaller encoding field and the scope of the finite tests

The degree-six field in §4 can be replaced by a cyclic quartic. This version has the added feature that the degree is prime to three. Let $F=\mathbf Q(\zeta_5)$, $\sigma:\zeta_5\mapsto\zeta_5^2$, and take the unique place $v$ over two. It has local degree four. Identify a tuple of four $\mathbf Q_2$-coordinates with $a=x_0+x_1\zeta_5+x_2\zeta_5^2+x_3\zeta_5^3\in F_v$. Use the fixed rational function
$$
                  s(x)=3\,\frac{\sigma a}{a},\qquad
                  u(x)=s(x)(s(x)-1)(s(x)-2)^2 .                     \tag{8}
$$
In the rational formula $\sigma$ acts on the coefficients of the linear form. At local tuples it is precisely the automorphism of the local extension. The denominator is nonzero on projective $\mathbf Q_2$-points, and the norm of $s(x)$ is $3^4$, which excludes the finite branch values. Equality for two tuples implies their ratio is fixed by $\sigma$ and hence belongs to $\mathbf Q_2^\times$. If $s(x)=b\in F$, the rational linear equation $3\sigma a=b a$ has kernel dimension one over $\mathbf Q_2$ and therefore over $\mathbf Q$. This gives exactly (4). All arguments of §§4–5 apply to (8) with this smaller field and the same genus-two equation. The proof uses only the proper section conjecture for these curves.

The parameter argument of §5 also excludes a finite list of rational recipes for selecting the bounded-support point. Suppose $X(\mathbf Q)$ is nonempty and $g_1,\ldots,g_r:X\dashrightarrow X$ are nonconstant rational maps over $\mathbf Q$. Given a finite set of excluded primes and a positive integer $M$, there is a rational point $P$ where all maps are defined and **each** $u(g_i(P))$ has at least $M$ prime factors outside that set of order nonzero modulo three. Indeed after composition with a dominant parametrization from the plane, each $s\circ g_i$ is nonconstant by local injectivity and density. The genus-two argument and the valuation-one construction can then be performed for each of them using disjoint sets of rational primes and weak approximation on the same plane. The proof also works inside any prescribed nonempty open of parameter points at finitely many places. This excludes as well a selection rule using a locally constant choice among nonconstant rational recipes at such a parameter point. It leaves open rules depending on unbounded arithmetic data of an input point.

The companion note [Simultaneous ramified Kummer descent](kummer-ramified.md) establishes a stronger obstruction to passing from the conductor criterion to a finite test. On any smooth cubic surface with a Brauer–Manin family, every finite simultaneous list of split power-class tests at levels $3^e$ can be met by global classes with realizations at **every** place. The new primes can be taken outside an arbitrary preassigned finite set. This applies over $F$ after base change, since the Brauer–Manin condition persists by corestriction. At $v\mid2$ one may retain a component coming from $X(\mathbf Q_2)$, moving the original rational local family first to avoid the finitely many zeroes, poles and excluded loci. The old-place construction preserves that component exactly. Consequently even a finite addition of Kummer functions on the base to (8) cannot supply the desired negative certificate on that branch. This concerns varying global twists and does not extend to all finite étale covers of a fixed proper curve.

## 9. One cubic power class over the quadratic cyclotomic field

We can lower the encoding field further and work over $F=\mathbf Q(\sqrt{-3})$ using only closed incidence constraints at rational primes which split in $F$. The geometric idea is to leave a finite fibre of length at most nine. In that range local solubility at the split primes forces a point of degree prime to three. There is an explicit universal function.

Let $\theta=\sqrt{-3}$, $c=\theta$ and $d=1+\theta$. For coordinates $[x:y:z:w]$ put
$$
          A=zx+c y^2,\qquad B=zy+d x^2,\qquad
          s=A/B,\qquad u=s(s-1)(s-2)^2.                             \tag{9}
$$
If $[0:0:0:1]\in X$ the original problem has a visible rational point and may be settled first. Otherwise projection to $[x:y:z]$ gives a finite map $X\to\mathbf P^2$ of degree three, since the coefficient of $w^3$ is nonzero and the equation for $w$ is monic after rescaling on each chart.

Let $D$ be the blowup of $\mathbf P^2$ at $a=[0:0:1]$, and let $H,E$ be the pullback of a line and the exceptional divisor. Treat $A,B$ as sections of $2H-E$. Use the pencil $L_T$ cut out by $A-T B$, with the usual convention at infinity, and the pencil with conjugated coefficients denoted by $\bar L_{T'}$.

**Uniform fibre length.** No member of the first pencil and member of the conjugate pencil share a component, even for arbitrary independent parameters in the algebraic closure. Each conic has multiplicity one at $a$, because its tangent is $u_1 x+u_2 y$ for the nonzero coefficient pair $(u_1,u_2)$ of the combination $u_1 A+u_2 B$. Thus $E$ is never a component. Two conics cannot be proportional since their tangents would force proportional pairs and neither $c$ nor $d$ is rational. A reducible member must factor as the tangent line times a line missing $a$. For $u_1=0$ or $u_2=0$ this is impossible. Otherwise normalize the pair to $(1,r)$, so the factorization would be
$$
        (x+r y)(z+r d x+(c/r)y),\qquad r^3=-c/d .
$$
A common tangent component with the other pencil is impossible because $c/d$ is not rational. A common component missing $a$ is impossible because the product of the two coefficients beside $z$ is $cd$, also nonrational. This proves the assertion. It follows that every such intersection on $D$ has length
$$
                              (2H-E)^2=3 .
$$

For each $T\in\mathbf P^1(F)$ the scheme $L_T\cap\bar L_{\bar T}$ descends to $\mathbf Q$. Taking its fibre product over the plane with $X$ gives a finite scheme $V_T$ over $\mathbf Q$ of length nine. It is important here to use the strict transforms on $D$. Leaving the common plane base point in the incidence would add three to the length.

**Small finite schemes.** If a finite scheme $V/\mathbf Q$ of length at most nine has a point over $\mathbf Q_p$ for every rational prime split in $F$, it has a closed point of degree prime to three. In fact let a finite Galois group $G$ split the geometric support and contain $F$ in its associated field. Fix a three-Sylow $P\subset G$. If every closed point has degree divisible by three, no element of the geometric support is fixed by all of $P$. Thus the $P$-orbits have size three or nine. If one orbit has size nine, the action is transitive and some element fixes no point, since the mean number of fixed points is one and the identity fixes nine. Otherwise there are at most three orbits. On each, $P$ acts through a cyclic group of order three, so elements fixing a point there form a subgroup of index three. The union of at most three such subgroups is proper, since they share the identity. Again some element fixes no geometric point. It acts trivially on $F$, and Chebotarev gives a split prime with this Frobenius class outside all bad primes. This contradicts local solubility. The argument uses only the geometric support and so covers nonreduced fibres too.

**Conditional criterion with (9).** Assume the proper section conjecture for the smooth proper genus-two curves
$$
                         C_b:\quad b Z^3=T(T-1)(T-2)^2
                           \qquad (b\in F^\times).
$$
Then it suffices to compute from $X$ a finite set $S_X$ of primes of $F$ such that, when the surface is soluble, at least one rational point where $u$ is defined and nonzero has $\operatorname{ord}_{\mathfrak p}u\equiv0\bmod3$ outside $S_X$. As before one can add all primes over three. The estimate is also necessary for a decision algorithm, since after a positive decision one can search on this dense open by unirationality.

Take the finite list of possible $b$ modulo cubes. In the finite descent test of §2 impose at **every** split rational prime $p$ the following joint condition. For the two local $T$-coordinates over $p$ the corresponding conics, with the two embeddings of the coefficients in $F$, have a common point of $D(\mathbf Q_p)$ mapping to the projection of some $X(\mathbf Q_p)$-point. This is a closed subset of the product of the two local coordinate spaces, since one projects a closed incidence in projective varieties. Failure is semidecidable by local congruences. Explicitly impose the conditions at increasing finite lists of split primes, along with the ordinary local tests at the other places. The inverse-limit argument of §2 is unchanged since these are closed conditions on the same compact product. If a finite quotient has no compatible lift, each of its finitely many candidate lifts fails at a finite place or a finite pair of places. Joint conditions here concern disjoint pairs of places.

The promised point passes these tests for its own $b$. Conversely if one $b$ passes all finite tests, the section conjecture supplies an $F$-point of $C_b$ whose local coordinates satisfy every paired incidence, by local Kummer injectivity as in §2. For its $T$, including any branch value, $V_T$ has a point at every split prime. The small finite scheme argument gives a point of $X$ over an extension of degree prime to three. The [degree theorem for cubic surfaces](https://arxiv.org/abs/2609.15930) gives a rational point. This proves the criterion.

In this formulation the fixed function is over the smallest number field containing the cube roots of unity. Local conditions involve two places at a time. The equivariant form of [finite Kummer descent, §8](kummer-ramified.md) shows that any finite list of cubic power-class conditions imposed directly on the surface admits a simultaneous adelic specialization respecting these pairs at **every** split prime in the Brauer–Manin case. This permits the twist to vary. The finite-scheme argument does not construct the missing support bound.
