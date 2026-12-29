> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Effective bounds and a one-pencil criterion for cubic surfaces

26 December 2026. Research note for C17, C19 and C30 §§1,6. All surfaces below are smooth projective cubic surfaces over $\mathbb Q$. The conclusions about effectivity are conditional on the specific inputs indicated. I have read the external statements and verification reports, without independently replaying the Lean proofs.

## 1. A sufficient and necessary prime bound

Let $U$ be the complement of the 27 geometric lines on $X$. For any one line $L$, let $K$ be a Galois splitting field of the lines and choose coordinates on the pencil of planes through $L$ over $K$. Write $t_L(P)\in\mathbb P^1(K)$ for the plane through $L$ and $P\in U(\mathbb Q)$. The five tritangent planes through $L$ give five distinct values $a_1,\ldots,a_5$. These are the five reducible residual conics of the pencil. The values remain distinct outside an effectively computable finite set $S$ of finite places of $K$.

For $t\ne a_i$ and $v\notin S$, let $m_v(t)$ be the total contact multiplicity with these values. In locally primitive coordinates this is the sum of the valuations of the five two-by-two determinants of $t$ and $a_i$. At most one summand is nonzero. Put
$$
 A(t)=\frac1{[K:\mathbb Q]}\sum_{v\notin S,\ m_v(t)=1}\log Nv.
$$

**Criterion.** Assume effective truncated Vojta for $\mathbb P^1/K$ with five punctures, for $K$-rational points only. On any decidable class of smooth cubic surfaces, deciding rational solubility is equivalent to computing a bound $B(X)$ with the following property. Whenever $X$ is soluble, for some $P\in U(\mathbb Q)$ and some $L$, all places with $m_v(t_L(P))=1$ lie over rational primes at most $B(X)$. One can instead prescribe a single line effectively from the input. There is no restriction on the primes of higher multiplicity. The bound need only hold for one point.

**Proof.** If a decision procedure is given, first use it. In the positive case search for a point of $U$ and factor its five determinants. This terminates because a soluble smooth cubic is unirational over $\mathbb Q$ by [Kollár, Theorem 2](https://arxiv.org/abs/math/0005146). In the negative case any bound works.

For the converse, write $h$ for absolute logarithmic height. The five-point inequality gives, off an effectively computable finite set,
$$
 (3-\epsilon)h(t)\ \le\ N^{(1)}(t)+C,\qquad
 N^{(1)}(t)=\frac1{[K:\mathbb Q]}\sum_{v\notin S,\ m_v(t)>0}\log Nv.
$$
Here $\deg(K_{\mathbb P^1}+\sum a_i)=3$ and the field discriminant term is constant. The [effective statement](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveVojta.lean) uses computable codes for the geometric input, exceptional cut and additive constant. See the [scope statement](https://github.com/openai/math/blob/main/lean/docs/383.md) and [Sutherland's verification report](https://math.mit.edu/~drew/vojta/). The classical five-point version just displayed is the exact input to this criterion.

By the product formula the untruncated finite count is at most $5h(t)+C_1$. For each $a_i$ the determinant contributes at most $h(t)+h(a_i)+\log 2$. Since $2\,1_{m>0}\le m+1_{m=1}$,
$$
             (1-2\epsilon)h(t)\ \le\ A(t)+2C+C_1.
$$
With $\epsilon=1/4$, the putative prime bound therefore bounds $h(t)$ effectively, since $A(t)\le\sum_{p\le B(X)}\log p$. Enumerate all such $K$-points by effective Northcott and add the finite exceptional set. One may even replace the prime bound by a bound $A(t)\le(1-\delta)h(t)+C_X$ with computable $\delta>0,C_X$, taking $0<2\epsilon<\delta$.

If there is a rational line, answer positively. Otherwise the plane $H_t$ corresponding to a surviving value cannot be rational. A rational plane through $L$ would also contain a distinct conjugate and its cubic section would be three geometric lines, one of the five excluded values. Hence every rational point in $H_t$ lies in the intersection of its conjugates, a rational linear space of dimension at most one. Restrict the cubic to that space, solve by rational factorization, and discard points on the lines. A contained line was already handled. This gives a finite test using no rank algorithm or Tate–Shafarevich assumption. If the line was unspecified, try all 27. This proves the criterion.

There is a direct height comparison. If $L$ has a skew conjugate $L'=\sigma L$, the intersection of $H_t$ and $\sigma H_t$ meets $L,L'$ at two distinct points $Q,Q'$ of heights at most $h(t)+O_X(1)$. Its third point is $P$ because $P$ is off the lines. The secant formula has bidegree $(2,2)$, giving $h(P)\le4h(t)+O_X(1)$ with computable constants. If the orbit is pairwise incident, it has at most three members. Two conjugates give a rational intersection point when the orbit has size two, and a concurrent triple gives a rational Eckardt point. A triangular triple is coplanar. The three conjugate planes through $P$ intersect the triangle plane in its three sides and hence meet in a single point $P$ by linear algebra, giving $h(P)\le3h(t)+O_X(1)$.

**What remains.** No algorithm for $B(X)$ is obtained here. In particular a bound on the number of primes, even with multiplicities, gives no upper bound on their logarithmic weights. The criterion locates the missing control on one pencil independently of any simultaneous twist. The least-point result of [Browning–Zanoli, Theorem 1.4](https://arxiv.org/pdf/2611.33932) permits exceptions of density zero in the space of equations. Every fixed proper geometric moduli locus can lie in such an exceptional set.

## 2. An explicit gluing bound from the released order statement

Use the decomposition of C30 with $m=2,3$, $r=5-m$, $C$ the pure factor and $W$ the minority factor of the principally polarized $J$. Assume the geometric inputs of the project's finiteness section. In particular $C\simeq E_0^r$ geometrically for the equianharmonic elliptic curve, $\operatorname{Hom}(C,W)=0$, and $D=C\cap W$ is the kernel of the polarization restricted to $C$. Write $N=\exp D$ and $\mathcal O=\mathbb Z[\zeta_3]$.

The released [UniformEndRings statement](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/further/statements/AbelianVarietyEndomorphismRings.lean) bounds the absolute **regular trace discriminant** of $R=\operatorname{End}_{\overline{\mathbb Q}}J$ by $a^a$ for $a=\operatorname{ack}(6,14)$, because $J$ has dimension five and is defined over $\mathbb Q$. The definition of `Order` specifies that discriminant bound separately from the cardinality of the list of orders. See the [independent report](https://math.mit.edu/~drew/alpoge-anon-claude/further/). Treat this external statement in its classical interpretation as an input.

In fact, with $R_W=\operatorname{End}_{\overline{\mathbb Q}}W$,
$$
      (3r^2)^{r^2}\,|\operatorname{disc} R_W|\,|D|^{2r}
                 \ \mid\ |\operatorname{disc}R|,
      \qquad
      (3r^2)^{r^2}N^{4r}\le a^a .
$$
Every geometric endomorphism preserves both factors by the Hom vanishing and duality. Thus $R$ is a full suborder of $R'=M_r(\mathcal O)\times R_W$. For the Hermitian Gram matrix $H$ of the restriction to $C$, identify $D$ with $H^{-1}\mathcal O^r/\mathcal O^r$ in period coordinates. A pair $(u,0)$ descends through the gluing exactly if $u$ kills $D$, equivalently $u\in M_r(\mathcal O)H$. Therefore the additive quotient $R'/R$ contains the image of $M_r(\mathcal O)\times0$ of order $|\det H|^{2r}=|D|^r$. The index enters the discriminant squared. The regular trace on the matrix algebra is $r$ times the field trace of the matrix trace, so its order has absolute discriminant $(3r^2)^{r^2}$ by the matrix-unit basis. Finally the polarization kernel has a perfect alternating pairing and hence $|D|\ge N^2$. In the nonsplit exchange $r=2$ and $|D|=M^4/9$, giving $(4/3)^4 M^{16}\le a^a$ for the common elliptic degree $M$.

The resulting computable bound is far too large to enumerate in practice. It bounds the possible pure Hermitian lattices, without bounding rational point heights on their associated cubic surfaces or excluding a positive-dimensional low-level moduli family.

## 3. An alternative algorithm using effective weak Lang

Here is a separate way to make the uniformity step in the project's uniform-gluing argument effective. Assume a procedure returning a proper closed subset containing all rational points of any smooth projective variety of general type over a number field. This is the only arithmetic input for this section. It would follow from effective Vojta with empty boundary and big error bundle equal to the canonical bundle. The algorithm uses [Abramovich's fibre-power theorem](https://arxiv.org/abs/alg-geom/9604024) and adapts [Abramovich–Voloch, §§2–3](https://nyjm.albany.edu/j/1996/Abramovich-Voloch.pdf).

Let $Y\to B$ be a presented family over a number field $k$ whose geometric fibres have all positive-dimensional subvarieties of general type. One can compute a uniform upper bound on the number of $k$-points of a fibre over $B(k)$. Start $F_n$ at the open variety of distinct ordered $n$-tuples in the same fibre. Maintain closed subsets relative to those opens. Dovetail these operations fairly, introducing arbitrarily many indices.

* For each coordinate selection $\pi$ from $m$ down to $n$, intersect $F_m$ with $\pi^{-1}F_n$ and $F_n$ with the relative closure of $\pi F_m$.
* For each surviving geometric irreducible component dominating a positive-dimensional general-type variety by a rational map, replace it by a proper closed subset containing its $k$-points. Work over a finite extension defining the component, target and map, and use effective weak Lang on a smooth projective target. Include indeterminacy in the cut. Such maps can be found by enumeration over algebraic numbers. Verify smoothness, projectivity, dominance and general type by elimination and an exhibited pluricanonical system with full-dimensional image. These finite witnesses exist over algebraic numbers by spreading out and specialization even if an existence theorem is first applied over $\mathbb C$.

Any finite stage retains every distinct tuple from any rational fibre with at least as many rational points as the largest index yet used. If an empty $F_n$ occurs, that largest index minus one is a valid bound.

For termination take the componentwise eventual closed sets, which exist by Noetherianity. Suppose all are nonempty. Their projections are dense and no component can dominate a positive-dimensional general-type variety. For every component $G$ of every $F_n$ take the dimension of the whole generic fibre of $F_{n+1}$ over $G$, and minimize these integers to obtain $\delta$. Zero is impossible. A zero-dimensional generic fibre gives a uniform finite bound on its cardinality over a dense open of $G$, whereas projections of longer distinct tuples are dense there and supply arbitrarily many different next entries.

Choose a minimizing $G$. Follow a chain of dominating components of the next levels with maximal generic relative dimension at each step. The component obtained after $j$ steps has relative dimension at least $j\delta$ over $G$. By the coordinate projections it lies inside the $j$-fold fibre power of $F_{n+1}|_G$, whose generic dimension is $j\delta$. It is therefore a dominant component of that power. It uses only components over $G$ of maximal relative dimension $\delta>0$, since a smaller factor would lower the dimension. Taking closures in $G\times_B Y$ if necessary, Abramovich–Voloch Proposition 2.1 applies to those components. For sufficiently large $j$ the component dominates a positive-dimensional variety of general type, a contradiction. No numerical bound on the power in that theorem is needed.

For a fixed variety $V$ with the stated geometric property, apply this algorithm to the Weil restriction of $V$ along the universal degree-$d$ finite étale algebra over the space of monic squarefree polynomials of degree $d$. The geometric fibres are $V^d$, with the same property by the product result used in Abramovich–Voloch §3.2. For affine charts the restriction is obtained by expanding equations in the power basis. Summing the bounds for finitely many affine charts and varying $d$ through the desired range gives an effective bound over fields of bounded degree. With explicit equations for the project's two high-level Siegel moduli spaces and their cited geometric hyperbolicity, this makes the scalar-graph counting argument effective. Section 2 avoids these additional moduli inputs.

## 4. Effective finite tests after the geometric list is given

Suppose representatives $Z$ of finitely many geometric classes have been supplied. Enlarge a Galois field $L/\mathbb Q$ to define $Z$, all isomorphisms between its conjugates and the auxiliary pure Hom data used in the arithmetic-forms argument. Fix an absolute pro-three Sylow $\mathcal P$, write $P$ for its image in $\operatorname{Gal}(L/\mathbb Q)$ and put $K=L^P$. Assume that for each relevant rational form $X$ a geometric isomorphism $f:Z\to X$ is fixed by $\mathcal P\cap G_L$. This is automatic when $3\nmid|\operatorname{Aut}Z|$ by orbit counting. For noncyclic repetitions it is the specific projective triviality assertion needed from the project's repeated-forms argument.

Now $f^{-1}g(f):{}^g Z\to Z$ factors for $g\in\mathcal P$ through $P$. Enumerate all coherent systems of these isomorphisms for the finite group $P$. Each descends $Z$ to a cubic over $K$ by the intrinsic anticanonical embedding and linear descent on its four-dimensional space of sections. At least one resulting cubic becomes isomorphic to $X_K$ over an extension of degree prime to three, since that isomorphism is fixed by $\mathcal P$. This gives a finite list of tests, recognizable by solving the finite projective isomorphism schemes and testing orbit degrees. Solubility agrees by [Alexeev–Schreieder, Theorem 1.2](https://arxiv.org/abs/2609.15930) and $3\nmid[K:\mathbb Q]$. No extension of a guessed cocycle to the full absolute Galois group is needed.

A finite list of tests still requires answers for the individual cubics. Without those bits it gives only a nonuniform existence assertion on the corresponding promise class. None of these reductions proves a terminating negative search for all smooth cubic surfaces.

## 5. Why the prime bound needs an actual point

The ordinary étale–Brauer–Manin set of $X$ equals its Brauer–Manin set. Over $\mathbb C$ the surface is the blowup of the plane at six points and is simply connected. Thus every finite étale torsor comes from the ground field. A twist makes it admit a section, and pulling Brauer classes back along the section lifts every Brauer-compatible tuple. By [Cao–Demarche–Xu](https://arxiv.org/abs/1604.02709) and [Cao](https://arxiv.org/abs/1704.05425), ordinary descent under linear algebraic groups and its iterates give the same set. This rules out a stronger negative certificate obtained merely by iterating those tests on the proper surface.

There is also a specific issue for the open-surface method in C19. Assume its twenty-prime construction at a fixed exponent $n>1$, with the fresh good primes away from $n$ and with one transverse line at each, away from all crossings. Even the condition of **no new simple contacts** in §1 can then be imposed on the local witnesses at this level. At a fresh prime $q$ replace the transverse parameter with valuation one by one with valuation $1+n$, keeping the leading unit and the smooth coordinate along the line. In a local splitting field each geometric unit is a fixed integral power of that parameter times a unit. Its quotient following the change is the corresponding power of $q^n$ times a principal unit. The same statement holds in the torus over the ground field because the line column is Frobenius-fixed, and principal units admit $n$th roots at $q$. Thus the global Kummer class still matches. The fibre of each pencil over a special value is a pair of lines after the base line is removed. At a smooth point of just one line each special contact has multiplicity zero or $1+n$. Exclude the finitely many bad model primes from the outset. At all other unprescribed primes the old witnesses are integral on the open.

This observation concerns local Kummer witnesses at a finite order. It gives no global parameter $t\in K$ to which the height inequality could be applied. It explains why simply imposing the additional contact condition on the existing finite-level construction cannot supply the missing implication.
