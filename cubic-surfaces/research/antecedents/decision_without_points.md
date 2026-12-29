> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 14–272*

## 1. The setting and what is used

Work over a **fixed** number field $K$ containing $E=\mathbb Q(\zeta_3)$. In an application allowing descent of a point to the original surface, the degree of $K/\mathbb Q$ must be prime to three. Let $A/K$ have an order-three action $\sigma$ satisfying $1+\sigma+\sigma^2=0$, with an invariant polarization. Write $\lambda=\sigma-\sigma^2$, so $\lambda^2=-3$. Consider scalar twists $A_t$ by adjoining a cube root of $t$. Exclude a fixed finite set $S$ including three and the bad primes. Write
$$
 R=\prod_{v\notin S,\ 3\nmid v(t)}Nv.
$$
Here $v(t)$ is normalized to be integral. All asymptotics are for fixed $K,A,S$ as $R$ grows. The finitely many local twist classes at $S$ affect only constants.

Use [paper VII, Theorem 1.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L155-L196) for finiteness, the leading coefficient with all finite factors, and nonvanishing for $\Re s>1$. In the analytic argument for a pure factor we additionally use the classical **entire finite-order functional equation** for the relevant Hecke functions. The argument needs no nonvanishing in a fixed disk about the central point. For a general mixed factor I have not obtained the same analytic estimate from VII.

## 2. Period, minima and rank

At a new prime the cubic local extension is totally and tamely ramified. Let $u$ be a local uniformizer in that extension and $\tau$ a generator with $\tau u=\zeta_3 u$. In twisted descent the condition on each diagonal Lie coordinate is $\tau x=\zeta_3^{e_i}x$, where $e_i=1,2$. Define
$$
 a_v=\tfrac13\sum_i e_i,\qquad
 W=\sum_{v\mid R} a_v\log Nv,
$$
where $v\mid R$ refers only to the new places in the defining product. Inverting the local twisting character exchanges the two exponents. Then
$$
 \Omega_K(A_t)\asymp_{K,A,S} e^{-W}.
$$
Indeed the Néron model is obtained locally as the fixed locus of tame descent in the Weil restriction of the good model. Fixed points are smooth by averaging infinitesimal lifts, and the Néron property follows from the mapping property upstairs. Thus the invariant Lie lattice in each coordinate is $u^{e_i}\mathcal O_{K_v}$. The determinant index gives the displayed factor with the negative sign. Equivalently pull an invariant differential of $A_t$ back to the fixed variety upstairs. The scalar multiplying a fixed differential cancels over all places by the product formula, with absolute values averaged over the extension. At unramified good places the index is one.

For the fivefold of signature $(4,1)$ these costs are $2,3$. On a pure component of dimension $g$ they are $g/3,2g/3$, and on a mixed component with one minority direction they are $(g+1)/3,(2g-1)/3$. These statements concern the full Néron period, not just the complex torus.

**Height lower bound.** In a fixed invariant polarization, any nontorsion vector on $A_t(K)$ has squared norm at least $\kappa\log R-O(1)$ with $\kappa>0$ independent of $t$. Indeed identify it with $x$ on $A$ over $L=K(\sqrt[3]{t})$. At every new place inertia identifies the reductions of $x$ and $\sigma x$. Unless $x$ is fixed, a nonzero coordinate minor in a fixed projective embedding shows by the product formula that
$$
 \log R \le [L:\mathbb Q]\big(h(x)+h(\sigma x)+O(1)\big).
$$
Use a fixed symmetric ample bundle and compare naive with canonical heights. Fixed points are killed by $\lambda$. This also bounds the torsion uniformly, since for large $R$ every torsion vector must be fixed. The same observation on the Albanese torsor works after a fixed extension choosing a branch line as origin.

**Rank bound.** The module $A_t[\lambda]$ is fixed. On the fixed splitting field $F$ for it, restriction of the first Selmer classes is valued in a fixed number of copies of $F^\times/F^{\times3}$ with valuations divisible by three outside the primes over $S$ and the new support. The kernel of restriction is fixed finite, and units and three-class groups here are those of a fixed field. Thus
$$
 r=\operatorname{rank}_{\mathbb Z} A_t(K)=O(1+\#\{v\mid R\})=o(\log R).
$$
The first bound follows since $r/2$ is at most the first Selmer dimension. The second follows by bounding the number of prime ideals with any fixed small norm, or by factorial growth of the product of distinct rational primes.

Let $\mathcal R$ denote the actual BSD regulator and $\mathcal R_{\rm pol}$ the Gram determinant for the chosen polarization. By [paper VIII, §5](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L1874-L1928), the latter differs by the polarizing index, between one and $D^r$ for a fixed $D$ since the cokernel is killed by a fixed integer. The polarization and the isogeny back both descend on every twist. If $r>0$, Minkowski's second theorem with the Euclidean ball gives
$$
 \mathcal R\ \ge\ (c\log R/r)^r,
$$
after adjusting $c>0$. For rank zero set $\mathcal R=1$. In particular the regulator is at least one for all sufficiently large $R$.

## 3. Subpower leading coefficients when the analytic hypotheses hold

Suppose the functions $L(A_t/K,s)$ have entire finite-order continuations with the expected functional equations, fixed archimedean factors and conductors at most $O(R^C)$ for a fixed $C$. Then
$$
 L^*(A_t/K,1)=L^{(r)}(A_t/K,1)/r!\ \le R^{o(1)} .
$$
Here is the detail relevant to varying rank. By absolute convergence and the functional equation, the three-lines principle gives a polynomial bound in $R(2+|\Im s|)$ in each fixed strip around $1$. On a disk centered at $2+i u$ of radius $1-\delta/4$, $\log L$ exists by VII, with its branch fixed by the Euler logarithm at the center. Its real part is bounded by $O_\delta(\log(R(2+|u|)))$. Borel–Carathéodory gives the same bound for the whole logarithm on radius $1-\delta/2$. On radius $1/4$ it is bounded independently by absolute convergence. Hadamard's three-circles theorem now gives a bound $O_\delta((\log(R(2+|u|)))^\theta)$, $\theta<1$, on radius $1-\delta$ for small fixed $\delta>0$. In particular $|L|$ is subpower on the line $\Re s=1+\delta$. Reflection costs only $R^{O(\delta)}(2+|u|)^{O(\delta)}$ on the opposite line. Applying three lines again, with an auxiliary Gaussian or polynomial weight for the imaginary direction, gives $R^{O(\delta)+o(1)}$ on $|s-1|\le\delta/2$. Cauchy's inequality costs $(2/\delta)^r=R^{o(1)}$. Let $\delta$ tend to zero after taking the upper limit.

Consequently the BSD formula and $c_v\ge1$ give
$$
 \boxed{\quad \mathcal R\cdot\#\Sha(A_t/K)\le \exp(W+o(\log R)).\quad} \tag{1}
$$
A fixed degree twist at a good prime with nontrivial scalar inertia has conductor exponent $2g$ by the tame conductor formula, so the conductor hypothesis causes no problem.

In particular this applies to a fixed equianharmonic elliptic axis over a field containing $E$, via its two Hecke characters. The same applies to a restriction of scalars of such an axis from a fixed extension, by induction of Euler factors. For the general fivefold VII does not assert the additional entire functional equation. Its reflection proposition [expressly requires an extra hypothesis](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L6832-L6865). Nor can one use an eventual numerical estimator as a certified bound uniformly in the twist. See [paper VI, finite Euler data](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/build/main.tex#L24344-L24394) and [VII, bounded-order prime estimates](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L7996-L8060). The latter allow the ramification product to move in a specified range relative to the prime scale. I see no central upper bound on $L^*$ for a moving general fivefold from that statement.

## 4. Pure axes, moving witnesses and gluing

**Pure part.** After a fixed extension of degree prime to three, the pure factor of dimension at most four is deck-equivariantly isogenous to a product of restrictions of scalars of equianharmonic elliptic axes, with inducing degrees one or three. To see this, identify the pure factor geometrically up to isogeny with $E_0^g$ for the equianharmonic elliptic curve. Keep a Sylow three-subgroup of the finite Galois action on $\operatorname{Hom}^0(E_0,A)$, a vector space over $E$. Complex irreducibles of this group have degree one or three. More precisely every nontrivial action of a finite three-group on an $E$-space of dimension at most four can be decomposed as follows.

For an irreducible $E$-summand, quotient the group by its kernel. If the quotient is abelian, the image is cyclic and the irreducible space is a cyclotomic extension of $E$. Its dimension is one or three. In the latter case the character has order nine and this representation is induced from its order-three restriction to the index-three subgroup. If the quotient is nonabelian, take an element $b$ central modulo the center and noncentral. Its commutator with some $x$ is central and nontrivial. The center is cyclic since it embeds in the finite multiplicative subgroup of the endomorphism division algebra's center. A central element of order nine would supply scalars $E(\zeta_9)$, leaving at most one dimension over that field and forcing commutativity. Thus the center has order three and acts by $E$-scalars. Now $b^3$ is central. If $b^3\ne1$, then $b$ has irreducible polynomial $T^3-b^3$ and its centralizer acts through $E(\zeta_9)^\times$. The centralizer has index three, and the action there can involve ninth roots. This case requires the following qualification.

The faithful group in that case is contained in $E(\zeta_9)^\times\rtimes\operatorname{Gal}(E(\zeta_9)/E)$ acting semilinearly, because $b$ generates the field and conjugation sends it to a central scalar times itself. Multiply an element inducing a nonidentity automorphism by a power of $b$ to arrange that its cube is one. This is possible since the norm of $b$ is $b^3$, generating $\mu_3$. The resulting element is noncentral of order three. Use it instead of $b$. It is central modulo the center because the finite three-subgroup of $E(\zeta_9)^\times$ lies in $\mu_9=\langle b\rangle$, with commutators in $\mu_3$.

Thus one may take a noncentral $b$ of order three central modulo the center. Its three eigenspaces over $E$ are cyclically permuted by $x$. All have dimension one. This is induction from a $\mu_3$-character of the stabilizer of an eigenline. The geometric Hom descriptions descend the resulting isogenies. Passing from an induced summand to its individual axis over the degree-three field computes its $L$-function and regulator estimate. This operation is **not** a degree-three descent of a rational point.

Accordingly, on the pure side (1) is available after the indicated fixed prime-to-three extension. In particular if the pure part has dimension at most two, every axis separates over a prime-to-three extension. All constructions below then take $t$ over the chosen new fixed field. Restricting a twist initially defined over a smaller field changes $R$ and must be charged.

**Height of a genuine class.** Let $u_1\le\cdots\le u_r$ be the Euclidean successive minima of the Mordell–Weil lattice in the polarization metric. Each span of lattice points of norm at most a given bound is $\sigma$-stable and hence even dimensional. Therefore $u_{r-1}=u_r$ in positive rank, and Minkowski's second theorem gives
$$
 u_r^2\le \frac{C^r r^{r/2}\sqrt{\mathcal R_{\rm pol}}}{(\kappa\log R)^{(r-2)/2}}
 \le \sqrt{\mathcal R}\,R^{o(1)} .
$$
The last loss uses $r=o(\log R)$. Given a coset modulo $\lambda$, express a representative in the real basis obtained by applying $\lambda$ to independent vectors of lengths at most $u_r$. Round all coefficients. The remainder still represents the original coset, has norm at most $\sqrt3 r u_r/2$, and its torsion part is harmless. Thus each genuine first class has a representative of canonical height
$$
 \hat h\ \le\ \exp\big(W/2+o(\log R)\big).
$$
In rank zero use torsion. On an elliptic axis with $a_v=1/3$ throughout, this gives $R^{1/6+o(1)}$. The geometric torsor point obtained by division has the same order of height upstairs on the fixed variety. For a fivefold even granting the additional analytic hypothesis, the best orientation here gives $R^{1+o(1)}$.

**Length of a nongenuine lift.** Suppose the $\lambda$-Selmer mark $\eta$ lifts to $\mathrm{Sel}_{\lambda^n}(A_t/K)$. If its image $\xi$ in $\Sha(A_t/K)$ is nonzero, the lift has image $x$ with $\lambda^{n-1}x=\xi$ and $\lambda^n x=0$. Hence $x$ has additive order $3^{\lceil n/2\rceil}$. For a principally polarized factor the perfect alternating Cassels–Tate pairing at three forces
$$
 \#\Sha(A_t/K)\ge 3^{2\lceil n/2\rceil}.
$$
Indeed an element pairing with $x$ to exact order $3^{\lceil n/2\rceil}$ has that much order even modulo $\langle x\rangle$. A fixed polarization of nontrivial degree gives the same bound up to a fixed factor by losing at most its three-primary exponent on mapping to the dual.

Now work on the original integral fivefold. Let $f:J\to\prod A_i$ and $s:\prod A_i\to J$ be fixed deck-linear isogenies with $sf=[D]$, and $b=2v_3(D)$. They descend to every simultaneous twist. If $\xi\ne0$, then for **some** factor the image of $x$ has $\lambda$-length at least $n-b$. Otherwise $[D]x$ would be killed by $\lambda^{n-b-1}$, a contradiction. This argument uses an actual length-$n$ lift on $J_t$, with its local Kummer conditions. Separate first lifts on the factors would not suffice.

In particular assume a sequence of lengths $n\to\infty$ on simultaneous twists. If on every factor either the $\lambda$-exponent of $\Sha[3^\infty]$ is at most $n-b-1$, or (1) holds with
$$
 W_i\le(1-\delta)n\log3\qquad\text{for some fixed }\delta>0,
 \tag{2}
$$
then the original mark is eventually genuine. If $R$ stays bounded, use finiteness of the twist list and of each $\Sha$ instead. This is an existence implication even with ineffective starting constants. A positive witness search can run in parallel. For individual split axes of the favorable orientation, (2) permits $R\le3^{(3-\delta')n}$. For a degree-three induced axis the threefold period must be charged, giving only $R\le3^{(1-\delta)n}$. The favorable full fivefold threshold would be $R\le3^{(1-\delta)n/2}$.

## 5. A lower bound on the price of a scalar prime

At a good degree-one place $v\nmid 6$ of $K$, suppose the arithmetic Frobenius of the unramified fivefold acts as an Eisenstein scalar modulo $\lambda^h$ on the full Tate lattice. Write $q=Nv$. Then
$$
                 q\ \ge\ 3^h/2500. \tag{3}
$$
Changing Frobenius by a deck power does not affect the hypothesis. When the action is the identity modulo $\lambda^h$, at a place of **any** degree, one has the stronger elementary estimate
$$
       3^{5h}\le\#J(\mathbb F_q)\le(1+\sqrt q)^{10}.
$$

Here is a proof of (3). Let $\alpha_1,\dots,\alpha_5$ be the Frobenius roots on one Eisenstein summand of the Tate module and put $T=\sum\alpha_i$. Their characteristic polynomial lies in $\mathbb Z[\zeta_3][X]$. Indeed traces of $\sigma^j\mathrm{Frob}^k$ on the full Tate module are rational integers by the characteristic-polynomial theorem for endomorphisms of the good special fibre. The two coefficient embeddings separate by Fourier projection, and integrality follows from the Weil roots. All $|\alpha_i|=\sqrt q$.

They cannot all coincide. To see this, let $\phi$ be the Tate character of the equianharmonic elliptic curve with the majority deck action. Then
$$
         \det_{E\otimes\mathbb Q_3} V_3 J=\omega\phi^4\bar\phi
$$
for a finite character $\omega$. Indeed the quotient has Hodge–Tate weights zero at every place over three by the $(4,1)$ signature and the Hodge–Tate decomposition, with the two multiplicities exchanged at the opposite embedding. Its inertia image is finite there by [the weight-zero case of Sen's theorem](https://www.math.u-bordeaux.fr/~dbenoua/Documents/Hodge2025-M2.pdf#page=66). Elsewhere inertia is finite by local class field theory, and trivial off a finite set. Global class field theory makes the character finite, with values in $\mu_6$ since the coefficient field is $\mathbb Q_3(\zeta_3)$. At the degree-one prime the CM Frobenius $\pi=\phi(\mathrm{Frob}_v)$ is an Eisenstein integer of norm the split rational prime $q$. Thus $\omega\pi^4\bar\pi$ has valuations four and one above $q$. It cannot be the fifth power of an Eisenstein integer, which it would be if all roots equalled $T/5$.

Consider the polynomial
$$
              \prod_i (Y-(5\alpha_i-T)).
$$
Its coefficient of $Y^{5-j}$ is divisible in $\mathbb Z[\zeta_3]$ by $\lambda^{hj}$, by using the matrix $5\mathrm{Frob}-T$ whose entries are all divisible by $\lambda^h$. For some $j>0$ it is nonzero. Its modulus is therefore at least $3^{hj/2}$ and at most $\binom5j (10\sqrt q)^j\le(50\sqrt q)^j$. This proves (3).

As a consequence, three distinct new degree-one scalar primes at precision $h\ge n-O(1)$ already cost $\log R\ge3n\log3-O(1)$. Even (2) for the cheapest single pure axis cannot then hold with any fixed saving. At one such prime the induced degree-three cutoff already fails. This is a limit on **this quantitative sufficient condition**, not an impossibility theorem for lifts. If scalar precision is needed only at primes outside the final support, or to substantially smaller depth, those primes should not be charged at full cost. The argument does not cover arbitrary higher-degree primes with nonidentity scalar action.

## 6. Can Vojta turn the estimate into a bound on the first witness?

The height in §4 is logarithmic canonical height. Even the best pure-axis estimate is a positive power of the multiplicative ramification product. A bound logarithmic in that product would already be much stronger. In the other direction, ramification of a scalar twist on a point is charged by a collision with its deck translate, as in §2.

For a more precise Vojta check use the fixed Albanese torsor $T$ with its deck action and the quotient $Q=T/\langle\sigma\rangle$. Fixed points are finite. On a resolution $Z\to Q$ the canonical divisor is rationally linearly equivalent to an exceptional divisor with strictly positive coefficients. Indeed $3K_Q$ is trivial since the top form cubed descends in codimension one. The isolated singularities are cyclic quotients of type $1/3(1,1,1,1,2)$ or its inverse. In the toric lattice every nonzero nonintegral vector in the positive cone has coordinate sum at least two, giving discrepancy at least one on new rays. Further smooth blowups over the exceptional locus preserve positivity. One can use a resolution over $K$ isomorphic on the smooth locus.

A marked point away from the fixed locus projects to $y\in Q(K)$ and lifts uniquely to $z\in Z(K)$. Outside fixed bad places a ramified new prime must reduce into the singular locus, since the cover is étale on the complement. Thus its prime weight is charged to the exceptional divisor upstairs. By the height of an effective divisor and the product formula,
$$
       \log R\le C h_{K_Z}(z)+O(1).
$$
Apply [effective truncated Vojta, Theorem A](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L238-L251) with empty boundary over the fixed field and a big bundle pulled back from an ample bundle of $Q$. The resulting inequality off an effectively cut proper subset is
$$
       \log R\le\epsilon h_Q(y)+O_\epsilon(1)
$$
for every fixed $\epsilon>0$. Here $h_Q$ may be chosen comparable, up to constants and bounded errors, to the canonical height of the point upstairs after choosing a fixed geometric origin. The inequality is compatible with every power bound in §4. Moreover the actual tangent-direction construction has image in the fixed surface quotient of the Fano surface inside this fivefold. A proper exceptional subset is large enough to contain that entire source. The inequality supplies no upper bound on $R$ for a first successful witness.

**Missing input.** One possible sufficient target, for any case where the mixed-factor exponent has already been controlled, is a simultaneous ordinary Selmer lift on the integral fivefold for unbounded lengths with the pure-factor costs in (2). The conditions use the same scalar and field and allow the fixed gluing loss. The new BSD input would then force an actual marked point for sufficiently long lifts. No construction of such low-cost lifts on arbitrary surfaces is established here. Without the additional analytic hypotheses even the analogous quantitative estimate for the full mixed part remains unproved.

## 7. Removing the extra analytic hypothesis in dimension two

The mixed surface $W$ of the cubic construction has signature $(1,1)$ and is defined over $\mathbb Q$. Over $E$ the deck element is defined, with rational conjugation exchanging it with its inverse. For this factor the estimate (1) holds for scalar twists over **any fixed tower of cyclic extensions of $\mathbb Q$ containing $E$**, in particular $E$ itself or its compositum with a quadratic field. Here $W_{\rm cost}=\log R$ independently of orientation. I give the argument since only a meromorphic functional equation would be insufficient in §3.

**Quaternionic structure.** On rational homology take an Eisenstein volume form $\omega$ and the conjugate-linear operator $j$ defined by $\mathcal H(x,jy)=\omega(x,y)$ with $\mathcal H$ linear in its first slot. In an orthogonal basis with Hermitian entries $a,b$ of opposite signs its square is a positive rational scalar, namely $-N(\omega_{12})/(ab)$. The two distinct complex-structure lines are orthogonal and $j$ exchanges them conjugate-linearly, so it commutes with the real complex structure. It is therefore a geometric endomorphism up to isogeny. This is also the construction in [the project's determinant lemma](../reductions/scalarell.tex). Together with $E$ it generates a possibly split indefinite quaternion algebra $D$.

If $W$ is geometrically simple its full endomorphism algebra equals $D$, since a division algebra acting on four-dimensional rational homology has dimension dividing four. A product of nonisogenous elliptic curves is impossible since its endomorphism algebra is commutative. In the remaining cases $W$ is a square up to geometric isogeny. The endomorphism algebra is then $M_2(\mathbb Q)=D$ or $M_2(F)$ for an imaginary quadratic $F$.

**Case of full algebra $D$.** Take a prime $\ell\ge5$ and algebraically closed coefficient field $\overline{\mathbb Q}_\ell$. The Tate space is $U\otimes B$, with $D$ acting through the full matrix algebra on the two-dimensional $U$ and $\dim B=2$. The Galois representation normalizes this matrix algebra. By Skolem–Noether it acts projectively on $U$ through a finite group, since the action on the geometric endomorphisms is finite. Pick determinant-one representatives of this finite projective action. Their obstruction is a continuous finite cocycle in $\{\pm1\}$. By Tate's vanishing of $H^2(G_\mathbb Q,\mathbb Q/\mathbb Z)$ with trivial coefficients, multiply by a finite-valued scalar cochain to obtain a finite-image lift. Thus the original representation is an honest tensor product of this Artin representation and a representation on $B$. For the lifting method see [the argument for strong varieties, Theorem 3.3](https://arxiv.org/pdf/2412.03184#page=6).

The representation on $B$ is absolutely irreducible even on the field of all endomorphisms, by Faltings and the double centralizer. It is finitely ramified and de Rham of weights $0,1$ in the Tate-module convention, by tensoring with the dual finite representation and taking a summand. It is odd. Indeed perform the same tensor decomposition on Betti homology over $\mathbb C$. Its two Hodge summands are $U$ tensored with two distinct lines of the multiplicity space, since the endomorphisms preserve Hodge type. Complex conjugation on Betti homology acts by a tensor and exchanges the summands. Thus its multiplicity matrix is trace zero. Under Betti–étale comparison the two multiplicity matrices for complex conjugation agree projectively up to conjugacy, since the decomposition is defined by $D$. Trace zero and the involution identity give determinant $-1$.

Hence $B$ comes from a weight-two modular form by [the regular odd two-dimensional Fontaine–Mazur theorem, in particular Pan's theorem stated as Theorem 1.0.1](https://arxiv.org/pdf/2412.06812#page=2). Over $G_E$ the Artin representation on $U$ commutes with the deck operator, so is a sum of two finite characters. Each deck twist over the indicated tower consequently has two modular factors, obtained by cyclic base change of the weight-two form and finite character twists. The restrictions stay irreducible by the same endomorphism argument. This uses only cyclic base change iterated along the stated tower, not general base change to nonnormal subfields of solvable extensions.

**CM square.** In $M_2(F)$ the deck field is noncentral by signature. It and the center generate an étale algebra of dimension four acting with four one-dimensional eigenspaces over the algebraic closure of the coefficient field. Over $G_E$ these lines are permuted, because the center is Galois-stable and the deck action is defined. Each orbit contributes the induction of a one-dimensional geometric character of the stabilizer, with a Hecke $L$-function by CM theory. A further scalar twist preserves the description.

In either case the automorphic or Hecke functions agree with the geometric functions outside a fixed set, allowing also ramification in the twisting character. At new primes of good original reduction both twisted local factors are one. At fixed omitted places the finitely many possible local twists give bounded factors and bounded inverses on a sufficiently small fixed strip around the center. The modular factor is tempered at finite places by the weight-two theorem and local base change. Thus the estimate of §3 may be applied to the completed automorphic product and transferred to the geometric leading coefficient. Consequently
$$
 \#\Sha(W_t/K)\le R^{1+o(1)},\qquad
 \hat h(\text{a representative of any genuine first class})\le R^{1/2+o(1)}.
$$

**Combined implication.** If the pure threefold is already a product up to deck-linear isogeny of axes or degree-three induced axes over this same fixed field, and all new primes have favorable pure orientation, then any sequence of genuine local-condition Selmer lifts on the integral fivefold with lengths $n\to\infty$ and $R\le3^{(1-\delta)n}$ eventually realizes the mark by an actual point. Here “Selmer lift” means an ordinary Selmer class, without presupposing it comes from a point.

There is a weaker variant for a pure representation that is not monomial over the chosen $K$. Choose a fixed extension $B/K$ of degree $d$ splitting the pure axes individually. A $\lambda$-length-$j$ element restricts to length at least $j-2v_3(d)$ by corestriction. After the fixed isogeny loss some axis over $B$ therefore retains length $j-O(1)$. Charge $R_B\le R^d$ up to fixed factors. The favorable simultaneous condition becomes $\log_3 R\le(1-\delta)\min(1,3/d)n$. The field $B$ is used solely to bound an exponent on $K$. No transfer of a point from degree divisible by three is asserted.

The same induction-of-characters observation covers a mixed factor of any dimension $m$ if the geometric deck-linear endomorphism field in [the project's minority lemma](../reductions/partition.tex) has degree $m$ over $E$. Its rank-one eigenspaces over the split coefficient field are permuted by Galois, so one uses Hecke functions of the stabilizers. This does not supply the missing analytic hypothesis in the general higher-dimensional mixed case.

## 8. Uniformity in the moving quadratic field

The fixed-field restriction can be removed in the most relevant case of §7. Suppose the factors and the isogeny comparison are given over $E$, and let $K/E$ now have degree at most two. This includes the compositum with the direction field of a rational point on the surface. Put
$$
 U=|D_K|R,\qquad W_A' = W_A+\frac{\dim A}{2}\log|D_K|.
$$
On the mixed surface of §7 and on any fixed pure factors with the induced-axes description over $E$, uniformly as $U\to\infty$,
$$
 \begin{aligned}
 \mathcal R\cdot\#\Sha(A_t/K)&\le\exp(W_A'+o(\log U)),\\
 \hat h(\text{a representative of any genuine first class})
      &\le\exp(W_A'/2+o(\log U)).
 \end{aligned} \tag{4}
$$
Therefore, with unbounded ordinary Selmer lengths $n$ on the integral fivefold over these fields, it suffices to achieve simultaneously
$$
          W_{A_i}'\ \le (1-\delta)n\log3
$$
on each factor, or to have separate bounds on the $\lambda$-exponent as in §4. This is an all-input sufficient lifting criterion for this factor configuration. It uses no seed point.

**Uniform analytic step.** Every quadratic extension of $E$ is a cyclic base change, and restriction of a pure induced representation remains a sum of induced Hecke characters by the double-coset formula. In the CM cases the inducing extensions are composita with fixed fields. Their discriminants are bounded by fixed powers of $|D_K|$ up to constants by the compositum discriminant inequality. Archimedean types and degrees are bounded with finitely many possibilities. Away from a fixed base set the automorphic conductor is supported on new primes with bounded local exponents. Unramified parameter base change stays unramified also at ramified places of the field extension. At the fixed places all local extensions of bounded degree and scalar classes form a finite list up to isomorphism. Hence the analytic conductor is $O(U^C)$ and the three-lines argument of §3 is uniform. For the geometric period the only extra unbounded factor is $|D_K|^{-\dim A/2}$, exactly as in VII.

For the rank estimate, the same bounded logarithm argument at $1+\delta/4$ gives $|L(1+\delta/4)|\ge U^{-o(1)}$ for fixed small $\delta$. The upper bound on the disk of radius $\delta/2$ about $1$ is $U^{C\delta+o(1)}$ with $C$ independent of $\delta$. Schwarz's lemma for a zero of order $r$ gives
$$
           U^{-o(1)}\le 2^{-r} U^{C\delta+o(1)}.
$$
Thus $r=o(\log U)$, by letting $\delta$ decrease after the upper limit. Cauchy's inequality again gives a subpower leading coefficient.

**Uniform regulator step.** Here is a general elementary bound useful even when the degree of $K$ is any fixed bounded integer. Let $A_0$ be a fixed polarized abelian variety over a number field $F$. Suppose a polarized lattice embeds isometrically up to bounded fixed height normalizations into $A_0(L)$ modulo torsion, with $[L:F]\le d$. Then its Euclidean successive minima satisfy
$$
                     u_j^2\ge c(A_0,F,d)\,j. \tag{5}
$$
The point is that small points need not generate the full field. For a nontorsion point $x$, let $F_x\subset L$ be its individual field of definition over $F$. A bounded linear combination of the affine coordinates is a primitive element over $F$, by separation of the boundedly many pairs of embeddings. Its height is at most a fixed multiple of the canonical height plus a constant. Inclusion of a fixed primitive element of $F$ in this combination separates all absolute embeddings as well. The discriminant estimate for the resulting minimal polynomial gives
$$
      \log|D_{F_x}|\ll 1+\hat h(x).
$$
For example, after multiplying the primitive element by its leading coefficient one obtains an integral generator of comparable logarithmic height in this bounded degree, and the field discriminant divides its polynomial discriminant.

For any intermediate field $M$, one has $\operatorname{rank}A_0(M)\ll1+\log|D_M|$. Indeed pass to the compositum with a fixed field splitting $A_0[3]$ and containing $\mu_3$. Its discriminant has logarithm $O(1+\log|D_M|)$. Bound the three-Selmer group via units and three-torsion of the class group as in §2. Only the fixed bad primes and three are needed for $A_0$, with a bounded number of places above them. The class number is polynomially bounded in the discriminant by Minkowski's ideal bound and the elementary count of ideals of bounded norm. There are at most a bounded number of subfields of $L$, since its normal closure has bounded degree. The span of all points of height at most $H$ consequently has dimension $O(1+H)$. A positive lower bound on the height of nontorsion points of bounded degree by Northcott removes the additive constant and proves (5).

Apply (5) upstairs to the fixed variety after adjoining $\sqrt[3]t$. Torsion is uniformly bounded by the same bounded-degree argument. Minkowski's second theorem now gives $\mathcal R\ge c_1^r$, using $r!\ge(r/e)^r$ and the fixed polarization index bound. Moreover
$$
       u_r^2\le C_1^r\,\sqrt{\mathcal R}
$$
in positive rank by the equality of the last two minima, (5) on the first $r-2$ and $r^{r/2}/\sqrt{(r-2)!}\le C_2^r$. These exponential losses are $U^{o(1)}$ by the analytic rank estimate. This proves (4), including twists descending to smaller subfields.

**When the twisting character does not descend.** If $[K:E]=2$ and $t$ is outside the image of $E^\times/E^{\times3}$, each nontorsion point has squared norm $\gg\log U-O(1)$. Its image in the fixed quotient $A/\mu_3$ must generate $K/E$, since otherwise its free orbit above an $E$-point would be a $\mu_3$-torsor over $E$ realizing that character up to inversion. Use the individual-field discriminant bound on the image, and the collision estimate of §2 for $R$. Conversely when the scalar descends and the mark is originally over $E$, a successful marked point already descends in the torsor-class sense by restriction and corestriction at degree two. This does not allow one to assume ahead of time that the first useful scalar descends.

The field-uniform bound still grows as a positive power of $U$. It proves that a suitably inexpensive lift suffices, without producing such a lift or bounding the first successful $U$ from the coefficients of the surface.

## 9. Making a certified precision bound from arithmetic data

This section explains how to make (4) effective when given equations of the polarizable factors, their actions, an invariant ample symmetric embedding and the isogeny comparison. It applies to the analytic cases of §§7–8. Existence of the modular representation suffices. It need not be numerically recovered. No ineffective starting point for the Euler estimators in VI is used.

**Completions and conductor.** Use the complete functional equation in these cases. For the two-dimensional modular representation in §7 this uses [Carayol's local-global compatibility for modular forms](https://archive.numdam.org/articles/10.24033/asens.1512/) away from the auxiliary Tate prime and [cyclic base change for $\mathrm{GL}_2$](https://publications.ias.edu/sites/default/files/base-change-for-gl2_rpl_2.pdf). At the auxiliary prime repeat the tensor decomposition with another Tate prime. The automorphic products agree almost everywhere and therefore everywhere by strong multiplicity one for isobaric sums. This also identifies local conductors. In the monomial cases use the local Hecke factors and induction. The completion has $a=g[K:\mathbb Q]$ factors $\Gamma_\mathbb C(s)=2(2\pi)^{-s}\Gamma(s)$ and conductor
$$
                  Q=|D_K|^{2g}N\mathfrak f(A_t)\le C_0 U^{2g}.
$$
There is an elementary computable choice of $C_0$. Outside $S$ use good reduction or the tame exponent $2g$. At a place above $S$ of residue characteristic $p$, use $\ell=2$ or $3$ different from $p$ and put $D_0=|\mathrm{GL}_{2g}(\mathbb F_\ell)|$. The wild action is detected on $\ell$-torsion since a pro-$p$ subgroup cannot intersect the pro-$\ell$ congruence kernel nontrivially. The last positive upper break is bounded by the different exponent of the torsion extension, at most $D_0(1+4\log_2 D_0)$ by the local different bound and $[K:\mathbb Q]\le4$. Thus the conductor exponent is at most $2g(1+D_0(1+4\log_2 D_0))$. These crude bounds suffice.

**An effective error term.** Put $B=\log(e C_0 U^{2g})$ and take a rational $0<\delta<1/4$. One obtains computable constants $C_\delta$ and $0<\theta_\delta<1$ such that
$$
 M=\delta B+C_\delta(1+B^{\theta_\delta}),\qquad
 r\le M/\log 2,\qquad
 \log|L^*|\le M+r\log(2/\delta). \tag{6}
$$
For clarity, on $\Re s=2$ the Euler bound is $3^{2a}$. On $\Re s=0$ the functional equation gives $3^{2a}Q(1+|\Im s|)^{2a}$ by the gamma recurrence. Divide by $(s+2)^{2a}$ for the strip estimate. These are effective input bounds in the disk proof of §3. For the inner radius $1/4$ use $|\log L|\le 2a\log\zeta(5/4)$. For the outer radius $1-\delta/2$ apply Borel–Carathéodory from radius $1-\delta/4$. Three circles at radius $1-\delta$ has outer exponent $\log(4(1-\delta))/\log(4(1-\delta/2))<1$. Repeat at radius $1-\delta/4$ with correspondingly smaller margins for the lower bound at $1+\delta/4$, and use the larger of the two exponents. On reflecting at $1-\delta$ an extra factor at most $Q^\delta (C(1+|\Im s|))^a$ suffices. The ratio of gamma factors is bounded by the recurrence and the beta integral since $1+\delta<2-\delta$. On the strip divide by $(s+2)^{a+1}$ and bound the leftover vertical growth by the finite maximum of $C_\delta' y^{\theta_\delta}-y$ for $y\ge0$. Increasing $C_\delta$ to include the lower point bound gives (6) by Schwarz and Cauchy. No zero-spacing data are required.

**Arithmetic constants.** For the regulator, (5) is effective. A duplication formula bounds the difference between canonical and naive heights by telescoping with effective height constants. Enumerate the bounded-degree points of small naive height in that fixed model. Torsion can be recognized with a uniform order bound by reduction at two distinct good residue characteristics, using residue degrees at most the algebraic degree bound. Refine the canonical heights of the remaining finite list to positive lower bounds. For the rank step in (5) the discriminant, Minkowski and unit bounds used there are explicit. Thus $\mathcal R\ge e^{-C_1r}$ and the torsion product is at most a computable constant.

To lower-bound the period times local components no construction of a global minimal differential is necessary. Use a fixed geometric differential and the product-formula comparison of §2. At each of the finitely many bad local models choose a local differential and compare its scalar with the geometric one over the local splitting field. For a differential $\omega$ on the local variety the identity
$$
 \int_{A(K_v)}|\omega|_v
     =c_v\,|\omega/\omega_v|_v\,
       \frac{\#\mathcal A^0(\mathbb F_q)}{q^g}
$$
follows by integrating over residue disks of the Néron model $\mathcal A$. The last factor is at most $4^g$ by the toric, unipotent and abelian parts of the connected group. An explicit nonempty Hensel neighborhood of the identity therefore gives a positive lower bound for $c_v|\omega/\omega_v|_v$. At infinity use a small coordinate neighborhood and the nonvanishing of the differential. The local possibilities here are finite and enumerable in bounded degree, or may simply be computed for the supplied field and scalar. This gives a computable $C_2$ absorbing the torsion and all fixed normalizations.

Combining these steps, one may take
$$
       B_A=W_A'+M\left(1+\frac{\log(2/\delta)+C_1}{\log 2}\right)+C_2
       \quad\text{as an upper bound for }\log\#\Sha(A_t/K).
$$
A cyclic Eisenstein module of $\lambda$-length $j$ already has size $3^j$. Thus the following is a certified sufficient length, with $D$ as in §4,
$$
       1+2v_3(D)+\max_i\left\lfloor B_{A_i}/\log3\right\rfloor . \tag{7}
$$
Use rounded-up bounds when doing rational interval arithmetic and allow an extra digit. For any fixed desired relative error choose $\delta$ small enough and then $U$ sufficiently large, effectively from (6). Formula (7) stops a test on a supplied pair and quantifies the gain needed from a uniform construction of pairs. It is not a bound on the first successful pair.


---

*Original lines 1138–1203*

## 27. A single BSD threshold for unbounded degrees

Assuming VII as throughout the note, there is for each rational $\epsilon>0$ a computable constant $C_\epsilon$ independent of $J$ and $\gamma$ such that
$$
          \log\#\Sha(E_\gamma/J)
         \le \tfrac12\log|D_J|+\tfrac16\log V
             +\epsilon\log(|D_J|V)+C_\epsilon d,                    \tag{40}
$$
where $d=[J:\mathbb Q]$ and $V$ uses the sextic residues as in §10. Thus for the ordered finite-depth construction it is sufficient that
$$
          r>\tfrac14\log_3|D_J|+\tfrac1{12}\log_3 V
                  +\epsilon\log_3(|D_J|V)+C'_\epsilon d.           \tag{41}
$$
Unlike the earlier fixed-degree bound, the last term is explicitly **linear** in the degree. The argument applies also to (8) with $n$ in place of $r$.

### Uniform conductor, period and leading coefficient

For $E_\gamma:y^2=x^3+\gamma$ write $\Delta_{\min}$ for its minimal discriminant ideal. The elementary local scaling in §10 gives
$$
               \log N\Delta_{\min}\le 2\log V+C d .
$$
At two and three this follows by summing $(v(432)+10)\log Nv$ and using the degree sum. Elsewhere $2(v(\gamma)\bmod6)$ is the minimal exponent. The local conductor exponent is at most the minimal discriminant exponent by the conductor formula for elliptic curves. Thus for the completed $L$-function conductor
$$
        Q=|D_J|^2N\mathfrak f,\qquad
        \log Q\le2\log(|D_J|V)+C d.
$$
For the period take the differential $dx/(2y)$. The finite local factor is $(Nv)^{(v(432\gamma^2)-v(\Delta_{\min}))/12}$ by the transformation rule for a discriminant. Its $\gamma$ dependence cancels the archimedean scaling by the product formula. The archimedean period constants after removing that scaling come from the two fixed real types and the one complex type. In particular
$$
             \log\Omega_J(E_\gamma)^{-1}
                  \le \tfrac12\log |D_J|+\tfrac16\log V+C d .
$$

For clarity here is the required uniformity in the logarithm argument. The elliptic CM functions have the finite-order entire continuation and functional equation used in §10, with $d$ copies of $\Gamma_{\mathbb C}(s)$. Put $B=\log(eQ)$. On the vertical strip $0\le\Re s\le2$ the upper bound for $\log|L|$ is $B+C d\log(3+|\Im s|)$ by the two boundary estimates in §9 and three lines. One may divide by $(s+2)^{2d}$ as there. For fixed $0<\delta<1/4$ take the logarithm centered at $2+i\tau$ with the Euler choice. It exists in the open unit disk by VII. Borel–Carathéodory gives an upper bound
$$
                    C_\delta (B+d\log(3+|\tau|))
$$
for its absolute value on radius $1-\delta/2$, by the preceding strip estimate on radius $1-\delta/4$ and absolute convergence to the right of two. The bound on radius $1/4$ is $C d$. Three circles therefore gives at radius $1-\delta$
$$
       |\log L|
          \le C_\delta d^{1-\theta}(B+d\log(3+|\tau|))^\theta
          \le \rho B+C_{\delta,\rho}d\log(3+|\tau|),               \tag{42}
$$
for each $\rho>0$, where $\theta<1$ depends only on $\delta$. The last inequality is weighted Young's inequality. The same holds with $\delta/4$ in place of $\delta$ after increasing the constant.

Reflect the line $1+\delta$ to $1-\delta$ with the functional equation. This costs $\delta\log Q+C_\delta d\log(3+|\tau|)$ in the logarithm. Apply three lines after dividing by $(s+2)^a$ with $a$ the ceiling of a sufficiently large constant times $d$. On $|s-1|\le\delta/2$ this gives
$$
           \log|L(s)|\le(\delta+\rho)B+C_{\delta,\rho}d.
$$
Use the lower bound from (42) at $1+\delta/4$. The Schwarz estimate for the order $k$ at one and Cauchy's estimate for the leading coefficient give
$$
 \begin{aligned}
         k\log 2&\le(\delta+2\rho)B+C_{\delta,\rho}d,\\
         \log|L^*|&\le(\delta+\rho)B+k\log(2/\delta)+C_{\delta,\rho}d .
 \end{aligned}
$$
Taking $\rho=\delta$ and then $\delta$ small makes the coefficient of $\log(|D_J|V)$ in the latter bound as small as desired. All constants are effective by the explicit disk radii, Euler estimates, elementary gamma bounds of §9 and Young's inequality.

Now take any fixed $2<s<\pi$ in (39). The logarithmic cost of torsion over regulator is at most $O(\log(2d))$, uniformly even in rank. Substitution in VII with $c_v\ge1$ gives (40). The passage to (41) follows from §24.

This establishes a uniform sufficient comparison even in the moving-degree setting. For instance one would obtain a point from a sequence with $d=o(r)$ and
$$
                \tfrac14\log_3|D_J|+\tfrac1{12}\log_3 V
                                       \le (1-\delta_0)r
$$
for a fixed positive $\delta_0$ at arbitrarily large $r$. If no point exists, (41) fails for every actual output. Bound (33) shows why the stated implementation of the arbitrary-depth construction cannot reach this cutoff. The variant with more totally ramified branch points avoids that proof of a lower bound, but supplies no needed upper bound.


---

*Original lines 1394–1443*

## 32. A computable stopping rule on a fixed nonconstant scalar family

The following stopping rule concerns cohomology on a parameter curve. It uses the integral Tate homomorphism theorem over number fields. It has no analytically estimated constants and uses the entire fivefold.

Let $K$ contain $\mu_3$. Let $A/K$ be an abelian variety with a $K$-automorphism $\sigma$ satisfying $1+\sigma+\sigma^2=0$. Put $\lambda=1-\sigma$, $M=A[\lambda]$, and take a constant mark $\eta\in H^1(K,M)$. Let $f(z)\in K(z)^\times$ have nonempty geometric cubic branch set. Write $C$ for the smooth projective model of $y^3=f(z)$, $U$ for the complement of its branch values on the projective line, and $C^\circ$ for the inverse image of $U$. Trivial zeros or poles of order divisible by three do not have to be removed. Write $\mathscr A$ for the twist of $A$ over $U$ by this étale cubic cover, fixing the deck convention so sections correspond to maps satisfying $q(\tau P)=\sigma q(P)$ for the chosen generator $\tau$. Its first kernel is the constant-in-the-parameter module $M$.

**Proposition.** A positive integer $b=b(K,A,f)$ can be computed such that the following are equivalent.

1. There is a cohomological lift of $\eta$ in $H^1_{\mathrm{et}}(U,\mathscr A[\lambda^{b+1}])$ under $\lambda^b$.
2. The mark is the first Kummer of an actual section of $\mathscr A$ over $U$.
3. With $B\in C(\overline K)$ any ramification point there exists a homomorphism $\phi:\operatorname{Jac}(C)\to A$ over $K$ such that $\phi\tau_*=\sigma\phi$ and
$$
                 \eta=[g\mapsto-\phi([gB-B])] .                    \tag{45}
$$

In (45) one may change the common sign by replacing $\phi$ by its negative. The condition has a finite test, described below. There are **no** local Selmer conditions in assertion 1. Conversely the lift is required on the indicated open. Allowing unrestricted extra ramification at new parameter points is a different question.

### Computing the geometric threshold

Set $D=\operatorname{Jac}(C)$ and $T=T_3 A$. Use the identifications $T/\lambda^iT=A[\lambda^i]$ by sending a vector $v$ to $\lambda^{-i}v$ modulo $T$ inside $(T\otimes\mathbb Q_3)/T=A[3^\infty]$. In these coordinates the transitions are reductions. Compute
$$
     L_i=\operatorname{Hom}_{G_K,\tau,\sigma}
           (T_3 D,\ T/\lambda^i T),
$$
meaning continuous additive homomorphisms commuting with Galois and intertwining the two deck actions. These are finite computations on $D[3^{\lceil i/2\rceil}]$ and $A[\lambda^i]$, with both linear actions obtained on a common finite splitting field. In $L_1$ the images of $L_i$ form a descending chain. Separately enumerate genuine $K$-homomorphisms intertwining the automorphisms, by enumerating algebraic maps and checking the group and intertwining identities. Compute their reductions in $L_1$ and take the increasing span over $\mathbb F_3$. One can use graphs in projective coordinates, testing that the source projection is an isomorphism, or a finite list of affine charts and the gluing equations.

Stop when the two finite spaces agree, and take $b=i$ at this equality. The procedure terminates. Indeed membership in every image gives a compatible infinite lift by compactness of inverse limits of finite sets. Its limit is a Galois- and deck-equivariant map from $T_3D$ to $T_3A$. By [Faltings' integral Tate homomorphism theorem, statement (2)](https://www.zib.de/userpage/lindner/faltings.pdf#page=1), these maps are the $\mathbb Z_3$-span of the genuine intertwining homomorphisms. To impose intertwining, take the kernel of the difference of the two compositions, which commutes with flat scalar extension. Thus the two limiting subspaces of the finite space $L_1$ coincide. Reduce the actual finite list in (45) by using its $\mathbb F_3$-span on cohomology. This is a finite test: if a genuine intertwining homomorphism is zero modulo $\lambda$ on Tate modules, it is $\lambda$ times another such homomorphism after tensoring with $\mathbb Z_3$, by dividing its Tate map and using the same theorem. It kills the branch differences after evaluation since they are deck-fixed and their images before this last multiplication are killed by $\lambda$. Equivalently on a deck-fixed three-torsion input one can use integral descent through the isogeny $\lambda$ on the target. Evaluation of (45) therefore depends only on the reduction in $L_1$. For the last assertion note that $3[B'-B]=0$ for any two branch points because the base is the line and the two fibre divisors $3B,3B'$ are linearly equivalent.

### From a finite lift to a homomorphism

Take a continuous cocycle $x$ representing assertion 1 on the arithmetic fundamental group of $U$. Its first coordinate is the pulled-back mark, after changing a representative if necessary. On the geometric fundamental group of $C^\circ$ the coefficients are constant and the action trivial, so restriction is a homomorphism. It is unramified at the missing points of $C$. In fact the cube of a boundary inertia generator on $U$ is a generator upstairs, and the cocycle value on the cube is zero by $1+\sigma+\sigma^2=0$, also for inverse orientation. Thus it factors through the maximal abelian pro-three quotient of the geometric fundamental group of the complete curve, namely $T_3D$ via the Abel map.

This geometric homomorphism takes values in $\lambda T/\lambda^{b+1}T$ because the first mark is constant in the parameter. Dividing by $\lambda$ gives an element of $L_b$. Indeed equivariance follows by conjugation of the geometric subgroup by the arithmetic fundamental group. Its quotient acting on the cover and constants is $C_3\times G_K$ because the cover is geometrically connected and cyclic over $K$. The convention for $\tau$ is the same one as for equivariant maps of the cover. The finite stopping rule now gives an actual intertwining homomorphism $\phi$ with the same reduction modulo $\lambda$ as this divided geometric homomorphism, by taking an integer combination of the enumerated maps.

Choose a branch point $B$ and form
$$
                 q(P)=\lambda\phi([P-B]).
$$
Every branch difference $[B'-B]$ is fixed by $\tau_*$, so its image under $\phi$ is killed by $\lambda$. Thus $q$ is independent of the branch choice, is defined over $K$, and is equivariant for the two deck actions. It gives an actual section over $U$. The geometric restriction of its second Kummer class is the map $\lambda T_3\phi$ modulo $\lambda^2$: the geometric Kummer cover is the pullback of the isogeny $[\lambda^2]$ by this translated homomorphism from the Abel curve. This uses the same Abel convention in the two geometric identifications.

Subtract that second Kummer class from the reduction of $x$ at level two. The resulting cocycle vanishes on the geometric fundamental group of $C^\circ$ and therefore factors through $C_3\times G_K$. It has zero first projection on the central $C_3$ generator, since both first projections are constant in the parameter. For the section this follows directly by using $\phi([P-B])$ as its division point, which is deck-equivariant over $\overline K$. The value on the central generator thus lies in $\lambda T/\lambda^2T$, exactly the image of one minus this generator. Change by a coboundary to make that value zero. By centrality every remaining value is fixed by the generator and is therefore killed by $\lambda$. The first projection is zero in cohomology. This proves that $\eta$ is the first Kummer of $q$, and the Galois differences of the displayed division point give exactly (45).

Conversely (45) gives the same section and first Kummer calculation. A section has Kummer lifts at every level. This proves all equivalences.

### Scope of the cutoff

Arbitrary degree-prime-to-three constant extensions do not evade this test. Nor do degree-prime-to-three pullbacks of the parameter line when one has the lift on the full inverse image of $U$. Indeed trace of a finite flat pullback on the locally constant coefficients takes the lifted class back to a class projecting to the degree times $\eta$. Equivalently use generic corestriction and note that an unramified class on all points above a good point has unramified corestriction, by restriction to inertia and the local double-coset formula. Divide by the degree at three. It suffices that the lift extend over all points over $U$, including any ramification of the auxiliary map.

For a fixed scalar family this is a stopping rule for a genuine **generic** point. A positive result gives a successful arithmetic specialization over $K$ by taking any ordinary rational parameter. Failure does not exclude isolated or even infinitely many successful arithmetic specializations. The rational base changes in [exchange_nonnorm.md, §§21–22](../alternative-endpoints/exchange_nonnorm.md) can have degree divisible by three. For them transfer can annihilate the very first mark being tested. Their growing branch sets also change the Jacobian in the computation of $b$. These are distinct gaps between this proposition and all-input termination.


---

*Original lines 1527–1562*

## 35. A depth-two geometric obstruction for the full flex mark

Here is a uniform obstruction to building the required arithmetic lifts as specializations of a common lift on the pencil. It is independent of BSD and Vojta.

Let $C/\mathbb Q(t)$ be the generic fibre of any pencil of §33 with three distinct base points and twelve $I_1$ members, $E$ its Jacobian and $\beta$ the nine-flex class. Call a class **geometrically parabolic** if it restricts trivially to geometric inertia at every point of the compact parameter line.

**Theorem.** The following are equivalent.

1. There is a geometrically parabolic lift of $\beta$ in $H^1(\mathbb Q(t),E[9])$.
2. The axis meets $X$ in a rational point, or some Galois orbit on the 27 lines has size prime to three.
3. The generic curve $C$ has a rational point over $\mathbb Q(t)$.

Condition 2 gives a rational divisor of degree prime to three on $C$, using the intersections with the lines. Together with $H$ of degree three it gives a divisor of degree one, hence a point by Riemann–Roch. A point implies lifts at all levels by Kummer. Those lifts are geometrically parabolic since the geometric local points of $E$ are divisible by three at both good and $I_1$ fibres. It remains to prove that 1 implies 2.

**Geometric parabolic cohomology.** Put $L=E(\overline{\mathbb Q}(t))$. This is a free lattice of rank eight by the Picard calculation of §34. Indeed the geometric blowup has rank ten, the fibre contributes one primitive class, and degree on the generic fibre maps onto $\mathbb Z$. For every $m=3^j$, Kummer gives an equivariant isomorphism
$$
             L/mL\ \simeq\
 H^1_{\rm par}(\overline{\mathbb Q}(t),E[m]).                    \tag{49}
$$
Here the right side consists of classes trivial on all geometric inertia groups. To see surjectivity count cocycles on the punctured line. The twelve puncture generators have product one, with actions $T_i$ primitive transvections. In a parabolic cocycle the twelve values belong to the rank-one direct summands $(T_i-1)E[m]$. Their relation is that their sum after applying successive prefixes $T_1\cdots T_{i-1}$ vanishes. The resulting map onto $E[m]$ is surjective, since modulo three the first line and the first distinct line after it still span the plane after applying these prefixes. There are $m^{10}$ cocycles. The coboundaries have size $m^2$ since the common invariants vanish. Thus the order is $m^8$, proving (49). The punctured-line calculation uses finite étale comparison and the standard profinite presentation, or its topological version over $\mathbb C$.

**The line count.** Choose any geometric base section $O$. In (49) the class $\beta$ corresponds, up to the harmless sign convention, to $H-3O$ modulo three. An arithmetic lift as in 1 gives a $G_{\mathbb Q}$-invariant class $D\bmod 9L$ with this reduction. Use a representative $D\in L$ and put $D_0=(H-D)/3$ in the geometric generic Picard group. This is integral since $D\equiv H-3O\bmod3L$, and has degree one. Its class modulo three is invariant.

On the blowup represent $D_0$ by $D_X+\sum a_i E_i$ with $E_i$ the exceptional divisors. For any $g\in G_{\mathbb Q}$ its difference with the translate is, modulo three, a multiple $j_g F$ of $F=H-\sum E_i$, choosing the difference in the order $gD_0-D_0$. If the axis has no rational base point, the three $E_i$ are transitive. Then $\sum a_i=0\bmod 3$. Indeed if every $j_g=0$ the three residues are equal. Otherwise the multiset of three residues is preserved by a nonzero translation and therefore has each residue once. Consequently
$$
                     H\cdot D_X=1\bmod3 .
$$
Let $N_i$ count the geometric lines with $D_X\cdot\ell=i\bmod3$. The two identities
$$
 \sum_{\ell}\ell=9H,\qquad
 \sum_{\ell}(D_X\cdot\ell)^2=5(H\cdot D_X)^2-6D_X^2
$$
follow by summing the six exceptional divisors, fifteen transforms of pair lines and six transforms of conics in the plane blowup model. Thus $N_1-N_2=0$ and $N_1+N_2=2$ modulo three, giving $N_0,N_1,N_2\equiv1\bmod3$. Since $gD_X-D_X=j_g H\bmod3$, a nonzero $j_g$ would preserve the three counts by cyclic shift and make them all nine, a contradiction. All three subsets of lines are therefore Galois stable, and each contains an orbit of size prime to three. This proves the theorem.

The condition is genuinely geometric. Even on a soluble surface the absence of an orbit as in 2 and the choice of an irreducible base triple preclude this generic lift. On a surface with a rational point, an axis through the point instead gives a generic section from the start.
