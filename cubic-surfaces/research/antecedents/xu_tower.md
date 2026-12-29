> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# The marked Selmer image, a norm relation and leading Fitting ideals at three

Note, 27 December 2026. The surface is arbitrary. All maps below use the original fivefold, with one scalar on every factor.

**Results.** There is a fixed sixfold $D/\mathbf Q$ and a family of elevenfolds $B_t$ whose norm kernels detect exactly the mark. The test works over every number field of degree prime to three, with no exceptional set of twists. On Selmer duals the answer is the difference, either zero or one, of two leading Fitting valuations. One of the modules must be the **image of a specified integral map**. This distinction persists in a one-variable determinant calculation. Separately, the entire first Kummer image for any given finite list of twists can be computed using only first-level Selmer groups at varying primes and rational points. This bounds the required Selmer depth across all inputs. It does not bound the auxiliary primes, the heights of the points or the twists one must test.

The use of the new papers is specified in Sections 4–7. Their number-field finiteness assertion is an input to the termination argument for a specified finite list. I do not obtain termination of the existential search over all twists.

## 1. The residual extension

Use the [geometric identification](../reductions/mastergeo.tex) for the cyclic cubic threefold $F=t z^3$ attached to $X:F=0$. Write $A=J_t$, $H=-K_X$, $R=H^\perp$ in the geometric Picard lattice, and $\Lambda=R^\vee=\operatorname{Pic}(\bar X)/\mathbf Z H$ via projection. With $L_0$ a geometric line, put $\ell=L_0-H/3$. We have a finite Galois module extension
$$
 0\longrightarrow M=R/3\Lambda
 \longrightarrow V=\Lambda/3\Lambda
 \xrightarrow{\ \deg\ }\mathbf F_3\longrightarrow 0,
 \qquad \partial 1=[\eta],\qquad \eta_g=g\ell-\ell .
 \tag{1}
$$
Here $\deg$ is intersection with $H$ modulo three on a representative in the Picard lattice. Write $\sigma$ for the geometric deck action, $\lambda=\sigma^2-\sigma$, and $\chi$ for the cyclotomic sign. The kernel of $\lambda:A\to A^\chi$ is $M$, and $1+\sigma+\sigma^2=0$ on $A$. We use the same $M$ for all $t$. The class $\alpha_t$ of the Albanese torsor is the image of $[\eta]$ in $H^1(K,A)$.

Call the mark **genuine** if $\alpha_t=0$. This includes the case where the first Kummer class comes from torsion. The geometric implication to a point of $X$ uses the degree-20 cycle and [Alexeev–Schreieder, Theorem 1.2](https://arxiv.org/pdf/2609.15930#page=2). Conversely a rational point of $X$ gives an asymptotic tangent direction over a field of degree at most two. On its line the cubic is a scalar times a cube, giving an actual line on a scalar twist. A line contained in $X$ works for any scalar. Thus to decide solubility one may restrict to $K$ of degree at most two. The following arguments allow any $[K:\mathbf Q]$ prime to three.

## 2. A single auxiliary elliptic curve over $\mathbf Q$

The two-curve construction in [quartic_centralizer.md](quartic_centralizer.md) and this one use the same residual extension. Here a single split mod-three representation suffices. It need only split as two characters over $\mathbf Q$.

Choose two distinct rational primes $p_1,p_2>3$ splitting in $\mathbf Q(\zeta)$, where $\zeta$ is a primitive cube root, unramified in the line field. Fix primes above them in $\mathbf Q(\zeta)$. Choose an integer $a$ by the Chinese remainder theorem with
$$
 v_{p_j}(a-\zeta^j)=1\quad(j=1,2)
$$
at those embeddings. Set
$$
 E:\quad x^3+y^3+z^3=3a xyz,\qquad
 O=(1:-1:0),\qquad e=(1:0:-1).
$$
The nine base flexes with one coordinate zero form $E[3]$ over $\mathbf Q(\zeta)$. Their equations follow directly by intersecting each tangent with the cubic. Since the extension has degree two and the determinant on $E[3]$ is $\chi$, we have $E[3]=\mathbf F_3 e\oplus\mathbf F_3(\chi)$ over $\mathbf Q$.

The reduction at $p_j$ consists of the triangle
$$
 x+\zeta^i y+\zeta^{2i+j}z=0,\qquad i=0,1,2 .
$$
At each node $xyz$ is a unit, so the valuation-one perturbation makes the total model regular. The components meet transversely with self-intersection $-2$, giving split type $I_3$. The identity component is the line $i=0$, containing $O$. It misses $e$ for both primes. Its three flexes give a line $U_j\subset E[3]$. These two lines are different, as witnessed by $(1:0:-\zeta^{-j})$. See also [Artebani–Dolgachev on the Hesse pencil](https://sites.lsa.umich.edu/idolga/wp-content/uploads/sites/1334/2024/08/hesse09.pdf#page=6).

On $E[9]$ inertia at $p_j$ therefore contains $1+3N_j$ where the endomorphism $N_j$ of $E[3]$ has image and kernel $U_j$. Indeed in the [Tate parametrization](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=456) the parameter has valuation three. Tame inertia on its ninth root contributes a nontrivial third root of unity, with roots of the unit part unramified. The root-of-unity direction reduces to the identity component. This proves the assertion including the precise nonzero coefficient modulo three.

Let $L/\mathbf Q$ be the compositum of the line field and $\mathbf Q(\zeta)$. The image of $G_L$ on $E[9]$ is a three-group since $E[3]$ splits over $L$. It contains both transvections, by the choice of the primes. For any $K$ under consideration, $[LK:L]$ divides $[K:\mathbf Q]$ since $L/\mathbf Q$ is Galois. Hence $G_{LK}$ still has the entire image of $G_L$ on $E[9]$. This permits arbitrary ramification of $K$, and $K$ need not be Galois.

Form the fixed sixfold $D=\Lambda\otimes E$ by finite Galois descent using the lattice action. Let
$$
 j:M\hookrightarrow D[3],\quad m\longmapsto m\otimes e,\qquad
 f:D\longrightarrow C=D/j(M),\qquad y=f(\ell\otimes e).
$$
Then $y$ is a rational point of order three and $\partial_f y=[\eta]$.

**Uniform torsion calculation.** We have
$$
 C(K)_{\rm tors}/ fD(K)_{\rm tors}
  =\begin{cases}
       \langle\bar y\rangle\simeq\mathbf F_3&[\eta]\ne0,\\
       0&[\eta]=0 .
    \end{cases} \tag{2}
$$
To prove this, lift a rational three-primary torsion point to $d\in D[3^\infty]$. Every Galois difference belongs to $j(M)$. If $d$ has order $3^m$ with $m\ge2$, take $d'=3^{m-2}d$ of order nine. For the two elements of $G_{LK}$ constructed above, the differences of $d'$ are $(1\otimes N_j)(3d')$ in $V\otimes E[3]$. They belong to both $V\otimes U_j$ and $M\otimes e$, whose intersection is zero. Thus $3d'$ belongs to $V\otimes (U_1\cap U_2)=0$, a contradiction. Consequently $d\in D[3]$. The same proof applies to rational torsion of $D$.

Taking invariants now uses only
$$
 D[3]=V\oplus V\chi,\qquad D[3]/j(M)=\mathbf F_3\oplus V\chi,
 \qquad f\bmod j(M)=(\deg,1)
$$
in the indicated decompositions. The missing degree coordinate is exactly (1). At primes other than three the isogeny is an isomorphism on primary torsion. This proves (2). Restriction preserves nonvanishing of $[\eta]$ by corestriction.

## 3. The point norm and the saturation

Write $m$ also for its image in $A[\lambda]$. Define
$$
 B_t=(A\times D)/\{(m,-j(m)):m\in M\},
 \qquad 0\longrightarrow A\xrightarrow{i}B_t
       \xrightarrow{q} C\longrightarrow0.
 \tag{3}
$$
The map $q$ sends $[a,d]$ to $f(d)$. The maps from $A,D$ to $B_t$ are both embeddings, with common subgroup $M$. Denote the latter embedding by $j_D$. The graph construction is fixed before twisting. In fact $s=[\sigma,1]$ acts on $B_t$ since $\sigma$ fixes $M$. The involution of $\mathbf Q(\zeta)/\mathbf Q$ sends $s$ to $s^{-1}$ in the sense of Galois conjugation, so
$$
 N=1+s+s^2,\qquad N[a,d]=[0,3d]
$$
is defined over the working field. One also has a $K$-map $p:B_t\to A^\chi$ given by $p[a,d]=\lambda a$ with $p i=\lambda$. Over $K(\zeta)$ the map $i p$ is $s^2-s$.

For $[\eta]\ne0$ the exact point criterion is
$$
 \boxed{\ 
 \frac{\ker(N:B_t(K)\longrightarrow B_t(K))}
 {iA(K)+j_D D(K)[3]}
 \simeq
 \begin{cases}
 \mathbf F_3&\alpha_t=0,\\
 0&\alpha_t\ne0 .
 \end{cases}
 \ } \tag{4}
$$
Indeed $\ker N$ is the inverse image of $f(D[3])$ under $q$. By Section 2 its rational image in $C$ can be tested inside $C(K)[3^\infty]=f(D[3])^{G_K}$. The obstruction to lifting $y$ to $B_t(K)$ is $\alpha_t$, by taking the differences of $[0,\ell\otimes e]$. The image of $D(K)[3]$ lifts automatically. Now use (2). Keeping the components of the norm kernel is essential. Its identity component is just $iA$.

Let $\bar A,\bar B$ denote the free point lattices over $K$, and let $\delta_t$ be one if $[\eta]$ has nonzero image under
$$
 H^1(K,M)\longrightarrow H^1(K,A[3^\infty]),
$$
and zero otherwise. Vanishing here means that the cocycle is a coboundary of a three-primary torsion point. Equivalently the first class comes from a torsion point, by the Kummer sequence restricted to three-primary torsion. It implies genuineness. When $[\eta]\ne0$, the exact saturation formula is
$$
 [\operatorname{sat}_{\bar B}(i\bar A):i\bar A]
  =\begin{cases}
       3&\alpha_t=0,\ \delta_t=1,\\
       1&\text{otherwise}.
    \end{cases} \tag{5}
$$
In fact the saturation quotient equals $(q B_t(K)\cap C(K)_{\rm tors})/q B_t(K)_{\rm tors}$. By (2) it is enough to know whether $y$ lifts, then whether it lifts to torsion. The latter obstruction is the image in $H^1(K,A[3^\infty])$ by the same difference calculation. In particular a test using only (5) without the torsion case would lose genuine marks.

## 4. The leading Fitting comparison

Write $S(Z)=\operatorname{Sel}_{3^\infty}(Z/K)$, $Y(Z)=S(Z)^\vee$, the Pontryagin dual. Suppose $[\eta]$ belongs to the first isogeny Selmer group, a necessary test. Its image $s_t$ in $H^1(K,A[3^\infty])$ lies in $S(A)$. This follows from the Kummer diagram, or from the local criterion that its image in $H^1(K_v,A)$ vanishes. Write $Y=Y(A)$ and
$$
 Z_t=\operatorname{im}\big(i^*:Y(B_t)\longrightarrow Y\big).
$$
Then
$$
 \ker\big(S(A)\xrightarrow{i_*}S(B_t)\big)=\langle s_t\rangle,
 \qquad Z_t=\ker\big(Y\xrightarrow{\ \mathrm{ev}_{s_t}\ }\tfrac13\mathbf Z/\mathbf Z\big).
 \tag{6}
$$
Indeed taking geometric $3$-power torsion in (3) gives a short exact sequence, since $A(\bar K)$ is divisible. Its cohomological kernel is the boundary of $C(K)[3^\infty]$. By (2) the only possible generator is $s_t$. The other torsion generators lift through $D$, and $s_t$ is already locally Kummer. Dualizing gives the second assertion. The geometric embedding thus removes exactly the selected line, with no assumption on the rank or the Tate–Shafarevich groups of $C$ and $D$.

Assume finiteness of $\Sha(A/K)[3^\infty]$, as in [number-field BSD, Theorem 1.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L155-L173). Let $r=\operatorname{rank}_{\mathbf Z} A(K)$ and write $v$ for the exponent of a nonzero ideal of $\mathbf Z_3$. Then
$$
 \boxed{\quad
 v(\operatorname{Fitt}_rY)-v(\operatorname{Fitt}_r Z_t)
 =\begin{cases}0&\alpha_t=0,\\1&\alpha_t\ne0.\end{cases}
 \quad} \tag{7}
$$
All Fitting ideals here are over $\mathbf Z_3$ and the first potentially nonzero one of a module of rank $r$ has index $r$. In particular one need not transport a coefficient order across an integral isogeny. By Kummer duality the torsion of $Y$ is exactly $\Sha(A/K)[3^\infty]^\vee$. On this subgroup the functional in (6) evaluates at $\alpha_t$. For a finitely generated module of rank $r$ over a discrete valuation ring, Smith form identifies the valuation of $\operatorname{Fitt}_r$ with the length of the torsion subgroup. This proves (7). The remaining free index has exponent $\delta_t$ minus the left side of (7), agreeing with (5).

Here is the finite-precision version. For $n\ge1$,
$$
 \frac{\#(Y/3^nY)}{\#(Z_t/3^n Z_t)}
       =\#\mathrm{ev}_{s_t}(Y[3^n]).
 \tag{8}
$$
This follows by dividing $[Y:Z_t]$ by $[3^nY:3^nZ_t]$. In particular one can have ratio one for many lengths even if the limiting ratio is three. Also $Z_t/3^n Z_t$ need not inject into $Y/3^nY$. The image of the arrow after specialization is a different object from specialization of the image.

## 5. Which conclusions of the new Artin paper transfer

The references below use [8.tex, full source](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex) in the 27 December brief.

* [Section 15, lines 7524–7745](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L7524-L7745) uses a cyclic prime-degree extension and prior Selmer control. In particular the Smith presentation over the group ring uses a free augmentation quotient. The zeroth Fitting formula when the reduction map need not be onto still retains the standing hypotheses from Section 13, including the primary vanishing for the base and the residual image hypothesis. A positive-rank module has zero zeroth Fitting ideal over a domain. Formula (7) uses the first nonzero ideal and a specified image. It generalizes the length calculation to a distinguished residual class without those Selmer hypotheses.
* [Section 16, lines 8332–8514](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L8332-L8514) uses a particular curve, trace surjectivity, absence of global primary torsion, cyclicity of the Selmer dual and a lower-layer saturation hypothesis for the integral presentation. It treats the trace kernel of a restriction of scalars. In (3) the disconnected norm kernel carries the very generator in question. Its fibre description yields (4) and (6), without giving the arithmetic presentation by a single modular element. Even the comparison of the map $i^*$ with multiplication by $s^2-s$ needs care. Over a field containing $\mu_3$ the latter endomorphism on $Y(B_t)$ is $p^*i^*$, so its image is $p^*Z_t$. Removing $p^*$ requires control of its kernel on $Z_t$.
* [Section 17, lines 8698–8781](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L8698-L8781) includes $p=3$ for elliptic curves over $\mathbf Q$. The height-one lengths compare global cohomology with a zeta submodule, and the integral section is on a cyclotomic branch. The statement does not identify the image in (6). The issue would persist if comparable unmarked determinant data were available for every fivefold. Section 6 gives a precise algebraic reason.
* [The individual rank equality and its corollary, lines 2630–2703](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L2630-L2703) concern the rational summands. Here $B_t$ is isogenous to $A\times D$ by construction. The rational representation splits even with the $s$-action where defined. In particular all Artin-twisted $L$-functions of $B_t$ factor accordingly. In the ordinary BSD formula the product of regulator and Tate–Shafarevich order is constrained by this factorization and the local and torsion factors. The regulator still involves precisely the integral point lattices. Substituting the same BSD formulas in their isogeny ratio does not compute $v(\operatorname{Fitt}_r Z_t)$.
* [Section 14, lines 7069–7083](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L7069-L7083) applies to a fixed finite list for sufficiently large auxiliary primes. The theorem supplies no equality at the fixed prime three and no bound uniform in the infinitely many fivefolds. The finite-list procedure below only needs finiteness of the individual groups.

## 6. Why an absolute determinant and bounded precision do not recover (7) by module theory alone

This section concerns algebra over a branch ring. It makes no assertion that arbitrary modules of the displayed shape occur as Selmer modules of these varieties.

Let $\mathcal O=\mathbf Z_3[\zeta]$ with uniformizer $\lambda=\zeta^2-\zeta$, so $\lambda^2=-3$. Fix any desired precision $3^b$ and choose an odd $m>4b+1$. Over $R_0=\mathcal O[[U]]$ put
$$
 a=\frac{2\lambda^m}{1-\lambda^m},\qquad
 \mathcal Y=R_0/(U)\ \oplus\ (R_0/(U-a))^2.
$$
Here $v_3(a)=m/2$ and $\overline{1+a}=(1+a)^{-1}$. Thus both defining ideals are stable even under the involution given by conjugation on coefficients and $1+U\mapsto(1+U)^{-1}$. Consider two arrows $\mathcal Y\to\mathcal Y$, given by the diagonal matrices
$$
 d_1=\operatorname{diag}(\lambda,1,1),\qquad
 d_2=\operatorname{diag}(1,\lambda,1).
$$
Each has a complementary diagonal arrow obtained by replacing each entry $c$ by $\lambda/c$, so that both composites are $\lambda$. Each arrow is injective with cokernel $R_0/(\lambda,U)$. In particular the images are isomorphic as modules and agree with the target after localization at every height-one prime. All their absolute Fitting ideals agree, and the determinants of the two displayed lifts on free presentation coordinates are equal. Modulo $3^b$ the first two summands can be interchanged, identifying even the arrows, their complements and the maps to the marked cokernel. The equalities hold already for their displayed diagonal relation matrices.

At $U=0$ the target becomes
$$
 Y_0=\mathcal O\ \oplus\ (\mathcal O/\lambda^m)^2.
$$
The image of $d_1(0)$ has torsion length $2m$ and free index three. The image of $d_2(0)$ has torsion length $2m-1$ and free index one. Thus (7) differs. The two finite summands of $Y_0$ are consistent with alternating duality and skew-adjoint $\lambda$. For instance a perfect alternating pairing on these two summands is
$$
 (x,y)\longmapsto
 \operatorname{Tr}_{\mathbf Q_3(\zeta)/\mathbf Q_3}
   \big(\lambda^{-m-1}(x_1\bar y_2-x_2\bar y_1)\big)
 \pmod{\mathbf Z_3}.
$$
Here $m+1$ is even and the inverse different is $\lambda^{-1}\mathcal O$. The formula gives skew adjointness by conjugation and perfectness by that inverse different. The pairing is on the ambient torsion. Its restriction to the subgroup killed by $3^b$ vanishes, since those elements belong to $\lambda^{m-2b}$ times the torsion and $2(m-2b)\ge m$. No assertion about unspecified comparison maps of polarized varieties is needed.

At every nontrivial finite cyclotomic character the full specialized arrows agree up to isomorphism. In fact put $U=\xi-1$ with $\xi$ a nontrivial root of unity of three-power order. Since $v_3(\xi-1)\le1/2<m/2$, the two elements $U$ and $U-a$ generate the same ideal in the valuation ring of $\mathbf Q_3(\zeta,\xi)$. Interchanging summands works at every such character.

Even the lengths of the specialized **images** at all nonzero integral Tate powers agree. At $U=4^n-1$ for $n\in\mathbf Z\setminus\{0\}$ both $U$ and $U-a$ are nonzero since $v_3(U)$ is integral and $v_3(a)$ is not. The target is finite and the two cokernels are each $\mathcal O/(\lambda,U)$, proving the asserted equality of lengths.

The calculation shows what would have to be added to a height-one or absolute determinant comparison. Formation of the embedded image at augmentation must be controlled, with the finite kernel created there. Knowing that the determinant section itself is integral or a generator does not give this control. The example allows arbitrary prescribed finite depth before the two diagonal relation matrices separate.

## 7. An algorithm of Selmer depth one on any specified finite list

Here is a way to determine the actual first image without a depth bound for the three-primary Tate–Shafarevich group. It works uniformly as an algorithm taking the twists and fields as input. Its other searches have no fixed size. This weaker uniformity is useful for distinguishing the two obstacles.

First pass to $K'=K(\zeta)$, of relative degree at most two. The marked Kummer condition descends by corestriction. For the entire first image over $K$, use the original sign on the target and take invariants of the first Kummer image over $K'$. In detail, the natural restriction on $H^1(K,M)$ identifies it with the invariants, by prime-to-three inflation-restriction. If the restriction is Kummer, corestriction of the corresponding point and inversion of $[K':K]$ modulo three give a Kummer preimage over $K$. Over $K'$ identify $A^\chi$ with $A$ in forming the Kummer map.

1. For each fivefold over its $K'$, enumerate rational points and compute independent lower bounds on the Mordell–Weil rank. An independence certificate may be obtained either from certified heights or by the following finite test. For an odd prime $l$ at which $A(K')[l]=0$, require the points to be independent in $A(K')/lA(K')$. This is decidable by the finite fibres of $[l]$. A rational dependence would give an integral relation after clearing denominators and torsion. Dividing out common powers of $l$ is permissible since there is no rational $l$-torsion. Conversely, a free basis passes this test for each such $l$.
2. For primes $l>3$ in parallel compute
$$
 d_l=\dim_{\mathbf F_l}\operatorname{Sel}_l(A/K')-
      \dim_{\mathbf F_l} A(K')[l].
$$
This is a rank upper bound. The finite arithmetic computations use the torsion fields, classes unramified away from the bad primes and $l$, and local Kummer conditions. For example, after adjoining the torsion and $\mu_l$ one uses the finite group of classes with valuations divisible by $l$ outside this set, with the unit and ideal class exact sequence. Inflation-restriction and the finite cochain identities give the classes downstairs. Local Kummer membership is the existence of a local point on the corresponding covering and can be tested over the finite completions. The method of [effective fixed-twist descent](../../verification/sources/effective.md) applies equally to a single prime.
3. Stop the rank searches when the lower and upper bounds agree. Under the finiteness assertion of number-field BSD this happens since $d_l$ is exactly the rank for every $l$ outside the prime divisors of $\#\Sha(A/K')$. For a finite list the auxiliary prime can be taken **common to the list**, since all excluded sets are finite. We do not assume an explicit last exceptional prime.
4. Write $r'$ for the certified $\mathbf Z$-rank over $K'$. The dimension of the actual $\lambda$-Kummer image is
$$
 \frac{r'}{2}+\dim_{\mathbf F_3} A(K')[\lambda].
$$
Indeed the completed free part is a torsion-free, hence free, $\mathcal O$-module. The finite torsion contribution to the cokernel of $\lambda$ has size equal to that of its kernel. Enumerate points over $K'$ and take their first Kummer classes until their span reaches this dimension. The dimension is attained by Mordell–Weil and the Kummer sequence. No choice of generators of the whole point lattice is needed. Descend as above, then test the actual $[\eta]$ in this computed span.

This proves termination for the given list with **one Selmer layer at each tested prime**, regardless of the size of the three-primary groups. It uses unbounded point enumeration and possibly large auxiliary primes. It is not a bounded-cost test. One can use it to evaluate (4) or (7) for a specified pair without ever computing a higher three-primary Fitting length.

## 8. Remaining quantifier

In the nonzero-mark case, the general problem is now equivalent to finding a pair $(K,t)$ with nonzero quotient (4), or certifying that it is zero for all such pairs. With local first membership imposed it is equivalent to asking whether the two valuations in (7) are equal anywhere. A finite list of absolute Fitting invariants would be insufficient without identification of the moving integral images. Even a uniform evaluation of (7) at each parameter does not by itself give a finite negative search. Section 7 provides such evaluation by independent means. Neither the point norm calculation nor the new BSD identities treated here bound the first successful parameter or give a certificate of simultaneous failure. I do not have a proof of general termination.
