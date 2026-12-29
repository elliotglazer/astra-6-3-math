> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Quantitative Frobenius weights and linear slots in the mixed prime lemma

27 December 2026. Proof draft, independent of a solution of the global marked Selmer problem. I use the nilsequence and prime-element estimates in [Kai](https://arxiv.org/pdf/2306.16983) as inputs. The quantitative issue matters here. An unspecified relative $o(1)$ in the pattern theorem is not enough when intersecting with a prescribed set of density $\log^{-r}X$ for arbitrary fixed $r$. The number-field variable and the strength of the error both go beyond the statement needed for fixed rational linear patterns in [Frei, König and Tinková](https://arxiv.org/abs/2408.17441).

## 1. The assertion

Let $k$ be fixed, $d=[k:\mathbf Q]$, $J$ a fractional ideal in a fixed basis, $M/k$ a fixed finite Galois extension with group $G$. For a class function $D:G\to\mathbf C$ whose sum on every fibre of $G\to G^{\rm ab}$ is zero, put
$$
 f(a)=\log N\mathfrak p\ D({\rm Frob}_{\mathfrak p})
 \quad\text{if } a\in J,\ (a)=J\mathfrak p,
$$
and zero at all other inputs, including ramified primes. I claim for each fixed $h\ge2$, uniformly for convex $\Omega\subset[-X,X]^d$,
$$
 \|1_\Omega f\|_{U^h([-X,X]^d)}\ll\exp(-(\log X)^{c})
 \tag{1}
$$
for some $c>0$ depending on the fixed data. Constants in the working proof are for fixed fields and fixed step only.

Consequently in [mixed-primes.md](mixed-primes.md) any linear slot may require a fixed Frobenius conjugacy class $C$ over $k$. Require the old data and real signs to force its image in $G^{\rm ab}$. Take
$$
 D(g)=1_C(g)-\frac{|C|}{|[G,G]|}1_{g^{\rm ab}=C^{\rm ab}}.
$$
The second term is a positive constant times the original weight. Higher powers and primes of larger absolute degree can be discarded as there. For each fixed choice of the auxiliary small cubes, apply independent-kernel Cauchy--Schwarz to any term with a discrepancy. All other weights are polylogarithmic. In the two-copy moment do this also across the two sets of slots, discarding the determinant-zero locus. Keep real signs fixed by taking sufficiently small initial boxes. Any polylogarithmic enlargement of boxes, or loss in Fourier smoothing the source, is harmless by (1). This gives fixed-field Frobenius, leaving the mutual symbols of two moving primes unrestricted.

## 2. The base cancellation

Write $L=\log X$. At one induction step put $R=\exp(L^\epsilon)$ with small $\epsilon>0$. Call a size controlled when bounded by $\exp(L^{O(\epsilon)})$, with constants depending only on fixed data. Dimensions of nilmanifolds will be $L^{O(\epsilon)}$. A bounded number of operations raising controlled sizes to powers polynomial in the dimension preserves control. The number of such operations does not depend on that dimension.

Fix $0<\delta<1/2$. For $N\mathfrak q\le\exp(L^\delta)$ we need
$$
 \left|\sum_{a\in\Omega,\ a\equiv c\bmod\mathfrak qJ} f(a)\right|
 \ll X^d \exp(-L^{\delta'})
 \tag{2}
$$
for some $\delta'>0$. Decompose $D$ into irreducible characters $\rho$ of dimension $>1$. For a Hecke character $\psi$ of $k$, unitary and trivial on the diagonal positive reals, with conductor norm and infinity parameters $\le\exp(L^\theta)$ for fixed $\delta<\theta<1/2$, we have
$$
 \sum_{N\mathfrak p\le Y} \log N\mathfrak p\ \rho({\rm Frob}_{\mathfrak p})\psi(\mathfrak p)
 \ll Y\exp(-c\sqrt{\log Y})
 \tag{3}
$$
for $X^{d/2}\le Y\ll X^d$, omitting ramified primes.

Indeed write $\rho$ as a fixed integral combination of inductions of linear characters of subgroups of $G$. Apply the classical Hecke prime ideal theorem to each $\theta_i(\psi\circ N_{E_i/k})$ with $E_i$ the fixed field of the subgroup, $\theta_i$ its finite character. Prime powers and relative degree above one contribute $O(Y^{1/2}(\log Y)^{O(1)})$. Here we use the zero-free region with **both** finite conductor and archimedean parameters in the logarithm (cf. [Mitsui notes, §2](https://arxiv.org/pdf/2209.11816#page=9), keeping the archimedean dependence). At height $\exp(c_1\sqrt{\log Y})$, the usual explicit formula for the finite list of fields gives the error in (3) after retaining the pole terms and any real simple exceptional zeros. All these L-functions are trivial on the real norm direction, so there are no translated pole terms.

If any character in the combination is real, then $\psi$ has bounded order, since restriction to diagonal idèles of $k$ raises it to $[E_i:k]$. The compositum $M'$ of $M$ and the class field of $\psi$ is Galois of bounded degree with $\log|\Delta_{M'}|\ll1+L^\theta$ by the conductor-discriminant formula. In this case the combined pole coefficient vanishes by orthogonality, since the inflated $\rho$ times $\psi$ is irreducible of dimension $>1$.
 At any real $\beta$ within $c_2/\sqrt{\log Y}$ of 1, the order of $\zeta_{M'}$ is at most one by the classical exceptional zero bound. The Heilbronn character of $M'/k$ at $\beta$ has that degree. On every cyclic subgroup it is a sum of linear characters with nonnegative multiplicities by Artin formalism and Hecke holomorphy there. Thus it is bounded by one in absolute value and its squared norm, an integer, is at most one. If nonzero it is a linear character by its degree. Consequently the combined coefficient at $\beta$ is zero. The more distant zeros fit the error in (3). This argument uses no general Artin holomorphy conjecture.

For precision, the passage from (3) to (2) is Fourier expansion on compact idèle classes modulo $\mathfrak q$ and the positive norm direction. For $\mathfrak p\nmid\mathfrak q$ count the generators of $J\mathfrak p$ with the required residue and size. In the class of $J\mathfrak p$ prescribe the principal component, fixing trivializations of $J$ at the primes of $\mathfrak q$. Its angular and residue coordinate runs over
$$
 ((k_\infty^\times/\mathbf R_{>0})\times(\mathcal O_k/\mathfrak q)^\times)/\mathcal O_k^\times.
$$
In this description the angular/residue function to be summed is the periodization by units of the desired test on generators of norm $N(J)N\mathfrak p$. The idèle convention can invert both coordinates harmlessly.

Here are explicit size controls on this expansion. Discard $|a_\nu|<X/H$ at any embedding for $H=\exp(L^{\theta_0})$ with $0<\theta_0<\delta$. This costs $O(X^d L/H)$ by counting all lattice points. Smooth the convex cutoff at scale $X/H^2$, costing the same order. On the remainder the logarithmic archimedean coordinates have size $O(\log H)$ after normalization. At most $O((1+\log H)^d)$ unit translates then contribute to each value. The norm variable can be cut into $H^{O(1)}$ intervals of relative length $H^{-C}$ and frozen to total error $O(X^d L/H)$ for large fixed $C$. The smooth periodic functions have derivatives of any fixed order $\ll H^{O(1)}$. Fourier characters are indexed by characters of a group of size $O_k(N\mathfrak q)$ and a fixed archimedean frequency lattice or its cosets (the unit relations). Thus truncation at $H^{C'}$ for sufficiently large $C'$ depending on smoothness, or at $\exp(\tfrac12L^\theta)$, is valid by integration by parts. In the former truncation one sums the errors using finite Fourier coefficients of a single residue indicator, of total absolute value one. Each character extends across the bounded class-group quotient, and the principal component is selected by finite Fourier inversion. The total cost $\exp(O(L^\theta))$ is absorbed by (3). Primes dividing $\mathfrak q$ contribute negligibly even when the prescribed residue is not primitive.

## 3. Detecting horizontal characters above the base field

Use Kai, Appendix A. Let $G_0/\Gamma$ be a nilmanifold of positive step $s$, bounded filtration degree, controlled complexity and $L^{O(\epsilon)}$ dimension. Take a controlled Lipschitz $F_0$ of nonzero controlled vertical frequency $\xi$ for the last lower central group. Let $P$ be polynomial on a lattice of a fixed field $E$ of dimension $m=[E:\mathbf Q]$, and $T=X^c$ for fixed $c>0$. Suppose
$$
 T^{-m}\left|\sum_{x\in\mathfrak a\cap[-T,T]^m} \Lambda_E^{\mathfrak a}(x)\ 1_{\Omega'}(x)\ 1_{x\equiv b} F_0(P(x)\Gamma)\right|
$$
is at least inverse controlled, for a norm-length basis on a fixed fractional ideal $\mathfrak a$, axis box $\Omega'$ and controlled integral modulus. We claim there are controlled horizontal characters $\eta_i$ with
$$
 \|\eta_i P\|_{C^\infty([-T,T]^m)}\le \exp(L^{O(\epsilon)}),
 \qquad (\bigcap_i\ker\eta_i)_{(s)}\subset\ker\xi .       \tag{4}
$$
Here take the kernels of the real horizontal lifts and the $s$th term of the lower central series.

Use [Kai, Theorem 9.3](https://arxiv.org/pdf/2306.16983#page=38) to replace $\Lambda_E$ by its Siegel model at $Q=\exp((\log T)^{1/10})$. If the exceptional conductor norm exceeds $\exp(L^{C_1\epsilon})$ for sufficiently large fixed $C_1$, remove the exceptional term by Proposition 7.2 and the converse Proposition A.2. Indeed a controlled correlation forces a Gowers norm at least inverse controlled, even dividing the weight by $O(\log T)$ for boundedness. The conductor decay in Proposition 7.2 beats this by choosing $C_1$ after that comparison, as in §9.6. Congruences expand in additive characters, and the proposition allows a convex cutoff. If the conductor is smaller, retain the term by splitting into controlled residue classes and archimedean sign regions and freezing the norm factor on small boxes. Discard coordinates where any absolute embedding is less than $T/H$ for $H$ sufficiently large controlled. This costs $O(T^m/H)$ points. Elsewhere the norm factor has controlled derivatives in coordinates $x/T$. After this step we have inverse controlled correlation with the Cramér model on a box and residue class, with unchanged phase and frequency.

Shrink the Cramér cutoff to $Z=\exp(L^{C_2\epsilon})$ for new large $C_2$. At each fixed $u\ge2$ the $U^u$ distance is $\ll Z^{-c_u}$, also with convex cutoff. Expand the power $2^u$. At every prime ideal the tested forms $x+\omega\cdot h$ are pairwise independent by a unit minor, so normalization gives local factor $1+O_u((N\mathfrak p)^{-2})$. Thus all terms have the same product through $Z$ and tails differing by $O_u(1/Z)$ up to fixed residue constants. Truncate inclusion-exclusion at $j=\lfloor L^{1/3}\rfloor$ prime-ideal events and its neighbor. The moduli and numbers of terms are $\exp(O_u(j\log Q))$, small enough for convex lattice counting. The omitted main terms cost
$$
 (\log Q)^{O_u(1)}(O_u(\log\log Q))^j/j!
$$
by Bonferroni and Mertens. The common leading term cancels. This also works grouping by rational primes. Apply A.2 with $u\ge3$ larger than the degree. For this error alone expand the congruence in additive characters, multiplying the nilmanifold by a circle. The correlation with the smaller model is still inverse controlled.

Expand the last sieve to $j=\lfloor L^{C_2\epsilon}\rfloor$ events instead. The absolute error is bounded by the next elementary symmetric sum of events, negligible on average by the same bounds. Moduli and numbers of terms are now controlled. Some box and congruence give an **unweighted** sum of size $T^m$ times at least inverse controlled. Split into products of progressions of common integral step bounded by the modulus norm, then into cubes of sidelength $T/H$ in grid coordinates with $H$ sufficiently large controlled. Discard the negligible boundary. Apply A.3 on a cube with large average. The small-side alternative is impossible as $T$ dominates every controlled size. Extrapolate each horizontal character by A.7, multiplying by controlled integers. This gives (4) without artificial horizontal characters.

## 4. Pullback of the test and descent of the characters

Suppose $\sum_a 1_\Omega(a)1_{a\equiv c}f(a)F_0(g(a)\Gamma)$ has size at least inverse controlled times $X^d$, with step $s\ge1$, $F_0$ and $\xi$ as in §3. We show (4) for $g$ at scale $X$. As in (3), degree-one induction replaces $\mathfrak p$ by primes $\mathfrak P$ in $E$ above it of relative degree one and weights $\theta(\mathfrak P)$ with $\theta$ fixed of finite order.

Take $e=[E:k]$, $T=X^{1/e}$. Fix the inverse class ideal $\mathfrak a$ of $\mathfrak P$, write $(x)=\mathfrak a\mathfrak P$, and select a unique generator by a half-open domain on normalized logarithmic coordinates and finite roots of unity. We need $J/N_{E/k}\mathfrak a$ principal with generator $b$ chosen once. Then
$$
 a=\nu b N_{E/k}x,\qquad \nu\in\mathcal O_k^\times .
$$
Discard embeddings of $a$ smaller than $X/H$ as before. All embeddings of $x$ have size between $T$ divided by a controlled size and $O(T)$. The units $\nu$ and their inverses have controlled size and range over a controlled set. Restoring all primes and powers in the top field costs $O(X^{d/2+o(1)})$ by ideal counting for powers and relative degrees above one. The character $\theta$ becomes constant on fixed congruence classes of $x$ and sign regions. The original congruence pulls back to a controlled union of residue classes since the displayed polynomial in lattice coordinates is integral.

Subdivide the archimedean domain into boxes. The unit domain boundaries are finitely many smooth pieces after removing small embeddings. In normalized coordinates the norm is a submersion with controlled right inverses. At infinity it is a product, using squared moduli over a real embedding for complex places. On sign or argument charts one may use the output in place of one real or complex coordinate per embedding of $k$, keeping remaining angular coordinates. The Jacobian and Lipschitz bounds on both maps are controlled. Thus boundaries pulled back from convex sets have $\delta$-tube volume bounded by a controlled multiple of $\delta$, also for the additional size cuts. Use a sufficiently fine controlled mesh and count all lattice points near the boundaries.

We obtain (4) for $P(x)=g(\nu b N_{E/k}x)$ at scale $O(T)$. On composing a polynomial sequence with a homogeneous degree-$e$ map we use the filtration $G^\prime_j=G_{\lceil j/e\rceil}$ for $j>0$, which multiplies the filtration degree by $e$ without changing the step. Put $R_i=\eta_i g$, an ordinary real polynomial. The homogeneous part of degree $j>0$ pulls back to degree $ej$ over $E$. The integer matrix on coefficients has controlled entries and full column rank by dominance of norm. Changing between binomial and ordinary coefficients costs a fixed multiplier. Applying the adjugate of a nonzero maximal square minor gives
$$
 \|q_i R_i\|_{C^\infty([-X,X]^d)}\le\exp(L^{O(\epsilon)})
$$
for controlled integers $q_i>0$, since $T^{-ej}=X^{-j}$. Multipliers preserve the real kernels in (4).

## 5. End of the proof of (1)

Assume inverse controlled correlation on the base, allowing one further congruence. Expand along the last lower central group by A.8 at sufficient accuracy for the $O(L)$ weight. A zero-frequency term descends directly. Otherwise §4 gives (4). Use A.5 on an independent subset spanning the same characters over the rationals and [Kai, §10.4](https://arxiv.org/pdf/2306.16983#page=47). Write $g=\epsilon_0 g_1\gamma$ with controlled smooth and rational factors and $g_1$ valued in the common horizontal kernel $G_1$. Fix a residue class for the rational factor and freeze the smooth part on small boxes. Here $\gamma$ is rational in Mal’cev coordinates and periodic modulo the lattice. Choose controlled rational representatives as in the coordinate interpretation after A.4. On $G_1$ the test is periodic for the intersection with the conjugated lattice, invariant under $(G_1)_{(s)}$ by (4) and centrality. The quotient test has step at most $s-1$ and controlled data by the cited reduction. We return to the **original** weight before descending a step.

Induct at most the original fixed number of steps to contradict (2), taking $\epsilon$ sufficiently small. Finally, if (1) fails with sufficiently small $c$, apply Kai A.1 to $1_\Omega f$ divided by its $O(L)$ bound. The dimension is $L^{O_h(c)}$, complexity controlled with $\epsilon=O_h(c)$ and correlation at least inverse controlled, exactly the case just excluded.

This proof with preprint analytic inputs is pending independent checking. It makes no claim of prescribing Frobenius in a field varying with $X$. No conclusion on termination follows from (1) alone.
