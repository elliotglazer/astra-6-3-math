> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 16–157*

## 1. Audit of the specialization

I use $\sigma:w\mapsto\zeta w$, $\pi=1-\sigma$ and $k=\mathbf Q(\zeta)$, with $\zeta$ a primitive cube root. All arguments with another convention for $\sigma$ exchange the names of the orientations. Put $Y_a:F=a w^3$, $S_a$ its Fano surface of lines and $A=J_a$. The discussion in marked-rank.md also works with any fixed nonzero $a$ in place of one.

At a point $x$ off the 27 lines with nonsingular binary second fundamental form, the two asymptotic directions give two triples of lines over the geometric field. The nonzero contact scalars give three distinct cube roots each. One can also see reducedness by using the directions in the tangent space on the threefold at $(x,0)$. The quadratic equation factors into two distinct lines in the projectivized tangent space, meeting at the vertical direction, where the cubic equation is nonzero. On each of the two lines the cubic has the three simple roots just described. Thus the intersection map from the Fano surface has degree six and is étale over a nonempty open. The differential of the Gauss map on $X$ has full rank generically by finiteness and characteristic zero, so the indicated open exists.

For the cover in the note, the geometric map to the Albanese has surjective first integral homology, with the usual convention of taking the free quotient on the target. The assertion about a full Tate translation group follows by pulling back the multiplication covers, then using geometric connectedness at every level. The arithmetic image contains all translations and has the full indicated quotient, which implies equality with the semidirect product. One may take a sufficiently deep congruence subgroup for the open normal pro-three subgroup. Its Frattini quotient is finite. A subgroup surjecting on the displayed finite quotient meets that open subgroup in a subgroup surjecting on its Frattini quotient, as required.

The finite composite is integral over $k$ even though it need not be geometrically integral after restriction of the constant field. Shrink the open on $X$ so all intermediate maps are finite étale there. An integral fibre of the composite has integral fibres at all intermediate steps and the correct degrees. In particular disjointness from the constants is obtained before using the Frattini argument. The cited [Demeio–Streeter–Winter, Proposition 3.6 and Corollary 3.7](https://arxiv.org/pdf/2303.09299#page=9) supply the stated Hilbert property. The action of the deck group on the six-point fibre gives a cyclic subgroup of order three in the automorphisms of the degree-six field. The proof only needs the extension over its fixed quadratic field to be Galois.

For the saturation argument, the prime-to-three part of any torsion correction is divisible by three *within* the subgroup it generates. For its three-primary part all the required division points are in the indicated torsion field. Thus divisibility of $f(u)$ modulo torsion really forces $f$ to kill $J[3]$. Descent through multiplication by three and iteration give primitivity and injectivity. The rational homomorphisms form a primitive sublattice of the geometric homomorphisms. The descent obstruction for $f(u)$ modulo torsion is exactly the class of $-f\eta$ in torsion cohomology. Since the cocycle itself is killed by three, the three-primary coordinates suffice. The point ranks then have the analytic interpretation in [8.tex, Artin twists](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L183-L193). The last rank test in marked-rank.md uses the free point lattice modulo torsion over the Eisenstein ring. I found no error in that test.

## 2. A fixed pair of targets

Use the [project's residual identification](../reductions/mastergeo.tex), $M=A[\pi]$, the class $\eta$ from a geometric branch line, and $\alpha_a$ its image in $H^1(k,A)$. Suppose $[\eta]\ne0$, since otherwise the geometric implication already gives a point. Use the fixed sixfold $D$, $f:D\to C$, $y\in C(\mathbf Q)[3]$ and
$$
 B=B_a=(A\times D)/\{(m,-j(m)):m\in M\},
 \qquad 0\longrightarrow A\xrightarrow{i} B
                 \xrightarrow{q_B} C\longrightarrow0
 \tag{1}
$$
of xu_tower.md. Write $s=[\sigma,1]$ on $B$. In particular $q_Bs=q_B$ and $si=i\sigma$. Over each field $K$ of degree prime to three,
$$
 C(K)[3]/f D(K)[3]=\langle y\rangle\simeq\mathbf F_3,
 \qquad \partial y=\alpha_a .
 \tag{2}
$$
The assertion with $D[3]$ follows from the full torsion calculation in that note. Over all fields considered, lifting $y$ to torsion in $B$ means precisely that $\eta$ is a coboundary in $A[3^\infty]$.

Choose a finite place $\mathfrak q$ of $k$ outside three, all bad reduction of $X,J_1,D$, and ramification of the lines. Let $a$ have valuation one there. We can take $a$ to be a large rational prime splitting in $k$ and the line field and choose $\mathfrak q$ above it. In this fixed-reference test require
$$
 K\supset k,\qquad 3\nmid[K:k],\qquad
 L=K(\sqrt[3]d),\quad [L:K]=3,\qquad
 \tau(\sqrt[3]d)=\zeta\sqrt[3]d .
$$
Put $t=ad$. In the geometric identification from $J_t$ to $A$ multiplying $w$ by $\sqrt[3]d$, the rational points over $K$ correspond to the points with $\tau P=\sigma P$. The analogous identification for $B_t$ uses $s$. We impose two conditions.

* At one place above $\mathfrak q$, $L/K$ is totally ramified and $v(t)=0\bmod3$. Then both $J_t$ and $B_t$ have good reduction there. The latter assertion follows by quotienting a product of abelian schemes by the finite étale graph of order prime to the residue characteristic.
* Over $k$ the field $L$ is disjoint from the fixed finite Galois field $D_0$ generated by the lines and $A[3]$.

The second condition implies that $\eta|_L$ is nonzero even in $H^1(L,A[3^\infty])$. In fact $A(k)[3^\infty]\subset M$ by the nontrivial scalar inertia at $\mathfrak q$. Thus $A(L)[3]=A(k)[3]\subset M$, which also implies $A(L)[3^\infty]\subset M$ by applying powers of $\pi$ to any point of greater $\pi$-order. If a torsion point $z$ has Galois differences $\eta$ over $L$, its three-primary part suffices and $\pi z\in A(L)[3^\infty]$. Thus $z\in A[3]$. Disjointness from $D_0$ makes the same equation true over $k$. At $\mathfrak q$ the unramified mark forces $z$ to be fixed by scalar inertia, so $z\in M$, a contradiction.

Write $\bar Z(H)=Z(H)/Z(H)_{\rm tors}$ and let $W$ be the saturation of $i\bar A(L)$ in $\bar B(L)$. Put $\Delta=s^{-1}\tau$ on $B(L)$, respectively $\Delta=\sigma^{-1}\tau$ on $A(L)$.

**Converse.** Under these conditions the following are equivalent.

1. The first mark on $J_t$ is genuine over $K$.
2. $W^\Delta/(i\bar A(L))^\Delta$ has order three.
3. There is a free class $P\in\bar A(L)$ with $\tau P=\sigma P$ such that
$$
 \frac{i(-\sigma^2\pi P)}{3}\in\bar B(L),
 \qquad \frac{-\sigma^2\pi P}{3}\notin\bar A(L).
 \tag{3}
$$
4. There is a nonzero class in $\ker(A(L)/3\to B(L)/3)$ admitting a $\Delta$-invariant lift in $A(L)/9$.

For the first equivalence note that
$$
 \bar Z(K)=\bar Z(L)^{\operatorname{Gal}(L/K)}
$$
for $Z=J_t,B_t$. Indeed a representative of a fixed free class changes by torsion. At the selected place the generator is inertia, so this difference has zero reduction. Its three-primary component vanishes by injectivity of prime-to-residue-characteristic torsion under good reduction. The remaining prime-to-three cohomology vanishes by averaging. Thus a rational representative exists. Transporting to the reference forms, saturation commutes with taking these fixed lattices since $i$ is injective on the free parts. Now apply (5) of xu_tower.md, with the torsion-only possibility already excluded.

On $W$ the endomorphism $1-s$ has no rational kernel, and $(1-s)W\subseteq i\bar A(L)$ because $q_Bs=q_B$. Its inverse on the rational span of $i\bar A$ is induced by $-\sigma^2\pi/3$. This proves the equivalence with (3). The two membership tests are exactly the labelled saturation tests for $f=i$ and $f=1$ in marked-rank.md. No assumption on the other Hom spaces is needed.

For 1 implying 4 choose $b\in B_t(K)$ over $y$ and write $3b=iP_0$ in the transported groups. Then $P_0$ is a genuine eigenpoint. If $P_0$ were three times a point of $A(L)$, subtraction from $b$ would give a torsion lift of $y$ over $L$, excluded above.

For 4 implying 1 choose $P_0\in A(L)$ representing the lift. Write $(\Delta-1)P_0=9u$. Then
$$
 P_1=P_0+3(2u+\Delta u),\qquad
 3P_1=(1+\Delta+\Delta^2)P_0.
$$
The difference $(\Delta-1)P_1$ is killed by three and has zero reduction in the good twisted model at the ramified place, so is zero. Choose $b\in B(L)$ with $3b=iP_1$. The same reduction argument shows $\Delta b=b$. Thus $q_B b\in C(K)[3]$. If it were $f(d_0)$ for $d_0\in D(K)[3]$, subtracting $[0,d_0]$ would make $P_1$ divisible by three in $A(L)$. Hence (2) gives $\alpha_t=0$.

The disjointness condition was only needed for the exclusion of torsion-only lifts and the forward implications. The sufficient test 4 implies genuineness without it.

## 3. Necessity with a predetermined ramified prime

The reference $a$ and $\mathfrak q$ in Section 2 can be fixed from $X$ before finding any point. If $X(\mathbf Q)\ne\varnothing$, all the claims in marked-rank.md can be imposed with reference $a$, with the two conditions of Section 2 and $[K:k]=2$. One may include $A,B$ in the list of targets. Thus the converse in Section 2 applies. One may retain any finite set of old open conditions on the base point of $X$ already met by a single global point over $k$, provided $\mathfrak q$ lies outside them.

Here are details of the local control. Take $\mathfrak q$ split in the line field with residue field sufficiently large. We want the resulting point to reduce off the lines with both asymptotic directions distinct. At such a point the direction algebra is unramified and both contact scalars are units in integral frames. Thus each resulting cubic radical relative to $a$ is ramified, and the descended scalar $t$ has valuation zero modulo three.

Without old conditions the approximation theorem of Swinnerton-Dyer, stated as [Demeio–Streeter–Winter, Theorem 3.8](https://arxiv.org/pdf/2303.09299#page=9), suffices. To retain old neighborhoods containing a global point $x$, write $i_z$ for the third-point involution with centre $z$. Over the residue field choose $w$ off the lines such that $xw$ has three transverse intersections, using reductions in this paragraph. Such a $w$ exists uniformly in $x$ for large residue field. The excluded loci consist of the lines, the tangent plane section and the polar quadric section. The latter quadric is nonzero by smoothness in characteristic greater than three. They have bounded degree and $O(\#\kappa)$ points, whereas the split surface has $(\#\kappa)^2+7\#\kappa+1$ points. By the cited good-place approximation choose a rational $w$ with this reduction.

Let $c:\mathbf P^1\to X$ parametrize the integral tangent cubic at $w$. It is the usual third point of a tangent line through $w$, given by cubics in the direction parameters. The tangent section is integral because a reducible plane cubic singular at $w$ would have a line through $w$ in this situation. Indeed a reducible cubic with a singularity away from its line component must have reducible or nonreduced conic component. The parameter map reduces well since no tangent line at $w$ is contained in $X$. Consider
$$
 (u,v)\longmapsto i_{c(u)} i_{c(v)}x .
 \tag{4}
$$
It equals $x$ generically on the diagonal. It is dominant over the residue field. To check this geometrically, $i_x$ maps the tangent cubic to a curve singular at $z=i_x(w)$ because the involution is an isomorphism near $w$. For a general $u$ the involution $i_{c(u)}$ is an isomorphism near $z$, since this holds at $c(u)=w$ by transversality. The image curve is singular at the moving point $i_z(c(u))$, which varies since $i_z$ is an isomorphism near $w$. These curves cannot coincide as an integral curve has finitely many singularities.

The secant formula has bidegree $(2,2)$ in the two points. Thus (4) has a bounded-degree presentation of bidegree at most $(6,12)$. Avoiding the lines and the degenerate second fundamental form requires only nonvanishing of a bounded-degree polynomial after composition, for example the product of one plane equation through each line and the Hessian determinant. It is nonzero by dominance. Large residue field therefore suffices uniformly. Alternatively the finite-field condition can be checked for every residue class of $x$ when choosing the split prime. Use weak approximation on the two parameters, near a rational diagonal pair at the old places and at the selected parameters at $\mathfrak q$. This yields a global point $x'$ satisfying all the desired neighborhoods.

To impose the Hilbert conditions while keeping the neighborhoods, start with a rational dominant parametrization $\rho$ with geometrically integral generic fibre, as supplied by the cited Proposition 3.6. Choose a rational source point $v$ with $\rho(v)$ general relative to $x'$, and put $z=i_{x'}(\rho(v))$. Then $i_z\circ\rho$ is defined at $v$, takes it to $x'$ and has geometrically integral generic fibre. The pullback of the finite integral composite from Section 1 is integral over the function field of the parameter space, by regularity. Hilbert irreducibility on affine space with local approximation now gives the required integral fibre. In forming the finite constant field include $D_0$. This proves the claim.

In particular the existential problem is equivalent to the mod-nine test in Section 2 for a fixed pair of abelian varieties and degree-six fields over $k$. No upper bound on the discriminants follows.

## 4. A construction without a global point hypothesis

Assume now $X(\mathbf A_{\mathbf Q})^{\operatorname{Br}}\ne\varnothing$. The following construction of **unoriented** saturation uses a varying reference $a$. It is independent of the specialization in Section 3.

There exist $k_0\supseteq\mathbf Q(\zeta)$ of degree at most four over $\mathbf Q$, a quartic extension $k_1/k_0$, $K/k_1$ of degree prime to three and at most 80, a scalar $a\in k_1^\times$ and $L/K$ cyclic cubic. Write $L=K(\sqrt[3]d)$ and $t_\pm=ad^{\pm1}$. They have the following properties.

1. The reference threefold $Y_a$ has an actual line over $L$. For $A=J_a,B=B_a$ the saturation quotient $W/i\bar A(L)$ has order three if $[\eta]\ne0$. Moreover
$$
 \dim_{\mathbf F_3}\ker(A(L)/3\to B(L)/3)=1.
 \tag{5}
$$
2. Both companion marks on $J_{t_+}$ and $J_{t_-}$ are locally Kummer at **every** place of $K$. For the finite set of old places, including those over three and bad reduction, one can take the two actual local contact coefficients of a Brauer-orthogonal adelic point. At each place lying above an old one, the unordered pair of cube classes of the two companions is the prescribed pair after scalar extension. This does not prescribe which global sign has which local coefficient.
3. At a chosen good auxiliary place the cyclic cubic is totally ramified and one companion has good reduction. At another, $L/K$ is unramified but the reference has nontrivial scalar inertia. The primes can be chosen split in the line field. Thus passing to $L$ does not trivialize the mark by a torsion correction.

A consequence is that, for one orientation naming the good companion at the first auxiliary place, the only further condition in test 4 of Section 2 is the lift modulo nine of the nonzero line (5). The other orientation has a separate descent test in Section 9. The construction does not assert the lift.

### 4.1. The two local coefficients and the Brauer classes needed below

Take an adelic point as above. We can work in the open on which the two asymptotic directions are distinct and neither is a contained line, perturbing at finitely many places if necessary. This preserves orthogonality since the geometric Brauer group vanishes and $\operatorname{Br}X/\operatorname{Br}\mathbf Q$ is finite, with locally constant evaluations. On each direction write
$$
 F(\alpha x+\beta d_i)=c_i\beta^3.
$$
The coefficient class modulo cubes is intrinsic. The product $n=c_1c_2$ is a rational function on $X$ modulo cubes. More precisely take a rational frame of the direction line on the quadratic generic direction algebra and take the norm of its contact coefficient.

Modulo three the divisor of $n$ is supported on the 27 lines. To see this, pass to the normalization in the direction algebra at a codimension-one point. The projective tangent direction extends over each valuation ring there by properness. A primitive local frame gives a unit coefficient unless the specialized contact line lies on the surface. Changes of frame contribute cube factors. Pushing down valuations by the norm proves the assertion. After removing finitely many rational primes the same calculation of divisors spreads out, with no vertical contributions.

Choose an initial finite set $S$ of rational places containing infinity, $2,3$, bad reduction, ramification of the geometric line field, the above exceptions, and the finitely many small primes to be excluded below. It can also include any finite set where one wants the contact pair of the given adelic point. Adjoin to $k=\mathbf Q(\zeta)$ at most one further square root to make both directions rational in every completion above the finite places of $S$. This uses simultaneous local square classes by weak approximation. Call the field $k_0$. At old places put
$$
       a_v=(c_{1,v}c_{2,v})^2 \pmod{(k_{0,v}^\times)^3}.
 \tag{6}
$$

Let $E/k_0$ be the line field with group $G$ and let
$$
 H_0=\{g\in G:\eta_g\in(g-1)M\}.
$$
This conjugacy-stable subset contains all elements fixing a geometric line. If $\chi_0:G\to\mathbf F_3$ is any character vanishing on $H_0$, the cyclic algebra $(\chi_0,n)$ belongs to $\operatorname{Br}(X_{k_0})$. Indeed at each line the restricted character is trivial on the stabilizer and all other valuations are multiples of three. Use the residue formula and purity. Outside $S$ the local invariant is zero even after base change to $k_0$. One verification uses the split geometric divisor over an unramified line field locally. If the unramified Frobenius has nonzero $\chi_0$, all its orbits on lines have lengths divisible by three. Intersection multiplicities with the specialized point are constant along each orbit, so their total contribution to the valuation of $n$ is divisible by three. The remaining divisor contributes multiples of three. This argument can be made at points avoiding the divisor, then extended by local constancy. The spread of the divisor may be taken on the original line field, so the initial set works for the later quadratic extension as well.

The diagonal base change of a Brauer-orthogonal adelic point remains orthogonal over $k_0$, by corestriction of each Brauer class. Consequently
$$
       \sum_{v\mid S}\operatorname{inv}_v(\chi_0,a_v)=0
            \quad\text{for every such }\chi_0 .
 \tag{7}
$$
At the old places we use local points avoiding the chosen rational frame divisors. This can be arranged before adjoining the square root.


---

*Original lines 13237–13311*

## 220. A conditional extension of the section argument

This concerns a simultaneous integral module \(\mathcal M\) as in [scalar_geometric_escape §136](scalar_geometric_escape.md). Write \(P=\mathcal M/\lambda\), \(R=k[[t,v]]\), \(N=H-1\), \(\sigma t=t+vX\), \(X=1+t\). Use the X-equivariant section and a single component of its error. Thus
\[
                 te_Y=0,\qquad ve_H=N e_Y,\qquad
              e_Y=-(t+vX)e_H,\qquad \lambda b=-t\hat e_Y .
\]
Use the module K generated by the H-translates of \(\ker t\) as in §136. Write \(K'=K+\sum_i k[[N]]e_{H,i}\), including all components when necessary. A second section equivariant for H gives a component \(\phi\in P\) with \(e_H=N\phi\), choosing the sign of the difference of the two sections accordingly.

Here is a sufficient condition for b to vanish on the head of a free R-quotient L of P. Assume \(\lambda\) injective on \(\mathcal M\), and for nonnegative integers \(a,r\) assume
\[
                t^{a+1}\phi=0,\qquad v^r(e_Y-v\phi)=0
                               \quad\text{in }P .                  \tag{598}
\]
These conditions on P are stronger than vanishing after projection to L. Put \(z=e_Y-v\phi\) and increase a by one if necessary, so \(t^a z=0\). Choose integral lifts with \(\hat e_Y=v\hat\phi+\hat z\). Altering the lift of \(e_Y\) changes b by a t-multiple. We have
\[
   t^a b=-v C-t D,\quad C=t^{a+1}\hat\phi/\lambda,\quad
                  D=t^a\hat z/\lambda,\quad v^r D=t^a(v^r\hat z/\lambda).
\]
All divisions are integral and all identities exact. Consequently the image of D belongs to \(t^a L\) by regularity of v modulo \(t^a\). Reducing the first identity modulo v now gives \(b\in(t,v)L\) by t-regularity. This proof does not ask for \(e_Y\) and \(v\phi\) to have separate X-invariant quotients by v.

For example, assume the Noetherian and decomposition hypotheses on K of §136.3 there. Suppose additionally that \(P[v^\infty]\) is t-torsion, and \(\phi\) has R-torsion image modulo \(K'\). These assumptions give (598). Indeed \(\phi\) modulo \(K'\) is H-fixed, so its nonzero annihilator in R is invariant. It contains a power of v by the finite-orbit argument for \(\sigma\) on \(k[[t,v]]\). Thus \(v^j\phi\in K\) for some \(j\ge1\), since v kills \(K'/K\). The element \(v^j(e_Y-v\phi)\in K\) is N-killed. Its projection on the free \(k[[v,N]]\)-part of K vanishes, so it is killed by a power of v. Since \(te_Y=0\), it follows that \(t\phi\in P[v^\infty]\). The additional t-torsion assumption gives (598).

This separates two extra issues in trying to apply §219 to a new H-only retraction. The vanishing on Gauss quotients need not imply the R-torsion condition, and the residual v-torsion need not vanish after inverting t without further hypotheses.

## 221. Retaining a torsion Kummer class in the first comparison

This is a conditional variant of [quartic_centralizer §170](quartic_centralizer.md). The issue with applying it to actual point lattices is in §221.3.

### 221.1. The Gaussian bound with a larger primary radical

Use the data and notation of §§169–170 there, with one positive torsion generator \(T_0\), no central markers, the active spaces A and the horizontal variable \(z=v/t\). Assume the simultaneous section on the **saturated** lattice and upper generation modulo the Kummer image of torsion exactly as there. Replace (N183) by
\[
 \operatorname{rad} C_h=Z=\ker E,\qquad
                  W/Z\xrightarrow[\ E\ ]{\ \sim\ } A.             \tag{599}
\]
Require every class of Z to restrict on the upper kernel into the Kummer image of torsion. The example of interest is
\[
              Z=\langle hT_0,\kappa(T_0)\rangle,\qquad
              \kappa(T_0)=\partial_\lambda(T_0).
\]
In this example the requirement on restriction holds automatically. Keep the spectral condition on K induced by the alternating form on the quotient in (599), including the two simple exceptional lines.

For precision in the absence of markers one may add a free auxiliary summand \(k[z]/z^b\,u\) to R, where b is the number of relative lines, so \(z^bR=0\). Use \(H u=(1+z)(u+B)\) and the semilinear action on multiples of u from §169.2 there. The product and sum formulas in §170.2 still give \(H^{3m}=1\). The corrected cocycle \(p'\) has exactly the same ordinary reduction and active defects as (N184). On the new summand its reduction modulo z reads \(-xT_0\) on the coefficient of u and has zero upper restriction.

Here is a shorter proof of (N185) in this setting. Suppose that H has a Jordan chain of length at least two on the head \(R'/zR'\), where \(R'=R\oplus k[z]/z^b\,u\). Project the coefficient module to that cyclic summand and through two digits in \(D=H-1\). Its first coefficient is given by a nonzero functional \(\phi\) on \(R'/zR'\). The two digits satisfy the ordinary local conditions, since all active Frobenius defects vanish modulo z. Hence the first class is in \(\operatorname{rad} C_h=Z\). Restrict to the upper kernel. The u coefficient makes no contribution, and upper generation modulo torsion forces \(\phi\) to vanish on the image of R. Consequently the first class is a nonzero multiple of \(xT_0\). This contradicts \(E(xT_0)=J_0T_0\ne0\). Thus \(DR'\subset zR'\).

In §170.3 the ambiguity in the ordinary first comparison now belongs to Z, which has zero active readings. The same congruence (N186) follows. The scalar test (N190) is unchanged, and the final ambiguity in §170.5 belongs to \(Z+kxT_0\). Again upper generation modulo torsion eliminates it. In particular
\[
                   b\le 3m(\dim A-2)
\]
under these hypotheses, still impossible for unbounded b when A is bounded and \(m=O(b/\log b)\).

### 221.2. The formal parity count

Suppose Z consists of the two displayed lines, that an ordinary lift of \(\kappa(T_0)\) through the h-chain of length d exists, and that the comparison over the h-field of degree d is precisely the induced ordinary one with the division and restriction properties of [e8-parity §172.1](e8-parity.md). Then its first dimension is \(\dim W+d-1\). In fact any initial term on a chain of length at least two must belong to Z. Subtract the corresponding lifts of the two lines and divide by D. For every length \(l\ge2\), the map on first classes to length one has image of dimension two and its kernel is the image of length \(l-1\). The latter map kills exactly the one-dimensional connecting image of the old invariants. Indeed the h-character is nontrivial on an inertia where the old residual action is trivial, so no invariant lifting \(T_0\) across two digits exists. The connecting class is represented by the geometric sum for \(hT_0\). This uses the assumed division property on the local comparison spaces. Induction gives the dimension claimed. For d odd and \(\dim A\) even, subtracting the one torsion dimension leaves odd parity. No parity discrepancy from additional neutral places would be needed in this conditional version.

### 221.3. Why the retraction cannot simply be presumed

To keep \(\kappa(T_0)\) in W one cannot use a shallow split place \(I=X,F=1\) at which the Kummer reading of \(T_0\) is nonzero. On the other hand the rational identity \(X^N=\zeta^\epsilon\) on the selected summands does not give that identity on the actual points over their saturated free lattice B. For a section s the map
\[
              e(P)=(X^N-\zeta^\epsilon)s(P)\in T                \tag{600}
\]
is independent of s. Any X-equivariant section forces it to vanish. The actual equalities at the individual point level matter here, as emphasized by quartic_centralizer. At a good place with \(I=X,F=Y\) and old residual Frobenius one, reduction only shows
\((1-\zeta^\epsilon)\operatorname{red}(s(P))=\operatorname{red}(e(P))\).
This does not put the reductions in the first kernel if e survives.

Even integrally the obstruction is possible under the horizontal polynomial relation alone. Take \(B=O[X]/(X^N-\zeta)\), and above it take the extension generated by \(w,T_0\) with
\[
   (X^N-\zeta)w=T_0,\quad (X-1)T_0=0,\quad \lambda T_0=0 .
\]
It has the indicated quotient and exactly the indicated torsion by division by the monic polynomial. The other factors of \(X^{3N}-1\) annihilate \(T_0\). Yet \(e(w\bmod T)=T_0\). This example tests only the horizontal module argument.

Cutting B to \(\ker e\) alone does not fix the issue. At a nonzero e choose P with \(e(P)=T_0\). The class of \(\lambda P\) is nonzero modulo \(\lambda\ker e\). Every lift of this class to actual points has upper Kummer class in the image of torsion. Thus the upper generation input used in §221.1 fails on that finite cut. A separate argument is needed to remove the lost direction, including its possible z-multiples after enlargement. This is the outstanding qualification on the conditional parity calculation.
