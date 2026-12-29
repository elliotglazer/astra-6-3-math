> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# A uniform local construction for the actual marked quotient

Working proof, 26 December 2026. References to the cubic project use the earlier working archive. This note gives a proposed reduction and identifies a remaining global requirement. It does not establish termination.

## 1. The result

Let $X/k_0$ be a smooth cubic surface over a number field with an adelic point orthogonal to its Brauer group. Use the actual Fano construction of paper/mastergeo.tex. Write $J_t$ for the fivefold of the cyclic threefold of parameter t, $T_t$ for its Albanese torsor, and
\[
                   \eta_g=g a(L_0)-a(L_0)\in J_t[\lambda]
\]
for a chosen geometric branch line $L_0$. Here $\lambda$ is either of the two conventions for $\zeta-\zeta^2$, consistently on all factors. Its kernel and the displayed cocycle are independent of t. Let Q be the smooth proper surface of tangent directions with generically finite degree-two map $q:Q\to X$. Use the good-model, tangent, and Fano class identifications in paper/mastergeo.tex and paper/basejoint.tex.

Over an initial field k of degree prime to three over $k_0$, suppose given a deck-equivariant quotient with connected kernel
\[
             0\longrightarrow B\longrightarrow J
               \xrightarrow{\ \pi\ } C\longrightarrow 0.            \tag{1}
\]
The hypothesis for the construction is that the ordered scalar divisions of $\pi\eta$ admit a rational parametrization with a rational lift of the generic tangent data. This is formulated precisely in §3 and proved in §2 for a common equianharmonic scalar of multiplicity one or two, including equal or opposite quadratic signs. A common fixed cubic twist may be absorbed into t. A quotient isogenous by an isogeny of degree prime to three to that product suffices. The zero quotient is allowed. In particular, one may take a field containing $\zeta$ if preservation of the negative cyclotomic sign is unnecessary. The construction over k with equal or opposite signs does not require losing that sign.

Choose a deck-equivariant isogeny section $s:C\to J$ with
\[
                    \pi s=[N],\qquad N=m3^h,\quad 3\nmid m .
\]
For example use the orthogonal complementary abelian subvariety for the principal polarization and clear the denominator of its inverse isogeny. All these maps twist together. Fix in advance any finite splitting data, including the lines, the residual kernels, and any finite Tate precision. At any finite list of old places one can use the two tangent directions above each local member of the Brauer–Manin family, after arbitrarily small moves into the necessary open. Specify any finite local division precision there.

**Proposed conclusion.** After a further extension F of k of degree prime to three, there are one common parameter $t\in F^\times$, an ordered $c\in C_t(\bar F)$ with $d c=\pi\eta$, and a class
\[
          \xi\in \operatorname{Sel}_{\lambda^{2h+1}}(B_t/F),
          \qquad \iota_*\,[\xi]=m[\eta]\quad\text{in }H^1(F,J_t).
                                                                   \tag{2}
\]
Here $d c(g)=gc-c$, $\iota:B_t\to J_t$ is inclusion and the Selmer condition uses the signed target of the indicated isogeny. In particular the image of $\xi$ in $H^1(F,B_t)$ is locally trivial. One can use the literal representative
\[
                \xi=m(\eta-s\,d r),\qquad [N]r=c .              \tag{3}
\]
The projected first classes are genuine on this very twist. The ordered scalar divisions and the marked local comparisons on the full fivefold can be taken to the prescribed finite accuracy at every old place. The remaining ramification of t, after finitely many additional places with actual tangent comparisons, can be required to occur at primes completely split in the fixed finite data, with only one such prime needed per orbit of nontrivial polynomial factors in §3. Ramification here means valuation nonzero modulo three outside the fixed old set. The further extension can be disjoint from the prescribed data over k.

In this formulation a local comparison means an actual local Kummer, with a single choice of the scalar, compatible under all the maps under discussion. No independent local test on a projection is substituted for this condition. A uniform global result that makes the image of (3) vanish in $H^1(F,J_t)$ for one of the resulting specializations would finish the Fano step. Section 7 gives the exact quotient of $\Sha(B_t)$ to test. Local compatibility, even to every precision, does not prove this global assertion.

## 2. A pair of scalar projections without a separate arithmetic seed

Write $E_t:y^2=x^3+t^2$, $T=(0,t)$ and $\chi$ for the sign on cube roots of unity. For a quadratic sign $\omega$ (possibly trivial) an ordered scalar division for a literal first cocycle $a\in Z^1(k,\mathbf F_3(\omega))$ is
\[
                 gR=\omega(g)(R+a(g)T).                         \tag{4}
\]
Thus $R$ on the signed curve has coboundary $aT$. In particular $\lambda R$ is a genuine point on the appropriate opposite sign. Identify the deck actions on the scalar and quotient compatibly. These equations use the first cocycles themselves, including any coboundary in the choice of origin.

On the open of finite distinct nonzero entries put $w_i=2t/x(R+iT)$ for $i\in\mathbf F_3$. The three entries have sum zero and product $-2t$. They determine R with its ordering. For clarity the cubic of the entries is $W^3+3x(\lambda R)W+2t$, by the addition formula and
\[
             x(\lambda R)=-\frac{x(R)^3+4t^2}{3x(R)^2}.
\]
Above $2t/w_0$ the two ordinates exchange the other entries, as
$x(R+T)-x(R-T)=-4t y(R)/x(R)^2$. Conversely $w_0$ fixes the linear coefficient of this cubic once its constant coefficient is fixed, giving the inverse on the open. The action is $g w_i=w_{a(g)+\omega(g)i}$. Common scaling by u transports $t$ to $u^3t$ and all points by $(x,y)\mapsto(u^2x,u^3y)$. This is the ordered-triple construction used in the adjacent twist-sieve.md §§1–2.

For two such cocycles $a,b$ of signs $\omega_1,\omega_2$, let $L_a,L_b$ be the cubic étale algebras of their affine index permutations. Up to common scaling the ordered divisions are parametrized on an open by the smooth cubic surface
\[
 S:\quad \operatorname{Tr}w=\operatorname{Tr}w'=0,\qquad
                     N_{L_a/k}w=N_{L_b/k}w'.                    \tag{5}
\]
The projectivized trace-zero spaces have combined ambient dimension three. Smoothness follows over the algebraic closure by writing $w_i=\zeta^i A+\zeta^{-i}B_1$ and $w'_i=\zeta^i C_1+\zeta^{-i}D$. Then $A^3+B_1^3=C_1^3+D^3$. For a single scalar use just the trace-zero projective line and recover the twist from its product.

### A k-point of (5)

Only simultaneous local first membership after extensions of degree prime to three is required. Such membership follows from the true tangent comparisons of §3. Over the multiquadratic field K splitting both signs and $\mu_3$, write $a,b$ as Kummer characters of $a_0,b_0\in K^\times$. Their local cup vanishes at every place of K. Indeed restriction to a completion supporting both divisions kills it by isotropy of the Kummer group for $\lambda$ on the same curve, using the self-duality up to sign. Such a completion of degree prime to three exists over each place, and restriction followed by corestriction is multiplication by that degree. The sign twists are split over K.

Over K the Fourier form of (5) becomes
\[
             a_0 x^3+a_0^2 y^3=b_0 z^3+b_0^2 w^3 .
\]
This follows by using $A=\sqrt[3]{a_0}x$, $B_1=(\sqrt[3]{a_0})^2 y$ and their counterparts, also for a trivial class. Put $d_0=b_0/a_0$. If it is a cube, taking $y=w=0$ gives a point. Otherwise $M=K(\theta)$ with $\theta^3=d_0$ is cyclic cubic. The equation is
\[
                  N_M(x-\theta z)=-a_0\,N_M(y-\theta^2w).
\]
The symbol $(d_0,-a_0)$ vanishes by the cup calculation, alternation and the fact that $-1$ is a cube. Thus $-a_0=N_M(u)$ by the cyclic norm criterion and Brauer reciprocity. The two planes $\langle1,\theta\rangle$ and $u\langle1,\theta^2\rangle$ in the three-dimensional K-space M meet nontrivially. This gives a K-point. Descent through the quadratic tower by secants gives a k-point on (5). At each step a point equal to its conjugate already descends, and a conjugate pair determines a rational line giving the third point or lying in the surface. Smooth cubic unirationality over an infinite field supplies a k-point on every nonempty open, using [Kollár, Theorem 2](https://arxiv.org/abs/math/0005146). This removes the separate seed in the additive-pair parametrization, under the local hypothesis of this paragraph.

### Equal signs

Suppose $\omega_1=\omega_2=\omega$. On the Fourier open let
\[
      Z_i=\frac{A-\zeta^i D}{C_1-\zeta^i B_1},\qquad \prod_i Z_i=1 .
\]
The three linear equations for the four homogeneous coordinates have rank three generically. Rank two would put both $(Z_i)$ and $(\zeta^i Z_i)$ in the span of $(1),(\zeta^i)$, forcing the $Z_i$ constant. Hence these give a birational parametrization over the splitting field. Direct Fourier substitution gives
\[
 gZ_i=\big(\zeta^{a(g)-b(g)} Z_{p_g(i)}\big)^{\chi(g)\omega(g)},
               \qquad p_g(i)=\omega(g)i-a(g)-b(g).
\]
Divide by the coordinates of any one k-point on this open. The resulting $U_i$ satisfy $\prod U_i=1$ and $gU_i=U_{p_g(i)}^{\chi(g)\omega(g)}$. They can be written
\[
         U_i=V_{i+1}/V_{i-1},\qquad g V_i=V_{p_g(i)}^{\chi(g)}.
\]
Indeed the map of tori is surjective geometrically with kernel the common diagonal norm-one torus of $k(\zeta)/k$, interpreted as split for $\chi=1$. The obstruction to lifting a rational U is killed by two, by Hilbert 90 over the splitting quadratic and restriction-corestriction. It is killed by three because the product of the three V entries is an equivariant map to the kernel restricting to cubing on the diagonal. Hence the obstruction is zero over every field extension, including the generic point. The V torus is rational, by Weil restriction from the cubic étale algebra of $p_g$ of a rational norm-one torus. For instance use the usual quadratic line parametrization over that algebra. This supplies a rational chart in three variables and a rational section to it on an open of (5).

### Opposite signs

If $\omega_1\omega_2=\chi\ne1$ use the following six geometric lines. In the family $A=\zeta^i C_1,\ B_1=\zeta^j D$ take $i+j=1$. In the family $A=\zeta^i D,\ B_1=\zeta^j C_1$ take $i+j=-1$. Within a family distinct chosen lines have different i and j, hence are skew. Between the two families an intersection would require equal sums. A Galois element exchanges the two families exactly when $\omega_1\omega_2$ is negative. It multiplies the sum by $\chi$, since the two monomial multipliers on either Fourier pair have product one. Thus the skew six is stable. Its simultaneous contraction gives a k-form of the projective plane, split by the k-point just proved. This supplies a birational chart with rational inverse. If the relative sign is independent of $\chi$, a quadratic extension killing the relative sign reduces to equal signs. When $\chi$ is nontrivial and the signs are independent, this extension preserves $\chi$. Any change in the other Galois data at this initial step must be accounted for.

### Scope of the scalar quotient hypothesis

For a pure multiplicity-two quotient the common scalar situation occurs, for example, when its positive action on the geometric equianharmonic Hom lattice is scalar over a pro-three Sylow. After the fixed-field extension of index prime to three and adjoining $\zeta$, the scalar action is then through $\mu_3$. Geometrically the pure quotient with its deck action is an equianharmonic square, since the deck-stable complex lattice of pure type is free over $\mathbf Z[\zeta]$. On the indicated field the two geometric identifications therefore descend after a common cubic change. If a negative semilinear involution is retained and the positive action has been normalized to the identity, take a residual eigenbasis of that involution over $\mathbf F_3$. Lift by applying $1\pm s_0$ to arbitrary integral lifts, with $s_0$ the involution. The resulting Hom basis is invertible at three, giving an isogeny of degree prime to three to the two signed scalar factors. These statements require an actual quotient defined over the chosen field. Two coordinate axes in a rational Tate space alone are insufficient without realizing the maps.

## 3. The geometric input for simultaneous interpolation

At a tangent direction over any field of characteristic zero, represented by $P,v$, the scalar is $t=F_X(v)$, where $F_X$ is the cubic equation of X. The line spanned by $(P,0),(v,1)$ on the corresponding threefold gives $y\in T_t$. In particular
\[
           x=a(L_0)-y,\quad d x=\eta,\quad c=\pi x,\quad
                          d c=\pi\eta.                            \tag{6}
\]
The division tower of x is the actual local tower in paper/basejoint.tex. Both directions over one point occur over an étale algebra of total degree two on the unbranched open. This proves the local assertion used to get a k-point of (5).

In the scalar situation of §2 the map from Q to (5) given by (6) is dominant. Over the geometric field fix the untwisted threefold. The Fano surface maps dominantly to every two-dimensional abelian quotient of its Albanese. Indeed its cycle class is $\Theta^3/3!$, so the pullback of an ample divisor on such a quotient has positive self-intersection on the Fano surface. The intersection is positive since the pullback to the fivefold has numerical dimension two and $\Theta$ is ample, or by evaluating the two Hermitian forms. The same argument gives dominance for a one-dimensional quotient. On the geometric Fano surface the two ordered triples at the fixed twist map dominantly to (5), since a generic pair there can be scaled to that fixed nonzero product. More precisely the latter map is from the product of the ordered scalar curves, composed with the preceding dominant projection. It descends rationally to Q since a simultaneous deck rotation only scales both triples. This uses the cyclic map from the blown-up Fano surface in paper/mastergeo.tex. Thus the open and rational-section choices in §2 apply to the generic tangent data.

Here is the abstract parametrization property we use from now on. On a nonempty open of $\mathbf A^d_k$ there is a nonzero rational function $f(z)$ and an algebraic family of ordered divisions $c(z)$ on $C_{f(z)}$ satisfying the prescribed cocycle equation. There is a rational map $u:Q\dashrightarrow\mathbf A^d$ whose generic value lies in this open, and pulls back the scalar and divisions to the tangent data up to one simultaneous cube transport. The lift of the generic point furnished in §2 gives such u by composition, after a rational choice of frame. If $C=0$, use $d=1$, $f(z)=z$ and the tangent function itself in a rational frame. Finite division choices above (6) are locally constant at any prescribed finite precision after the allowed changes of frame. This follows from étale local continuation, or by dividing a sufficiently small difference in the formal group.

A prime-to-three isogeny $a':C\to C'$ to a parametrized quotient gives the same local construction with the following adjustment. Choose $b':C'\to C$ with $b'a'=[M]$, $3\nmid M$. By multiplying $b'$ choose $M\equiv1\bmod 3^A$ for arbitrarily large prescribed A. Use the parametrization for $a'\pi\eta$ and compose back by $b'$. Its first cocycle is exactly $\pi\eta$. On tangent data the new c is $M\pi x$. The difference $(M-1)\pi x$ is a rational point divisible by $3^{A-1}$ over the local field since $3\pi x$ is rational there. Multiplying M further within its congruence if needed, require also $M\equiv1\bmod m$. The difference then has a rational N-division to the precision used in §6. Thus (6) can be restored by an arbitrarily divisible local correction on J. Nothing here requires a global division by an integer prime to three.

## 4. A simultaneous ray condition on all branch orbits

The following construction is a several-factor version of the moving-polynomial device in the adjacent field-transfer.md. The extra step is to discharge the complete ray-character constraints by the actual tangent surface, before making the global polynomial.

Factor the rational function in §3 modulo cubes as
\[
           f(z)=a\,b(z)^3 \prod_{j=1}^r
                  N_{k_j/k} f_j(z)^{\,e_j},\qquad e_j\in\{1,2\}. \tag{7}
\]
Use distinct Galois orbits of absolutely irreducible polynomials over $\bar k$, normalized by fixing one nonzero coefficient to one. The field $k_j$ of the coefficients is the stabilizer field of the chosen factor. All divisions, factor values, denominators, and the chart are regular and nonzero as appropriate on a smaller open meeting the generic image of u. This last property follows from working on an affine chart where f is a regular unit near that image and factoring a reduced fraction there.

Enlarge a finite Galois field $L/k$ to contain the normal closures of all $k_j$ as well as the prescribed splitting data. For every
$\gamma\in\operatorname{Hom}(\operatorname{Gal}(L/k_j),\mathbf Z/3)$
use the Brauer class
\[
             A_{j,\gamma}=
              \operatorname{Cor}_{k_j/k}(\gamma,f_j(u))
                        \quad\text{on an open of }Q .          \tag{8}
\]
Here the symbol is the cup with the Kummer class, equivalently the cyclic algebra, so no primitive root in k is needed. These classes form a finite group after taking their span $\mathcal A$. They are chosen **before** the tangent quadratic extension and before choosing an affine line in the parameter space.

Extend the given adelic family from $k_0$ to k. It is still orthogonal to $\operatorname{Br}X_k$ by corestriction with the sum over the local extension algebra. Take a finite set $S_0$ containing the prescribed places, infinity, the primes over $3N$, bad reduction, ramification of L, bad denominators, small residue fields as in §5, and places where proper members of $\mathcal A$ need attention. More precisely include all places where any class in $\mathcal A\cap\operatorname{Br}Q$ might have nonzero evaluation away from the original controls. This is finite by spreading out and properness.

Move the local points slightly above $S_0$ into the open where both directions and the chosen rational lifts are defined, preserving the evaluations of the finite list of proper corestrictions. Indeed the complement of this requirement downstairs is contained in a proper closed set. As in paper/basejoint.tex the corestriction of each $\operatorname{Br}Q$ class to $k(X)$ extends over X by the residue formula and properness. Its evaluation on this open is exactly the sum over the two directions. Hence those sums for $\mathcal A\cap\operatorname{Br}Q$ vanish over $S_0$.

Choose a quadratic field $k'/k$ matching both tangent directions as a local algebra at every place of $S_0$, disjoint from L. This uses approximation and ramification at one further good prime. The field $k'$ can be arranged to have Q-points locally at all other places, since outside a finite set Q has local points by smooth geometric integrality and good reduction. Include that finite set in $S_0$ before the choice. A combination of the classes (8) that becomes proper on $Q_{k'}$ was already proper over k. Indeed corestriction of the proper class under the constant extension is proper and equals twice the original class on the open, and multiplication by two is invertible here.

Now apply [Harari’s formal lemma in Wittenberg’s formulation, p. 23](https://www.math.univ-paris13.fr/~wittenberg/genusone.pdf#page=23) to $Q_{k'}$, the common open, and the finite group from (8). It gives finitely many additional places with honest local points of that open. Retain all the original local choices. In the resulting finite set S of places of $k'$ we have tangent parameters $z_v=u(P_v)$ satisfying, simultaneously,
\[
 \sum_{v\in S}\;\sum_{w\mid v\ {\rm in}\ k'k_j}
       \operatorname{inv}_{w}(\gamma,f_j(z_v))=0
                \quad\text{for every } j,\gamma.               \tag{9}
\]
The new places may have nontrivial line image. They use actual tangent data and are explicitly part of the local comparison set. In particular (9) does not assert any independent vanishing at each original place. One may insert further specified tangent data at fresh good places before the formal lemma, since proper classes there evaluate trivially.

## 5. One moving field and split support

In this section work over $k'$ and abbreviate $k'_j=k'k_j$ and $L'=k'L$. They have the same finite stabilizer groups as before by disjointness. Fix a finite list of nonzero polynomial factors defining an open where all the data in (7) and the ordered parametrization are valid. Include every norm polynomial in (7). Let D bound the sum of the degrees of this list. At the start choose $S_0$ to contain all places of residue cardinality at most $2D+2$, and all places where the chosen integral polynomial reductions outside $S_0$ could vanish identically.

Choose an affine line $z=p_0+p_1 X$ over $k'$ such that:

* $p_0$ is sufficiently close to every $z_v$ for $v\in S$ finite, preserving all local targets and (9), and $p_1$ is small enough there for the local polynomials below.
* The two vectors are integral away from S. At every finite place away from S there is an integral X where all listed factors are units.
* With $d_j=\deg f_j$ the polynomial $g_j(X)=f_j(p_0+p_1 X)$ has degree $d_j$, is irreducible even over $L'$, and all its distinct conjugates over $k'$ and those for other j have disjoint root sets.

Here are details of the choice. First choose $p_0$ outside all the divisors by integral approximation. At the finitely many new primes where one of its listed values is a nonunit, impose that $p_0+p_1$ have all values units, possible by the degree bound over the residue field. Elsewhere $X=0$ suffices. For fixed $p_0$ off the divisors, $f_j(p_0+Y X)$ is irreducible over $L'(Y)$ with Y the variable direction vector. Indeed invert X and change coordinates from Y to $p_0+YX$; the original irreducible polynomial stays prime in this Laurent polynomial ring and it has nonzero constant term at $X=0$. The same change gives coprimality for every pair of distinct factors. Use Hilbert irreducibility with integral approximation for the simultaneous choice of $p_1$, imposing the coprimalities by open conditions. Equivalently impose irreducibility over $k'$ of the corresponding finite field extensions obtained by adjoining $L'$ first. This is the usual integral Hilbert irreducibility input, independent of any polynomial prime-value conjecture.

Let $\theta_j$ be a root of $g_j$, $M_j=k'_j(\theta_j)$. By disjoint root sets and irreducibility, $k'(\theta_j)=M_j$ and
\[
       \operatorname{Gal}(L'M_j/M_j)
                 =\operatorname{Gal}(L'/k'_j)
                 =\operatorname{Gal}(L/k_j).                   \tag{10}
\]
The degree over $k'$ is $[k_j:k]d_j$. Write $G_j$ for the monic minimal polynomial over $k'$ and $G=\prod_j G_j$. Enlarge the control set to $S'$ to include the bad reduction of all these polynomials, the leading coefficients of all $g_j$, denominators, ramified primes of $M_j$, discriminant and index primes, and primes of coincident branch reductions. At these additional finite places choose an integral $x_v$ with every listed factor a unit. At old places use $x_v=0$. At one further good prime outside all controls with all values at zero units prescribe an Eisenstein polynomial near $X^n-\varpi_v$ to force a field disjoint from $L'$; put this prime in $S'$ as well.

Take any sufficiently large $n>\deg G$ prime to three. At each remaining finite $v\in S'$ prescribe a monic separable polynomial $P_v$ of degree n with all roots in $k'_v$ sufficiently close to $x_v$. In particular the desired old completions are repeated n times. We only use local conditions at infinity for groups killed by powers of three, which are automatic. For the new Eisenstein prime the roots need only be integral and have reduction zero. Then
\[
       \sum_{\mathfrak w\mid S'\ {\rm in}\ M_j}
       \operatorname{inv}_{\mathfrak w}
                    (\gamma,P_v(\theta_j))=0
                         \quad\text{for all }j,\gamma.          \tag{11}
\]
To check this, put $a_j$ equal to the leading coefficient of $g_j$. The norm from $M_j$ to $k'_j$ of the local value $P_v(\theta_j)$ is
$(-1)^{nd_j}a_j^{-n}\prod_{\beta:P_v(\beta)=0} g_j(\beta)$.
The first constant contributes zero in total by global reciprocity, since outside $S'$ it is a unit and $\gamma$ unramified. The product is a unit at new controls where $\gamma$ is unramified. At old controls its contribution is n times (9) by continuity and the projection formula. At real places cubic characters vanish.

### Ray calculation

For each j choose $\kappa_j\in M_j^\times$ arbitrarily close at the finite controls to the prescribed $P_v(\theta_j)$, integral elsewhere, with its outside ideal of the form
\[
                          \mathfrak q_j\mathfrak b_j^3 .          \tag{12}
\]
Here $\mathfrak q_j$ can be a prime splitting completely in $L'M_j/M_j$. Both primes can have absolute residue degree one, and all their underlying rational primes may be kept distinct and away from any further finite list.

To prove this take any first approximation and its fractional ideal I outside the controls. Choose a ray modulus supported at the controls, sufficiently deep for the approximation and for every cubic character in (10). In the ray group let H be the subgroup of classes realizable by primes splitting in $L'M_j$. By class field theory and Chebotarev this is the kernel of restriction to the intersection of the ray field with $L'M_j$. In particular its annihilator modulo cubes consists exactly of the cubic characters factoring through (10). They vanish on I by (11) and the reciprocity law for the first approximation. Thus $[I]\in H\cdot\operatorname{Cl}_{\mathfrak m}^3$. Choose one prime in each of the two needed classes, imposing the splitting condition on the H prime, and take a generator congruent to one at the modulus of $\mathfrak q_j\mathfrak b_j^3/I$. Multiplication by this generator gives (12). The degree-one condition is possible since the Chebotarev sets have positive density in $M_j$ and primes of higher absolute degree have density zero. If necessary repeat with extra primes having admissible prescribed Frobenius and adjust the corresponding ray class; this last variant requires its own reciprocity test.

Use polynomial Chinese remaindering to take R of degree below $\deg G$ with $R(\theta_j)=\kappa_j$ for every j. Its coefficients are integral outside $S'$, by the index and discriminant conditions there. With no branches use $G=1,R=0$. Seek
\[
                       P=R+G H_0
\]
monic of degree n. By construction the local remainders of $P_v$ can be approximated arbitrarily well. Approximate the local quotients by the coefficients of monic $H_0$ integral outside $S'$, and at each prime below (12) require $P'(\theta_j)$ a unit modulo the selected degree-one prime. This avoids one residue for the value of $H_0$ there since $G'(\theta_j)$ is a unit and the degree of $H_0$ is at least one. The distinct rational primes permit these independent congruences. The resulting P has the required local behavior. The Eisenstein place makes $F=k'[X]/P$ a field disjoint from $L'$ since every subfield is totally ramified there, whereas $L'$ is unramified.

For $\theta=X\bmod P$, take $z=p_0+p_1\theta$ and $t=f(z)$. The degree can also be chosen larger than the degrees of the remaining restricted open conditions, so z is in the chart. Off $S'$, a prime can divide a norm polynomial $N_{k'_j/k'}g_j(\theta)$ only above the support of (12), by the resultant. At such a prime there is precisely one common reduced root, simple for P and $G_j$, over the ground residue field. This follows from the unique degree-one prime chosen there in $M_j$ and the unit derivative. Hensel lifting gives exactly one degree-one completion of F meeting that root. Its valuation of $G_j(\theta)$ equals that of $P(\theta_j)$, since both are the depth of the difference of the two lifted roots. Equivalently the valuation follows from the resultant and the uniqueness. The valuations are respectively one and three. At the latter, t is unramified modulo cubes. At the former every required finite datum splits by (10), (12) and residue degree one. The old targets and the tangent corrections agree to arbitrary finite precision. This proves the claimed support control.

The polynomial and field are allowed to vary. This construction asserts no bound for the dimension of the Selmer group over F, and gives no interpolation of Frobenius actions on classes discovered only after constructing F.

## 6. The actual mixed class

For the global ordered c just obtained, $d c=\pi\eta$. Choose $[N]r=c$ and define (3). Then $\pi(\eta-s\,dr)=0$ and
\[
            [N](\eta-s\,dr)=[N]\eta-s(\pi\eta)
\]
is killed by $\lambda$. Thus $\lambda^{2h+1}\xi=0$ by $\lambda^2=-3$. Changing r by an N-torsion point preserves the image in $H^1(F,J_t)$, which is $m[\eta]$. A particular choice is used in (3). We verify local Kummer membership for that choice on B itself.

At every prescribed tangent completion, identify the twists by the chosen cube transport. For the true local value $x_v$ of (6) the difference $c-\pi x_v$ is a rational point since both ordered coboundaries are literally $\pi\eta$. It is arbitrarily small and hence N-divisible locally. The adjustment at the end of §3 for a prime-to-three isogeny is likewise N-divisible. Choose $[N]u_v=c-\pi x_v$ rational over the local field. Then
\[
        y_v=x_v+s u_v,\qquad d y_v=\eta,\qquad \pi y_v=c .
\]
Consequently $m(y_v-s r)$ lies in B over the algebraic closure and has coboundary $\xi$ locally. The correction can be made divisible to any prescribed finite precision, so the actual marked local comparisons are retained. For a local field of characteristic zero the needed deep divisibility follows from the formal logarithm, and at a real or complex completion the cohomology of odd order already vanishes.

At good places off $3N$ where t has valuation divisible by three, the cubically normalized twist has good reduction over the local field. The cocycle $\eta$ is unramified, so c is inertia-fixed. Division by N is finite étale over the good model, hence every r is inertia-fixed there as well. Thus $\xi$ is unramified and belongs to the local Kummer condition by good reduction and Lang's theorem, with the appropriate sign. This also covers all polynomial-specific controls where a unit value was imposed.

It remains to check the new places of valuation prime to three outside the tangent comparisons. The splitting field chosen above makes $\eta$ zero as a cocycle and splits both first kernels there. Thus $c\in C_t(F_v)$. The primary torsion in $C_t(F_v)$ is exactly $C_t[\lambda]$. Indeed the untwisted inertia is trivial on three-power torsion, and the twist inertia contains a generator acting by the deck rotation, whose fixed part is precisely this kernel. The same assertion holds for J. Since (1) has connected kernel the map on $\lambda$-kernels is surjective over the algebraic closure, hence on local points here. To see the geometric surjectivity directly, lift a first point to J and remove its $\lambda$-multiple by division in B.

The local group is the direct sum of its finite three-primary subgroup and a subgroup uniquely divisible by three, by the open pro-residue-characteristic subgroup. Write $c=c_3+c'$ accordingly. Take $j_3\in J_t[\lambda](F_v)$ lifting $c_3$ and $u\in C_t(F_v)$ with $[3^h]u=c'$. Then $[m]j_3+s u$ is rational and projects to $[m]c$. Subtract $[m]s r$ to obtain a geometric point in B with coboundary $\xi$ locally. This proves (2) and the full local comparison on the actual marked variety. In particular the separate scalar divisions and the mixed Kummer were produced on one common twist, including the primes over three.

## 7. The exact remaining global target

Denote the connecting map of (1) on the chosen twist by
\[
               \partial_t:C_t(F)\to H^1(F,B_t).
\]
Let $\bar\xi$ be the image of (3) in $\Sha(B_t/F)$. By the exact cohomology sequence,
\[
       [\eta]=0\text{ in }H^1(F,J_t)
        \quad\Longleftrightarrow\quad
       \bar\xi=0\text{ in }
       \frac{\Sha(B_t/F)[\lambda^{2h+1}]}
       {\partial_t C_t(F)\cap\Sha(B_t/F)[\lambda^{2h+1}]} .      \tag{13}
\]
The left implication uses that $\iota_*\bar\xi=m[\eta]$, and the reverse uses $3\nmid m$ and $3[\eta]=0$. Thus the quotient is important. One does not need every class of the mixed factor to be a global Kummer. Equivalently one may adjust the ordered scalar c by a global rational point. In fact, if $\bar\xi=\partial_t b$ and $m$ is general, changing c by an integer multiple of b with multiplier inverse to m modulo the order of $\bar\xi$ removes this obstruction: (3) changes in $H^1(F,B_t)$ by $-m\partial_t$ of that point. This adjustment is for the cohomological test and need not preserve additional pointed local frames.

A sufficient single missing global lemma is the vanishing in (13) on **one** specialization of the kind above for every initial datum to which this reduction is applied. Under this lemma the actual Albanese torsor has an F-point. The Fano argument of paper/mastergeo.tex and continuation/C18/result.md yields a point on X, descending through degree prime to three. For a decision procedure this sufficiency would be paired with the negative obstruction test and the search for points. The main unproved issue is making (13) vanish. In the zero-quotient case (13) is exactly the original fixed-twist obstruction. When the quotient removes a repeated scalar pair it is a smaller target, with no unproved local comparison remaining in the argument above.

Two limitations are intrinsic. For a fixed twist, restriction and corestriction through an extension of degree prime to three preserve the nonvanishing of a given three-primary Weil–Châtelet class. Changing the field helps here because the scalar is allowed to change as well. Also a sequence of increasing finite lift heights with different fields or twists does not show that any one of the classes (13) is zero, even under finiteness of every individual Tate–Shafarevich group. This construction supplies a local input for further work on the global problem, with no claim of an independent global stopping bound.
