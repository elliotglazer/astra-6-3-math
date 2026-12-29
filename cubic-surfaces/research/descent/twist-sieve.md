> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Two ordered additive scalar points and the threefold middle equation

Research draft, 26 December 2026. References to C14, C15, C18, C29 and the paper use the local cubic-project snapshot. This is a proposed conditional argument for the abelian rotation group $A$. Sections 1–4 concern elliptic curves and interpolation. Sections 5–7 specify the additional signed-graph, local, and finiteness inputs needed for the surface application.

## 1. Claim and scalar conventions

Let $k$ be a number field of degree $n$, $\zeta$ a primitive cube root of unity outside $k$, $K=k(\zeta)$, $\lambda=\zeta-\zeta^2$, and $\chi$ the sign of $K/k$. Take two independent additive characters $\alpha,\beta\in H^1(k,\mathbf F_3)$ and write $J_a$ for the cyclic cubic field of any nonzero additive character $a$. Put
$$
 M=J_\alpha J_\beta,\qquad J=J_{\alpha+\beta}.
$$
We use additive and odd for the modules $\mathbf F_3$ and $\mathbf F_3(\chi)=\mu_3$. The scalar curve and kernel point are
$$
 E_t:\quad y_0^2=x_0^3+t^2,\qquad T_t=(0,t),\qquad t\in k^\times.
$$
Use the automorphism $\zeta(x_0,y_0)=(\zeta x_0,y_0)$, so $\lambda^2=[-3]$. A point of $E_t^\chi(k)$ is viewed as a geometric point of $E_t$ transformed by the sign. Its first division with additive character $a$ is an $R$ such that
$$
 P=\lambda R,\qquad hR=R+a(h)T_t.
$$
The odd first classes come from $E_t(k)$. Denote the additive local first condition by $D_v$ and its odd annihilator by $D_v^\perp$. The torsion character on the odd side is $\tau$, with change on replacing $t$ by $t'$ equal to $[t'/t]$ up to the fixed global sign convention. Transport by a cube $t'=c^3t$ uses $(x_0,y_0)\mapsto(c^2x_0,c^3y_0)$.

**Scalar input.** Assume there is one base scalar $t_0$ on which both $\alpha,\beta$ are additive Kummer classes of actual points. It need not be the scalar $t$ of the initial graph. This input is supplied for the coherent rational labels of C29/mordell.md, with its nondegeneracy and character normalizations. In that notation $M_s=s^3-1$ and the plane cubic $X^3+Y^3=M_s Z^3$ has Weierstrass model $Y_W^2=X_W^3-432M_s^2$. This is the twist by $-3$ of $E_{4M_s}$, so $t_0=4M_s$ works up to the chosen generator. C29 obtains $\alpha$ from $Q_1-Q_0$ and $-\beta$ from $P+Q_0$. The sign of either point can be changed to agree with a fixed generator. These points persist after restriction. The general argument below takes the scalar input as a hypothesis.

**Conclusion of the scalar construction.** There is a three-variable family over $k$ carrying both ordered divisions, with complete local approximation up to simultaneous transport. Its twist ratio to $t_0$ is a product of nine conjugate irreducible quadrics modulo cubes. At all sufficiently good primes any new ramification splits both additive characters. With ordinary Schinzel for one irreducible integer polynomial of degree $18n$, a single good negative ramified place of the initial graph can be exchanged for one fresh negative place. All first groups of the indicated type are preserved. No Frobenius condition on a prime value is included in this conjecture.

**Application.** On the two-row first graph of C14/branch-field.md (4), the ordered second letter over $\beta$ pays the private middle tests. The remaining unknown second letter over the odd character $y$ enters only the last plane, where its cost is annihilated by those tests. This uses the scalar input, the hypotheses in §§5–7 and the one polynomial above. It does not require the preliminary prime specialization or the degree-27 branch-field extension of that route.

## 2. A surface for two divisions

For a division $R$ put $w_i=2t/x_0(R+iT_t)$, $i\in\mathbf F_3$. Work on the open where the three entries are finite, nonzero and distinct. They are permuted by $i\mapsto i+a(h)$, and they have polynomial
$$
 w^3+3x_0(P)w+2t.
$$
Indeed $x_0(\lambda R)=-(x_0(R)^3+4t^2)/(3x_0(R)^2)$. Conversely an ordered trace-zero triple of product $-2t$ recovers the division uniquely. Choose either ordinate above $2t/w_0$. The two choices exchange the other two abscissae, since
$$
 x_0(R+T_t)-x_0(R-T_t)=-4t\,y_0(R)/x_0(R)^2.
$$
The polynomial shows the required unordered set agrees. Equivariance of this inverse gives the stated descent law. Common multiplication of both triples by $c$ transports the points to $E_{c^3t}$.

For the two characters, the locus of pairs of such triples up to common scaling is an open in the projective cubic surface
$$
 S:\quad \operatorname{Tr}_{J_\alpha/k}w=\operatorname{Tr}_{J_\beta/k}w'=0,
 \qquad N_{J_\alpha/k}w=N_{J_\beta/k}w'.
$$
Write the triples over the splitting field as
$$
 w_i=\zeta^i A+\zeta^{-i}B,\qquad w'_j=\zeta^j C+\zeta^{-j}D.
$$
Then $F=A^3+B^3=C^3+D^3=-2t$. In particular $S$ is smooth. For $h$ fixing $\zeta$ the multipliers of $A,B,C,D$ are respectively $\zeta^{\alpha(h)},\zeta^{-\alpha(h)},\zeta^{\beta(h)},\zeta^{-\beta(h)}$. The involution fixing $M$ exchanges $A,B$ and $C,D$.

The base scalar supplies a $k$-point of every required nonempty geometric open in $S$. Indeed a first division of a nonzero additive class cannot come from a torsion point of order prime to three. Under the C29 hypotheses the two independent first classes have the stated infinite-order lifts. More generally independence already implies positive rank, since the rational kernel of $\lambda$ on the sign twist is zero, and the rational three-primary torsion of the sign twist is cyclic at most. To see the last assertion, full rational three-torsion would imply $\zeta\in k$ by the Weil pairing. Thus there is a non-torsion rational point on the sign twist, and one may independently translate either target by its multiples of three. The resulting first divisions form Zariski-dense subsets on the two elliptic curves. Their product is dense on the product, which maps dominantly to $S$ by the ordered triples. Over geometric constants any generic projective pair can be scaled to the fixed product $-2t_0$. This justifies all base-point open choices below. Locally, small divisible translations give the same avoidance at finite precision.

Define
$$
 Z_i=\frac{A-\zeta^iD}{C-\zeta^i B},\qquad \prod_i Z_i=1.
$$
The product follows from $A^3-D^3=C^3-B^3$. Conversely the three equations $A-\zeta^iD=Z_i(C-\zeta^i B)$ have rank three unless all $Z_i$ coincide. For rank two the columns $(Z_i)$ and $(\zeta^iZ_i)$ must both lie in the span of $(1),(\zeta^i)$, which forces $Z_i$ constant. Thus this is a birational map on the indicated open. Its inverse descends by uniqueness of the projective solution and the original triple coordinates. A positive element sends $Z_i$ to $\zeta^{\alpha-\beta} Z_{i-\alpha-\beta}$. The involution fixing $M$ sends $Z_i$ to $1/Z_i$.

The scalar satisfies
$$
 \prod_i(Z_i^3-1)=27 F\,\frac{(AB-CD)^3}{(C^3-B^3)^3}.                 \tag{1}
$$
Indeed set $U=A^2C-BD^2$ and $V=AC^2-B^2D$. For each $r$,
$$
 \prod_i(Z_i-\zeta^r)=\frac{3\zeta^r(\zeta^r V-U)}{C^3-B^3}.
$$
In the expansion of $V^3-U^3$ the two pure differences sum to $F((AB)^3-(CD)^3)$ and the mixed terms to $3F ABCD(CD-AB)$. This gives $V^3-U^3=F(AB-CD)^3$ and proves (1).

## 3. Explicit parameters and ordered local data

Choose a base pair of product $-2t_0$ as above, with all $Z_i^0$ finite and nonzero, $Z_i^0\ne\zeta^r$ for all $i,r$, and the inverse and (1) defined. For $x\in J$ use its three independent geometric coordinates $x_i$ numbered so that $h:x_i\mapsto x_{i-\alpha(h)-\beta(h)}$. Put
$$
 U_i=\frac{x_i+\lambda}{x_i-\lambda},\qquad
 Z_i=Z_i^0\,\frac{U_{i+1}}{U_{i+2}},\qquad
 c_{ir}=\lambda\,\frac{Z_i^0+\zeta^r}{Z_i^0-\zeta^r}.
$$
These $Z_i$ have exactly the descent just computed. Define
$$
 B_{ir}(x)=x_{i+1}x_{i+2}+3+c_{ir}(x_{i+2}-x_{i+1}),\qquad
 \mathcal B(x)=\prod_{i,r}B_{ir}(x).                               \tag{2}
$$
The ratio $(Z_i-\zeta^r)/(Z_i^0-\zeta^r)$ is $B_{ir}$ divided by $(x_{i+1}-\lambda)(x_{i+2}+\lambda)$. Hence
$$
                   [t/t_0]=[\mathcal B(x)]\quad\text{in }k^\times/k^{\times3}.       \tag{3}
$$
For descent of the cube in this equality, the product of all denominators is $(\prod_i(x_i^2+3))^3$. The ratio of the factors $(AB-CD)/(C^3-B^3)$ at the parameter and at the base point is $k$-rational, since each factor is invariant under the positive subgroup and negated by the involution fixing $M$. Choose actual representatives of the two pairs over $k$. This proves (3) over $k$ itself and permits using $t_0\mathcal B(x)$ as the common scalar by transport.

Each $B_{ir}$ is a geometrically irreducible affine quadric. In its two variables it is $(X+c_{ir})(Y-c_{ir})+3+c_{ir}^2$, with
$$
         3+c_{ir}^2=-12 Z_i^0\zeta^r/(Z_i^0-\zeta^r)^2\ne0 .
$$
The supports and coefficients give nine distinct quadrics. The involution fixing $M$ fixes the coefficients. Positives act on the labels by $(i,r)\mapsto(i-\alpha-\beta,r-\alpha+\beta)$, a regular action since the characters are independent. Thus $\mathcal B$ is a norm from $M/k$. Outside a finite set, an unramified prime of $k$ not splitting $M$ has residue degree three in $M$, so every norm has valuation divisible by three there. This proves the assertion about new ramification, even for an arbitrary specialization with no prime-value hypothesis.

For local approximation take any two ordered local divisions on the same scalar with the required first characters. The open conditions may be imposed by small divisible translations. The ratios $Z_i/Z_i^0$ then define an element $z$ of the étale algebra $JK\otimes k_v$ with both relative norms one. In the cyclic degree-three algebra over $K\otimes k_v$, Hilbert 90 provides a unit $U$ with entries satisfying $z_i=U_{i+1}/U_{i+2}$. The element $U\bar U$ is fixed by the cyclic permutation and the involution, hence equals $a\in k_v^\times$. Taking the degree-three norm gives $a^3=N_{K_v/k_v}(N_{(JK)_v/K_v}U)$. Dividing the inner norm by $a$ produces a $K_v$-unit of quadratic norm $a$. Divide $U$ by this unit to achieve $U\bar U=1$. A common norm-one multiplier in $K_v$ avoids entries equal to one. Now $x_i=\lambda(U_i+1)/(U_i-1)$ are the entries of a local $x\in J\otimes k_v$. This argument applies also to split local algebras.

The inverse is continuous on these opens. For sufficiently close parameters the transported first divisions differ from the target divisions by points arbitrarily close to zero with linear descent. Such differences are locally divisible to any fixed depth by openness of the isogenies. On the sign kernel this matches the two ordered second letters $Y,\Delta$ above $\alpha,\beta$, up to the same scalar-frame change
$$
                 (Y_v,\Delta_v)\longmapsto
                 (Y_v+c_v\alpha_v,\Delta_v+c_v\beta_v).
$$
At nonsplit places project to the two signs using restriction and transfer divided by two, as in C18/paired-family.tex. In particular at a split tame site where $\alpha=\beta=0$ and $\tau$ is ramified, one can hold the first division above $\alpha$ fixed while changing the division above $\beta$ by a multiple of $T_t$. This changes $\Delta_v$ independently by any multiple of $\tau_v$, by division of $T_t$. The common frame ambiguity is zero on these two entries there.

## 4. One ordinary prime and an exchange at negative places

Use the following precise analytic assumption. Every irreducible integer polynomial of degree $18n$, with positive leading coefficient and no fixed prime divisor, takes arbitrarily large positive prime values at positive integers. Only one instance is needed for each application.

Let $t$ now denote the initial graph scalar. Fix the finite old places and the desired ordered targets of §3 with this scalar. Reserve a negative place $r$ away from three with good underlying data and all line characters zero, $\tau_r$ ramified, and the odd rows to be retained, including $y$, zero locally. Negative means residue cardinality $-1$ modulo three. Use a good scalar at $r$ in the new family, taking divisible targets over the zero first characters. At every other old place use the assigned targets. Include full fibres above the controlled rational primes, all primes supporting constants or bad reductions, all primes over three and all rational primes at most $18n$. At additional good places use any unramified old targets. These exist by membership in the two old additive groups. A zero archimedean cohomology condition imposes no restriction.

Here is how to force the unknown prime to be negative despite the even degree. Add a sufficiently large fresh negative place $v$ splitting $M$, by independence of $K$ and $M$. Outside the excluded primes all three $x_i$ are independent residue coordinates and all nine quadrics have distinct good reductions with the stated nonzero constants. There is a smooth residue point on $B_{00}=0$ avoiding the other eight. Indeed one coordinate of its hyperbola determines the other except for one excluded value, the other quadrics on that pair exclude boundedly many choices, and the free third coordinate avoids finitely many further values. Choose one local ball with $v(\mathcal B)=3$ over this point, using the nonzero derivative, and a second with $v(\mathcal B)=0$, for instance near zero. Avoid any exceptional opens in both balls. Both scalar classes agree with the good old one since every unit is a cube at this negative place. All local comparisons here can be unramified. No matching of preassigned individual second letters at $v$ is required.

In integral coordinates on $J$ take
$$
                 G(x)=N_{k/\mathbf Q}\mathcal B(x).
$$
Use a fixed rational scaling of $x$ and a fixed positive clearing factor on $G$ to get integral coefficients and integral target balls. They are the same for the two alternatives at $v$, with factors supported on controlled primes. Choose an integral center $x_0$ separately for each alternative by approximation. On these balls the orders at controlled primes are fixed. If $C$ is the product of those rational prime powers, the values $G(x_0)/C$ for the alternatives are opposite modulo three. Shrink the balls over three so that the unit there after removal of its own power of three agrees. The only other change in controlled orders is $3f_v$ at the prime $\ell$ under $v$, where $\ell^{f_v}\equiv-1\bmod3$. Choose the alternative giving $-1\bmod3$.

We detail the irreducibility issue because unlike a product of linear forms each factor of (2) has degree two. Over $\overline{\mathbf Q}$ the factors of $G$ are $9n$ distinct conjugate quadrics. Different embeddings of $k$ use disjoint coordinate summands. Choose an integral direction $x_1$ sufficiently divisible at each controlled prime so that $x_0+jx_1$ stays in the balls and every nonconstant coefficient of $G(x_0+jx_1)$ has valuation strictly larger there than the corresponding order of $C$. At any uncontrolled prime dividing $G(x_0)$ impose $x_1\equiv-x_0$ modulo the prime, since $G(0)$ is a unit outside the fixed set.

At one further sufficiently large rational prime splitting the normal closure of $M/\mathbf Q$ and avoiding these supports, prescribe the direction to make the discriminant of the restriction of one quadric a nonsquare. In coordinates for $(X+c)(Y-c)+3+c^2$ with center $(a,b)$, the discriminant in the two direction entries $(u,v')$ is
$$
 ((b-c)u+(a+c)v')^2-4B(a,b)uv'.
$$
Its determinant is $-4B(a,b)(3+c^2)$, a unit. A nondegenerate binary quadratic form over the odd finite residue field represents every nonzero value, by the split product or the quadratic norm. The coordinate change for $J$ is invertible at the chosen prime. This restriction is therefore irreducible over $M$ and each conjugate restriction is irreducible over its corresponding coefficient field. More precisely the two roots of a fixed factor are permuted transitively by the subgroup fixing its copy of $M$.

Choose $x_1$ in the resulting full lattice coset avoiding zero leading coefficients and all coincidences between roots of distinct factors. These are proper algebraic conditions. For two distinct geometric quadrics through neither center, a common root requires that the projective direction point from $x_0$ toward their intersection. That intersection has codimension at least two, so its image in the projective direction space is not dense. This also excludes roots at infinity by the leading-coefficient choice. The $18n$ roots are now one orbit. The leading coefficient of $G$ along the line is positive, since the product of the nine leading terms over $k$ is $(N_{J/k}x_1)^6$ up to the positive clearing factors. Thus
$$
                         g(j)=G(x_0+jx_1)/C
$$
is integral, irreducible, has positive leading coefficient and no fixed prime divisor. At the controlled primes it is a constant unit modulo the prime. Elsewhere $j=0$ or $j=1$ suffices. The affine parameter lies in the geometric open by the initial local choices.

The analytic assumption gives a prime value outside the controlled set. Its residue modulo three is $-1$. By the absolute norm, outside that set there is exactly one prime $q$ of $k$ dividing $\mathcal B$, of absolute degree one and order one. Consequently the new scalar $t'$ differs by a switch $\xi=\tau'-\tau$ zero at the old places other than $r$, equal to $-\tau_r$ at $r$, ramified at $q$ and unramified elsewhere. Both $r$ and $q$ are negative.

**First-group transfer.** At a negative place away from three the additive cohomology is the unramified line and the odd cohomology the ramified line. Their pairing is perfect. At $r$ originally and at $q$ finally require the direct first conditions with odd space full and additive space zero, on each coordinate. At $r$ finally and at $q$ originally use the unramified conditions. This is the good normalized, ramified scalar division rule, an input for the threefold. The old opposition characters $\rho_i$ on the odd lines $\tau+\rho_i$ vanish at both places. No further positive prime is needed for this exchange.

Let $H_0,H_1$ denote all additive and odd classes unramified outside the old set containing $r$. For $X\in H_0$, reciprocity gives
$$
             \operatorname{inv}_q(X_q\cup\xi_q)
                =\operatorname{inv}_r(X_r\cup\tau_r).
$$
Each local functional is nonzero. Hence $X_q=0$ exactly when $X_r=0$. No new additive ramification is possible at $q$, and every old admissible additive class is retained literally. For odd coordinates the map
$$
                     Y\longmapsto Y+(Y_r/\tau_r)\xi                   \tag{4}
$$
is a bijection. An inverse first matches the new residue at $q$ by subtracting a multiple of $\xi$. The resulting old class determines that multiple by the zero final condition at $r$. The map sends $\tau+\rho_i$ to $\tau'+\rho_i$ and retains $y$ literally. Both maps preserve every old localization off $r$, so arbitrary joint linear constraints there remain valid. The same argument preserves the additive tests for the pure middle and proves they vanish at $r,q$. The line characters vanish at $q$ also directly by (3). The extra sign-control place $v$ was unramified throughout.

## 5. The graph needed for the application

We spell out the interface to the signed graph of paper/aone.tex. Its geometric realization on the original fivefold, its integral recombination and the resulting implication for a point on the cubic surface are inputs. Use the diagonal unit plane metric $G_{\rm met}$, plane basis $f,g$, and the actual rotation characters $\alpha,\beta$ of the order-nine line group, independent of the sign. Write $\sigma=\tau+\rho$ with $\rho$ the odd opposition and $b$ the odd first digit from $g$. Let $L_v$ be the grade-$B$ threefold first condition with odd middle and two additive plane entries. Let $L_v^\perp$ be its opposite. For the direct sums over the recorded places put
$$
 \begin{gathered}
 U=\bigoplus H^1(k_v,\mathbf F_3),\qquad U^*=\bigoplus H^1(k_v,\mu_3),
 \qquad D=\bigoplus D_v,\qquad F_2=\langle f,g\rangle,\\
 E_0=\{c:(c,0)\in L\},\quad \Pi=\pi_{\rm plane}L,\quad
 \Xi=L\cap F_2 U,\quad T=\pi_e L,\quad
 G=\pi_e(L\cap(U^*\oplus F_2D)).
 \end{gathered}
$$
Here $F_2D$ denotes the two plane copies of $D$. The middle cost $C(v)$ of $v\in\Pi$ is the class of a middle lift modulo $E_0$. Assume $F_2D\subset\Pi$, $\Xi\subset F_2D$, and that $\alpha,\beta$ annihilate $G$. In particular $C(F_2D)=G/E_0$. Use the first scalar Selmer groups $A_E,B_E$ and threefold groups $A_P,B_P$ of the two grades. Assume the following exact first groups at the initial scalar, with the indicated local comparisons and the removable $r$ of §4.
$$
 \begin{aligned}
 A_E&=\langle\alpha,\beta\rangle,\qquad B_E=\langle\tau,y\rangle,\\
 A_P&=\langle t_f,t_g\rangle,\qquad
 B_P=\langle t_e,(0,g\alpha)\rangle,\\
 \mathcal U&=\langle\alpha,\beta,\mu_1,\ldots,\mu_s,\theta_f,\theta_g\rangle .
 \end{aligned}                                                       \tag{5}
$$
The symbols $t_f,t_g,t_e$ denote first Kummers of rational kernel points, with $t_e$ projecting to a nonzero multiple of $f\alpha$. All displayed bases in (5) are independent. The test group $\mathcal U$ consists of additive characters annihilating the local pure middle $E_{0,v}$ everywhere. Each $\mu_i$ annihilates $G$. The two $\theta$'s evaluate invertibly on $C(f\beta),C(g\beta)$. For each $\mu_i$ require a private split tame place on which $\alpha=\beta=y=0$, $\rho\ne0$ unramified, $\tau$ ramified, and the direct lines are $\sigma,\tau,\tau$. Here $\mu_i$ is a nonzero multiple of $\sigma$ in split coordinates and the other $\mu$'s vanish. Use zero initial comparisons there. One may use opposite copies of each private coordinate in constructing the graph.

### Relation to the first-space construction

For clarity, the following sufficient linear data explain where (5) and its private coordinates occur. This paragraph uses the simultaneous relaxed-image realization of paper/grassmann.tex as an input. Put $W=U/D$, $w=\dim W$, $P=\Pi/F_2D$, $p=\dim P$. The cost induces an isomorphism $P\to T/G$, since the kernel is the image of $\Xi$. Assume both dimension indices are zero and the relaxed images are injective, with additive image $H\subset U$ of dimension $w$, odd image $H^\perp$, and $\dim E_0=w-p$. Assume $\alpha,\beta\in D$, $y,\tau\in D^\perp$, independent in each pair, with $y,\sigma\in G$. The four evaluations by $\tau,y$ on the two coordinates of $P$ have rank three. Denote their kernel by $P_0$ and assume $\beta$ nonzero on $P_0$ via the cost. Assume $\sigma,y,C(f\beta),C(g\beta)$ independent modulo $E_0$. The old torsion and marked first rows must be locally present. These are the rank and comparison hypotheses of C14/branch-field.md §§3,5. Two active copies of a split exceptional completion with different assignments of $y$ are one proposed source. Their existence is a separate local question.

Choose $s=p-4$ tests $\mu_i$ annihilating $G$ so that they and $\beta$ are a dual basis on the cost of $P_0$. Choose $\theta_f,\theta_g$ annihilating $E_0,\sigma,y$ and dual to the two plane costs. At sufficiently many split supplementary places as above, use local additive coordinates $A_j=D_j,B_j$ with $\sigma_j=A_j^*$ and $\tau_j=B_j^*$ under the local pairing. Thus $B_j$ is the additive line identified with $\langle\sigma_j\rangle$. Write $b_j=c_j\rho_j$, using both coefficient values when needed for the independent rows $\rho,b$. Extend tests in the $B_j$ coordinates to annihilate $\tau$ and, if independent, $b$. The two rows on these coordinates are the constant row and $-c_j$. Each test may then receive a disjoint opposite pair of $B_j$ entries at equal $c_j$, furnishing precisely the private directions required above. This leaves all cost evaluations intact, with no use of the extra places $h_i$ of C14. If $\mathcal Y$ is the span of the proposed tests, then $\mathcal Y\cap D=\langle\alpha,\beta\rangle$ and $\dim\mathcal Y=p$.

For the graph completion prescribe a section of $U\to W$ over $W^0=\ker(\tau,y\mid W)$, using $\mathcal Y$ as the prescribed lifts on its image. Add the kernel $\langle\alpha,\beta\rangle$. Require annihilation by $\sigma,b$ when applicable, and an isomorphism $H/\mathcal Y\to E_0^*$. Here are the linear details. Omit the supplementary coordinates in subscript $o$. On $U_o\oplus\bigoplus B_j$ subject to $y_o=0$ and $\tau_o+\sum B_j^*=0$, the readings $E_{0,o},\sigma_o$ and, if needed, $b_o-\sum c_j B_j^*$ are jointly onto by the independence modulo $E_{0,o}$ and the two supplementary rows. Modulo their image on $D_o$ they are therefore onto on $W^0$. Assign fresh directions in the common kernel of the supplementary rows, disjoint from the prescribed lifts, arbitrary $D_o$ coordinates spanning the missing image. In the $A_j$ coordinates the same rows impose annihilation by $\sigma,b$ and the remaining free coordinates complete the indicated isomorphism by equality of dimensions. This uses sufficiently many extra supplementary pairs. The prescribed lifts have all the required zero readings.

Assume the relaxed-image operation realizes this $H$ retaining the old $\alpha,\beta,\rho,b$ and a global $y$ with the assigned localizations. This uses the old compatibility and line-kernel hypotheses of that operation. Alternatively the local $y$ can first be globalized on a temporary relaxed image. At any additional graph sites retain the direct common lines, the specified local comparisons and the zero readings needed for (5). Now $H\cap D=\langle\alpha,\beta\rangle$, $H^\perp\cap D^\perp=\langle\tau,y\rangle$, $H^\perp\cap E_0=0$ and $H\cap E_0^\perp=\mathcal Y$. The projected plane $F_2H\cap\Pi$ maps onto $P_0$ with kernel $F_2\langle\alpha,\beta\rangle$. Its middle lifts uniquely precisely when the cost is killed by $\mathcal Y$, since $H^\perp+E_0=\mathcal Y^\perp$. The tests $\beta,\mu_i$ remove every nonzero projected input. The two $\theta$ tests exclude both $\beta$ axes. Torsion and the mark supply the surviving two rows. The zero threefold index and the two opposite torsion rows give the claimed opposite space. This proves the linear assertions in (5) under the listed realization inputs.

## 6. The middle equation on one final twist

Use the action, signs and cochain conventions of paper/aone.tex, in particular the indicated integral graph and the marked bottom entry $\eta_d=(\alpha\beta,\alpha)^t$. Required matching has the form
$$
 \begin{aligned}
 H_{\rm pl}&=-g\alpha+\lambda(fy-gY)+\lambda^2(f Z-g W),\\
 P_3&=(\lambda\beta+\lambda^2m,\ H_{\rm pl}-\lambda^2G_{\rm met}^{-1}\eta_d),\\
 dY&=-\tau'\cup\alpha,\qquad dZ=-\tau'\cup y,\\
 dm&=C_0-\tau'\cup\beta,\qquad C_0=-\rho\cup\beta+b\cup\alpha+\alpha\cup y.
 \end{aligned}                                                       \tag{6}
$$
Assume actual old local Kummer comparisons through the displayed precision, with $Y_v,W_v,Z_v,m_v$ on the old scalar and the prescribed odd $y$. Assume the pure-middle obstruction criterion by Poitou–Tate, and the torsion test against $\alpha$ of paper/aone.tex lines 468–475. Assume the old $\beta$ test
$$
 \sum_v\operatorname{inv}_v\bigl(\Theta_\beta+z_\beta\cup\tau+
       \beta\cup(m_v-(\tau\beta))\bigr)=0,\qquad
 z_\beta=-\beta^2/2,\quad d\Theta_\beta=\beta\cup C_0.                \tag{7}
$$
Products in parentheses are pointwise. In the setting of C15/paired.md §5 this can be imposed before the present interpolation by its auxiliary switch changing $\tau,y$ together. That step requires the stated independence and commutator prescriptions and preservation of (5), the private pairs and $r$. One may simply assume (7) on the given initial graph.

Choose an old primitive $d\kappa=C_0$, using local solubility of (6), scalar first isotropy for $\beta,\tau$ and degree-two injection. Include all fixed cochain supports in the old set. Choose an ordered local division above $\alpha$ giving each prescribed $Y_v$. Independently choose a local division above $\beta$ with second letter $\Delta_v$, which exists by $\beta\in A_E$. Its class satisfies $d\Delta_v=-\tau\cup\beta$ in the old frame. At $r$ use divisible zero targets on the new good scalar. The tests at $r$ vanish.

For each $\mu_i$ impose
$$
                 \sum_{\rm old}\operatorname{inv}_v
                  \bigl(\mu_i\cup(m_v-\kappa-\Delta_v)\bigr)=0 .     \tag{8}
$$
The term in parentheses is closed. A common change of frame adds the same $c_v\beta$ to $m_v$ and $\Delta_v$. At the private place of $\mu_i$ the local targets over $\alpha,y$ remain zero. Vary only the choice of ordered division above $\beta=0$, which changes $\Delta_v$ by a multiple of $\tau_v$ as in §3. The coefficient of that multiple in (8) is, up to a unit, $\operatorname{inv}_v(\rho_v\cup\tau_v)\ne0$. The other private tests are unchanged. This chooses all the local targets before applying §4. The term (7) has no dependence on these choices.

Apply §4 once. Use the actual global additive points on its final scalar $t'$, with letters $\alpha+\lambda Y+\lambda^2 W$ and $\beta+\lambda\Delta$. The latter gives the global middle trial
$$
                       m^0=\kappa+\Delta,\qquad dm^0=C_0-\tau'\cup\beta.       \tag{9}
$$
All first groups and tests have transferred. We now justify using an actual odd lift of $y$ on this same scalar.

For either pair of signed factors let $D_A',D_B'$ denote the two three-primary Tate–Shafarevich groups, and $K_A',K_B'$ their respective $\lambda$-kernels. Assume the usual first Selmer exact sequences, $\lambda^2=[-3]$, and finiteness with perfect alternating pairings on the actual terminal obstruction groups. Both additive scalar generators in (5) are genuine, giving $K_A'=0$. The odd scalar group has the genuine torsion class $\tau'$, so $\dim K_B'\le1$. Since $\lambda$ maps $D_B'[3]$ to $K_A'$, we have $D_B'[3]=K_B'$. The three-torsion of a finite group with perfect alternating pairing has even dimension, by splitting maximal-order pairs of cyclic factors. Hence $K_B'=0$. The literal odd class $y$ is genuine. In particular we may take a global $y+\lambda Z$ arising from a point, without prescribing its second letter. This argument never infers vanishing from a two-dimensional upper bound.

At each old place identify frames as in §3. The ordered $\alpha$ gives the specified $Y_v$ in this frame. Thus $W-W_v\in D_v$ in cohomology by dividing the difference of the matching scalar points by $\lambda^2$. The actual odd point likewise gives $Z-Z_v\in D_v$ by one division. The whole extra plane at the last step is
$$
                         f(Z-Z_v)-g(W-W_v)\in F_2D_v .             \tag{10}
$$
It admits a local middle correction with cost in $G_v/E_{0,v}$ by §5. The corrections are killed by $\alpha,\beta,\mu_i$. There is no unknown second-letter error on the $g$ axis. At $r$ ordinary unramified local conditions apply. At $q$ all additive tests and line characters vanish. The unramified odd rows vanish there since the sign is negative. The ordered $Y$ over zero is on the odd torsion line, the additive letter over zero has zero ramified-twist first space, and the scalar and normalized plane digits agree through order two. Use the corresponding divided kernel for the plane through the third letter. This last direct local comparison is the one of C18/one-prime.md §3, assumed here. At outside good sites use unramified comparisons throughout.

The discrepancy against $\mu_i$ of the trial (9) is now exactly (8) since (10) costs zero against $\mu_i$. The $\beta$ discrepancy is (7), equivalently by subtracting the globally closed expression for $m^0$ and applying reciprocity. At $r$ the fixed primitive term is unchanged, and at $q$ it is unramified. Both $z_\beta$ and $\beta$ vanish at these sites. The $\alpha$ discrepancy is automatic by the torsion test in (6). Finally add
$$
                       \lambda^2(c_f f+c_g g)\beta
$$
to both planes. This is a genuine scalar adjustment since $\beta$ has an actual point. It affects no lower letter and leaves (9) unchanged. Its costs are killed by all prior tests and form an invertible two-by-two matrix against $\theta_f,\theta_g$. Choose the two coefficients to settle the remaining discrepancies. The pure-middle Poitou–Tate condition supplies the final $m$.

On the threefold the two opposite torsion generators give $K_A'=0$ and the genuine torsion $t_e$ gives $\dim K_B'\le1$. The same parity argument gives $K_B'=0$, so both three-primary groups vanish by $\lambda^2=[-3]$. The matched Selmer lift is therefore genuine. Under the original signed graph, integral recombination, Fano-to-surface and prime-to-three descent inputs this gives a point on the original surface when $[k:\mathbf Q]$ is prime to three.

## 7. Scope and checks

* The explicit identity and local parametrization require the independent additive characters and the base pair of §1. The evaluation of (1) also passed a finite consistency check on 95,472 quadruples over $\mathbf F_p$ for $p=13,19,31,37,43$ with $A,B,C,D$ nonzero, $A^3+B^3=C^3+D^3\ne0$, $AB\ne CD$ and $C^3\ne B^3$. The algebraic proof is in §2.
* The first graph, local comparisons, gauge (7), threefold digit and duality rules, and arithmetic stopping and descent steps are hypotheses here. In particular the availability of the split exceptional copies or equivalent rank conditions and the signed geometric realization are not proved by the parametrization.
* This directly addresses the two-row graph (5), including arbitrary numbers of private middle tests. It does not supply a proof of paper/aone.tex's mixed threefold statement with an extra nontorsion $B_P$ row. The parity bound on that larger group would need a separate argument.
* The single-prime assertion remains conjectural. Replacing it by the existence of an almost-prime alone would leave two independent issues. Every unramified odd character vanishes at a negative prime but can survive at a positive prime, which prevents retaining $y$ on a new ramified line. Also multiple new negative primes would supply several additive tests, whereas reciprocity with one switch controls only their weighted sum. The two additive line characters are forced to split by (3), but the other additive tests in (5) are not. The linear-form sieve estimates for the different C18 paired norm do not transfer directly to (2), which has irreducible quadratic factors.

The proposed gain in the active exceptional branch is the use of a single polynomial of degree $18[k:\mathbf Q]$ over the field of the initial graph. This is conditional on the base pair and the other inputs stated here. No additional field carrying the branch of a second additive character is required.
