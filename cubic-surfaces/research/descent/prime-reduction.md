> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# A nonic tangent family, a five-factor bound and a transfer with extra positive primes

Research draft, 26 December 2026. Companion to **twist-sieve.md**. Paper and C-number references refer to the local cubic-project snapshot. This draft addresses the paired additive construction with independent $\alpha,\beta$. General solubility remains open.

## Results and limitations

* The old local additive Kummer conditions already supply the base pair used in **twist-sieve.md**. The C29 rational-label identity is an alternative starting point.
* Passing to a suitable tangent section gives an explicit binary form of degree **nine** over the original field. Both local ordered second letters are preserved. The single polynomial prime-value hypothesis in that draft can therefore be reduced from degree $18[k:\mathbf Q]$ to **$9[k:\mathbf Q]$**, without extending the working field.
* Every geometric branch of a fixed pair of independent additive characters has residue field containing their degree-nine compositum. Consequently a binary cubic over the working field cannot carry the generic pair. A rank-three linear parametrization of the nine branches over that field is impossible as well. The binary nonic is sharp for rational one-parameter families with a moving cube class.
* An unconditional weighted sieve leaves at most **five** rational prime factors, counted with multiplicity, outside the prescribed finite conditions. The bound also works after extracting a fixed number of small variable primes with prescribed compatible Frobenius. The remaining factors have no individual Frobenius guarantee.
* With the additional hypothesis in §6, a first-group and middle-equation transfer permits one fresh negative place and any prescribed number of additional positive places. Only two rank conditions are imposed on the latter. The five-factor bound alone does not imply this pattern. The final prime step remains conditional.

## 1. Obtaining a base pair from local classes

Write $k$ for the working field, $n=[k:\mathbf Q]$, $K=k(\zeta)$ quadratic with $\zeta=\zeta_3$, $\lambda=\zeta-\zeta^2$, and $M=J_\alpha J_\beta$ for the compositum of the cyclic cubics of two independent additive characters. Use the scalar $E_t:y_0^2=x_0^3+t^2$ and $T_t=(0,t)$. An ordered additive division for $a$ satisfies $hR=R+a(h)T_t$ and gives the point $\lambda R$ on the sign twist. Its trace-zero triple $q_i=2t/x_0(R+iT_t)$ has product $-2t$.

Assume that at every place the two characters are in the additive first condition on the same old scalar. After restriction to $K$ the two local scalar conditions coincide and are isotropic. Put $s=\alpha+\beta$ and $d_*=\alpha-\beta$. Then $s\cup d_*=0$ over $K$ by local isotropy and Brauer injection, identifying coefficients by $\zeta$. Choose $a\in KM$ with $g(a)=\zeta^{d_*(g)}a$ on $G_K$. Thus $a^{-3}$ is a norm from $KJ_s/K$ by the cyclic-algebra norm criterion. Write $u_i$ for the conjugates of a preimage, numbered so $g(u_i)=u_{i-s(g)}$. With the bar denoting the involution fixing $M$, set
$$
         Z_i^*=a u_i,\qquad Z_i^0=(Z_i^*/\overline{Z_i^*})^2 .
$$
Their respective products are one. On $G_K$ the multiplier for $Z_i^0$ is $\zeta^{4d_*}=\zeta^{d_*}$, with subscript shifted by $-s$. The bar sends $Z_i^0$ to its inverse.

These are exactly the descent rules for $(A-\zeta^iD)/(C-\zeta^i B)$ on $A^3+B^3=C^3+D^3$ in the two Fourier triples of **twist-sieve.md** §2. Multiply $Z_i^0$ by $U_{i+1}/U_{i+2}$ with $U_i=(x_i+\lambda)/(x_i-\lambda)$ and $x\in J_s$. Over geometric constants, the three $x_i$ are independent and the ratios dominate the product-one torus. One therefore obtains a point in the birational open. Locally the cubic Hilbert 90 argument of that draft supplies every ratio of product one and quadratic norm one. In detail, solve for $U_i$ first over the quadratic algebra. Then $U_i\bar U_i$ is the same base unit $c$ for each $i$, and $c^3$ is a quadratic norm by multiplying the three $U_i$. Dividing a preimage of $c^3$ by $c$ gives a preimage of $c$, so a common scaling of the $U_i$ makes them norm one. A further common norm-one scaling avoids entries equal to one, giving the local $x_i$ by the inverse fractional transformation. Approximation in $J_s$ now gives a global center pair arbitrarily close to any finite list of allowed local pairs, up to common scalar transport. All opens can be reached by small divisible translations locally.

This eliminates the separate global base-point hypothesis for the scalar parametrization. The input is the old local scalar membership of both independent characters. The conclusion does not assert global points on the **old** scalar.

## 2. The tangent on both elliptic curves at once

Let $q_i,r_j$ be the two ordered triples of a chosen global center, with common product $F=-2t_c$. Assume the entries of each triple are distinct and nonzero. Set
$$
 \begin{split}
 d_i&=q_{i+1}-q_{i+2},& e_j&=r_{j+1}-r_{j+2},\\
 \prod_i(L+d_i X)&=L^3+aLX^2+dX^3,&
 \prod_j(L+e_jY)&=L^3+bLY^2+eY^3 .
 \end{split}
$$
Both difference triples are trace zero and have pairwise distinct nonzero entries. For example $d_0=d_1$ implies $3q_2=0$. Neither $a$ nor $b$ vanishes, since otherwise three distinct elements of an odd-degree extension of $k$ would be cube roots of the same nonzero number. Write
$$
 \begin{split}
 H&=a u^2-b v^2,\qquad L=e v^3-d u^3,\\
 Q_i&=q_i(L+d_i uH)=q_i\prod_j(e_j v-d_i u),\\
 R_j&=r_j(L+e_j vH)=r_j\prod_i(e_j v-d_i u),\\
 P(u,v)&=\prod_{i,j}(e_jv-d_i u)
       = N_{M/k}(e_0v-d_0u).                                      \tag{1}
 \end{split}
$$
Both factorizations follow by inserting $d_i^3+a d_i=d$ and $e_j^3+b e_j=e$. The trace identities use $\sum_i q_i d_i=\sum_j r_j e_j=0$. Their products are $F P(u,v)$, so the new scalar is exactly $t_c P(u,v)$.

The nine roots are distinct. An equality of ratios would force $d_i/d_{i'}=e_j/e_{j'}\in J_\alpha\cap J_\beta=k$. If $i\ne i'$ this ratio is carried to the ratios of the next conjugates and has cube one. There is no nontrivial cube root of unity in $k$, and the $d_i$ are distinct. The other index is then also unchanged. The nine roots form a regular orbit under $\operatorname{Gal}(M/k)$, so (1) is a binary irreducible nonic. In particular $a^3/d^2\ne b^3/e^2$. Equality would make the two difference triples proportional as unordered triples over the geometric field, by matching the quadratic and cubic coefficients with one scaling, giving repeated ratios.

**Why local matching survives the tangent restriction.** On each single trace-zero plane the affine cubic $\prod_i w_i=F$ is the ordered-division model of $E_{t_c}$ with coordinates $w_i=2t_c/x_0(R+iT_{t_c})$. Its smooth projective completion has equation $\prod_i w_i=Fz^3$ with $\sum_iw_i=0$. The point $R=O$ maps to the point at infinity with $w_0=0$, a flex since the line $w_0=0$ cuts out three times this point. The ordered inverse from **twist-sieve.md** §2 is birational and hence gives the isomorphism of the smooth curves. The tangent at $q$ is $w_i=q_i(1+Xd_i)$. Its intersection equation is $1+aX^2+dX^3=1$, so the residual point at $X=-a/d$ represents $-2R$. Use the same argument for the second triple. For
$$
                    (u,v)=(-a/d,-b/e)
$$
one has $H=L=a^3/d^2-b^3/e^2\ne0$. After dividing the triples by this common scalar, (1) therefore supplies **both** residual points simultaneously.

Multiplication by $-2$ on a division preserves its translation character because $-2\equiv1\bmod3$. It preserves the two-letter class because $-2-1=-3=\lambda^2$. More concretely, apply $-2$ to the division and one further division. The first two Kummer digits stay fixed. The third digit may change by a first-class term, which lies in $D_v$ as required in **twist-sieve.md** (10). Translation of the original division by $T_t$ is retained since $-2T_t=T_t$. Thus all independent choices of the second letter over $\beta$ at the private pairs survive. The argument first chooses the global center close to the local ordered targets, then the local directions close to its displayed residual direction. This gives the required scalar class and both second letters in a common frame. It does not claim full weak approximation of the **points themselves** on a fixed tangent curve.

A finite check independently tested the residual point formula on 7,980 ordered triples over $\mathbf F_p$ for $p=5,7,13,19,31,37,43,67$. For each $i$ it compared $q_i(1-a d_i/d)$ with $2t_c/x_0(2(R+iT_{t_c}))$ using Weierstrass duplication. The two product identities passed on 252,720 pairs of equal product with $H(-a/d,-b/e)\ne0$, at five directions per pair. The algebraic proof above is independent of these checks.

## 3. Coefficients, additional places and the prime assumption

Initially impose the finite scalar and ordered local conditions, including the removable negative place $r$ on its new good scalar. Negative means residue cardinality $-1\bmod3$. Enlarge the initial set to contain all places over three, the old supports of the graph and cochains, and small primes. At the other places the old scalar and underlying data are good. Choose the center as in §2. The coefficients of (1) and the center scalar can introduce additional bad primes of the parametrization away from the old set. They need attention **after** this choice.

* At an extra prime splitting $M$, each factor of (1) has a simple root over the local field. Arbitrarily near one such root the other factors have constant nonzero cube classes, even if their reductions collide. Adjusting the vanishing factor through a sufficiently small open ball of any prescribed nonzero cube class realizes the old good scalar class exactly.
* At an extra prime not splitting $M$, the extension is unramified of residue degree three on every component, so $v(P(u,v))$ is a multiple of three. Also $v(t_c)$ is a multiple of three. To see the latter directly, at least one of $J_\alpha,J_\beta$ is an unramified field of local degree three, and the corresponding trace-zero center triple has norm $-2t_c$. Include places over two in the initial set. Thus the new scalar is unramified for every nonexceptional direction. The unramified local conditions are unchanged. We do not need the new scalar unit to equal the old unit modulo cubes at these extra places.

Choose scalings and an integral lattice in $k^2$ so that $G=N_{k/\mathbf Q}P$ in lattice coordinates is integral up to a fixed positive clearing factor. Include all support of the scaling and clearing factors in the controlled set. The construction above applies to full fibres over the finitely many controlled rational primes. Take a congruence coset of the lattice realizing these open requirements, so every controlled order is fixed. The homogeneous degree of $G$ is $9n$ in $2n$ variables. Its geometric factors are pairwise distinct linear forms in one orbit, since at distinct embeddings of $k$ the coordinate summands are disjoint. It has no nonzero rational zero since $d_0/e_0\notin k$.

For the single-prime conclusion, restrict $G$ to an affine integer line $x_0+jx_1$ in the coset. Write $C$ for the product of the attained prime powers at the controlled primes. Require $x_1$ so divisible there that each nonconstant coefficient has valuation strictly above the corresponding order of $C$. At any uncontrolled prime dividing $G(x_0)$ require $G(x_0+x_1)$ a unit, possible by an integral vector fixed beforehand whose nonzero value has its divisors included in the controlled set. Such a vector can be fixed after choosing the center and before assigning the extra good targets. Avoid the finitely many proper linear conditions giving coincident roots or zero leading coefficient. This is possible in the lattice coset of directions with a fixed archimedean leading sign. Then $\pm G(x_0+jx_1)/C$, with positive leading coefficient, is integral, irreducible of degree $9n$ and has no fixed prime divisor.

As in C18/one-prime.md, multiply the local direction at $r$ by a uniformizer if necessary, increasing the controlled absolute norm order by $9f_r$, where $f_r$ is its absolute residue degree. This changes only the sign modulo three after removing $C$, since the residue cardinality is $-1\bmod3$. It scales the pair of triples by a common cube of the uniformizer and preserves all target classes under transport. Hold fixed the leading sign and the unit after removing the three-part at the places above three. Use the alternative that gives residue $-1\bmod3$.

Ordinary prime values for this one polynomial give one new negative prime $q$ with residue degree one and order one, and no other new ramification. The proof of **twist-sieve.md** §§4–6 now applies verbatim to its exact two-row graph, with the old scalar-gauge and finiteness inputs. The arithmetic prime hypothesis has been halved in degree. More weakly, the transfer only needs one new negative ramified place and no new positive ramification. Any additional prime ideals of valuation divisible by three are harmless for this statement. Their contributions to the sign of an absolute norm must still be counted if using that sign to infer the negative place.

## 4. A branch obstruction to a cubic norm reduction

Here is an intrinsic restriction, independent of the tangent formula. Suppose a rational parameter space over $k$ carries a moving scalar $t$ and both ordered divisions with the **fixed** additive characters. On the geometric parameter space, let $D$ be a prime divisor at which the order of $t$ is nonzero modulo three. Work on the cover $s_0^3=t$ and carry the two divisions to the constant curve $E_1$ by
$$
                (x_0,y_0)\longmapsto(x_0/s_0^2,y_0/t).
$$
The divisions are defined over constant extensions before this transport. Over a geometric divisorial valuation the cover is totally ramified. Specializations exist by properness and are fixed by the cubic automorphism of $E_1$ by inertia. Each thus specializes to one of $O,\pm T_1$. Give $D$ the pair of labels in $\mathbf F_3^2$ specified by these specializations. Changing the chosen cube root has no effect on the labels.

The label on $gD$ is obtained by a translation by $(\alpha(g),\beta(g))$ up to the common sign from the convention for the group action on places. Indeed the translated ordered points differ by these multiples of $T_t$, and after transport the fixed points $O,\pm T_1$ are rational even under the quadratic involution. In particular the stabilizer of $D$ is contained in $G_M$. Every orbit has size divisible by nine. This applies after any rational change or restriction of parameters that still gives the two generic divisions.

For $k(\mathbf P^1)$ a nonconstant class modulo constants and cubes has such a divisor, by factorization. A product of cubics over $k$ in one parameter cannot give the pair in this manner. Formula (1) attains the lower bound with one orbit. Its formal factorization
$$
            N_{J_\alpha/k}\bigl(N_{M/J_\alpha}(e_0v-d_0u)\bigr)
$$
does not alone put it under the cubic norm-plane theorem used in paper/normprimes.tex. The inner theorem over $J_\alpha$ would allow coefficients $u,v$ in $J_\alpha$. Here the projective ratio must descend to $k$. The obstruction concerns the generic fixed pair. It leaves open other approaches permitting a varying character, exceptional specializations or a prime theorem directly for the restricted norm.

### Why nine linear factors do not give a higher rank of parameters

Suppose exactly nine geometric branching hyperplanes occur, with distinct normal points in dual projective space. They have distinct labels and are defined over $M$ by the orbit calculation. Suppose the normals have rank at least three. If two normals span a line containing no third, at a generic point of the corresponding codimension-two intersection only those two branches meet. In local coordinates $u_0,v_0$ the scalar is a unit times $u_0^i v_0^j$ modulo cubes. Pass to a smooth geometric transverse surface, extract the cube root of the unit étale locally and substitute $u_0=x^3$, $v_0=y^3$. Both transported points are rational maps to $E_1$ on a smooth surface. Such a map extends through the origin. For example resolve its indeterminacy by point blowups. The exceptional fibre is connected and covered by rational curves, which map constantly to $E_1$ in characteristic zero. The proper graph over the original normal surface then has single-point fibres, hence is an isomorphism by finiteness and birationality. The two branch labels on the axes must agree at the origin. This contradicts their distinctness.

It remains to see there is such a two-point line. Project the nine normal points generally over $M$ to the plane, preserving every dependence and independence of triples. If every secant has at least three points, a maximal collinear subset of size $m_0$ requires $8-m_0\ge m_0$, by joining one exterior point to each point on the line and finding another exterior point each time. For $m_0=4$ equality holds, so for any fixed point of the four these joins pair off all **five** exterior points, impossible. Thus all secants contain exactly three points. Through each point pass four triples. Fix a triple on a line $L_0$. Each of the six exterior points has three triples meeting $L_0$ and one disjoint, so two more lines partition the exterior points into triples. Every join between two different triples of this partition into three triples meets the third in a listed point.

If the three lines are concurrent, send their common point to infinity. Write the lines $x=c_i$. The three-element sets of $y$ coordinates on the first two lines give on the third all sums $a_*y_1+b_*y_2$ with fixed nonzero $a_*,b_*$. Two different choices of $y_1$ would make the third set invariant under a nonzero translation. In the triangle case write the points
$$
              (1:a_i:0),\qquad (0:1:b_j),\qquad (c_l:0:1).
$$
All entries shown as variables are nonzero. The relation $1+a_i b_j c_l=0$ for some $l$ for every $i,j$ makes the set of $b_j$ invariant under multiplication by a nontrivial ratio $a_i/a_{i'}$. This ratio then has order three in $M$. Both cases are impossible since the characteristic is zero and $[M:k]=9$ with $\zeta\notin k$. The rank is therefore at most two. The assertion uses exactly nine hyperplanes and no other branch divisors. It makes no claim for larger arrangements.

## 5. Five prime factors with optional Frobenius conditions on extracted primes

Fix the integral form $G$, a coset of integral lattice coordinates imposing the finite conditions, and a real box of positive volume on which $G$ has constant nonzero sign, bounded away from zero. Write $m=2n$, take a dilate by $T\to\infty$, and put
$$
         N=|G|/C,\qquad X=C_*T^{9n},\qquad V\asymp T^m,
$$
where $N\le X$ on the box and $V$ denotes its dilated volume divided by the index of the fixed lattice. Enlarge the controlled set as needed for all the linear factors to be integral, nonzero and pairwise nonproportional at every other prime of a splitting field. Exclude the ramified primes of that field and all remaining small primes. In particular $G$ is not identically zero on residue vectors at any uncontrolled prime.

**Claim.** For all sufficiently large $T$ there are $\gg V/\log X$ vectors with $\Omega(N)\le5$. More generally choose finitely many disjoint intervals $(l_i,r_i)$ of positive exponents with $\sum_i r_i<0.001$. At each index prescribe a nonempty conjugacy class in a fixed finite Galois extension of $M$. One can require primes $\mathfrak P_i$ of $M$ of absolute degree one with the prescribed Frobenius, over rational primes
$$
                X^{l_i}<p_i<X^{r_i},
$$
such that the factor of $G$ corresponding to $\mathfrak P_i$ vanishes modulo $p_i$, $v_{p_i}(N)=1$, and
$$
         H_*=\prod_i p_i,\qquad
         \Omega(N/H_*)\le5,\qquad p\mid (N/H_*)\ \Longrightarrow\ p\ge X^{0.055}.
                                                                  \tag{2}
$$
Here the number of indices and their intervals are fixed independently of $T$. The same lower bound for the number of vectors holds with constants depending on these choices.

### Distribution estimate

For an uncontrolled $p$ let $\delta(p)$ be the proportion of zeros of $G$ on $\mathbf F_p^m$. Put $\delta(p)=0$ at controlled primes and extend multiplicatively to squarefree integers. A rational residue vector on a geometric hyperplane also lies on all its Frobenius conjugates. The zero locus is a union of boundedly many linear subspaces over $\mathbf F_p$, and
$$
             \delta(p)=a_p/p+O(p^{-2}),
$$
where $a_p$ counts Frobenius-fixed hyperplanes. Equivalently $a_p$ counts degree-one prime ideals of $M$ above $p$. All other orbits impose at least two independent equations. The prime ideal theorem for the fixed field and partial summation give dimension one, including
$$
 \prod_{w\le p<z}(1-\delta(p))^{-1}
       \le (1+O(1/\log w))\frac{\log z}{\log w},\qquad
 V(z)=\prod_{p<z}(1-\delta(p))\asymp 1/\log z .
$$
These formulas use the usual quantitative prime ideal theorem for a fixed field. For the lower bound on sums of $1/p_i$ below, the Chebotarev asymptotic suffices.

For squarefree $d$ on uncontrolled primes, inclusion-exclusion and the Chinese remainder theorem express the divisibility count by at most $B^{\omega(d)}$ signed lattice terms, for a fixed $B$. Each underlying lattice lies in the set $G\equiv0\bmod d$. Intersect with the fixed parameter coset. The main term is $V\delta(d)$, and for a single lattice term of shortest nonzero length $\ell$ the error is
$$
                 \ll 1+(T/\ell)^{m-1}.
$$
This follows by translating the box and applying [Widmer, *Counting primitive points of bounded height*, Theorem 5.4](https://arxiv.org/pdf/1204.0927#page=17). Passing to the fixed sublattice can only increase the minimum.

For $d\le D_0$ the number of terms of minimum $\le L\le T$ is
$$
                 \ll_\varepsilon T^\varepsilon\min(D_0,L^m)
$$
for $D_0$ bounded by a fixed power of $T$, even with a fixed divisor-function weight. In addition to counting all terms there is the bound obtained by charging each to a nonzero vector $v_0$ of length at most $L$. It has $d\mid G(v_0)\ne0$, hence admits $O_\varepsilon(T^\varepsilon)$ weighted divisors. Summation on dyadic ranges, breaking at $D_0^{1/m}$, now bounds the total absolute remainders by
$$
           \ll_\varepsilon T^\varepsilon(D_0+T^{m-1}D_0^{1/m}).
                                                                  \tag{3}
$$
This saves a power of $T$ up to $D_0=X^{0.221}$ since $0.221<2/9$.

The same estimate counts families indexed by squarefree radicals $d$ with boundedly many additional linear congruences mod $p^2$ for $p\mid d$, provided each underlying lattice still forces $d\mid G$. In particular $p^2\mid G$ is a union of boundedly many such conditions of index at least $p^2$. In an unramified splitting field, two distinct linear factors can vanish modulo $p$, or one factor must vanish modulo $p^2$. In the second case some coefficient is a unit, giving index at least $p^2$ on integer vectors. Every intersection used in inclusion-exclusion satisfies the same bound.

### Extraction with Frobenius data

Count vectors with multiplicity over tuples of prime ideals as in the claim, first imposing just the selected hyperplane at each $p_i$. Its index is $p_i$. The expected mass is
$$
                  V_* = V\sum_{\rm tuples} 1/H_* \asymp V .
$$
Indeed the harmonic prime-ideal mass in each exponent interval tends to a positive constant by Chebotarev and partial summation. Prime ideals of higher absolute degree contribute $o(1)$. The intervals are disjoint. In the case of no extractions take $H_*=1$ and $V_*=V$.

Sieve the aggregate sequence of integers $N_*=N/H_*$. For $d\le X^{0.22}$ squarefree, the expected term for $d\mid N_*$ is $V_*\delta(d)$, with the following correction estimate. When $(d,H_*)=1$ it is exact at the level of local densities. For $p_i\mid d$ the actual local condition includes $p_i^2\mid G$ as well as the selected hyperplane, with density $O(p_i^{-2})$, the same upper bound as the formal product $p_i^{-1}\delta(p_i)$. Summing the resulting main-term differences over $d$ costs at most
$$
         \ll V(\log X)^{O(1)}\sum_{\rm tuples}H_*^{-1}\sum_{p\mid H_*}1/p,
$$
which saves a power since every $l_i>0$. Formula (3) applies with radical $\operatorname{rad}(dH_*)\le X^{0.221}$. The number of ways to recover the distinguished primes, hyperplanes and divisor from the radical is at most a fixed power of the divisor function. This proves the required level with a power saving for the aggregate sequence. Likewise the number of terms with $p^2\mid N_*$ for some $X^{0.055}\le p<X^{0.219}$ is $o(V/\log X)$, by summing the index-$p^2$ bound and (3) with radicals $pH_*$. The selected primes are all smaller than this range.

### Weight and constants

Use the dimension-one linear sieve as stated in [Matomäki and Zuniga Alterman, *Weighted sieves with switching*, Definition 2.4 and Lemma 2.5](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/weighted-sieves-with-switching/986429394BA969687D48224E177E2F1C), with their $g(p)=p\delta(p)$. Their §6.1 discusses the corresponding linear weights. Set
$$
       D_*=X^{0.22},\qquad z=X^{0.055},\qquad y_*=X^{0.219}.
$$
On the sequence free of primes below $z$ use
$$
       1-0.74\sum_{\substack{z\le p<y_*\\p\mid N_*}}
                       (1-\log p/\log y_*).
$$
In units of $V_* V(z)$, the lower bound for the initial sift is $f(4)+o(1)=2e^\gamma\log 3/4+o(1)$. For the subtracted terms split the exponent interval into a fixed fine partition. For each part with upper exponent $b_*$ apply the upper sieve to the aggregate of terms divisible by one prime of the part, counting once per such prime. Use level $X^{0.22-b_*}$ and size $V_*\sum_{p\ {\rm in\ part}}\delta(p)$. The remainder estimate follows as above with modulus $\operatorname{lcm}(p,d)$ and bounded divisor weights. For the terms $p\mid d$ the extra density error is bounded by $O(V_*(\log X)^{O(1)}\sum_{p\ge z}p^{-2})$, since such $d$ have already supplied a factor $\delta(p)$. One can thus take the limit for a fixed partition and then refine. The smallest sieve argument is bounded away from zero by the gap $0.22-0.219$.

Writing $t=\log p/\log D_*$, the arguments $4(1-t)$ are at most three. The formula $F(s)=2e^\gamma/s$ and partial summation bound the limsup of the subtracted contribution by
$$
  \frac{2e^\gamma}{4}\,0.74
    \int_{1/4}^{0.219/0.22}\frac{1-(0.22/0.219)t}{t(1-t)}\,dt
  \le \frac{2e^\gamma}{4}\,0.74\log 4 .
$$
Since $\log 3>0.74\log4$, the lower bound is positive. Discard the negligible medium squares. If $\Omega(N_*)\ge6$, the sum in the weight is at least $6-1/0.219$ by including nonpositive terms at large primes with multiplicity and using $N_*\le X$. The weight is negative since $0.74(6-1/0.219)>1$. Every weight is at most one. This proves (2), including valuation one at each extracted prime since $p_i<z$. Each vector is counted only boundedly often by the lower bounds on the exponents $l_i$ and the bound on the number of ideals over each prime. This proves the claim.

For the sign $N\equiv-1\bmod3$ with no extraction, the number of negative factors counted with multiplicity is odd. This allows three and five. Even an absolute prime contributing exponent three can have trivial scalar ramification. The norm argument forces every uncontrolled ramified prime of $k$ to split in $M$. It supplies no analogous splitting in the fields for the remaining graph tests. Compatible auxiliary labels can be imposed on the **extracted** primes, for example one definitely negative prime. The same argument gives no individual sign or rank guarantees on the other five factors.

## 6. A conditional transfer allowing extra positive primes

This is a separate algebraic relaxation of the prime requirement. It specifies precisely the additional Frobenius conditions one would have to obtain. It does not follow from (2).

### Inputs

Use the initial scalar $t$, removable negative place $r$, direct local rules and two-row graph of **twist-sieve.md** (5)–(10). In particular the scalar additive and odd groups are $\langle\alpha,\beta\rangle$ and $\langle\tau,y\rangle$, the corresponding threefold groups have the two torsion rows and the torsion-plus-marked rows of (5), and the additive pure-middle tests have basis
$$
               \alpha,\beta,\mu_1,\ldots,\mu_s,\theta_f,\theta_g .
$$
At a new direct positive place write $\tau_i=\tau+\rho_i$ for the relevant old odd line generators, with $\rho_i=0$ allowed. The new lines after the scalar change $\xi=\tau'-\tau$ are $\langle\tau_i+\xi\rangle$, with the same line under the chosen identification for the opposite additive condition. At a new ramified negative place the additive condition is zero and the odd condition full. All old entries except $\tau_i$ required to vanish at $r$ do so, including $y,\alpha,\beta$ and the oppositions. Write $S$ for a finite set containing all old supports and $r$. Away from $S$ all original classes are unramified.

Use the initial comparison data $m_v,\Delta_v$ and primitive $\kappa$ from the companion, so
$$
       d\kappa=C_0=-\rho\cup\beta+b\cup\alpha+\alpha\cup y,\qquad
       d\Delta_v=-\tau\cup\beta,\qquad dm_v=C_0-\tau\cup\beta .
$$
Assume that for each $x=\mu_i$ one has
$$
       \sum_v\operatorname{inv}_v(x\cup(m_v-\kappa-\Delta_v))=0.                \tag{4}
$$
These are the old private payments. For $\beta$ assume the initial gauge in **twist-sieve.md** (7). Apply the $\beta$ comparison after the new $\Delta$ is global. In general a sum with arbitrary local $\Delta_v$ need not equal the old gauge.

As an additional hypothesis take $x\cup\alpha=0$ in $H^2(k,\mathbf F_3)$ for $x=\mu_i,\beta$. For example, at split places it suffices that the local $\alpha$ after coefficient identification lies in the space annihilated by each $x$. At nonsplit places local $H^2(k_v,\mathbf F_3)=0$, and restriction to $K$ and Brauer injection give the global conclusion. Choose cochains
$$
                         d\eta_x=x\cup\alpha .
$$
Include all initial cochain supports in $S$. All cochain computations can first be made on $K$, projecting to the indicated signs. For an odd cohomology class zero locally, its Kummer cocycle on $K$ is literally zero locally. This convention avoids using a nonzero coboundary in a cup product of cochains.

Fix an integer $h\ge0$ **before** the scalar specialization. The intended new uncontrolled ramification consists of one negative prime $q$ and $h$ positive primes $p_1,\dots,p_h$. In addition there will be $3h$ deliberately ramified positive primes, all prescribed by local conditions.

### Preparing the auxiliary places

Choose two sets of $h$ positive primes $A_i,B_i$ and let $O$ denote their union. At each $o\in O$ make all initial data split, including the cochains by splitting a finite extension through which they factor. Take classes $X_o$ additive and $Y_o$ odd with the following properties.

* Both are unramified outside $S\cup\{o\}$, zero at $S$ and all other places of $O$, with normalized nonzero residue at $o$.
* After identifying coefficients at $o$ they span the same ramified line. Indeed their cup product has zero local invariant there by global reciprocity, and the local space is a symplectic plane.

For the construction choose the $A_i$ first and then the $B_i$, one at a time. At each step split also the finite extensions of all classes unramified outside $S$ and the earlier sites in each of the two modules. Poitou–Tate for the relaxed conditions gives the desired new classes. Explicitly, take the old local condition zero on $S$ and the earlier sites, unramified elsewhere, and relax the new site from unramified to full. The old dual group is unramified outside $S$ and earlier sites, hence has zero evaluation at the new prime. The quotient map to the new ramification coordinate is onto. Earlier chosen classes vanish at subsequent sites by splitting. This uses only finitely many splitting requirements at each step.

For $x=X_{A_i}$ choose $d\eta_x=x\cup\alpha$, possible since at the support of one the other vanishes, and elsewhere both are unramified. Make all $B_j$ split these $\eta_x$ also. In choosing the $B_j$ include the incidental supports of every $\eta_{X_{A_i}}$ in the places where the new auxiliary classes are required to be zero. The relaxed-group argument applies with this enlarged finite set. After choosing the $B_j$ fix
$$
                        d\kappa_j=\alpha\cup Y_{B_j}.                            \tag{5}
$$
The support argument for the last equation is identical. Include incidental support primes of the new cochains in the finite scalar prescriptions, keeping the old good classes there. They need not be required to split the original classes.

Choose $h$ more positive primes $t_1,\dots,t_h$, splitting the initial data, away from all current supports. In compatible split coordinates prescribe the matrices of unramified evaluations, with rows indexed by the new primes and columns by $i$,
$$
       X_A(t)=0,\qquad X_B(t)=I,\qquad Y_A(t)=I,\qquad Y_B(t)=0.                 \tag{6}
$$
Chebotarev gives these choices. Over $K$ the two types of classes have opposite signs under the involution. Within either type their residues at their own sites prove independence modulo every initial extension unramified there. More explicitly, a nonzero combination in either type is ramified at one of its sites, and a relation mixing types splits into relations of each sign over the initial Galois extension by projection. Choose a Frobenius lift and compatible coefficient identifications at each split place. No splitting of the later $\kappa_j$ at the $t_i$ is needed.

Use the scalar family with the initial local choices off $r$, the removable condition $\xi_r=-\tau_r$, the prescriptions $\xi_o=Y_o$ at $o\in O$, and any ramified $\xi$ at the $t_i$. At $A_i$ take zero ordered second letters over both zero first characters. This is supplied by locally sufficiently divisible targets. At every deliberate new site $\tau_i=0$ initially. Use the initial splitting data to include every coordinate of the finitely many original first classes and tests.

### Remaining arithmetic and local assumptions

Assume this specialization has precisely the uncontrolled ramified places $q,p_1,\dots,p_h$ above, all outside the controlled set. By the norm, $\alpha,\beta$ vanish at these places. Require
$$
                    X_A(p)\ \text{and}\ Y_B(p)\ \text{invertible}.                \tag{7}
$$
There are no prescribed values of $y,\mu_i$ at the $p_j$ and no requirements on symbols between two of the $p_j$. The two rank conditions involve extensions fixed before specialization.

Assume the direct first rules above and the local higher comparisons for the marked vector of the companion at all these sites. More explicitly, at newly ramified direct sites with $\alpha=\beta=0$ require the scalar torsion-line choices for the odd entries and the ordered second letter over zero to allow a local threefold last-plane comparison with some middle value. At $A_i$ require the zero comparison with zero middle for zero choices. Elsewhere at the new sites no particular middle value is required because all the eventual tests vanish there, except at $A_i$. This condition at $p_j$ matters if $\rho,b$ are nonzero unramified. It has not been deduced from the norm. As in the companion, changes of the still unknown last scalar letters must have cost in the part annihilated by $\alpha,\beta,\mu_i$.

### Transfer of first groups

Let $P$ be the ordered list $(t_1,\dots,t_h,p_1,\dots,p_h)$. The square evaluation matrices $X_O(P),Y_O(P)$ are invertible by (6) and (7).

For any new admissible additive coordinate $x'$, pair it with each $Y_o$ by reciprocity. The local pairing at $o$ is zero because the two entries are on the same line. At $S$ the auxiliary class vanishes, at $q$ the additive condition is zero and at good places the two are unramified. Thus $Y_O(P)$ kills the vector of residues of $x'$ at $P$, up to the nonzero column or row units coming from local normalizations. Invertibility forces all residues zero. An unramified element in one of the new ramified lines at $P$ is zero, so $x'(P)=0$. Pairing $x'$ with $\xi$ now forces $x'(r)=0$. Here $x'$ was unramified at $r$ and $\tau_r$ is ramified.

Subtract the ramification coefficients of $x'$ at $O$ times the $X_o$. The remainder $x$ is old admissible and has the original localizations on $S$. Conversely every old $x$ has exactly one correction
$$
                    x'=x+\sum a_i X_{A_i}
$$
vanishing on $P$. Indeed the $t$ rows force the $X_B$ coefficients to vanish, since the original classes vanish there, and the $p$ rows solve for the $a_i$. The original classes here include every old admissible coordinate and every old pure-middle test, all included in the initial splitting data. The corrected $x'$ vanishes at $q$ by reciprocity with $\xi$, now using $x'(r)=0$. The literal $\alpha,\beta$ survive. Apply this argument coordinate by coordinate, preserving every joint linear constraint on $S$.

For an odd coordinate $z'$ choose $c$ to match $z'(q)=c\xi(q)$. Pair $z'-c\xi$ with the $X_o$. The same argument using $X_O(P)$ kills all its residues at $P$. Subtract the residues at $O$ by the $Y_o$. One obtains
$$
              z'=z+c\xi+\sum_{o\in O}d_oY_o,\qquad c=z(r)/\tau_r,
$$
with $z$ old admissible. The formula for $c$ uses the final zero odd condition at $r$. The equations on $P$ are
$$
                   \sum_{o\in O}d_oY_o(P)=c\tau_i(P)-z(P),
$$
since membership on the ramified line fixes the scalar coefficient to be $c$. At $t$ the right side vanishes, forcing $d_A=0$, and $Y_B(p)$ determines $d_B$. These operations are inverse to the restriction to the old graph. They take $\tau_i$ to $\tau_i+\xi$ and $y$ to
$$
                        y'=y+\sum_j d_jY_{B_j}.                                 \tag{8}
$$
The localizations on $S\setminus\{r\}$ do not change, and the direct conditions at $r$ are exactly those used in the construction. In particular all first dimensions and the two-row first graph transfer. The corrections to the middle tests are supported in ramification at $A$, and the correction to the retained odd row is supported in ramification at $B$.

### Middle equation and reciprocity

Replace the old primitive by
$$
               \kappa'=\kappa+\sum_j d_j\kappa_j .
$$
Its differential is $C_0'=C_0+\alpha\cup(y'-y)$. The actual ordered division over $\beta$ gives a global $\Delta'$ with $d\Delta'=-\tau'\cup\beta$. The trial is now $\kappa'+\Delta'$. As in the companion, the two actual additive generators, the first groups, terminal finiteness and the alternating pairings supply a genuine odd scalar lift of $y'$. The stated local comparison inputs allow middle values $m'_v$ with $dm'_v=C_0'-\tau'\cup\beta$ after the last-plane adjustments.

For $x'=\mu_i+\sum a_lX_{A_l}$ write $\eta_{x'}=\eta_{\mu_i}+\sum a_l\eta_{X_{A_l}}$. Then
$$
               x'\cup\kappa_j+\eta_{x'}\cup Y_{B_j}
$$
is a global cocycle because its two differentials cancel. Add the corresponding sum with coefficients $d_j$ to the local obstruction against $x'$. Reciprocity leaves its total unchanged and produces the local cocycle
$$
        x'\cup(m'_v-\kappa-\Delta')+\sum_j d_j\eta_{x'}\cup Y_{B_j}.            \tag{9}
$$
This calculation uses the whole closed sum. The separate cup products involving cochains need not be closed.

At $S$ the second term vanishes, $x'$ agrees with $\mu_i$ and (9) has the old invariant by matching ordered letters and the annihilation of the last-plane costs. At $r$ the test vanishes. At $A$ the second term is zero and the old $\kappa$ splits. The two ordered seconds are zero, $y'=0$, and the zero local comparison works up to the allowed last-plane costs. At $B$ the first term is zero by the vanishing of the corrected test and the second by splitting of the $\eta$'s. At $P$ and $q$ the first term again vanishes and the second is unramified. At the remaining good places use unramified comparisons. If there is an incidental ramification of an $\eta_{X_{A_i}}$ there, the $Y_{B_j}$ are zero. The possible ramification of the $\kappa_j$ has disappeared from (9). Thus the total reduces to (4).

For the $\beta$ gauge put $z_\beta=-\beta^2/2$ pointwise and take an old $d\Theta_\beta=\beta\cup C_0$. Use
$$
      \Theta'_\beta=\Theta_\beta+\sum_j d_j\eta_\beta\cup Y_{B_j},
      \qquad d\Theta'_\beta=\beta\cup C_0'.
$$
The gauge cocycle is
$$
      \Theta'_\beta+z_\beta\cup\tau'
                       +\beta\cup(m'_v-(\tau'\beta)).
$$
Its difference from the discrepancy against the trial $\kappa'+\Delta'$ is the restriction of a global cocycle, by substituting the trial for $m'_v$. The total difference is zero. At $S$ the gauge has its old invariant, since the correction to $\Theta_\beta$ vanishes there and at $r$ both $\beta,z_\beta$ are zero. At $A,B,P,q$ the two factors $\beta,z_\beta$ vanish and the primitive is unramified or has zero correction by the same support check. At good places use unramified comparisons. This is precisely the old gauge sum. The $\alpha$ test is the torsion test in the companion. The final $\theta_f,\theta_g$ evaluations on the two costs of $\beta$ are unchanged, since the adjusted tests agree on $S$ and $\beta=0$ at all new ramified sites. The two actual $\beta$ corrections from the companion therefore still settle them.

This proves the transfer subject to the indicated graph, local comparison, cup-product, rank and prime-pattern inputs. The finiteness and geometric stopping implications are exactly those in the companion.

## 7. What remains

The unconditional arithmetic assertion here is (2). For $h=0$ the missing prime assertion can be met by a single ordinary prime value at degree $9n$. For fixed $h>0$ it would suffice to find one negative and exactly $h$ positive uncontrolled ramified places with (7), subject to the local inputs in §6. Arbitrarily many further places of valuation divisible by three are allowed. Both the number $h$ and the fields used in the two rank conditions were fixed before forming the nonic.

Choosing one extracted negative place in (2) ensures its presence. The remaining factors could include other negative places, or have the wrong number or evaluations of positive places. The fact that their number is bounded does not supply an exchange for each of them. A proof requires either a stronger distribution result for this restricted norm, or a transfer robust to the number and evaluations of all remaining factors. The branch calculation in §4 explains one obstruction to using an existing cubic norm-plane theorem. The arguments above leave this final problem open.
