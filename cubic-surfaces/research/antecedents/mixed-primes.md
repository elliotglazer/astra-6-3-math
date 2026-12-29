> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# A prime with prescribed Frobenius up to a cube, simultaneous with linear primes

Research note, 27 December 2026. This analytic ingredient concerns an exchanged pair. The arithmetic still needed is indicated at the end.

Let $K/\mathbb Q$ be imaginary quadratic, $J$ a fixed fractional ideal, and $L_1,\ldots,L_s:K\to\mathbb Q$ nonzero rational homogeneous linear forms, pairwise nonproportional. Compare [Achenjang and Woo, Theorem A](https://arxiv.org/abs/2611.16062). Here a cube factor on the quadratic norm allows us to prescribe Frobenius on the prime in $K$.

Fix a finite Galois extension $M/K$, a conjugacy class $g$, local generators $a_p$ of $J$ and units $b_p$ of $\mathcal O_K$ at a sufficiently large finite set $S$ of rational primes. Require $L_i(a_pb_p^3)$ to be $p$-adic units. Take arbitrarily small fixed residue classes of $a,b$ about these data, and small fixed complex boxes about nonzero $a_\infty,b_\infty$ where $L_i(a_\infty b_\infty^3)>0$. Signs of the forms can be changed.

Include in $S$ the small primes in terms of $s$, the ramification and denominators, so off $S$ the forms are integral, pairwise independent and each nonzero on both axes of $K\otimes\overline{\mathbb F}_p$. The last exception is finite by the trace pairing. Include the conductor of the maximal abelian subextension $M^{\rm ab}/K$ in the local conditions. Require
$$
       [(a_0)J^{-1},M^{\rm ab}/K]=g^{\rm ab}
$$
for $a_0\in J$ in the prescribed classes. For sufficiently large $X$ there are $a\in J,b\in\mathcal O_K$ satisfying these finite conditions and with $a/X,b/B$ in the indicated boxes for $B=(\log X)^L$ with sufficiently large fixed $L$, such that
$$
   (a)=J\mathfrak q,\quad \operatorname{Frob}_{\mathfrak q}=g,\quad
      L_i(ab^3)\text{ prime for every }i,
$$
where $\mathfrak q$ has absolute degree one. All underlying rational primes may be required distinct. Prescribed congruences on the rational linear primes must be encoded in the input conditions. No independent nonabelian Frobenius test on these linear primes is asserted here.

Indeed any set of $\gg X^2/\log X$ possible $a$ in the box and class suffices if they are units locally off $S$ up to rational primes $(\log X)^{12}$. For $\mathfrak q$ use the fixed-modulus prime-element estimate with Frobenius in [the norm-plane note](../reductions/normprimes.tex). If the angular condition on $a$ is omitted, ordinary Chebotarev in the compositum with a ray field suffices. The ray class gives a generator in the prescribed classes and $|a|^2=N(J)N(\mathfrak q)$. Split the annulus into finitely many small boxes and choose the box of $b$ to compensate for the rotation of the populated box.

## 1. Uniform linear estimates

Over a two-dimensional coordinate box of side comparable to $X$, we use the normalized mean of a fixed number of von Mangoldt functions along pairwise independent affine-linear forms with coefficients bounded by $(\log X)^C$ and shifts bounded by $X(\log X)^C$, positive on the box. It equals the singular series up to $O_{A,C,s}((\log X)^{-A})$ for every fixed $A$. The same holds in a fixed or polylogarithmic residue class of the coordinates with local factors computed conditionally.

The printed [Leng Theorem 5](https://arxiv.org/pdf/2312.10772#page=6) permits dependence on the coefficient bound. For uniformity take instead the input to §5.3, namely
$$
       \|\Lambda-\Lambda_Q\|_{U^j[N]} \ll_{j,D}(\log N)^{-D}
$$
for fixed $j\ge2,D>0$. Here $\Lambda_Q$ is the normalized indicator of avoiding the primes below $Q=\exp((\log N)^c)$ with $c=1/10$. Use one common Gowers order $j=\max(3,2s-1)$. This follows from Theorem 7 and removing the Siegel correction as on pp. 37–38 of the same preprint, ineffectively, using [Tao and Teräväinen, Theorem 2.5](https://arxiv.org/pdf/2107.02158#page=9) and Siegel’s bound.

Take $N=X(\log X)^{C'}$ large enough for all values, and embed in a prime cyclic group of size between $10N$ and $20N$. Translate the variables to small coordinates if necessary. Fourier-expand the two interval indicators at cost $O(\log^2 N)$ in absolute coefficient sum. Linear phases can be absorbed into two independent form factors since no nonzero determinant vanishes at this prime. One can add a constant weight one along an independent form if needed. Finite-field generalized von Neumann by differencing along the other kernels uses at most one order per such form, with sup norms $O(\log N)$ on other entries. Zero extension of the functions on $[N]$ has group Gowers norm bounded by a constant times the interval norm because all four-vertex face identities lift. All volume and progression losses are polylogarithmic. Thus we can replace each prime weight by its model.

Truncate inclusion-exclusion on the model's excluded primes at adjacent orders around $(\log\log X)^2$. Product moduli and the number of terms are $X^{o(1)}$, so lattice counting gives the local averages. The excluded mass at $p$ is at most $2s/p$ for at most $2s$ forms unless some form vanishes identically modulo $p$, in which case the model and product both vanish. The factorial bound with total mass $O_s(\log\log X)$ beats every logarithmic power, also after normalization. Beyond $Q$ there are no bad determinants and factors are $1+O_s(p^{-2})$. This proves the estimate.

## 2. The small cubic multiplier

Use normalized lattice averages in the two boxes and residue classes. Set
$$
    F(a,b)=\prod_i\Lambda(L_i(ab^3)),\qquad T(a)=\mathbb E_b F(a,b).
$$
The forms are integral there. Let $C_S=\prod_{p\in S}(1-1/p)^{-s}$. At $p\notin S$ use independent uniform local lattices modulo $p$ and put
$$
 f_p(x,y)=(1-1/p)^{-s}\prod_i1_{L_i(xy^3)\ne0\bmod p},\quad
 g_p(x)=\mathbb E_y f_p(x,y),\quad m_p=\mathbb E_xg_p(x).
$$
For $x\ne0$, including a zero divisor, $g_p(x)=1+O_s(1/p)$. Each cubic polynomial is nonzero by the axis test so has at most $3p$ zeros. For $y$ invertible the average over $x$ is $1+O_s(p^{-2})$ by independence. For a nonzero nonunit $y$ it is $1+O_s(1/p)$ by the axis test and for $y=0$ it is zero. Thus
$$
 m_p=1+O_s(p^{-2}),\qquad
 \mathbb E_x(g_p(x)-m_p)^2=O_s(p^{-2}).
$$
All means are positive for $S$ sufficiently large. Put $Z=(\log X)^{12}$ and
$$
        H(a)=C_S\prod_{p\le Z,\ p\notin S}g_p(a).
$$
We will prove
$$
       \mathbb E_a |T-H|^2\ll(\log X)^{-4}.                      \tag{1}
$$

### Periodic truncation

Write $h_p=g_p/m_p-1$, $M_Z=C_S\prod_{p\le Z,p\notin S}m_p$. Divisor sums below have squarefree index prime to $S$, and $h_d=\prod_{p|d}h_p$. Set
$$
          H_0=M_Z\sum_{d\le Z} h_d .
$$
Then $\mathbb E_a |H-H_0|^2\ll Z^{-1/2}$. First truncate the product expansion of $H$ to $d\le X^{1/10}$. With $\eta=1/40$ the omitted terms are bounded by
$$
 X^{-\eta/10}\prod_{p\le Z,p\notin S}(1+p^\eta |h_p(a)|)
 \ll X^{-\eta/10+o(1)}\operatorname{content}(a)^{2\eta}.
$$
Content is the gcd of the coordinates in $J$. Use $|h_p(a)|\ll_s 1/p$ off primes dividing that content, $\sum_{p\le Z}p^{-1+\eta}\ll Z^\eta=o(\log X)$ and the divisor bound at the remaining primes. Content has bounded moment of order $4\eta$ by counting both coordinates divisible by each integer up to $O(X)$. The truncated functions are orthogonal up to a power saving by the Chinese remainder theorem. Each pair has period $\le X^{1/5}$ and sup norm $X^{o(1)}$, so box discrepancy is $O(X^{-4/5+o(1)})$ per pair. Off-diagonal means are zero and diagonal means $\ll C^{\omega(d)}/d^2$ in the residue model. This proves the claim and gives
$$
          \mathbb E_a H_0^2=C_S^2\prod_{p\notin S}\mathbb E_x g_p^2+O(Z^{-1/2}).
                                                              \tag{2}
$$

### Two moments of the actual weight

In $\mathbb E T^2$ expand in $b,b'$ and apply §1 to $L_i(ab^3),L_i(ab'^3)$ as functions of $a$. In $\mathbb E TH_0$ expand in $d,b$ and residue classes of $a$ modulo $d$ before applying §1 to the single list. Choose $L$ large compared with $s$ and 12, and all logarithmic savings in §1 large enough in terms of $L,s$. In the double list discard parameter pairs where the product $\Delta$ of all the pair determinants vanishes. This is a nonzero polynomial in $b,b'$ after clearing fixed denominators. For cross pairs one can vary the angle of $b$ continuously, changing the direction of the form, so no cross determinant vanishes identically. In the single list take $\Delta$ to be the product of within-list determinants, with the norm of $b$ included to cover a list of length one. The exceptional proportion is $O(1/B)$ by the elementary polynomial bound, negligible even with the trivial weights and the number of residue tests.

For clarity, the local averages from §1 at $p\notin S$, before averaging the parameters, are respectively
$$
 t_p=\mathbb E_x f_p(x,y) f_p(x,y'),\qquad
 v_p=\mathbb E_x f_p(x,y),
$$
and in the mixed moment one replaces $v_p$ at $p|d$ by $v'_p=\mathbb E_x f_p(x,y)h_p(x)$. At $S$ the constants are $C_S^2,C_S$. All the factors are bounded in terms of $s$. When every parameter vector is nonzero mod $p$, the two ordinary factors differ from 1 by $O_s(p^{-2}+1_{p|\Delta}/p)$ by counting lines. The axis condition is used here even for nonzero zero divisors. If a parameter vector vanishes, its ordinary factor is zero. In that case the difference from 1 costs one, absorbed below by the content of the parameter.

In either product keep the factors over $d$ (take $d=1$ for the double list) and expand the other ordinary factors as $1+$ their deviations. Truncate this expansion at support product $e\le B^{1/4}$. The omitted portion, in absolute value for $\Delta\ne0$, is
$$
     \ll B^{-1/8+o(1)}\prod_y \operatorname{content}(y)^{1/2},
$$
where the product refers to the one or two actual parameter vectors in lattice coordinates. Indeed weight each deviation by $p^{1/2}$. The ordinary primes cost a converging product. Primes dividing the nonzero integer $\Delta$ of size $B^{O_s(1)}$ cost $B^{o(1)}$ by a divisor bound, with the additional displayed content factor at primes where a vector vanishes. The factors over $d$ cost $O(C^{\omega(d)})=B^{o(1)}$. The mean of each content to this power is bounded.

The retained terms can now be averaged on all boxes, extending over $\Delta=0$ at cost $O(B^{-3/4+o(1)})$ for each $d$. They use only residue classes modulo $de$, of size at most $ZB^{1/4}$. Discrepancy from independent residues for a bounded function is $O(de/B)$ times its sup norm, here $B^{o(1)}$. Summing over $d,e$ is harmless. 
In the residue averages the ordinary deviations now have absolute means $O_s(p^{-2})$ even allowing the zero vectors, by their probability $O(p^{-2})$ and the polynomial bound $O_s(1/p)$ for a bad determinant. We included finitely many additional primes in $S$ if necessary so its defining polynomial remains nonzero. Thus the expansion can be restored after averaging, also at cost $B^{-1/8+o(1)}$ per $d$. Take, for example, $L=400(s+1)$. The accumulated errors can then be made $O((\log X)^{-8})$.

Averaging the local factors gives $\mathbb E_xg_p^2$ in the double list, $m_p$ at ordinary primes of the mixed list, and $\mathbb E_x g_ph_p=m_p\mathbb E_x h_p^2$ at $p|d$. Consequently the main terms of the two moments are
$$
 C_S^2\prod_{p\notin S}\mathbb E_xg_p^2,\qquad
 M_Z C_S\Big(\prod_{p\notin S}m_p\Big)
           \sum_{d\le Z}\prod_{p|d}\mathbb E_x h_p^2 .
$$
Both equal the main term of (2) up to $O(Z^{-1/2})$, proving (1).

For each of the allowed $a$, all the small-prime residues are units, so $H(a)\gg(\log Z)^{-C_s}$ by the uniform bound on $g_p$ and Mertens. By (1) the total proportion of $a$ failing $T(a)\ge H(a)/2$ is $o(1/\log X)$. This forces a positive weighted count on the allowed set. For fixed $b$, any higher prime power in a linear slot occurs for $O(X^{3/2}(\log X)^{O(1)})$ choices of $a$ by counting level lines. Equal prime values occur on single lines. These errors are negligible, while the prime under $\mathfrak q$ has order $X^2$. This proves the assertion.

## 3. Number fields and a desired list of split primes

Take $k$ any fixed number field of degree $d$, $K/k$ quadratic, $J$ a fractional ideal of $K$, $\mathfrak a_i$ fractional ideals of $k$, and $L_i:K\to k$ pairwise nonproportional $k$-linear forms. Require $L_i(a_pb_p^3)$ to generate $\mathfrak a_i$ at all places over $S$, with standard relative lattice positions off $S$. Take boxes in lattice coordinates of sides $\asymp X,\asymp B$ with every embedding of $a/X,b/B,L_i(ab^3)/(XB^3)$ bounded above and away from zero. At real places include the signs in ray requirements. We obtain
$$
   (a)=J\prod_{j=1}^r\mathfrak q_j,\qquad
   (L_i(ab^3))=\mathfrak a_i\mathfrak p_i .
$$
Here $\mathfrak q_j$ are degree-one primes of $K$ prescribed individually in a common finite Galois extension over $K$, and $\mathfrak p_i$ degree-one primes of $k$ with the given congruences. The product of prescribed Frobenius classes on the abelianization must equal the old Artin symbol in the statement. Assume $r\ge1$ fixed.

* For a common target ideal, the uniform assertion of §1 with normalized weights $\operatorname{Res}_{s=1}\zeta_k(s)\cdot\Lambda_k^{\mathfrak a}$ is [Kai, Theorem 12.1](https://arxiv.org/pdf/2306.16983#page=54). Each lattice map has finite cokernel on the kernel of each other map since they are pairwise independent over $k$.
  Different target ideals are handled by Corollary 9.2 in that paper applied on each target separately. Use §1 in dimension $2d$, with prime modulus exceeding all nonzero pair determinants of polylogarithmic size. Each pair of reduced maps is an isomorphism to two $d$-dimensional targets. Differencing along the kernel of one thus gives a uniform direction in the other. The same Fourier proof works with the multivariate norm on the full target box. Inclusion-exclusion on the models is on prime ideals, with the same truncation argument. Away from $S$ the local means factor over primes of $k$ by CRT.

* Replace $p$ in §2 by prime ideals $\mathfrak p$ of $k$, sizes by $N\mathfrak p$, periods by squarefree ideals and bounds on them by norm bounds. Take norm to $\mathbb Q$ of the fixed-denominator-cleared determinant product to bound exceptional divisors by divisors of an integer of size $B^{O(1)}$. The cross determinants are nonzero polynomials since cubing has dense image on the multiplicative group and multiplication moves each coefficient line by the two-axis condition. The exceptional locus costs $O(1/B)$ by a nonzero rational coordinate polynomial. A bad determinant locally has probability $O(1/N\mathfrak p)$ off finitely many places. A congruence modulo $\mathfrak d$ is periodic modulo the rational integer $N\mathfrak d$, so the same box discrepancies hold. Use the linear upper bound for the number of ideals of bounded norm.

* Content is the largest ideal $\mathfrak d$ with $a\in\mathfrak dJ$. At norm $U$ any nonzero vector therein has size $\gg U^{1/d}$ by its absolute norm. Packing gives proportion $\ll U^{-2}$, zero for $U\gg X^d$. Thus the content moments persist. Higher powers and higher-degree prime ideals in a linear slot give $O(X^{d/2}(\log X)^{O(1)})$ ideals with bounded generators per balanced box. Each value gives $O(X^d)$ choices of $a$ by solving for $d$ coordinates. Equal rational primes in two linear slots impose equality of absolute norms up to fixed factors, a nonzero polynomial condition by independence.

* For $r$ primes choose distinct positive exponents $c_j$ with sum one and $c_j\ne 1/2$. Use products of prime generators in balanced boxes at scales $X^{c_j}$. As in the norm-plane product prescription, take the first $r-1$ factors $J_j$ inverse to fixed prime ideals off $S$ with Artin images $g_j^{\rm ab}$, the last $J_r=J/\prod_{j<r}J_j$. At $S$ prescribe 1 in the first factors and the desired local data on the last. At added primes prescribe cancelling local generators with product a unit. Compatibility holds separately. Choose the infinite boxes to give products in the target box. Counting by the fixed Frobenius estimate gives $\gg X^{2d}/\log^r X$ distinct products since prime factors are distinguished by size and units relating balanced generators belong to a fixed compact set. The scales ensure that none of these primes are below the linear primes in the sense of sharing a rational prime. Choose $Z=(\log X)^{12(r+1)}$, $\eta=1/(40(r+1))$ and $L=400(s+r+1)$ in §2. The same proof gives normalized squared error $\ll(\log X)^{-4(r+1)}$, enough for the thinner set of products.

## 4. The exchanged scalar point

Let $\lambda^2=-3$, $K=k(\lambda)\ne k$. For $d_0\in K^\times$ put $D=d_0/C^3=u+\lambda v$ with $u,v\in k^\times$ by choosing $C\in K^\times$ generally. For $a=A/B\in k$ set
$$
  T=a-\lambda uv/(3a),\qquad
  X+Y=d_0/C^2,\qquad X-Y=CT .
$$
Then $X^3+Y^3=d_0t$ and
$$
     4t=D^2+3T^2=(u^2+3a^2)(a^2-v^2)/a^2 .
$$
Thus we have an explicit point on the twist, and conjugation gives one for the other coefficient on that same $t\in k$. With $Z_0=uB+\lambda A$, the four forms $A,B,A-vB,A+vB$ meet §3. Modulo cubes $4t$ is the product of these four and $N_{K/k}(Z_0)$, so §3 controls the fresh support.

Here is a compatible local choice, from the exchange calculation. Given $t_0\in k^\times$ supported on the old $S$, take $\alpha\in(3/(4t_0))k^{\times3}$ an $S$-unit extremely large at every finite place over $S$, using inverse rational cube powers. Arrange the signs at infinity so $A/\alpha,B,(A\pm vB)/\alpha$ are totally positive. Choose a prime generator $\beta$ of a good inert degree-one prime of $k$ in an allowed ray class, totally positive. (If the signs need changing at a real place, choose them together and retain them in the ray constraints.) At $S$ take $B$ sufficiently close to $\beta$ and $A$ to $\alpha\beta$. Then
$$
     A/\alpha,\ B,\ (A\pm vB)/\alpha,\ Z_0/(\lambda\alpha)
$$
are all close to $\beta$ to arbitrary fixed precision. The prescribed $t/t_0$ is a cube at every such finite place since $t$ is multiplicatively close to $3\alpha^2/4$. Apply §3 with $a_{\rm large} b_{\rm small}^3=Z_0/(\lambda\alpha)$ and the four indicated normalized forms. Take $b_{\rm small}$ close to one. The four primes are inert with the same ray reading as $\beta$, and any chosen list of split prime readings is possible whose product equals the Artin image of $(\beta)$ over $K$ on the abelianization.

The illustration assumes availability of such an inert principal ray class. Matching signs of $\beta$ instead of total positivity will also work. §3 does not assume this availability for every $k$.

In the model $y^2=x^3-432(d_0t)^2$ the point has coordinates $(12tC^2,36tC^3T)$. The first descent function $y-12\lambda d_0t$ has class
$$
 \frac{D-\lambda T}{D+\lambda T}
 =\frac{a-v}{a+v}\,\frac{u-\lambda a}{u+\lambda a}
                         \pmod {K^{\times3}} .
$$
Indeed $4t=(D-\lambda T)(D+\lambda T)$ and $-3\lambda=\lambda^3$. The valuations at the primes of $A-vB,A+vB$ are opposite. Torsion Kummers are multiples of $[d_0t]$ with equal valuations there. The kernel generator $(0,-12\lambda d_0t)$ has nonzero class $[-24\lambda d_0t]=[d_0t]$, so there is no higher rational three-primary torsion. Thus the point and its conjugate on the other factor are primitive modulo torsion.

By weak approximation one can also force a point pair with these valuations and all old finite scalar data without any prime control. The specific global mark is a separate constraint. The new places must leave the mark locally Kummer. The character for $d_0/\bar d_0$ can factor through the line action, excluding some Frobenius prescriptions. The two components of the displayed Kummer class can yield distinct surplus first Selmer directions, calling for a higher pairing or a different presentation. See [the exchange analysis](../alternative-endpoints/exchange_nonnorm.md). Neither full marked status nor termination is proved here.
