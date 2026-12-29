> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Third Cassels–Tate forms on reciprocal rational cubic twists

Research note for independent audit, 26 December 2026. The constants below are those of the local draft `xu-descent.tex`. The proof uses Shisong Xu's [lifting pairings and the local formula](https://arxiv.org/html/2612.32072v1#S2.SS3) and [conjugate comparison](https://arxiv.org/html/2612.32072v1#S5), adapted to a different family. All densities below are natural densities among rational primes unless explicitly qualified.

## 1. Statement and the computable test

Put $p=1783$. Let $r$ run over primes satisfying
$$
 r\equiv 4,7\pmod 9,\qquad
 p\in\mathbf F_r^{\times3},\qquad r\in\mathbf F_p^{\times3}.                 \tag{1}
$$
For $s=1,2$ write $d_s=p^sr,\ D_s=p^{3-s}r^2$. Then $d_sD_s=(pr)^3$. The pair in the local draft has $s=2$. Use
$$
 E_m:\ y(y+m)=x^3,\quad T_m=(0,0),\quad
 K=\mathbf Q(\zeta_3),\quad \theta=\zeta_3-\zeta_3^2,\quad
 S_j(m)=\operatorname{Sel}^{\theta^j}(E_m/K),\quad
 W_j(m)=\theta^{j-1}S_j(m)\subset S_1(m).
$$
The last notation means image under the map of torsion modules. We retain the line of the first Kummer class of $T_m$ in $S_1$ and in $W_j$. Let $\chi_x$ be the exponent of the action on $\sqrt[3]x$ read using $\zeta=\zeta_3$ on a field containing $\zeta$.

For each $s$ there is a test $\Omega_s$ defined below. Its vanishing is independent of the auxiliary choices. For either fixed $s$,
$$
 \Omega_s\ne0\ \Longrightarrow\
 \min\{\operatorname{rank} E_{d_s}(\mathbf Q),
           \operatorname{rank} E_{D_s}(\mathbf Q)\}\le1.                   \tag{2}
$$
The set satisfying (1) and $\Omega_s\ne0$ has density $2/81$. This is the density of a sufficient test. Neither necessity nor a density for the actual ranks is asserted.

Here are the fixed data. In the real cyclic cubic field $L=\mathbf Q(w)$ put
$$
\begin{split}
 w^3-w^2-594w-5283&=0,\qquad \sigma w=(-w^2+13w+393)/3,\\
 R&=33w^2+905w+6130,\qquad N R=3,\\
 U&=(-11615w^2+153407w+5026554)/3,\qquad N U=p,\\
 b(x)&=\sigma^2x/\sigma x,\qquad b=b(R).
\end{split}                                                               \tag{3}
$$
The polynomial is irreducible mod $2$, has discriminant $(3p)^2$, and substitution gives $\sigma$ of order three. The element $U$ satisfies $X^3-474278X^2-34609813X-p=0$. Fix $\iota:L\hookrightarrow\mathbf Q_3$ with $w=46\bmod81$. This is a simple root. The other two images $\iota(\sigma w),\iota(\sigma^2w)$ are $3,6\bmod27$. Thus $3$ splits, $\iota(\sigma R),\iota(\sigma^2R)=7,4\bmod9$, and $\iota$ is the embedding at the unique prime dividing $(R)$. The only ramified rational prime of $L$ is $p$ and it is totally ramified. By Kronecker–Weber and tameness $L$ is the cubic subfield of $\mathbf Q(\zeta_p)$. In particular (1) makes $r$ split in $L$. Also $p\equiv1\bmod9$ and $3^{594}\equiv1\bmod p$.

Write $\ell:\mathbf Z_3^\times\to\mathbf F_3$ for the logarithm modulo $9$ with $\ell(-1)=0,\ell(4)=1$. For $x$ a unit at all primes above $3$, set $a(x)=\ell(\iota b(x))$. In particular
$$
 \iota(\sigma U),\iota(\sigma^2U)=2,4\bmod9,\qquad a(U)=2.
$$
Choose $h\equiv1\bmod 3$ annihilating the ideal class group of $L$ and a prime $P$ above $r$. Choose $(z)=P^h$ with $N z=r^h$ and set $Z=U^sz$. Section 2 proves that $h$ exists. For a prime $\mathfrak r$ of $B=KL$ above $P$, write $[x]_{\mathfrak r}=\chi_x(\operatorname{Frob}_{\mathfrak r})$ for a local unit, with arithmetic Frobenius. Equivalently $\zeta^{[x]_{\mathfrak r}}$ reduces to $x^{(r-1)/3}$ at $\mathfrak r$. Define
$$
 A_s=\frac{a(Z)}{\ell(r)}
     =\frac{s a(U)+a(z)}{\ell(r)},\qquad
 \boxed{\quad\Omega_s=[b]_{\mathfrak r}+A_s[3]_{\mathfrak r}.\quad}         \tag{4}
$$
The denominator is nonzero by (1). With $3$ a cube modulo $r$ this reduces to the earlier test on $b$. If $[3]_{\mathfrak r}\ne0$ the second term is essential for independence of $P$.

## 2. Class groups, ray characters and choices

There is no $3$-torsion in $\operatorname{Cl}(L)$. Otherwise its $3$-torsion has a nonzero invariant vector under $\sigma$, since $(\sigma-1)^3=0$ on it. For an invariant ideal class, write $\sigma I/I=(x)$. Then $N x=\pm1$ and after changing sign we can arrange $N x=1$. Hilbert 90 makes $x=\sigma v/v$, so $I/(v)$ is invariant. Such ideals are products of rational ideals and powers of the unique prime over $p$, which is $(U)$. This proves the assertion.

For $C\in L^\times$ define a cochain $h_C$ on $G_K$ by choosing $\nu_i^3=\sigma^i C$ and writing
$$
 g|_L=\sigma^{\alpha(g)},\qquad g\nu_i=\zeta^{k_i(g)}\nu_{i+\alpha(g)},
 \qquad h_C(g)=-\sum_{i\in\mathbf F_3}i k_i(g).
$$
Composition and the product of the $\nu_i$ give
$$
 h_C(gh)=h_C(g)+h_C(h)+\chi_{N C}(g)\alpha(h).                             \tag{5}
$$
On a decomposition group with $\alpha=0$ this is the character of $b(C)$ in the indicated embedding. The cochain is unramified outside $3,p$ and the support of the conjugates of $C$. Changing the $\nu_i$ changes it by a multiple of $\alpha$.

For any unit $\epsilon$ of $L$, $h_\epsilon$ is a character since $N\epsilon=\pm1$. It is supported on $3p$ and at the place $\lambda=1-\zeta$ its radical is a rational $3$-adic unit. In $K_\lambda^\times/K_\lambda^{\times3}$ let $\mathcal U$ be the image of $1+\lambda^2\mathcal O_{K_\lambda}$. Rational $3$-adic units lie in $\mathcal U$ after removing a sign. The two classes of $\zeta,\lambda$ complement $\mathcal U$, by the valuation and the unit filtration $(1+\lambda^2\mathcal O)^3=1+\lambda^4\mathcal O$. As $K$ has class number one, global characters supported on $3p$ with local class in $\mathcal U$ have dimension at most two, by projection to the two valuations above $p$. The independent characters $\chi_p,\alpha$ attain the bound (opposite signs under complex conjugation). Both vanish at $\lambda$ and at $r$ by (1). Consequently $a(\epsilon)=0$ and $[b(\epsilon)]_{\mathfrak r}=0$. Here a rational $3$-adic unit that becomes a cube over $K_\lambda$ was already a cube by the degree-two norm.

Thus $\gamma(I)=a(z_I)$ for $(z_I)=I^h$ defines a ray class character on $L$ modulo $9\mathcal O_L$ for ideals prime to $3$. Indeed the ambiguity is a unit, and on a principal ideal $(x)$ the value is $h a(x)=a(x)$. The definition is independent of the admissible $h$ by comparing the two generators raised to the other exponent. The identity
$$
 \frac{\sigma b(x)}{b(x)}=\frac{N x}{(\sigma^2 x)^3}
$$
gives $\gamma(\sigma I)=\gamma(I)+\ell(N I)$. For $P\mapsto\sigma P$ and $\mathfrak r\mapsto\sigma\mathfrak r$ (extend $\sigma$ trivially on $K$), $A_s$ increases by one, while $[b]_{\mathfrak r}$ decreases by $[3]_{\mathfrak r}$. The sum in (4) is unchanged. Complex conjugation fixes $L$ and inverts $\zeta$, so changing the prime above $P$ negates both residue exponents. Reversing $\sigma$ negates both $a$ and $[b]$, hence also $\Omega_s$.

The choice of $\iota$ is tied to $(R)$ so that $b(R)$ is a unit there. Changing $R$ by a unit changes no relevant residue. Replacing $\iota$ by $\iota\circ\sigma$ requires $R\mapsto\sigma^{-1}R$ up to a unit. Then $A_s$ increases by one and $[b]$ decreases by $[3]$. This also gives (4) independently of a compatible change of the place over $3$.

## 3. First conditions and conjugate transport

Fix a sign $s$ and abbreviate $d=d_s,\ D=D_s$. Identify $E_m[\theta]$ with $\mathbf F_3$ by $T_m$. The first Kummer is the class of $y$ up to a fixed nonzero scalar, since $\operatorname{div}(y)=3(T_m)-3(O)$. At $T_m$ it gives $[1/m]$ by $y=x^3/(y+m)$. At $\lambda$ the first local image is $\mathcal U$. The torsion gives a class of depth two since $m=4,7\bmod9$, and at $x=\lambda$ the solution near $-m$ has $y/(-m)=1+\lambda^3/m^2+O(\lambda^6)$. These span $\mathcal U$ and the local index is $3/|\theta|_{K_\lambda}=9$. At primes over $pr$ the index is three, the first image is the line $[m]$, and $T_m$ generates the local point quotient at all levels by iterating division modulo this generator. Elsewhere the finite local condition is unramified by good reduction away from three.

Let $\beta$ be a nonzero cubic Dirichlet character of conductor $r$, restricted to $K$, and put $u=\chi_p,\ t=\chi_d$. The first groups of both curves are
$$
 V=V^+\oplus V^-,\qquad V^+=\langle\alpha,\beta\rangle,\qquad
 V^-=\langle u,t\rangle.                                                    \tag{6}
$$
Here the signs use complex conjugation on Galois characters. The third and fourth characters are odd because $p,d$ are rational. The first two are even since they extend to $\mathbf Q$. The local conditions at $\lambda$ for the latter two hold because unramified characters there are in $\mathcal U$ (the depth-three Kummer line is unramified). For example substituting $1+\lambda X$ for a cube root of $1+c\lambda^3$ gives $X^3-X=\bar c$ in the residue field, with separable irreducible reduction for $\bar c\ne0$. At the other prime each Dirichlet character vanishes by (1). At its own prime it kills the rational uniformizer by cyclotomic local reciprocity, so is in the annihilator of that uniformizer, its own Kummer line by the alternating Hilbert symbol. The two radical classes satisfy the same local conditions by (1). The valuation bound of §2 now gives dimension at most four even before imposing the conditions at $p,r$.

Write $\mathcal R=\mathbf Z_3[\zeta]$ and $\mathcal R_j=\mathcal R/\theta^j$. Choose compatible generators of the free rank-one CM Tate module starting with $T_1$ and transport by $(x,y)\mapsto((\sqrt[3]m)^2x,my)$. The action is $\rho_m=\psi\zeta^{2\chi_m}$, with $\psi$ the action for $m=1$, and the torsion Kummer is $\kappa_m=(\rho_m-1)/\theta$ before reduction. Since $E_1[3]$ is rational over $K$, $\psi=1\bmod\theta^2$, hence $\rho_m=1+\theta\chi_m\bmod\theta^2$. An overbar below means conjugating coefficients alone. We have
$$
\begin{split}
 \delta&=(\psi-\bar\psi)/\theta^3\bmod\theta=c\chi_3,\qquad c\in\mathbf F_3^\times,\\
 \rho_D-\bar\rho_d&=\theta^3\delta\bmod\theta^4,\qquad
 \kappa_D+\bar\kappa_d=\theta^2\delta\bmod\theta^3.                           \tag{7}
\end{split}
$$
Indeed $\psi-\bar\psi$ is divisible by $\theta^3$ since $\theta^2=-3$ and conjugation is trivial modulo $\theta$. The quotient gives an additive character unramified off three and odd under complex conjugation on $G_K$. The space of characters supported on $3$ has basis $\chi_\zeta,\chi_3$, the first even and the second odd. At a prime over $7$, $\#E_1(\mathbf F_7)=9$ gives roots $(-1\pm3\theta)/2$ with difference of valuation three. This proves the first equality. The remaining two use $\chi_D=-\chi_d$. In particular $\delta$ vanishes at $p$.

Here are details at $\lambda$ needed at level two. Coefficient conjugation identifies the Galois modules by (7) and transports the level-two Kummer images bijectively. To see the latter, let $L_1,L_2$ be these images in the same $H^1(K_\lambda,E_D[3])$. Both are self-annihilating for the perfect symmetric local pairing from the Weil pairing, since the identification changes the Weil pairing by a scalar. If $i$ is inclusion from the first kernel and $\pi$ is reduction, $\ker\pi=\operatorname{im}i$ is isotropic, both $L_j$ project onto $\mathcal U$, and both meet $\ker\pi$ in $i(\mathcal U)$. These assertions use surjectivity of reduction on point images and the preimage property under inclusion, obtained by mapping to $H^1(K_\lambda,E_m)$. By (7) they have a common vector over the nonzero torsion line. Choose $z_j\in L_j$ projecting to the same complementary vector. Since $z_2-z_1\in\ker\pi$ is isotropic, expanding the self-pairing of $z_2$ shows it is orthogonal to $z_1$ as well. It pairs trivially with the common vector and $i(\mathcal U)$, so belongs to $L_1^\perp=L_1$. This proves equality. At the tame bad primes (7) transports the point cocycles through level two by the torsion description. Through level three the same statement holds at $p$. For cocycles, all coboundaries are multiples of $\theta\kappa_m$.

## 4. The pairing identity

For $x,y\in W_j(m)$ use Xu's value $B_j(m)(x,y)=\langle X,\bar y\rangle_{\rm CT}$ where $\theta^{j-1}X$ is the image of $x$ in $\mathrm{Sha}[\theta]$ and $\bar y$ here denotes the image of $y$ in $\mathrm{Sha}[\theta]$. Equivalently take $X$ from a Selmer lift at level $j$. The forms vanish on the torsion line, are alternating for odd $j$ and symmetric for even $j$, and have radical $W_{j+1}$. This follows from adjointness of $\theta$ and nondegeneracy modulo the divisible subgroup, as in [Xu, Lemma 2.4](https://arxiv.org/html/2612.32072v1#S2.SS3). For complex conjugation $\mathfrak c$ on the Galois group,
$$
 B_j(m)(\mathfrak c x,\mathfrak c y)=(-1)^{j-1}B_j(m)(x,y)
$$
since $\mathfrak c\theta=-\theta\mathfrak c$. This sign is separate from the coefficient conjugation of (7).

Normalize $\mathcal B_j=\eta_j^{-1} B_j$ as in Xu (2.21). For clarity, the local rule used here takes a global cocycle at level $j+1$ lifting the chosen Selmer cocycle, subtracts local point lifts with identical level-$j$ reduction, divides by $\theta^j$ and pairs the resulting characters against $y$. Use global minus local in this order. At a tame split prime $v$ with unramified difference $z_v$ the contribution is $z_v(\operatorname{Frob}_v)y(\tau_v)$ where $\tau_v$ acts on a cube root of a uniformizer by $\zeta$. This convention fixes the harmless common unit $\eta_j$ on both twists. The rule follows from [Morgan–Smith, Definition 3.2 and §6.1](https://arxiv.org/pdf/2103.08530) as in [Xu, proof of Proposition 2.6](https://arxiv.org/html/2612.32072v1#S2.SS3). The order-three kernel pairings agree on the twists by transport of the Weil pairing from $E_1$. Local point lifts can be made to agree as cochains through level $j$ by lifting a coboundary. The global lift exists without any local point requirement at level $j+1$. Its obstruction in $H^2(K,E_m[\theta])$ is zero by local point liftability and Brauer–Hasse–Noether. Any new tame inertia off $3pr$ can be removed using characters of prime generators of $K$, as in Xu, Lemma 2.5. Thus outside $3pr$ all lifts can be taken unramified.

**Claim.** The lower forms compare by
$$
 B_1(D)=-B_1(d),\qquad W_2(D)=W_2(d),\qquad
 B_2(D)=B_2(d),\qquad W_3(D)=W_3(d).                                      \tag{8}
$$
When $W_3=V$, the entire sum of the third forms is determined by
$$
 \boxed{\quad
 (\mathcal B_3(D)+\mathcal B_3(d))(\alpha,\beta)
       =2c\,\beta(\tau_v)\,\Omega_s.\quad}                                 \tag{9}
$$
Here $v$ is the restriction of $\mathfrak r$ to $K$. The other values follow from alternation, the sign decomposition and the common torsion line. If $W_3\ne V$ both third forms are zero on $W_3$.

**Proof of (8).** At level one conjugate any unconstrained level-two lift and its local point comparisons. All local point conditions transport by §3, and the last digit of the difference changes sign. Equality of radicals gives equality of $W_2$. If $B_1\ne0$, it is nondegenerate on $V^+$, since the negative quotient has dimension one. Hence $W_2=V^-$ and $B_2=0$ by signs. Otherwise $W_2=V$. The only values of $B_2$ needed are $x=\alpha,\beta$ against $y=u$. Conjugation transports a level-two Selmer cocycle everywhere, and a global unconstrained level-three lift is still a cocycle by (7). At $p$ the local point comparison transports through level three as $\delta=0$ there. Its last digit has unchanged sign. At $\lambda$ and $r$ the test $u$ is zero. Thus $B_2(D)=B_2(d)$ even when $3$ is a noncube at $r$. This proves (8). If $W_3\ne V$ then $\dim W_3=2$, since a nonzero second form pairs the positive plane with a single negative direction modulo torsion and has rank two. The third forms therefore vanish on the one-dimensional quotient in this case.

**Proof of (9).** Assume $W_3=V$. By (5) the cochain
$$
 f_2=\alpha+\theta(h_Z-A_s\chi_d)
$$
is a level-two cocycle for $E_d$ since $N Z=p^s r^h$ has cube class $d$. At $\lambda$ this is zero as a cochain, by the choice of $A_s$. It is Selmer everywhere. Indeed its difference from any level-two Selmer lift is $\theta\chi$ with $\chi$ a global character supported on $3pr$. At $\lambda$ the preimage property gives $\chi\in\mathcal U$ locally, hence $\chi\in V$ by the dimension bound in §3. Moreover $f_2$ has a Selmer lift $f_3$. Subtract the reduction of a level-three Selmer lift of $\alpha$ and lift the difference by inclusion from level two, using $W_2=V$. Lift coboundaries to arrange exact cochain equality. This argument does not assume $W_4(d)=V$.

At $v\mid r$ choose the prolongation through $\mathfrak r$ and at the conjugate place its complex conjugate. Since $(z)=P^h$, both $\sigma Z,\sigma^2 Z$ are units in these embeddings. Therefore $h_Z$ is unramified at both places. As $f_2$ is Selmer and $\alpha=0$ there, $h_Z-A_s\chi_d$ lies on the first ramified line. Its unramified component $h_Z$ is consequently zero. We have, at both places,
$$
                 f_2=-\theta A_s\kappa_d\bmod\theta^2.                      \tag{10}
$$

Take an unconstrained global cocycle lift $f_4$ of $f_3$ for $E_d$ and form
$$
                  g_4=\bar f_4+\theta^3 c h_R\bmod\theta^4.                 \tag{11}
$$
This is a cocycle for $E_D$ by (5) and (7), as $f_4\bmod\theta=\alpha$. Its reduction $g_3$ is Selmer. At $p$ this follows from $\delta=0$, at $r$ from the factor $\theta$ in (10) and (7), and at $\lambda$ from $f_2=0$ and equality of the first conditions. Other finite places are unramified.

Now test against $\beta$. Its localization at $p$ is zero. At $\lambda$ take a local point lift $F$ of $f_3$ through level four. It is divisible by $\theta^2$ as a cochain. Dividing gives a level-two point cocycle by the preimage property, hence $\bar F$ is again a local point cocycle by §3. Also $h_R$ is locally the character of the rational unit $\iota b$, so $\theta^3 c h_R$ lies in the level-four point image. Using $\bar F+\theta^3 c h_R$ as comparison on $E_D$ cancels the two local last differences exactly. This works even when $\beta$ is nonzero at $\lambda$.

At $v\mid r$ choose the local point lift $F=\mu\kappa_d$ of $f_3$ matching $f_4$ on a tame generator, possible since $\kappa_d$ has unit inertia value. Then $(f_4-F)/\theta^3$ is unramified and (10) implies $\mu=-\theta A_s\bmod\theta^2$. The point lift for $g_3$ may be taken to be $-\bar\mu\kappa_D$. The two local differences sum after division to
$$
 \frac{\bar\mu(\bar\kappa_d+\kappa_D)}{\theta^3}+c h_R
                   =A_s\delta+c h_R \quad\bmod\theta.
$$
The terms from $f_4-F$ cancel since coefficient conjugation negates $\theta^3$. In particular no fourth digit of $\kappa_D+\bar\kappa_d$ is required. The last displayed character is unramified with value $c\Omega_s$ at arithmetic Frobenius. At the conjugate place $c\Omega_s$ and $\beta(\tau_v)$ both change sign, the latter since a tame generator normalized by $\zeta$ is the inverse of the conjugate generator on the cubic quotient. The two contributions add, proving (9).

Finally $\dim W_j(m)\ge 1+\operatorname{rank} E_m(\mathbf Q)$ because the reduced point classes persist. The free rank over $\mathcal R$ in the completion of $E_m(K)$ is the rational rank, as $\theta$ exchanges the two rational eigenspaces, and the torsion contributes one dimension. If $W_3\ne V$ both ranks are at most one. Otherwise (9) with $\Omega_s\ne0$ forces at least one third form of rank two and its radical $W_4$ has dimension two. This proves (2) without a finiteness conjecture.

## 5. Density and a four-curve refinement

The primes (1) are exactly those split in $B(\sqrt[3]p)$ with nontrivial Frobenius in $K(\zeta_9)/K$, outside the ramified primes. We have $[B:\mathbf Q]=6$, $\sqrt[3]p\notin B$ since $B$ is abelian over $\mathbf Q$, and $B(\sqrt[3]p)/K$ unramified above $3$ since $3$ splits in $L$ and $p$ is a cube over $\mathbf Q_3$. Thus (1) has density $2/54=1/27$.

On $G_B$ the character $\gamma$ pulled back from $L$ by restriction of its class field character and $\chi_\zeta$ are even under complex conjugation. For a degree-one prime of $B$ the former reads $\gamma(P)$ by norm compatibility of arithmetic Frobenius. The characters $\chi_p,\chi_3,\chi_b$ are odd. They are independent because the three valuations above $3$ of $b$ are $0,2,-2$ in some order, those of $3$ are all $2$, and $\chi_p\ne0$. This argument separates the two signs without requiring independence of the two even characters.

The composite of their kernel fields over $B$ is Galois over $\mathbf Q$. Indeed $\sigma$ transforms $\chi_b$ by a multiple of $\chi_3$ as in §2, and $\gamma(\sigma I)-\gamma(I)=\ell(NI)$ belongs to the cyclotomic ray direction cut out by $\zeta_9$. Complex conjugation preserves the character span. Condition on the two even readings and on $\chi_p=0,\chi_3$ with the even readings compatible with (1). The value of $\chi_b$ is then uniform by the independence just proved. The property $\Omega_s\ne0$ is stable under changing a prime above $r$ by §2. Chebotarev therefore gives conditional density $2/3$ and absolute density $2/81$.

There is a refinement for all four curves at the same $r$. Set
$$
 H=[b(U)]_{\mathfrak r},\qquad J=[b(z)]_{\mathfrak r}.
$$
Then
$$
 \mathcal B_1(d_s)(\alpha,\beta)=2\beta(\tau_v)(sH+J).                       \tag{12}
$$
Indeed the same $f_2$ is an unconstrained global level-two lift whether or not $W_2=V$. It vanishes at $\lambda$, and $\beta$ vanishes at $p$. At $r$ subtract $-\theta A_s\kappa_d$, leaving the unramified last digit $h_Z$. This proves (12). Thus if $H\ne0$ at least one of the two pairs has nonzero first pairing on both twists, irrespective of the moving term $J$.

The additional odd character $\chi_{b(U)}$ is independent of $\chi_b,\chi_3,\chi_p$ on $G_B$. Under the action on radicals of $\sigma-1$ it maps to $\chi_p$, whereas $\chi_b$ maps to $\chi_3$ and the last two map to zero. Hence $H$ is also uniform and independent of the readings used above. By $a(U)=2$, $\Omega_1,\Omega_2$ agree for $[3]=0$ and are distinct otherwise. Given (1), both are nonzero with probability
$$
 \tfrac13\cdot\tfrac23+\tfrac23\cdot\tfrac13=\tfrac49.
$$
Consequently the conditions (1), $H\ne0$ and $\Omega_1\Omega_2\ne0$ define a prime set of density $8/729$. For every such prime at least three of $E_{pr},E_{p^2r^2},E_{p^2r},E_{pr^2}$ have rank at most one. This follows by applying (12) to one pair and (2) to the other.

## 6. The prime 31 and the remaining limitation

At $r=31$ take $w=5\bmod31$ and $Q=-11w^2-301w-2033$, with norm $31$. One may use $z=Q$ in the test since $(Q)=P$ and $h=1\bmod3$. Direct reduction gives
$$
\begin{array}{c|ccc}
 &R&U&Q\\ \hline
(\iota(\sigma x),\iota(\sigma^2x))\bmod9&(7,4)&(2,4)&(7,4)\\
(\sigma x,\sigma^2x)\bmod31&(4,21)&(3,16)&(26,25)
\end{array}
$$
The two roots used for the second row are $10,17$ at the chosen prime. Thus $a(Q)=2$, $\ell(31)=1$, and $A_1=1,\ A_2=0$. At the chosen place $b(R)^{10}=5,\ 3^{10}=25,\ b(U)^{10}=5$ modulo $31$. Therefore $\Omega_1=0,\ \Omega_2\ne0$. The independent identity $b(U^2Q)=-1\bmod31$ gives $J=H\ne0$. Thus both curves of the $s=1$ pair already have rank at most one by (12). The $s=2$ pair has the fourth-level obstruction of the local draft.

As a check outside the old congruence class, $r=1039$ has $(1)$ and $z=29-w$ has norm $1039$ by direct substitution. Take $w=29\bmod1039$ so that the other roots are $669,342$ in $\sigma,\sigma^2$ order. Here $a(z)=1$ and $(A_1,A_2)=(0,2)$. The powers to exponent $346$ of $b(U),b(z),b(R),3$ reduce to $140,1,898,140$ respectively. Thus $\zeta^{\Omega_1},\zeta^{\Omega_2}$ reduce to $898,140$ and the residues for $\zeta^{sH+J}$ are $140,898$. Both first pairings are nonzero, so all four rational ranks are at most one already by (12). As a check of the place dependence, replacing $z$ by $\sigma^{-1}z$ and taking $w=669$ changes the two $A$ values to $(2,1)$ and the power of $b(R)$ to $1$. Taking $\sigma z$ and $w=342$ instead gives $(1,0)$ and $140$. The two final residues for $\Omega_s$ are unchanged throughout.

The sum alone cannot force a point on either prescribed twist. For a nonzero sum $C$ the two entries may both be $-C$ in $\mathbf F_3$. For sum zero they can also both be nonzero. Even if a particular third form vanishes, the argument places no general bound on the exponent of the remaining finite Tate–Shafarevich group or its divisible part. A simultaneous terminal point construction would need additional input.
