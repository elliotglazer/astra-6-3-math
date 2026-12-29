> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Moving the field in the scalar A case

26 December 2026. Working note on the earlier working archive. The inputs from the manuscript are paper/aone.tex, paper/primary.tex, the signed graph and the Kummer comparisons cited there. The companion calculations are continuation/C18/two-points.md, paired-terminal.md, one-prime.md and result.md, C14/scalar-audit.md, C29/mordell.md and result.md, and the ledger C30/result.md §3.

## 1. Conclusion and scope

If the working field can change, one can obtain a genuine additive point and a genuine odd point on a **single new scalar** with specified ordered local comparisons and just **one new prime** of scalar ramification. The field degree can be prime to three. The proof uses ray class primes and a polynomial resultant. It needs no Schinzel hypothesis.

In the mixed graph with one removable negative place and no private rows, one can keep both Selmer dimension differences and the old first classes modulo the necessary torsion replacement. The old first graph is a direct summand. The extra first classes are uncontrolled. In fact the same type of local and numerical data permits arbitrarily many extra additive Selmer classes. This does not repair aone:mixed or prove solubility of the original surface.

### The mark and a fixed parameter

Let $k$ be the working field, of degree prime to three over the rational field, and $K/k$ finite of degree $n$ prime to three. If $t=c^3t_0$ for $t_0\in k^\times$, scaling $X,Y$ by $c^2,c^3$ identifies the scalar models $Y^2=X^3+t^2$. The cube root ambiguity acts trivially on the first kernel. If an old first class becomes genuinely Kummer over $K$, corestriction of the lift gives a point with old first class multiplied by $n$. This multiplier is invertible on the first kernel. Hence no old missing genuine direction can be supplied this way. The same proof applies to the fivefold mark, or directly to its image as a torsor, and uses no normality.

For $t$ genuinely over $K$, the mark still restricts because the deck action fixes the branch lines. The ambient fivefold and higher Kummer modules generally change. Taking $N_{K/k}t$ gives no corresponding norm of points into the old fivefold. A lift of the actual mark on one $K$-twist suffices by the Fano argument and surface descent in C18/result.md. The two ordered scalar points alone give no such lift. The points in C29/mordell.md live on a fixed scalar, and the reciprocal comparison in xu-descent.tex concerns finite levels on specific twists. Neither transports genuine points to an arbitrary new scalar.

## 2. A necessary norm condition

Use additive characters with coefficients $\mathbf F_3$ and odd characters with coefficients $\mathbf F_3(\chi)=\mu_3$. Suppose an old additive character $x$ must be locally Kummer on the new scalar. At every good finite $v\nmid3$ where $x_v$ is unramified nonzero one necessarily has

$$
                       v(N_{K/k}t)=0\pmod3 .                    \tag{1}
$$

Exclude the fixed bad places for the coefficient normalization. At $w\mid v$ with scalar order prime to three, the first Kummer space after adjoining $\zeta_3$ is the ramified torsion line. For instance on $y(y+m)=x^3$ compare valuations of $y,m$ in the descent function $[y]$. If $v(y)<v(m)$ then $1+m/y$ is a cube and $2[y]=0$. If $v(y)>v(m)$ then $[y]=-[m]$. Equality requires cancellation in $y+m$ and gives $[y]=[m]$. The torsion values give the same line. Hence the unramified character must vanish at $w$, since the sign extension has degree at most two. But $x_w$ reads $f_w x(\operatorname{Frob}_v)$ on Frobenius. Each term $f_wv_w(t)$ vanishes modulo three. This proves (1) even for varying $K$ of arbitrary degree.

A good pointed site fixes an affine centre only if $\alpha=0$ by the top coordinate of aone:action and then $\beta=0$ by the middle coordinate. Conversely both zero suffice. Thus adding pointed sites after any base change cannot provide new nonzero old slopes.

For a chosen norm of the form $N_{K/k}t=c F(u)$ modulo cubes, with $F$ the paired form below and $c$ fixed, (1) imposes a density obstruction. Let $J$ be the cyclic cubic of $\alpha$, $L$ the nonnormal pure cubic of $y$, and $\beta$ additive independent of $\alpha$. The normal closure of $LJ$ together with the cubic of $\beta$ has group $S_3\times C_3\times C_3$. At primes splitting the first two factors but detecting $\beta$, the paired form splits into nine distinct linear factors. Vectors reducing to a smooth point of just one line and transverse modulo $v^2$ have $v(F(u))=1$, a forbidden density $\gg1/Nv$. Chebotarev and CRT over growing finite sets therefore give natural density zero in integral coordinate boxes, including any fixed open congruence restrictions. This remains true if $K$ depends on $u$. The average coefficient of $1/Nv$ in the forbidden local density is $9(2/54)+3(6/54)=2/3$ by counting fixed lines for identity and transposition in $S_3$ with $\alpha=0,\beta\ne0$. This leaves selected specializations open.

At a generic paired branch the residue constant field is a conjugate of $LJ$, where $\beta$ is still nonzero. A generically finite cover of degree prime to three cannot remove this obstruction by pulling back the same scalar. Above a branch the sum of $e_i f_i$ equals the degree, leaving a term prime to three preserving both the ramified scalar and nonzero residual $\beta$. If three independent constant classes $\alpha,\beta,y$ must all be locally Kummer at each ramified branch of a parameter curve, its residue field must contain the two cyclic cubics and a root of the pure cubic. Its degree is thus a multiple of 27.

## 3. A moving-field lemma

Assume $\chi\ne1$ over $k$, $\alpha,y$ nonzero of the indicated signs and $\alpha\cup y=0$. Use the signed construction of C18/two-points.md, including the ordering of the difference division. Its parameter and scalar are

$$
               F(u)=c\,N_{M/k}\ell(u),\qquad M=LJ,
               \qquad [M:k]=9,                                \tag{2}
$$

with $\ell$ the linear form on the ternary space there. The nine geometric factors are pairwise nonproportional. The two actual points have first classes $y,\alpha$ on the two scalar grades. Their ordered divisions $Q,R$ transform by the respective translations on the positive group. For $R$ one must use the lift $\tilde q_*[u]$ in that note. Approximating the point alone could lose its prescribed second letter. The construction supplies regular local targets after small divisible translations, up to compatible scalar scaling.

Let $S$ contain primes over $2,3$, all residue cardinalities at most nine, all old bad places for (2), curves, graph and characters, and all prescribed old finite tests. Choose $u_0$ integral away from $S$ sufficiently close to prescribed regular local parameters, with $F(u_0)\ne0$. Choose $u_1$ integral away from $S$ with $F(u_1)$ a unit wherever $v\notin S$ divides $F(u_0)$. CRT and the degree bound permit this. Avoid the proper closed conditions under which

$$
                         G(T)=F(u_0+Tu_1)                       \tag{3}
$$

has vanishing leading coefficient or coincident roots. Each pair of linear factors gives a proper condition since the two forms are nonproportional and both nonzero on $u_0$. The roots form one orbit of length nine, so $G$ is irreducible and a root $\theta$ generates $M$. Outside $S$ it is locally integral and primitive. At an extra finite place outside $S$ one can choose $T_v$ with $G(T_v)$ a unit by the cardinality bound.

**Lemma.** Fix $n\ge10$ prime to three. At $v\in S$ prescribe degree-$n$ local separable algebras by giving degree-$n$ separable polynomials $P_v$ and open root neighborhoods avoiding the exceptional values in (3). Prescribe any archimedean signatures by separable polynomials avoiding the branches. Assume the finite targets for the scalar and points come from (3) on these neighborhoods. Select either cyclotomic sign. Then there is an irreducible degree-$n$ polynomial $P$ over $k$ with the required local behavior such that for

$$
                   K=k[T]/P,\qquad t=G(T\bmod P),
$$

there is exactly one new place of order prime to three outside $S$. It has order one, the selected sign and absolute residue degree one. Its prime below on $k$ is unramified in $K$. The extension can be made disjoint from preassigned finite Galois data.

**Proof.** Enlarge the finite controls to $S'$ by including the leading coefficient, discriminant, denominators and index data for (3) and the order generated by $\theta$. At added places choose distinct local roots close to $T_v$ with $G(T_v)$ a unit. Add an auxiliary large good place, unramified in the fixed Galois data, with $G(0)$ a unit. Use $P_v=T^n-\pi_v$ there. Its roots give unit values of $G$ and the Eisenstein condition is open. Total ramification here implies disjointness since every subfield of $K$ is totally ramified here as well.

Prescribe $\kappa\in M^\times$ arbitrarily close to $P_v(\theta)$ at all finite controls. Require its ideal outside $S'$ to be one large prime $\mathfrak q$ of absolute degree one, optionally times a fixed auxiliary prime cubed. Indeed take an arbitrary approximation $\kappa_0$ and the part $I$ of its ideal away from the controls. Use a ray modulus sufficiently deep over the controls, including all real places and the conductor of $M(\zeta_3)/M$. Choose $\mathfrak b$ outside the controls of negative sign, possible since $[M:k]$ is odd. Choose $\mathfrak q$ in the ray class of $I\mathfrak b^{-3\epsilon}$ with $\epsilon=0$ or $1$. These choices have opposite signs. A generator of $\mathfrak q\mathfrak b^{3\epsilon}/I$ close to one at the controls supplies the multiplier of $\kappa_0$. Chebotarev supplies arbitrarily large primes in this class of absolute degree one. Write $q$ for the prime of $k$ under $\mathfrak q$, away from the prime under $\mathfrak b$.

To arrange signatures multiply $\kappa$ by $a^3$ with $a\in M^\times$ near one at all finite controls and over $q$, and close at infinity to chosen cube roots of $P_v(\theta)/\kappa$. This is weak approximation. Put $\kappa'=\kappa a^3$. Every new order away from the controls and $\mathfrak q$ is divisible by three, possibly negative.

Let $B$ have degree below nine with $B(\theta)=\kappa'$. Use

$$
                         P=B+G H,\qquad \deg H\le n-9.          \tag{4}
$$

Monicity is unnecessary. At all controlled finite or infinite places, polynomial division gives targets of $H$ for which $P$ is close to the prescribed $P_v$, since the remainders modulo $G$ are close. Degree and root conditions persist by openness.

At $q$ the remainder $B$ is integral. Exactly one residual geometric root of $G$ is also a root of $B$, the rational root belonging to $\mathfrak q$. Take $H$ integral there so $P$ has degree $n$ and is squarefree modulo $q$. Varying $d$ in $H=T^{n-9}+d$ works. A repeated root off $G$ gives a critical point of $B/G+T^{n-9}$, whose derivative is nonzero because of its simple poles at the other roots of $G$. There are boundedly many forbidden $d$, including at most one for the common root. Choose $q$ sufficiently large at the outset. Hensel lifting gives a unique degree-one place with $G$ nonunit, of order exactly one by $v_{\mathfrak q}(P(\theta))=1$ and the simple derivative. All other factors give units. The local algebra is unramified.

At further places where $B$ is nonintegral or some order of $\kappa'$ is nonzero, all these latter orders are multiples of three. Take $H$ sufficiently close to the constant $\pi_v^{-3m}$ for large $m$. A bounded root of $P$ satisfies $G(T)=-B(T)/H(T)$ and approaches a root of $G$ as $m$ grows. Near that root the valuation of $B$ is that of the corresponding nonzero conjugate of $\kappa'$. Consequently the valuation of $G(T)$ is a multiple of three. An unbounded root gives $9v(T)$ since the leading coefficient of $G$ is a unit. These statements persist in open coefficient neighborhoods.

Finally approximate $H$ at all targets, integral everywhere else except over one fresh large rational prime $b$ unramified in $k$. Require $b^3H\equiv1\bmod b$ coefficientwise there. The finite targets on the numerators of $b^3H$ give cosets of a fixed fractional ideal prime to $b$. Adding the congruences at $b$ gives, after division by $b^3$, the spacing of a fixed lattice scaled by $b^{-2}$ in the archimedean vector space. Thus the infinite conditions can also be met. Over $b$ each bounded root must reduce to a root of $G$, where $B$ is a unit, giving valuation three for $G(T)$ in the base normalization. At all remaining good places a bounded root cannot have $G$ nonunit because $B$ is a unit at every reduction of a root of $G$. Unbounded roots always give valuation divisible by nine. This covers a nonunit leading coefficient of $P$ as well.

The identity behind the construction is

$$
       N_{K/k}G(T\bmod P)=(-1)^{9n}
          \frac{\operatorname{lc}(G)^n}{\operatorname{lc}(P)^9}
                       N_{M/k} P(\theta).
$$

The individual root checks are needed because the total norm alone could conceal several unwanted places.


## 4. A balanced schedule and the trace splitting

Assume the signed mixed configuration of aone:zerogroups with $j=0$ over $k$, the stated local comparisons and the auxiliary switches already done. Thus the old first groups are

$$
\begin{array}{ll}
 A_E(k)=\langle\alpha,\beta\rangle,&
 B_E(k)=\langle\tau_0,y\rangle,\\
 A_P(k)=\langle t_f^0,t_g^0,v_*\rangle,&
 B_P(k)=\langle t_e^0,(0,g\alpha),w\rangle,
\end{array}
$$

where $\tau_0$ is the torsion digit on the old scalar $t_0$, $v_*=(0,gy)$ and $w=(h,g\beta)$. Both indices $d_E=\dim A_E-\dim B_E$ and $d_B=\dim B_P-\dim A_P$ are zero. Assume a removable old negative tame place $r$ with good normalized action and $\alpha=\beta=y=h=\rho=b=0$ locally, old $\tau_0$ ramified and zero local comparisons as in C18/one-prime.md. Here $b$ denotes the old odd action entry. Use the fixed initial frame. At a nonsplit place vanishing of an odd local class means cohomological vanishing. Cochain calculations can be made on the sign field and transferred with division by two as in aone.tex.

At each old finite $v\ne r$ use the old scalar and both ordered targets. At $r$ use the good replacement and sufficiently divisible points giving zero comparisons. Choose these targets in $u_0$ before (3). C18/two-points.md gives the common scalar frame and actual ordered divisions, fixing the second letters $Y,Z$. The possible last shift in $W$ by a multiple of scalar torsion is absorbed by the $g$ torsion at split places and vanishes in the required sign projection at nonsplit places. This uses actual old local point data, not merely formal cochains.

### A schedule with one retained copy

For each $v\in S$ choose a finite extension $D_v/k_v$ containing the sign field, splitting the line field and all needed fixed characters, and killing the restrictions of **both full local groups** $H^1(k_v,\mathbf F_3)$ and $H^1(k_v,\mu_3)$. These groups are finite. Include the splitting fields of the fixed normalized cochains for the tests below and all roots of $G$. Take $n=1+N\ge10$ with $N$ divisible by six and every $[D_v:k_v]$. Use one original completion with the indicated target and $N/[D_v:k_v]$ copies of $D_v$. At an old real place take one real continuation and $N/2$ complex ones. At a complex place use complex continuations.

The supplementary copies can take the old scalar cube class, now trivial, with zero marked comparisons through the required precision. Indeed on the geometric curve $s^3=G(T)$ the ordered divisions, transported to the constant curve by scaling with $s^{-1}$, extend to morphisms at every simple branch by properness. Their values lie in the deck-fixed kernel. The two labels run through the nine possibilities because the positive Galois group translates them independently by $y,\alpha$ and there are nine simple branches. Compare C18/nine-branch.md. Enlarge $D_v$ to contain the field of definition of the ordered maps before choosing $N$. Near the branch labeled $(0,0)$ take $s$ arbitrarily small in $D_v^\times$, using the simple derivative to solve $G(T)=s^3$. Both scaled divisions tend to the origin and are arbitrarily divisible to any prescribed finite depth by openness of the isogenies. The conditions on $T$ are open. Distinct close primitive $T$'s generating $D_v$ realize the repeated factors since proper intermediate fields have empty interior. At three this uses closeness to the origin, without assuming invertibility of three on the formal kernel.

Choose $q$ negative in §3. Denote its unique scalar-ramified place on $K$ by $w_q$, and the new torsion digit by $\tau$. For any additive character $x$ over $k$ unramified away from $S$, reciprocity with $N_{K/k}(t/t_0)$ gives

$$
        x(\operatorname{Frob}_q)=v_r(t_0)\,x(\operatorname{Frob}_r) .  \tag{5}
$$

Indeed the ratio is a cube at all original copies except $r$ and all supplementary copies. At $r$ an additive character is unramified since the place is negative tame, and the ratio has order $-v_r(t_0)$. The total order at $q$ is one modulo three. Other contributions vanish. Thus $\alpha,\beta$ vanish at $q$, killing the lines and mark there. The old odd unramified data there vanish in local cohomology since the sign is negative.

The first isogeny Selmer index formula in paper/tamebalance.tex has constant term one in both indices. Split-sign fillers away from three contribute zero to both. At three each contributes $[D_v:\mathbf Q_3]/2$ and $3[D_v:\mathbf Q_3]/2$ respectively by the differential and the square relation. At real places the local indices in order $E,P$ are $-1,-2$, at complex places $-1,-3$. The supplementary complex contributions cancel the supplementary terms over three. Changing the original $r$ from ramified to good adds one to each index, and the new negative $w_q$ subtracts one from each. Thus

$$
                         d_E(K)=d_B(K)=0.                       \tag{6}
$$

### Exact trace decompositions

The local corestriction from each $D_v$ on either first coefficient group is zero by adjointness to the opposite restriction, which was killed. Both old additive scalar classes restrict into $A_E(K,t)$ by (5). Conversely the corestriction of every new additive scalar class meets all old local conditions except possibly at $r$. At $q$ there is no additive ramification since the ramified negative condition is zero and every other factor is good. Pair the trace with the old global odd torsion $\tau_0$. All other local terms vanish, and at $r$ the old torsion spans the odd group. Reciprocity gives the required zero value at $r$.

For an odd scalar class subtract the unique multiple of $\tau$ killing its value at $w_q$. Its trace then satisfies all old odd conditions and vanishes at $r$ since the new original $r$ is good and negative. This cuts out exactly the span of $y$ in the old group, and $y$ survives restriction. Hence

$$
\begin{aligned}
 A_E(K,t)&=\operatorname{res}A_E(k,t_0)\oplus U_A,\\
 B_E(K,t)&=\langle\tau,\operatorname{res}y\rangle\oplus U_B,\qquad
 \dim U_A=\dim U_B.                                             \tag{7}
\end{aligned}
$$

Here $U_A$ is the kernel of trace in $A_E(K,t)$ and $U_B$ the kernel of trace in the subspace vanishing at $w_q$. The splitting uses $\operatorname{cor}\operatorname{res}=n$ prime to three. The dimension equality uses (6). Both displayed old odd directions are genuine by torsion and the ordered point. The restriction of $\alpha$ is genuine by the second ordered point.

For the threefold first rows subtract the two new torsion rows $t_f,t_g$ on grade $A$ to kill the odd plane at $w_q$, and subtract $t_e$ on grade $B$ to kill its odd middle there. These normalizations are unique by the full ramified odd condition at that negative line-split prime. The trace then meets all old conditions except possibly at $r$, where the new good copy contributes only additive coordinates. Pair with the opposite old torsion rows, which span the full complementary odd coordinates at $r$ since $\alpha=\rho=0$ and $\tau_0$ ramifies there. Reciprocity forces the remaining trace at $r$ to vanish. The normalized trace thus lands in the old group with the old torsion coordinates absent, as detected at $r$. All other displayed old rows survive restriction by (5), their vanishing at $r$, and the filler choices. Therefore

$$
\begin{aligned}
 A_P(K,t)&=\langle t_f,t_g,\operatorname{res}v_*\rangle\oplus V_A,\\
 B_P(K,t)&=\langle t_e,\operatorname{res}(0,g\alpha),
                                  \operatorname{res}w\rangle\oplus V_B,\\
                   \dim V_A&=\dim V_B.                          \tag{8}
\end{aligned}
$$

Here $V_i$ is the kernel of trace on the subspace vanishing at $w_q$. All trace maps in (7) and (8) concern the common **first** coefficient spaces only.

A simpler schedule takes $n$ copies of every old finite and real place and removes all $n$ copies of the negative $r$. In (5) the right side then acquires a multiplier $n$. Replication alone gives $(1-n,1-n)$, the removals add $(n,n)$ and the one new negative place subtracts $(1,1)$. The trace arguments apply to the sum of traces with no implication of separate vanishing at the individual old copies.

## 5. The old middle tests

Assume the old hypotheses for aone:gauge, including the prior switches giving the zero old $\beta$ test and nonzero mixed charge. With one original copy, aone:beta is unchanged. The old constant primitive can be used since $C_0$ depends on unchanged $y,\alpha,\beta,\rho,b$ with the scalar separate. At $r$ the $\beta$-terms are zero and the fixed primitive is unchanged. At $w_q$ the primitive is unramified and $\beta=0$. On the fillers the fixed cochains are killed. The mixed charge aone:mixedcharge is unchanged since it is tested against $h,\beta$, both zero on sign restriction at $r,q$. At unchanged old places use common frame transport and ordered second letters. Elsewhere use unramified continuations. Pure replication multiplies these sums by $n$.

For old $\mu\in\mathcal U$, the old pure middle at $r$ is full odd, so $\mu(r)=0$ and $\mu(q)=0$ by (5). Its restriction lies in the new $\mathcal U$. The old $\alpha$ test is the torsion test. For remaining old tests modulo $\alpha,\beta$, assume the choices of $a,b'$ and primitives in aone:gauge exist as in paper/aone.tex lines 363–406 and 462–492, with

$$
          dz_\mu=\mu\cup\beta+a\cup\alpha+b'\cup y .
$$

Use representatives with $y$ the affine character of sheet zero. On $G_M$ the last two terms vanish. The reading of $z_\mu$ on relative Frobenius over $M$ above $q$ is conjugacy invariant over $M$ because $\mu(q)=\beta(q)=0$. It can be varied independently for a basis of old tests modulo $\alpha,\beta$. The positive group over $M$ kills $y,\alpha$ and leaves the old independent additive classes modulo $\alpha$ independent by the signs. Commute a positive element dual to $\beta$ with positive elements dual to those $\mu$. The displayed differential reads the corresponding alternating tensor, giving each independent change. The commutators have trivial image in the abelian ray quotient over $M$, preserve elementary readings and preserve sign. This uses Chebotarev in a finite extension over $M$ containing the old cochains and ray field before selecting the prime and polynomial. One may verify (5) first for one prime in this ray class and then vary by those commutators.

At the new prime $\alpha=\beta=0$. The first odd class vanishes, and $Z$ is zero since the additive local scalar group is zero. The possible odd $Y$ in the gauge has a fixed torsion coefficient for the chosen branch. Indeed the ordered division $R$ of the additive point on the constant curve over $s^3=G(T)$ takes some fixed value $jT_1$ in the first kernel at $\theta$. Outside finitely many excluded primes the map and branch value have this same reduction. The unique root near $\theta$ at $\mathfrak q$ gives this reduction, so $R-jT$ lies in the good formal kernel after scaling. Division by $\lambda$ is unique there away from three, giving compatible signed descent of the division. Thus $Y$ over zero is $j\tau$ up to convention. Its contribution with $a$ is unchanged by the commutators. Only the reading in $z_\mu\cup\tau$ varies, with nonzero coefficient by the new valuation one. The gauge is invariant under the common frame at retained old places, and uses the fixed divisible targets at $r$. This pays the descended middle tests subject to the stated old choices. It gives no Chebotarev choice for characters defined only after constructing $K$.

## 6. Unbounded extra classes despite the local and numerical data

Here is a barrier to deducing exact first spaces from this kind of schedule. For any $m$ first construct a multiquadratic extension $F/k$ splitting completely at the old controls and at infinity, with $m$ independent everywhere unramified additive characters of $F$ split at the old controls and of trace zero to $k$.

Use $m$ cubic polynomials $X^3-3X-b_i$. Near $b_0=286/343$ the three roots stay distinct and split at the specified places since the original roots are $13/7,-2/7,-11/7$. At a new large place impose $v(b_i-2)=1$, giving new quadratic discriminant ramification by $\operatorname{disc}=27(4-b_i^2)$. Choose this place unramified in all previous Galois data. At another good place force irreducibility in reduction by taking $b_i$ outside the image of $X^3-3X$, which takes the same value at $1,-2$ and hence misses some residue. Arrange integrality off the old set except for a further auxiliary large rational prime $\ell$ unramified in $k$, with $\ell^3 b_i$ a unit at every place above $\ell$. For instance require $\ell^3b_i\equiv1\bmod\ell$ there. The lattice argument of §3 supplies all finite and infinite approximations simultaneously. The roots are unramified at the denominators by scaling $X$ by $\ell^{-1}$, giving separable reduction $X^3-\text{unit}$. At an integral prime away from $2,3$ no triple root is possible by differentiation. Thus inertia fixes at least one root and has order at most two.

Each splitting field has group $S_3$ and is disjoint from the previous joint data since every nontrivial Galois quotient would include its new ramified quadratic field. Take $F$ to be the compositum of these quadratic resolvents. The remaining cyclic cubic extensions over $F$ are independent, everywhere unramified and split at the controls. The corresponding characters have trace zero since conjugation by the respective quadratic involution negates them.

Apply §3 over $F$ with the replicated schedule, reproducing every original completion and replacing all copies of $r$ by good ones. Choose one negative $q$. Over $k$ the total degree is $2^m n$ prime to three and the replicated index calculation still gives $(0,0)$. Each of the $m$ extra characters vanishes at $q$ by reciprocity over $F$ against the norm of $t/t_0$, because it is unramified everywhere and split at every old control. It therefore lies in the new additive first Selmer space. The characters remain independent by prime-to-three restriction, and have trace zero to $k$. At the scalar-ramified place the local additive value is zero, as required. This proves unboundedness for moving degrees under these replicated local conditions, retaining the genuine ordered directions and balanced indices. It makes no assertion that every choice of the field has extra classes.

## 7. The outstanding implication

The old additive plane contains a genuine nonzero direction, but a second one is not yet established on this final twist. The parity argument of C14/scalar-audit.md works if $U_A=U_B=0$. Then the opposite first group is exhausted by genuine classes, and the additive first kernel on finite Sha has even dimension at most one, hence zero. With nontrivial complements (7), the same inference is unavailable. The threefold also has the extra groups (8) and possibly extra middle tests. Normalized trace-zero classes vanish individually at the retained old copies in the one-copy schedule because the fillers have zero local trace. This gives no general control on their higher lifts or cross pairings on the new scalar.

A possible further target is orthogonality of the trace-zero pieces to every relevant old obstruction, or construction of a field with sufficiently small extra pieces. Neither is proved. In particular the first-kernel splitting does not extend formally to higher layers where the scalar shear has changed. The argument establishes no full marked lift, no counterexample to surface solubility and no unconditional decision procedure.
