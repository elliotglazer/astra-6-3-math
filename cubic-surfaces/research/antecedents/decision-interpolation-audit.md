> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Independent audit of the primitive interpolation and descent

28 December 2026. Scope here is [exchange_deep.md, §§49–50 and 59](../alternative-endpoints/exchange_deep.md) and [twist_sieve.md, (114)–(119) and (51)–(52)](../alternative-endpoints/twist_sieve.md). References in parentheses use those notes' numbering. I get the conditional implication in §59, including the valuation and the final Weil–Châtelet argument. I found no need for uniform bounds on integral minors, sizes of raw arrays or the torsion of moving primitive varieties beyond the inputs below. The supply of hypotheses (1)–(3) at the beginning of §59, especially (175) simultaneously on a large enough family, is separate from this implication.

## 1. Quantifiers needed for this implication

Write $K\supset\mu_3$, $O=\mathbf Z_3[\sigma]$ with $\sigma=\zeta_3$, $v_\lambda(\lambda)=1$, $\lambda^2=-3$, $A$ the old variety with the integral Eisenstein action, $T=T_3 A$ and $M=T/\lambda$. All completions are at three. Use a **fixed** $K,A$ and marked $\eta\in\operatorname{Sel}_\lambda(A/K)$. If $\eta$ is already a first Kummer of a primary torsion point there is nothing to prove. Otherwise require its nonzero class modulo all such Kummers, automatic when arguing by contradiction to genuineness. The same residue identification $T/\lambda$ is used for all ordinary twists. A branch-dependent change of uniformizer identifying the primitive first kernel by a nonzero constant multiple is harmless for the unit reading.

The action here is an actual order-three automorphism over $K$. Sections 2 and 23 of [e8-stop.md](e8-stop.md) address this point. If $\sigma$ needs the indicated two-power isogeny, use the same integral model for the full construction, transporting all three-primary data by that isogeny. In the cyclic shift model the coefficient residue sends $u$ to $1$ and the old $O$-coefficient to its ordinary residue. The identification of the first kernel by division by $\pi$ has the same sign as division by $\lambda$. In particular a common first mark in these coefficient coordinates is what the normalization below requires. A claim only that each primitive variety has a one-dimensional free first image, with no identification of that image, would be insufficient.

For arbitrarily large $j$, put $n=m=3^j$. It suffices to have a family of labels long enough for the finite Ramsey number
$$
 R^{(m)}(2m-1\,;\,3^{n(2j+1)})
$$
after all preliminary thinnings. The meaning is the number for $m$-subsets with the specified count of colours. On this family the following hold simultaneously.

* One cyclic extension $L/K$ of degree $n$, one elementary scalar field $E/K$, disjoint, and $F=EL$. Good inertia away from three generates the two factors independently, with at least one full tower inertia where all scalars split. Scalar supports are separate from tower ramification. At the old bad places and over three both split. At every varying scalar support, $A$ is good, $M$ split and the additive tower Frobenius has three-adic valuation $0$ or $1$. The assumptions can be imposed for the full family before thinning. Retain the full field $F$ after thinning.
* Every active $m$-subset gives an old scalar twist of free $O$-rank one with first mark $\eta$ realized by a free generator modulo torsion. Require $d_i$ as in (114) of the sieve note, with $2j-d_i$ uniformly larger than $2a_j$ by an amount tending to infinity, where $a_j=\#\{l\le j:3^{l-1}\le16j+16\}$. In particular (175) with a fixed positive $c$ and a uniform additive constant suffices. The gain has to be on **all** the active subsets of the retained list or on a family already permitting the final selection. An individual favourable subset for each $j$ is insufficient.
* On both primitive orientations at each $l\le j$ with $e=3^{l-1}>16j+16$, all these twists have primitive rank one over $\Gamma=O[u]$, $u^e=\sigma^{\pm1}$, realized first mark, and primary group killed by $\pi=u-u^{-1}$. The proof only uses those levels. It does not use stability of norm lattices, a comparison of the mixed-product norm indices, or a primitive-rank bound at the short levels.

For the fixed-field conclusion the tower, support, number of labels, choice of readings and the soluble primitive generators may all change with $j$. The exponent of the old torsion in §6 below stays bounded by one fixed integer. The assumptions on separate good inertias imply disjointness if imposed on the compositum with the indicated generating property. They are stronger than just having many independent unramified Frobenius values.

## 2. Integral readings, torsion and restriction

All primary torsion of $A(F)$ is old. Indeed every specified generating inertia acts trivially on the old Tate representation by good reduction. This applies to the finite primary subgroup of $A(F)$ on which the quotient group acts, so generation gives the claim. The same argument gives $M^{G_F}=M^{G_E}=M^{G_K}$. An old class unramified at the indicated primes which vanishes on $G_F$ in cohomology inflates from a homomorphism of the product group to this trivial invariant module. Its inertia values vanish since these groups act trivially on $M$. The homomorphism is zero. Subtracting the old first Kummer of any old primary torsion point preserves the unramified property. Consequently $\eta$ remains independent of first torsion Kummers over $F$.

For a Tate lattice $T'$ over a discrete valuation ring $R$ and the Galois group in use, the saturated integral coboundaries are the differentials
$$
    D=\{d v:v\in T'\otimes_R\operatorname{Frac}(R),\
                                  d v\text{ has integral values}\}.
$$
The rational space has finite dimension and finitely many evaluations separate a basis, so this lattice is finite free. It is saturated in the product of the integral evaluation modules: if all values are divisible by the uniformizer then one divides the rational primitive by that uniformizer. Its residual image consists exactly of coboundaries and first Kummers of rational primary torsion, since $v\bmod T'$ is an invariant torsion point. In particular a basis of $D$ is independent modulo the uniformizer on the product. A finite set of coordinate evaluations already witnesses this, including the additional independent marked vector when desired. Indeed the kernel intersection on a finite-dimensional residual space is attained by a finite subcollection. The corresponding unit minor gives an integral projection onto $D$ and a row killing $D$ with unit value on the mark. Divisibility of **all** integral rows killing $D$ implies divisibility after subtracting that projection, because the remaining coordinates themselves are such rows. On point Kummers this detects divisibility modulo point torsion, by the finite Kummer sequence.

Apply this to $T$ on $G_F$ to choose the single $O$-row $\ell_0$ with value one modulo $\lambda$ on $\eta$, before choosing the final Ramsey subset. For each primitive level the literal Tate lattice on $G_F$ is $T\otimes_O\Gamma$. Its saturated differentials are $D_F\otimes_O\Gamma$, as is seen by taking the coordinates of a rational primitive in an integral $O$-basis of $\Gamma$. The same row is therefore integral and annihilates that saturation, with the same unit residual reading. Here reduction modulo $\pi$ on coefficients is ordinary reduction modulo $\lambda$ followed by $u\mapsto1$.

On $G_E$ alone the primitive action is common to all the scalar indices. At the full tower inertia over $E$ the old representation is unramified and the tower displacement is $\pi$ times a unit. Thus a rational primitive of an integral differential has denominator at most $\pi$. Its residue numerator belongs to $M^{G_E}=M^{G_K}$, which shows that its differential is integral over $K$ for every one of the scalar twists. Hence the saturated coboundaries over $K$ restrict **onto** the common ones over $E$. Restriction on these lattices is also injective by the same inertia, which has no invariant rational Tate vectors. The primitive primary torsion over $E$ and $K$ is killed by $\pi$, and a nonzero first Kummer of that torsion has nonzero inertia reading, directly by dividing the torsion by $\pi$. The mark is unramified, so independent. Take the remaining dual-coordinate readings of this common saturation on $G_E$ by a unit minor.

This use of two fields is material. Saturation over $G_F$ can be larger than the restriction of the primitive saturation from $G_E$, since the tower has become trivial there. It is the single normalizing row that is taken on $G_F$. The other dual-coordinate readings in the solver are taken on $G_E$. No equality of the two saturation lattices under this restriction is needed.

## 3. Uniformity of the precision solver

For a fixed primitive branch and a finite selected index set $I$, write $X_i$ for an integral primitive point cocycle. Normalize by $\ell_0(X_i)=1$ and zero in the remaining common readings on $G_E$. This is possible since the first marked point has unit first reading and hence generates the free rank-one $\Gamma$-module. Subtracting any saturated differential only changes a torsion point and the literal coboundary. The integral cochains representing global points are exactly the span of $X_i$ and the saturated differentials, by the Kummer sequence and the rank hypothesis. Their readings give integral coordinates.

Take the global and local equations $\mathcal D_i$ in §49.3. A literal cocycle with Kummer local classes at finite level can be computed by linear tests on cochains.

* At places with identical local action and twist data the same equations apply. The submodule of integral local point cocycles is finite free and saturated in the product of their coordinate evaluations. Finiteness follows from local point completion and the Tate lattice. For saturation, a divisible coordinate tuple can be divided continuously when all values are divisible, the cocycle equations remain true by torsion-freeness, and the quotient by point classes injects into the torsion-free Tate module of the local Weil–Châtelet group. A finite unit minor projects off this lattice as in §2. Every literal finite-level Kummer cocycle lifts to an integral one by lifting the point and correcting its coboundary. Thus these fixed equations work at every finite precision as well.
* At good places away from three with both actions unramified, point Kummers equal unramified classes. This is the usual finite-field Kummer calculation after reduction, the formal subgroup being uniquely three-divisible. One can impose literal zero on inertia, independent of the varying unramified twist.
* At an exceptional scalar support with $\nu_3(\Theta(F_q))=h\in\{0,1\}$, put $c=3^h$. Then $R_i(F_q)-1$ is $\pi^c$ times an invertible matrix. Both the old displacement and the ordinary scalar displacement have valuation at least $e$, and the tower displacement has valuation $c<e$. A local Kummer through any precision is equivalent, on cocycles, to
$$
   X(\tau)=(\sigma^{\beta_i(\tau)}-1)(R_i(F_q)-1)^{-1}X(F_q)
$$
at that precision. Indeed with any integral lift of the Frobenius value, the right inverse gives a rational Tate primitive whose inertia differential is integral as $e>c$. Its entire differential is integral, and modulo the lattice it represents an invariant primary torsion point. The two readings determine a cocycle: wild and prime-to-three tame inertia in the scalar kernel give zero readings by their orders. Conversely all local completed points here are torsion and give these readings. Changing a lift of the Frobenius value at precision $l$ changes the right side by an element of $\pi^{l+e-c}$ or higher. The same formula covers the indices unramified at that place.

The kernel precision estimate costs precisely the stated primary exponent bound. If $\mathcal D_i X=0\bmod\pi^l$ and the normalizing and other readings vanish, then for $l>1$ its projection to $l-1$ is a Kummer by the exponent-one hypothesis. Indeed the induced map on the corresponding primary groups multiplies by $\pi$. Choose an integral point cochain lifting the projection literally, using an integral coboundary if necessary. Its coordinate readings vanish modulo $\pi^{l-1}$, hence the integral cochain is itself divisible through that length. This proves the required estimate.

Let $Z$ be the saturation of the span of the differences $X_i-X_{i_0}$. A finite rationally independent evaluation minor embeds it in a finite free lattice. It is therefore finite free, and its primitive elements form a compact set. No such element has every $\mathcal D_{i_0}$ coordinate zero modulo $\pi^2$ by the estimate and saturation. Finitely many coordinates witness this simultaneously. The Smith elementary divisors of that finite matrix have exponents at most one, since a larger one would give such a primitive vector. This gives the left inverse $L$ on $Z$ with $\pi L$ integral, extended by the same finitely many coordinates on the entire target. There is no growth of the denominator with $|I|$. The number or choice of evaluated coordinates need not be bounded. For exponent $a$ in §49 the identical argument uses $\pi^{a+1}$ and costs $a$.

In particular one should perform the construction with $\ell_0$ from the outset. An arbitrary subsequent division by a tuple of units need not preserve a character-order estimate with the original denominator. The direct normalization in §59 avoids that issue.

## 4. Polynomial Fourier readings and the precision independent of the list size

Use the integral cyclic shift model on a power of the old variety. With the primitive action on coefficients $u^{-1}$ on a generator $g$, the completed point
$$
                      \sum_{v=0}^{n-1}u^v g^{-v}Y_i
$$
is invariant, since applying $g$ to the old translates multiplies the sum by $u$. This is an integral point over $K$ on the primitive twist, by flatness of completion in the finite invariant equations. Its coordinates over $L$ use an ordinary integral $O$-basis of $\Gamma$ and the same cyclic shift matrix as on Tate modules. The Kummer map on the product commutes with these integral coordinate operations and restriction. In particular the two readings on $G_F$ give precisely $f_i(u)$ and $z_i(u)$ of (176). No isogeny projection from a primitive quotient, inverse different or choice of a rational eigenbasis is involved. Rank one and normalization give
$$
                             z_i(u)=f_i(u)\ell(X_i)
$$
even if the primitive projection vanishes. At one the corresponding identity is $z_i(1)=f_i(1)\ell(P_i)/\ell_0(P_i)$. Here $v_\lambda f_i(1)=d_i$ since the norm generator realizes the index and $\ell_0(P_i)$ is a unit. The orientation of $g$ merely interchanges the chosen branches.

In the equations of §3 a varying scalar character gives tuples in the character order $R_I=\operatorname{im}(O[H]\to O^I)$, $H=\operatorname{Gal}(E/K)$. For each inverse at the exceptional places expand around the scalar-zero Frobenius. Each successive factor uses a numerator of valuation at least $e$ and a denominator of valuation at most three in $\pi$ units. The initial inertia difference has the same bound. After subtracting the base-index value at each order, every term of total order $k\ge1$ belongs to $\pi^{-3k}(\Gamma\otimes R_I)$ with pointwise valuation at least $k(e-3)$, in integral cochain coordinates. The global differential differences obey the same bound. Every application of the left inverse costs at most one and there are at most $k$ applications at total order $k$. Substitution into
$$
                    X_i=X_{i_0}-L(\mathcal D_i-\mathcal D_{i_0})X_i
$$
is valid on the actual differences and converges since $e>4$. Thus at order $k$, every common integral reading has tuple in
$$
           \pi^{-4k}(\Gamma\otimes R_I),\qquad
                     v_\lambda\ge k(1-4/e)\quad\text{pointwise}.
$$
The expansion follows by induction since $\pi L$ uses only fixed integral linear combinations of coordinates. All products of tuple coefficients remain in the order before the indicated powers of $\pi$ are removed. This proves the required estimate without first replacing it by a bound for the entire order. The latter would bring in the number of labels.

The number of possible polynomials $f_i\bmod\lambda^{2j+1}$ of degree at most $n-1$ is at most $3^{n(2j+1)}$ because the coefficients are in the fixed ring $O$. This holds even though $F$ and $\ell_0$ were chosen on the long list. Ramsey selection therefore permits $2m-1$ labels with common colour on the $m$-subsets. The common valuation $d$ is determined by that colour since $d_i\le 2j$ by norming an old generator. The normalizing field and the cyclic generator can be kept fixed.

For any $m$-subset character $\chi_i$ and fixed $a\in H$, the weighting by $\chi_i(a)-1$ summed over these subsets is divisible by $\lambda^{2j+1}$ on every element of $R_I$. On a character tuple generator it is a difference of two elementary symmetric sums. In the expansion about all entries equal to one the constant cancels. For $1\le k\le m$ the coefficient is $\binom{2m-1-k}{m-k}$, with three-adic valuation $j-v_3(k)$. Indeed the valuation of the numerator in the falling-factorial ratio is $j+v_3((k-1)!)$ and that of the denominator is $v_3(k!)$. The original $\binom{2m-1}m$ is a unit by the same formula at $k=m$. This proves the claimed divisibility since $k-2v_3(k)\ge1$.

At $k\le4j+4$ the weighted valuation is at least $2j+1-4k/e>2j$. At larger $k$ the pointwise estimate alone exceeds $2j$. All sums are nonarchimedean, so their sizes do not erode these inequalities. Replacing $f_i(u)$ by a common value costs no loss below $2j+1$ since the primitive readings are integral. This proves (179) for both orientations at every retained level, with the same old polynomial $P$ for all branch tests.

## 5. Root count and descent of divisibility

For any integral polynomial $P$ over $O$ with $P(1)\ne0$, if $v_\lambda P(u)>v_\lambda P(1)$ then one factor of $P(1+Z)$ has a root $\rho$ with $v_\lambda(\rho-(u-1))>v_\lambda(\rho)$. In particular $v_\lambda(\rho)=1/e$. The ramification index of its field over $\operatorname{Frac}(O)$ is divisible by $e$, so this accounts for at least $e$ roots counted with multiplicity in that ball. All conjugates stay there since $u^\gamma/u$ is of order dividing $e$ and its nonzero displacement has valuation at least $3/e$. The two orientation balls are disjoint, since the ratio across the orientations has exact order $3^l$, and different levels give distinct valuations. Each branch therefore contributes at least one to $v_\lambda P(1)$. The leading coefficient plus the negative root valuations contribute a nonnegative amount by multiplicativity of the Gauss norm for integral polynomials. This proves (180), with the zero polynomial and $P(1)=0$ cases automatic.

The normalized sum of the old generators with coefficient $\binom{2m-1}{m}^{-1}$ has the common marked first free reduction. Indeed after restriction to $E$ their Kummer classes at the first level coincide under the scalar trivializations. The normalizing units are one modulo $\lambda$ in the common residue convention. Changing the chosen trivialization by a root of unity leaves this first reduction unchanged. For every integral reading $\ell$ killing the saturated differentials, (180) gives valuation at least
$$
                              b=2(j-a_j)-d
$$
on every Galois difference of the normalized sum, after replacing the values $f_i(1)$ by the common representative and dividing by it. The same colour and the same sum work for **every** such $\ell$. No second Ramsey selection is made. The common unit minor argument of §2 gives divisibility by $\lambda^b$ in the free completed point group over $F$.

To descend that divisibility to $E$, any dividing point has torsion differences under $\operatorname{Gal}(F/E)$. At a good generating tower inertia away from three these differences have zero reduction. This also holds for completed points by extending reduction to the primary subgroup of the finite residue group. Primary torsion injects there, so the differences vanish. Invariants in the completed point group are precisely the completion of the invariant points by flatness. This proves the asserted divisibility over $E$.

## 6. The actual Weil–Châtelet conclusion

The old class $\xi=\bar\eta$ restricts to zero over $E$. Write $B=A(E)\otimes\mathbf Z_3$, $\Lambda=B/B_{\rm tors}$ and choose $t_0$ with $\lambda^{t_0} B_{\rm tors}=0$. This exponent depends only on the original field and variety by §2. The image of $\xi$ in $H^1(H,\Lambda)$ is up to sign the connecting image of the common first reduction $w$ for multiplication by $\lambda$. One may use a representative in $A(E)$ of the first reduction before passage to the free quotient. Choose a division $Q$ matching the restriction of $\eta$ by changing $Q$ by a first torsion vector if necessary. Subtracting $dQ$ gives a cocycle factoring through $H$ with values in $A(E)$ whose $\lambda$ multiple is the negative coboundary of $\lambda Q$. This gives the stated boundary in the free lattice. Passage between $H^1(H,B)$ and $H^1(H,A(E))$ is exact since the latter is finite three-primary and the finite group calculation commutes with flat completion.

If $w$ lifts invariantly modulo $\lambda^b$, its boundary in $H^1(H,\Lambda)$ is $\lambda^{b-1}$ times the boundary for $\lambda^b$. The obstruction to lifting this latter boundary to $H^1(H,B)$ lies in $H^2(H,B_{\rm tors})$ and is killed by $\lambda^{t_0}$. Consequently
$$
                   \xi=\lambda^{b-1-t_0}\gamma+\xi_T
$$
for a class $\gamma$ in the restriction kernel and $\xi_T$ in the image of the primary torsion cohomology. At every place the decomposition group of **$E/K$**, not of $F/K$, has order at most nine. It is trivial over three and at complex places. Elsewhere its tame inertia and its cyclic unramified quotient each have order at most three. Hence $\lambda^4\gamma$ is locally zero by restriction and corestriction. For $b\ge5+t_0$ this implies that $\xi_T$ is locally trivial. It is represented by a homomorphism to old torsion. At each generating good inertia its values are local point coboundaries, reducing to zero. Reduction is injective on that torsion, so $\xi_T=0$. Therefore
$$
                     \xi\in\lambda^{b-5-t_0}\Sha(A/K).
$$
Since $a_j=O(\log j)$, inequality (175) forces this exponent to grow without bound. For a fixed old variety with finite primary group the mark is then genuine.

## 7. Ancillary checks

* The binary version (114)–(119) in the sieve note also follows with its stated estimates. A complete alternating sum of a character tuple times $\chi_i(h)-1$ on the punctured cube is the difference of two products of $m$ factors divisible by $\lambda$. The omitted origin has zero contribution. Thus the stated branch valuation $>m-1$ and the same root count give (117). Selection by finite unions is legitimate under the full original cube hypothesis, uniform norm bound and interpolation on the chosen subcube. Equation (119) is a **sufficient condition** and does not establish that supply. The single-weight version avoids the need for the full Boolean cube.
* The independent stability calculation in §49.1–2 also checks under the explicitly stated stability hypotheses. The multi-level quotient is $O$-free, its coinvariants have length $2bs_C$ by the determinant of $g-1$, and the full norm surjects to the stated quotient of the free norm lattice of that same length. This gives (112) by Nakayama and rank. On a primitive orientation the complementary polynomial has valuation $2e-d$, and multiplication by the two full complementary factors gives the reverse inclusion of valuation $2e$, as claimed. For maps factoring through the stated stable list, the single-isogeny matrix in (65) of [e8-stop.md](e8-stop.md) is equivalent to a unit block and a $\lambda$ block, using $\lambda\notin(\lambda,g-1)^2$. The primitive determinant valuation is therefore $e$ times the full norm index, and passing from these free quotients to actual primitive point projections changes it by the difference of the two cokernel lengths, giving (115). The mixed-lattice inclusions (118) follow from the common integral reading on one side and the saturated inverse image of point Kummers on the other. Their finite index comparison gives (119) under its further numerical bound. None of this stable-list input enters the direct argument in §§1–6 above.

As a check of how the assumptions fit together, [xu_reciprocity.md, §63](xu_reciprocity.md) states the choice of the old axis and $W_s$ before $j$ and the list size. It gives the ordinary marked line and the primitive calculation from conductor $27$ for tower Frobenius values $1,3$. The additional switches in [exchange_deep.md, §58](../alternative-endpoints/exchange_deep.md) use tower value $1$, with the same local places for all branches, and claim to preserve those calculations. On those stated conclusions there is no need to redo the axis choices after Ramsey selection. The numerical implication (174) to (175) uses $c=(2-38\delta)/(47+38C)>0$ with fixed $\delta,C$ and bounded additive errors before selection. The assertions about the controls, ranks and estimate (174) in those earlier sections are inputs here.

The interpolation proof therefore has no remaining loss depending on the family size. The arithmetic supply of (175) with the primitive and ordinary rank hypotheses, actual field compatibility and the same old marked pencil is essential. This audit does not prove the supply or independently certify the assumed finiteness input.

## 8. Stronger estimate using the character differences at every order

The argument admits a fixed loss of **two levels**, in place of $a_j$. This is useful if the estimates preceding (175) are weakened. Keep §59 hypotheses (1) and (3), including both primitive orientations for $l\ge3$, and the old scalar rank and mark assumptions of (2). For the norm hypothesis it suffices that
$$
                         2j-\max_i d_i\longrightarrow\infty
$$
on lists long enough for the same final selection. No fixed linear gain is needed.

Here are details. In the order $R_I$ set
$$
 \mathfrak m=(\lambda,\chi(h)-1:h\in H),\qquad
 W_a(q)=\sum_{i\in I}(\chi_i(a)-1)q_i .
$$
The notation $\chi(h)$ means the entire tuple. For $k\ge0$ one has
$$
 W_a(\mathfrak m^k)\subseteq\lambda^{2j+\rho(k)}O,\qquad
 \rho(k)=\min_{1\le t\le m}
                \left(\max(t,k+1)-2v_3(t)\right).
 \tag{A}
$$
To prove this it suffices to use the additive generators
$$
 \lambda^{k-v}\chi(h_*)\prod_{s=1}^v(\chi(h_s)-1),
                     \qquad 0\le v\le k .
$$
Include $h_0=a$ for the extra factor from $W_a$. Expand the product by inclusion and exclusion on $B\subseteq\{0,\ldots,v\}$. The unweighted sum for a term is the elementary symmetric sum of degree $m$ in the $2m-1$ entries
$$
        \gamma_{r,*}\prod_{s\in B}\gamma_{r,s},
       \qquad \gamma_{r,s}=\sigma^{\beta_r(h_s)}
$$
and likewise for $*$. On expansion about one, the term of degree $t$ has coefficient $\binom{2m-1-t}{m-t}$ as in (178). The constant term cancels. For a fixed set of $t$ rows expand
$$
  \prod_{r\text{ chosen}}\left(\gamma_{r,*}\prod_{s\in B}\gamma_{r,s}-1\right)
$$
in the deviations $\gamma_{r,s}-1$, treating occurrences separately even if some arguments are equal. Every monomial uses at least one deviation per row. In the alternating sum over $B$, only monomials involving every one of the $v+1$ indexed columns survive, since a missing column cancels by toggling its membership in $B$. Thus these monomials have at least $\max(t,v+1)$ factors divisible by $\lambda$. With the scalar $\lambda^{k-v}$ this gives at least $\max(t,k+1)$ factors. The valuation of the binomial coefficient from §4 proves (A).

In fact
$$
                \rho(k)>4k/9\qquad(k\ge0).
$$
For $t\ne3$ one has $4v_3(t)\le t$, since $3^c\ge4c$ for $c\ge2$ and the first positive valuation occurs next at $6$ after omitting $3$. Thus the term is at least $(k+1)/2$. For $t=3$ and $k\ge3$ the same lower bound holds, and for $k=0,1,2$ the term is $1>4k/9$.

Now retain the factors in the Neumann expansion of §4. A term of total order $k$ belongs to the smaller lattice
$$
                \pi^{-4k}\big(\Gamma\otimes_O\mathfrak m^k\big).
 \tag{B}
$$
Indeed a global differential difference has one scalar character difference. At a variable local place the term with $r$ successive Frobenius corrections has $r$ Frobenius character differences and one inertia character difference. The matrix factors after extracting the $r+1$ inverse losses are fixed integral matrices common to all indices. Subtracting its value at $i_0$ retains this containment because the subtracted constant has a numerator in $\lambda^{r+1}O$ times common integral coefficients. This also covers a zero character. In each substitution the fixed operator $\pi L$ is integral and multiplies by no index-dependent coefficients. The orders of the factors therefore add and (B) follows. The pointwise convergence is unchanged since $e-4>0$ for $l\ge3$.

Combining (A) and (B), the weighted reading of that term has $\lambda$-valuation at least
$$
             2j+\rho(k)-4k/e>2j\qquad(e\ge9).
$$
The sum retains this strict inequality by discreteness in each fixed branch. The common-colour error in (179) is still divisible by $\lambda^{2j+1}$. Hence (179) holds on every branch of conductor at least $27$ and the root count yields $v_\lambda P(1)\ge2j-4$. The rest of §§5–6 now gives
$$
               b=2j-4-d,\qquad
               \xi\in\lambda^{2j-d-9-t_0}\Sha(A/K)
 \quad\text{if }2j-d\ge9+t_0 .
$$
In particular, given any upper bound $\lambda^{t_A}$ on the exponent of the old primary group, a single selected list with $2j-d\ge9+t_0+t_A$ suffices. Finiteness alone suffices for a contradiction along unbounded gains. This argument removes the logarithmic loss but still requires an unbounded gain in the norm valuation or a bound meeting the displayed finite criterion.
