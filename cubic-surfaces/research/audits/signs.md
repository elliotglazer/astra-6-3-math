# Audit of the marked Selmer argument

## Scope and conclusion

This checks §§10.1–10.3 and 11 of the candidate cubic-surface proof, including formulas (31)–(35) and (38)–(39). I found no additional arithmetic hypothesis needed for the switches under the premises below. The two potentially delicate points are the sign of the connecting map for the second filtration and the use of readings *modulo the common local intersection*. The arguments below give direct checks of both. The affine prescriptions and the simultaneous ray constraint are compatible.

I take as inputs the following data.

* $K$ is a number field, $k=K(\mu_3)$ is quadratic over $K$, and $c$ is the nontrivial element of $\operatorname{Gal}(k/K)$. Write $\mathbb F=\mathbf F_3$.
* $C$ is a cyclic triple cover of a rational line with $d$ simple branch points of uniform weight, $6\mid d$. The second cyclic triple cover $\pi:Y\to D$ has $s\ge9$ simple branch points $Q_i$ of uniform weight, $s$ odd and $3\mid s$. Both covers and their scalar twists are defined over $K$ as $\mu_3$-covers. There is a point $p\in D(K)$. Initially both curves have points everywhere locally over $k$, and $p$ lifts to a degree-one class locally on $Y$ with the given norm.
* With $J_0=J(D)$ and $U=J_0[3]$, the branch labels, the symplectic module $U$ of dimension at least four and the thirds $3q_i=Q_i-p$ have the full simultaneous image (29) over $k$. In particular $\sum q_i=L|_D-(s/3)p$ for $3L|_D=\sum Q_i$. Over $K$ the other coset has multiplier $-1$ on $U$.
* The initial difference of the two signed Selmer dimensions for $C$ is odd, as required in (36). The final Cassels–Tate step assumes finiteness of the three-primary Tate–Shafarevich groups of the varieties to which it is applied.

The construction of these data, including the geometric monodromy and the separate parity argument in §10.4, lies outside this audit. I use local Tate duality for dual isogenies, Poitou–Tate duality with orthogonal local conditions, Chebotarev, ray class theory and the functoriality and nondegeneracy modulo divisible groups of the Cassels–Tate pairing.

## The two marks and the two filtrations

Write $\lambda=\rho-\rho^{-1}$ on the moving part, where $\rho$ generates the deck group. Then $\lambda^2=-3$ and $c$ negates $\lambda$. Put $J=J(Y)$, $B=\ker\pi_*$, $A=J/\pi^*J_0$. A nonzero geometric kernel of $\pi^*$ would contain a nontrivial line bundle of order three, since $\pi_*\pi^*=3$. Its connected étale cyclic cover would split after pullback to $Y$, so $\pi$ would factor through that cover. Equality of the two degrees contradicts ramification. Hence pullback is injective and duality gives connected $B$ and $A=B^\vee$. The restricted polarization $\psi:B\to A$ and the skew-adjoint map $\varphi:A\to B$ induced by $\lambda$ satisfy
$$
\varphi\psi=\lambda_B,\qquad \psi\varphi=\lambda_A,\qquad
\ker\psi=\pi^*U,\qquad c\psi c=\psi,\qquad c\varphi c=-\varphi .
$$

Set $M_j=\ker(\mathbb F^j\xrightarrow{\sum}\mathbb F)/\mathbb F\mathbf1$. Degree-zero differences of the ramification points $P_i$ above $Q_i$ give $T=\ker\varphi=M_s$. Triples are pullbacks. If a degree-zero combination becomes a pullback modulo a principal divisor, the function has invariant divisor and hence is a deck eigenfunction. Its valuations at the ramification points are constant modulo three by uniformity of the weights. The constant relation follows from the eigenfunction divisor. This gives an injection, and the sizes agree by $\dim B=2g(D)+s-2$, $\deg\lambda_B=3^{\dim B}$ and $\deg\psi=3^{2g(D)}$. The rational-base version gives $V=J(C)[\lambda]=M_d$.

For each cover the literal cocycle $g\mapsto[gP_1-P_1]$ has plus sign. For $C$ it maps to the class of $\operatorname{Pic}^1(C)$. For $Y$ use the fibre of the norm map on $\operatorname{Pic}^1(Y)$ over $p$, a $B$-torsor of class $\xi_p$. The point $P_1-\pi^*q_1$ has norm $p$. Its coboundary maps to the stated mark in $A$, since the pullback disappears there. Taking $P_1$ alone as an origin on this norm fibre would in general be incorrect. The initial local assumptions put both marks in the corresponding isogeny Selmer groups. Their nonvanishing follows from the group cohomology calculation below and injectivity of inflation.

Write $W=B[\lambda_B]$ and $W'=A[\lambda_A]$. Over $k$ there are exact sequences
$$
 0\longrightarrow U\longrightarrow W\xrightarrow{\psi}T\longrightarrow0,
 \qquad
 0\longrightarrow T\longrightarrow W'\xrightarrow{\varphi}U\longrightarrow0.
$$
They follow by taking preimages under the two isogenies. The quotient map of the second sequence reverses signs over $K$. All first kernels and both middle terms are fixed by the deck action, by $\rho-1=-\rho^{-1}\lambda$. Thus the coefficient modules persist on every twist.

For a degree-zero integral representative $a$, put
$$
 \ell(a)=\sum_i a_i P_i-\pi^*\sum_i a_i q_i .
$$
The norm is zero and $\lambda\ell(a)=0$. Changing $a$ by three times an integral difference changes $\ell$ by zero. For the diagonal relation take $\mathbf1-s e_j$. Its image is zero using $\sum P_i\sim\pi^*L|_D$, $3P_j=\pi^*Q_j$ and the specified sum of the $q_i$. Hence $\ell$ is a geometric linear splitting of the first sequence. If $Fq_i=q_{Fi}+b_{Fi}$, write $b(a)=\sum_i a_i b_i$. Then
$$
 F\ell(a)=\ell(Fa)-\pi^*b(Fa).
$$
In particular for $Fa=\epsilon a$, $\epsilon=\pm1$, the connecting class at $F^2$ is represented by $-(1+\epsilon F)b(a)$ modulo $(F^2-1)U$. This formula checks the sign on the affine contribution even when $a$ is fixed only after squaring.

## Local signs at an inert prime

At a fresh good prime away from three let $G$ denote upper Frobenius. Use superscripts for invariants, subscripts for coinvariants, and let $D_G:T^G\to U_G$ and $E_G:U^G\to T_G$ be the connecting maps. At an unramified twist the local Kummer conditions are unramified. On a ramified cubic twist the local three-primary point groups of $B,A$ are exactly $W^G,(W')^G$. Indeed old prime-to-residue-characteristic torsion is unramified and new inertia acts through a deck generator. The three-primary groups suffice to compute isogeny cokernels because the isogenies have inverse up to a power of three on the other parts.

For $\psi$, lift $x\in(W')^G$ to $y$ with $\psi y=x$. Then $\lambda_B y=\varphi x\in U$, so $3y=0$. The Kummer inertia reading is $\pm\varphi x$. Every element of $\ker E_G$ occurs in this way. Zero inertia requires $x\in T^G$, and division in $W$ gives exactly $\operatorname{im}D_G$ as the unramified intersection. The same argument for $\varphi$ exchanges the two sequences. For $C$ the new image is transverse. In particular the inertia images and intersections for the three groups are

| Kernel | Inertia image | Intersection with the unramified image |
|---|---|---|
| $U$ | $\ker E_G$ | $\operatorname{im}D_G$ |
| $T$ | $\ker D_G$ | $\operatorname{im}E_G$ |
| $V$ | $V^G$ | $0$ |

Suppose now the prime is inert, with lower Frobenius $F$ and $G=F^2$. For any of the modules $R$, the $\epsilon$-eigenspaces of $F$ on $R^G$ and $R_G$ have the same dimension. They identify respectively with the kernel and cokernel of $F-\epsilon$. This uses the coprime factors of $F^2-1$ and works for nonsemisimple $F$. In particular these dimensions on $U$ have a common value $d_*$ for the two signs, since its adjoint satisfies $F^\dagger=-F^{-1}$. Denote the two dimensions for $T,V$ by $t_\epsilon,v_\epsilon$ respectively. Let $e_\epsilon$ and $e'_\epsilon$ be the ranks of $D_G,E_G$ on the indicated source signs.

The $\lambda$-isogeny pairing makes $W,W'$ perfect duals with multiplier **plus** at $F$. The cyclotomic sign and the sign of the conjugated isogeny cancel. In particular the dimensions of the $\epsilon$-eigenspaces of $F$ on $W^G$ and $(W')^G$ are equal, by invariant–coinvariant duality. Computing them with the two exact sequences gives
$$
 d_*+t_\epsilon-e_\epsilon
   =t_\epsilon+d_*-e'_{-\epsilon}.
$$
Thus $e'_{-\epsilon}=e_\epsilon$. This also checks the unsigned equality of ranks at split primes by the same dimension calculation without signs.

An unramified class has the sign of its value. A tame inertia class has the opposite sign because lower Frobenius inverts cubic inertia. Consequently on $U$ the ranks transverse to the old conditions are $d_*-e_+$ and $d_*-e_-$ in the two signs. Adding back $e_+,e_-$ gives the original dimension $d_*$ on each. On $T$ the new plus dimension is $e_++t_--e_-$, and on $V$ it is $v_-$. The global changes in plus dimension minus minus dimension are therefore
$$
 \Delta_T=t_--t_++e_+-e_-,\qquad \Delta_C=v_--v_+ .
$$
Indeed the pairing on coefficients is alternating on $U$ and symmetric on $T,V$. The degree-one cup product reverses this symmetry. The local invariant pairing is preserved by $c$ on $U$ and negated on $T,V$, by the two isogeny signs. Thus $U$ has self-dual conditions separately in each sign. For $T,V$ the two signs give dual problems over $K$ by quadratic restriction and corestriction, and the difference formula of Poitou–Tate changes by precisely the plus local change. All fixed global and other local terms cancel. These arguments require no chosen unramified angular component of a ramified scalar.

## Why the reduction by the intersection gives the claimed drop

Let $L,L'$ be the old and new local conditions at the places being changed, and $R$ the image of global classes with these places relaxed and all other conditions fixed. By Poitou–Tate, $R=R^\perp$ in the local sum. For $U$ take a single sign. For a split $T$ or $V$ switch take both upper places together. Put $I=L\cap L'$. In $I^\perp/I$ let $\bar R=((R\cap I^\perp)+I)/I$. Since
$$
 (R\cap I^\perp)^\perp=R+I ,
$$
$\bar R$ is self-annihilating. More importantly,
$$
 (R\cap L)/(R\cap I)\simeq\bar R\cap(L/I)
$$
and likewise for $L'$. For surjectivity, any lift in $R\cap I^\perp$ of a vector in $L/I$ is already in $L$. The strict global kernel is unchanged. Thus dimension differences really can be computed in the reduced space.

In a reduced plane one needs a nonzero old reading **modulo $I$** to force $\bar R=L/I$. A nonzero reading inside $I$ would prove nothing. In the targeted $U$ sign below, $e_\epsilon=0$ and hence $I=0$ there. On the other sign the old and new conditions agree. At a split switch with one old line at each upper place, nonzero readings from both global signs at one place span both old lines together. In compatible coordinates the two vectors are $(a,a)$ and $(b,-b)$ with $ab\ne0$. The relaxed image equals this two-dimensional old space by self-annihilation. The two new lines are transverse to it, so each global sign drops by one.

## Simultaneous realization of the affine and Selmer readings

Write
$$
 \mathcal G=\operatorname{Hom}(\mathbb F^s/\mathbb F\mathbf1,U)
       \rtimes(S_d\times S_s\times\operatorname{Sp}(U)).
$$
The three modules $V,T,U$ are absolutely irreducible, pairwise inequivalent and have scalar endomorphisms. For $M_j$ the difference of a nonconstant vector and its transposition gives a nonzero root difference, and all root differences span. This proof works over any extension of $\mathbb F$. For $U$ use the symplectic transvections.

Here is a check of precisely which classes have to be excluded from the free choices. In the symmetric group case the permutation module has zero first cohomology by Shapiro, since a point stabilizer has no homomorphism to $\mathbb F$. The constant module has zero second cohomology. In a central extension by $\mathbb F$ every adjacent transposition has a unique involutive lift. The appropriate second or third power of the product of two such lifts is central and is inverted by either lift, hence is trivial. The Coxeter relations give a splitting. Now the augmentation and diagonal sequences, using $3\mid j$, give a single first class on $M_j$, the connecting class of a vector of sum one. It is exactly the marked class. On the symplectic factor the central minus kills first cohomology with coefficients in $U$.

The minus element need only be central in the **linear** symplectic factor. It acts by minus on the affine subgroup and trivially on $V,T$, so this subgroup has no equivariant maps to either. Equivariant maps to $U$ would correspond to fixed vectors of $\mathbb F^s/\mathbb F\mathbf1$ under $S_s$. A transposition displacing a representative by a constant has zero displacement by the coordinates it leaves untouched. The fixed space on the quotient is therefore zero. Inflation–restriction, including the other linear factors which contribute no classes, now gives
$$
 H^1(\mathcal G,V)=\mathbb F\eta_C,\qquad
 H^1(\mathcal G,T)=\mathbb F\eta_Y,\qquad H^1(\mathcal G,U)=0.
$$

At each stage choose sign bases of the current Selmer groups extending the two marks. Restrict all unmarked basis cocycles to the kernel of the full action through $\mathcal G$ over $k$. This is a homomorphism to a direct sum of copies of the three modules. Its image is the whole sum. Otherwise a nonzero equivariant quotient map to a simple constituent would kill the image, giving a nonzero linear combination within one module inflated from $\mathcal G$. This contradicts the displayed calculation and independence modulo the marks. The argument uses semisimplicity of this direct sum of simple modules, which holds even in characteristic dividing $|\mathcal G|$.

The plus and minus classes extend over $K$ with coefficients in the original module and its quadratic twist respectively. This follows from inflation–restriction for the degree-two extension. Therefore one may first prescribe a full linear and affine element over $K$ of the appropriate multiplier and then multiply by the preceding kernel to vary the cocycle values independently. At an inert prime the values at $F^2$ are $(1+\epsilon F)$ times the chosen values at $F$ for sign $\epsilon$. Modulo $F^2-1$ this reaches the entire prescribed sign because two is a unit. At a split prime use the values directly modulo $F-1$. Chebotarev gives conjugacy classes, which suffices since a choice of a prime above the lower prime realizes the chosen representative.

The condition on the principal scalar cannot simply be imposed by assuming disjointness from a ray class field. Instead, the full finite group just used has no quotient of order three. The two translation layers have zero coinvariants by the preceding actions, and the symmetric factors have no quotient of order three. The symplectic factor has none either. For independent orthogonal nonzero $x,y$ the product of transvections for $x+y,x-y$ with the same parameter equals the product of the squares of those for $x,y$. Conjugacy for fixed parameter kills their common class in any additive quotient of exponent three. Transvections generate, and the required orthogonal pair exists since $\dim U\ge4$. The quotient of order two from $k/K$ adds no quotient of order three.

Take a ray modulus sufficiently deep that congruence to one implies a local cube at every previous exceptional or ramified place. The intersection of the ray field with the finite field of readings has abelian group of order prime to three, since otherwise it would have a quotient of order three. The prescribed action on the intersection lifts to the prime-to-three part of the ray group. Choose a compatible prime by Chebotarev and let $m$ be the order of that ray action. A generator of its $m$-th ideal power congruent to one modulo the ray has valuation $m$ there and zero valuation elsewhere. Since $3\nmid m$, the cubic twist ramifies as required. Enlarge the modulus at every stage. Unramified good places retain their first conditions, and previously changed places are preserved by local cubes.

## Checking every switch

If the branch permutation has $o$ odd and $h$ even cycles and a fixed label, the two eigendimensions on $M_j$ are $o+h-2$ and $h$. For the plus eigenspace a displacement by a constant is zero at the fixed label. Impose augmentation and quotient by the diagonal. For the minus eigenspace adjust the representative by a constant, using that two is invertible, then use the alternating vectors of the even cycles. For type $(2,d-2)$ adding the two successive displacements on the length-two orbit gives zero, hence a constant displacement vanishes, and that cycle still gives a nonzero augmentation map. Thus the formula applies here too. This count does not require semisimplicity on long cycles.

As a finite check, I computed $\dim\ker(F-1)$, $\dim\ker(F+1)$ and $\dim\ker(F^2-1)$ on $M_j$ for all four first-branch cycle types at $d=6,12,\ldots,36$ and both second-branch types at $s=9,15,\ldots,39$. In all 36 tests the dimensions agreed with the count above and its sum. To reproduce the calculation, take the basis $e_i-e_j$ for $1\le i\le j-2$. For the permutation $\sigma$ the entry in row $h$, column $i$ is
$
 [\sigma(i)=h]-[\sigma(j)=h]-[\sigma(i)=j-1]+[\sigma(j)=j-1].
$
Compute the three nullities by row reduction modulo three. This checks examples with nontrivial three-parts as well as semisimple cases. The cycle argument proves the general count.

First take an inert prime with type $(1,d-1)$ on $C$, so $v_+=v_-=0$. On $U$ use one symplectic plane with eigenvalues $1,-1$, and on the others a block with characteristic polynomial $z^2+z-1$. Its determinant is $-1$ and it has neither indicated eigenvalue. On a plane determinant equals multiplier, so this gives a multiplier-minus element with $d_*=1$.

| Target on $U$ | Type on the second branch set | $(t_+,t_-)$ | $(e_+,e_-)$ | Transverse ranks on $U$ |
|---|---|---|---|---|
| Plus | $(1,s-1)$ | $(0,1)$ | $(0,1)$ | $(1,0)$ |
| Minus | $(1,1,s-2)$ | $(1,0)$ | $(1,0)$ | $(0,1)$ |

In the first row put opposite values of a nonzero minus eigenvector of $U$ at opposite parities on the even cycle. In the second row assign opposite values of a plus eigenvector at two labels other than the first where a nonzero plus branch vector differs. Such labels exist since a vector constant off the first label would, by augmentation, be constant everywhere. All other translations are zero. The translations sum to zero and the first label has translation zero. In both rows the contraction formula above doubles a nonzero matching eigenvector, nonzero also in the coinvariants as the chosen block is semisimple there. The $T$ condition is unchanged because the full invariant dimension is used up by the connecting rank. A chosen nonzero class of the target sign on $U$ can be assigned a nonzero reading. The intersection calculation removes exactly one dimension. Repetition kills $S_U$.

Next use inert primes with the same multiplier-minus blocks without $1,-1$ on all of $U$, so that $U^{F^2}=0$. Take zero translations. The independent options are

| First branch type | $\Delta_C$ | Second branch type | $\Delta_T$ |
|---|---|---|---|
| $(2,d-2)$ | $2$ | $(1,s-1)$ | $1$ |
| $(1,d-1)$ | $0$ | $(1,1,s-2)$ | $-1$ |
| $(1,1,1,d-3)$ | $-2$ | | |

For desired changes $2r$ and $b$ take a number of primes at least $\max(|r|,|b|)$ and congruent to $b$ modulo two. The zero first option fills unused positions. This reaches signed differences one and one because of (36). No control over the individual dimensions in this stage is necessary.

Finally use split primes with $-1$ on $U$, zero translations, type $(1,1,j-2)$ on the selected module and type $(1,j'-1)$ on the other. These give one invariant and none respectively. If the selected group exceeds its mark, difference one forces both an independent plus class and a nonzero minus class. The simultaneous readings and split calculation remove one dimension of each sign. The other two groups remain fixed. This proves (39) after finitely many changes.

All upper branch permutations used here have fixed labels, including the square of $(2,d-2)$. The fixed branch point is rational locally on the ramified twist, and the corresponding mark is locally zero. For $Y$ the chosen fixed label has translation zero, so its third is rational locally and the norm correction by pullback works. One may also use $U^G=0$ to obtain divisibility at an unramified good place. At the other unramified good primes include the finitely many small residue fields in the original exceptional list. The Weil bound and smooth lifting give points on both curves. Surjectivity of the norm on local Jacobians follows by Lang's theorem on the connected good kernel and smooth lifting, so a degree-one class can be adjusted to have norm $p$. The product of the chosen scalars thus preserves local solubility and both marks throughout.

## Passage from Selmer classes to divisors

For clarity, the kernel bound alone uses finiteness only at this final step. Let $H$ be a finite three-primary group with a perfect alternating pairing preserved by $c$ and an endomorphism $l$ skew-adjoint with $l^2=-3$, $cl=-lc$. If $\dim_\mathbb F H[l]\le1$ and $H\ne0$, the elementary divisors over $\mathbf Z_3[\sqrt{-3}]$ give a cyclic module of length $h$. Perfect alternation forces $h$ even. Lift an eigenvector modulo $l$ to a generator $x$ of that sign by averaging. The nonzero $l^{h-1}x$ has the opposite sign to $x$, so pairs trivially with $x$. It pairs trivially with $lH$ by skew-adjunction. This contradicts perfection.

For $C$ apply the argument to the finite three-primary Tate–Shafarevich group of its principally polarized Jacobian, using (39) and the Kummer sequence. For $Y$ the vanishing of $S_U$ gives injectivity of $\psi$ on the three-primary Tate–Shafarevich group of $B$. Perfect duality gives equality of its order with that for $A$, hence $\psi$ is an isomorphism there. The form $\langle x,\psi y\rangle_{\rm CT}$ is perfect and alternating at three, by symmetry of the polarization and Cassels–Tate duality. It is $c$-invariant and $\lambda_B$ is skew by $\lambda_B^\vee\psi=-\psi\lambda_B$. The $\lambda_B$-kernel injects under $\psi$ into the $\varphi$-kernel, of dimension at most one by (39). The same finite-group argument applies.

The torsor $\xi_p$ lies in this group. It is locally soluble and killed by three, since three times a geometric class in its fibre differs from $\pi^*p$ by an element of $B$. Thus both degree-one classes are rational over $k$. The Brauer obstruction to representation by an actual divisor vanishes at every completion by local solubility and hence globally by Brauer injectivity. This concludes the marked Selmer implication conditional on the data listed at the beginning. It gives no independent proof of the global geometric construction, (36), or the finiteness input.
