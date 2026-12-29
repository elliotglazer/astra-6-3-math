# Quadratic descent, scalar changes and the final pairing

Reviewed SHA-256 **b6e97998924b554ed69f6d3f9883384ed989e177dad0d63dea098a87bff3241f**.

**Scope.** I checked §§10.3–11.4, following the place in (20), the image in (29), the ordinary scalar action in (30), and the maps in (31)–(33) through the argument. I take the existence of the geometric objects and the stated arithmetic image as hypotheses. I do not reprove the construction in §§1–9, the two formal inputs, or the later decision procedures.

**Verdict.** I found no required correction to this part. There are three distinct actions to track. The ramified quadratic change of ground field makes the two close roots rational. The involution used for signs is the cyclotomic involution over the resulting field. Finally the scalar changes are cubic twists defined over that lower field. The resulting local sign in (37) and the invariant global pairing in §11.4 are consistent.

## Testing the scalar descent

Write $\epsilon$ for the cyclotomic character modulo three and $c$ for the nonidentity element of $\operatorname{Gal}(k/K)$. For a scalar $u\in K^\times$, choose $\alpha^3=u$ and put $g\alpha/\alpha=\zeta^{a(g)}$. In geometric coordinates the twisted operation is $g_u=\rho^{a(g)}g$ up to replacing $a$ by $-a$ according to the identification. Both conventions give
$$
a(gh)=a(g)+\epsilon(g)a(h),\qquad
g_u\rho g_u^{-1}=\rho^{\epsilon(g)},\qquad
(g_u)^2=g^2\quad\text{if }\epsilon(g)=-1.
$$
In particular a lift of $c$ need not square to the identity on geometric points. Its square acts by an inner action in upper-field cohomology. The last identity rules out an extra deck factor on squaring lower Frobenius at an inert place.

The polarizations and norm maps descend because the deck maps preserve the Jacobian polarizations and the quotient map. The maps $\lambda,\varphi$ change sign under $c$ and $\psi$ is fixed. Each module in (33) is fixed pointwise by the deck action, since $\lambda=\rho(1-\rho)$ on the moving parts. Branch labels and the thirds on $J_0$ do not acquire new translations from $u$. For a boundary with $\lambda Z=P$ the transported representative $gZ-Z$ is the boundary for $-cP$, so $c\partial(P)=-\partial(cP)$. The analogous statement holds for $\varphi$. The images are stable. A branch mark has plus sign because changing the origin from $P_1$ to $cP_1$ changes the cocycle by a coboundary. This comparison uses $u\in K^\times$ at every step.

## The exceptional contribution

Use $K_0,k_0$ for the fields just before §10.4. The place selected by the simple local zero in §7.5 has completion $E$ as in (20). The auxiliary point fields of §§8–9 effect no further change to that completion. Write $\gamma$ for the unit in (20), distinct from the symbol for the involution. Set
$$
r^2=\gamma\varpi,\quad E'=E(r),\quad M=E'(\mu_3),\quad
\sigma^3=r,\quad L=M(\sigma).
$$
The first extension is ramified quadratic. The residue size remains $q\equiv-1\bmod 3$ with residue characteristic greater than three. Thus $M/E'$ is unramified quadratic and $L/M$ is totally tamely ramified of degree three. Lower Frobenius for $E'$ fixes $r$ and may be lifted to fix $\sigma$. The involution interchanging $r$ and $-r$ would interchange the two roots. It does not represent $c$.

For completeness, in the node chart $a=t-b_0$, $ab=r$ one has $y^3=a^2w$ with $w=d_0(1-b^2)G(b_0+a)$ a unit. Adjoin $A=a/y$ and $B=\sigma/A$. Then
$$
A^3=a/w,\qquad B^3=bw,\qquad AB=\sigma,\qquad y=A^2w.
$$
Removing a cube root of the unit étale locally gives the regular node and a single preimage over the joining point. The remaining branch points are simple on their components, with infinity unramified on the main component. The main normalization has genus $d-3$ and the tail has genus one by counting the tame branch points. Their sum is the generic genus $d-2$.

The reduced fibre has two multiplicity-one components meeting at one separating node. Its degree-zero Picard group is the product of the two Jacobians, since the gluing scalar is absorbed by rescaling on one component. For this regular proper flat curve over a discrete valuation ring with perfect residue field, the identity component of the Néron model is given by relative degree-zero Picard theory. [Raynaud, Théorèmes 8.1.4 and 8.2.1](https://www.numdam.org/item/PMIHES_1970__38__27_0.pdf#page=41) The proper identity component and its finitely many translates give proper special fibre. Hence the Jacobian has good reduction over $L$, and reduction identifies all geometric $3^n$-torsion with the product on the special fibre. [Serre–Tate, Theorem 1 and Lemmas 2–3](https://wstein.org/papers/bib/Serre-Tate-Good_Reduction_of_Abelian_Varieties.pdf#page=5) Normalization, the action on the two components and restriction of line bundles are functorial under the semilinear descent maps. This gives the integral comparison needed to divide points, without asserting that the generic Jacobian is a product.

For $\tau\sigma=\zeta\sigma$, inertia fixes the main coordinates and rotates the tail coordinate $y/\sigma^2$ on points by $\zeta^2$. On the elliptic factor its fixed three-primary group is precisely the order-three $\lambda$-kernel. The difference of the two points over $x=\pm1$ is nonzero, since otherwise a genus-one curve would map to a line with degree one. The ratio $(x-1)/(x+1)$ shows it is killed by three. These points are rational over the residue field of $E'$ and their difference is the specialization of a multidegree-zero divisor supported on the tail. Thus the line is plus on points. It is the entire upper local three-primary group on this factor and its $\lambda$-Kummer is a **minus** line. Its contribution to (37) is $0-1$.

On the main factor all three-power torsion is unramified. Local Kummers can be computed on invariant three-primary torsion since a local open pro-residue-characteristic subgroup is uniquely three-divisible and has finite index. Division on the main factor stays unramified. Kernel and cokernel of $\lambda$ on the finite invariant torsion have equal size, giving the full unramified condition. For its first kernel $V_0$, the plus part of $V_0/(F^2-1)V_0$ has dimension $\dim\ker(F-1\mid V_0)$ by coprimality of the two polynomial factors and rank-nullity. Thus the main contribution is zero, even for nonsemisimple Frobenius.

## Global parity and the comparison formula

Take $K/K_0$ quadratic with completion $E'$ at the selected place, split at all other exceptional places for $C$, at three and at infinity. A further odd good prime unramified in the finite Galois field of (29) and $k_0$ can be assigned odd valuation in the defining square class. Simultaneous approximation of these open local square classes gives the extension, with disjointness forced by the last ramification. Thus $k=Kk_0$ is quadratic over $K$ and retains (29). The other places above the prime from §7.3 contribute either as split exceptional places or as good places.

For $M_0=V,T$ its ordinary self-duality comes from the symmetric coefficient pairing. Its Cartier dual over $K$ is $M_0\otimes\epsilon$. Transport by $c$ negates the upper local cup form because the isogeny changes sign, whereas local invariants commute with transport. Dual isogeny Kummers annihilate one another exactly, also above three. [Česnavičius, Proposition B.1](https://www.math.uni-bonn.de/people/kestutis/selmer-growth.pdf#page=17) Restriction identifies the two lower Selmer problems with the respective upper signs. Restriction multiplies local invariants by two, summing the two copies at split places. Thus these are dual conditions.

With $h^0$ denoting ordinary invariants and $D_v^+$ the descended plus condition, the exact signed difference is
$$
\dim S^+-\dim S^-=
h^0(K,M_0)-h^0(K,M_0^D)
+\sum_v(\dim D_v^+-h^0(K_v,M_0)).
$$
One check is to take a finite exceptional set containing the archimedean places, three, module ramification and all modified places. Let $a$ be the dimension of global degree-one cohomology unramified outside this set, $b$ the dimension of the dual strict kernel, and $H$ the sum of the local degree-one groups there. Orthogonal localization images give the difference as $a-b+\sum_v\dim D_v^+-\dim H$ on this finite set. The final degree-two terms give $h^2_S=b+\sum_{v\text{ finite in }S}h^2_v-h^0(K,M_0^D)$. Substitution of the Euler characteristics gives the formula above by the product formula, with ordinary $h^0$ even at infinity. [Milne, Arithmetic Duality Theorems, I.4.10](https://www.jmilne.org/math/Books/ADTnot.pdf#page=64), [I.2.8](https://www.jmilne.org/math/Books/ADTnot.pdf#page=39), [I.5.1](https://www.jmilne.org/math/Books/ADTnot.pdf#page=75)

For $V$ both global invariant terms vanish already on restriction to the full symmetric image. Good places away from three contribute zero, including the auxiliary ramified prime. All old exceptional terms other than the selected one occur twice. This leaves a single odd term $-1$, proving (36). Later scalar changes keep this place locally split as scalars and leave the two modules and their lower actions unchanged. Only the change of the plus local dimension enters (35).

## Realizing the simultaneous changes

In (33), the $W,W'$ pairing for $\lambda_B$ has ordinary multiplier one over $K$. Its two minus signs come from the cyclotomic action and the negation of the isogeny. The quotient $W'/T$ has action $U\otimes\epsilon$. For $G=F^2$ and $\delta=\pm1$, the $G$-invariant and $G$-coinvariant spaces have equal dimensions in each sign. Ordinary duality and (33) therefore give
$$
d_*+t_\delta-e_\delta
=\dim(W^G)_\delta=\dim((W')^G)_\delta
=t_\delta+d_*-\operatorname{rank}(E_G\mid U^G_{-\delta}).
$$
The equality of the two $U$ dimensions follows from the multiplier-minus pairing. Inertia evaluation reverses sign because lower Frobenius acts by inversion on cubic tame inertia. The unramified intersections for $U,T$ have dimensions $e_\delta$ in sign $\delta$, from $\operatorname{im}D_G$ and $\operatorname{im}E_G$ respectively. Their inertia images have dimensions $d_*-e_\delta$ and $t_{-\delta}-e_{-\delta}$ by the two kernel descriptions in §10.2. For $V$ there is zero intersection and inertia dimension $v_{-\delta}$. This gives (34) and (35).

To test (38) directly, a cocycle on $S_j$ with values in $M_j$ takes an adjacent transposition into its minus line, spanned by the corresponding coordinate difference. Choose a vector $w$ in the full permutation module with those successive differences. The cocycle is $[(g-1)w]$ since it agrees on generators. It is a coboundary exactly when $\sum_iw_i=0$, as a displacement by constants under transpositions must vanish on untouched coordinates. This gives exactly the mark. Any nonconstant augmentation vector generates all root differences over any scalar extension. The symplectic natural module is likewise absolutely irreducible by transvections, and the central minus kills its first cohomology on the linear factor. The translation subgroup of (29) has no equivariant map to a branch module by that minus. Maps to $U$ would give invariant vectors in $\mathbf F_3^s/\mathbf F_3\mathbf1$, excluded by the same untouched-coordinate argument.

Consequently the simultaneous restrictions of all unmarked basis cocycles to the kernel of (29) surject onto the sum of their coefficient modules. A proper image would have a nonzero simple quotient of its cokernel, giving a scalar relation modulo the marks by the distinct simple types. This permits independent readings at a chosen lower lift, since this kernel lies in the upper Galois group. A sign-$\delta$ extension has value $(1+\delta F)z(F)$ at $F^2$ for an inert place. In coinvariants this is twice the requested projection. At a split place one prescribes a value at one upper prime only.

The two translation layers have zero coinvariants. The symmetric groups have no three-quotient and the transvection identity of §11.1 kills every transvection in the abelianization because two independent orthogonal directions exist. The index-two enlargement cannot add a quotient of order three. Thus the intersection of the joint field with the lower ray field has degree prime to three. A compatible lift in the prime-to-three part of the ray group has order $m$ prime to three. Qualitative Chebotarev on the compositum gives the specified class, and a prime above the selected prime gives the chosen representative. The ray property makes the $m$-th ideal power principal with generator congruent to one to the required depths. [Serre, §2.1, Théorème 1](https://www.numdam.org/item/PMIHES_1981__54__123_0.pdf#page=10), [Kopp–Lagarias, Theorem 1.3](https://arxiv.org/pdf/2212.09177#page=4) Depth greater than twice the valuation of three suffices by Hensel. The fresh valuation stays $m$ in every upper completion there. No angular unit or independent second scalar is needed.

Each listed permutation has a cycle of length prime to three, so a constant displacement sums to zero on that cycle only if it is zero. For $o$ odd and $h$ even cycles, the plus dimension is $o+h-2$ and the minus dimension is $h$. The latter follows by subtracting a constant to give a genuine minus representative. In particular the two-cycle in the first row below suffices even without a lower fixed label.

| Lower type | Plus | Minus | Number of cycles after squaring | Uncorrected change |
| --- | --- | --- | --- | --- |
| $(2,d-2)$ | 0 | 2 | 4 | 2 |
| $(1,d-1)$ | 0 | 0 | 2 | 0 |
| $(1,1,1,d-3)$ | 2 | 0 | 4 | $-2$ |
| $(1,s-1)$ | 0 | 1 | 3 | 1 |
| $(1,1,s-2)$ | 1 | 0 | 3 | $-1$ |

Every square fixes a label. For the first elimination the one distinguished $U$ plane has eigenvalues $1,-1$. The other companion blocks have determinant $-1$ and neither eigenvalue. With the indexing in (29), for $Fa=\delta a$ in $T$ the corrected lift of §10.2 gives
$$
D_G(a)=-\left[(1+\delta F)\sum_i a_i b_i(F)\right]\in U_G .
$$
The index permutation in the second translation moves onto $a$ as $F^{-1}$, and constants disappear. For $(1,s-1)$ the alternating vector contracts with opposite minus translations at consecutive positions to twice a nonzero minus eigenvector. For $(1,1,s-2)$ take $a=e_2-e_1$ and opposite plus translations at 2 and on the long cycle. The matching projection doubles a nonzero coinvariant in each case. Keeping the translation at 1 zero fixes its third. The whole $T$ condition is common. The transverse $U$ ranks are $(1,0)$ and $(0,1)$ respectively.

The relaxed image is self-annihilating by Poitou–Tate. Indeed imposing unchanged conditions $D_2=D_2^\perp$ amounts to intersecting the full localization image $R=R^\perp$ with $H_1\oplus D_2$ and projecting onto the changing space $H_1$. Taking orthogonals gives the same projection. On $U$ the form is preserved by $c$, so this works separately in each sign. More generally reduction by a common intersection $I$ replaces the relaxed image $P$ by $((P\cap I^\perp)+I)/I$, again self-annihilating. The dimensions of the old and new intersections each decrease by $\dim(P\cap I)$. In this application the selected sign has $I=0$ and a nonzero old reading, forcing the relaxed line to equal the old line. Hence each step removes one dimension.

With companion blocks throughout, $U^G=0$ and the table applies without corrections. If the required changes to reach one are $a,b$, take $n\ge\max(|a|/2,|b|)$ of parity $b$. The first change uses $|a|/2$ signed nonzero steps and zeros, the second uses $(n+b)/2$ positive steps. This is possible because $a$ is even and (29) gives independent permutations in the entire multiplier-minus coset. Finally, at split places the upper action is $F$ itself. The selected type has three cycles and the other type has two, giving dimensions one and zero. The choice $-1$ on $U$ has no invariants. The two actual nonzero readings $(x,cx),(y,-cy)$ span the pair of old lines, so the relaxed image equals that pair. The transverse condition removes one of each sign. The fixed upper labels give zero readings of the marks. A fixed third of $Q_i-p$ supplies the norm condition. Its ordinary Kummer class at a fresh prime is unramified, so absence of upper invariants on $U$ also suffices by vanishing of the coinvariants. At split places it is $U^F=0$ that is used, even though $F^2$ fixes all of $U$.

The bases are taken anew at each step and the old exceptional set includes every previously changed prime. At the other good places unit twists have unramified conditions, local points for sufficiently large residue fields, and surjective norm by the smooth connected kernel. Thus (39), both local solubility assertions and the local norm assertion hold for the same product scalar.

## The final pairing and a test of its necessary sign

For $X(P)=\mathrm{Sha}(P/k)[3^\infty]$, the isogeny Kummer sequence maps the Selmer group onto the kernel on $\Sha$. Equation (39) therefore makes $\psi_*:X(B)\to X(A)$ injective and bounds the first kernels on $X(J(C))$ and $X(A)$ by one dimension. Input A is used on these fixed final varieties. By Cassels–Tate duality the two finite groups $X(B),X(A)$ pair perfectly, so the injection is bijective. This step is necessary because the degree of $\psi$ can be divisible by three. [Milne, I.6.13(a)](https://www.jmilne.org/math/Books/ADTnot.pdf#page=90)

Use $\theta$ equal to the canonical principal polarization for $J(C)$ or the restricted polarization $\psi$ for $B$. The induced form $b(x,y)=\langle x,\theta_*y\rangle$ is perfect in both cases. These polarizations arise from invariant geometric Néron–Severi classes, so antisymmetry holds even for the restricted polarization. Three-primary values then give alternation. [Poonen–Stoll, Theorem 5 and Corollary 6](https://arxiv.org/pdf/math/9911267#page=14) This avoids the unrestricted alternation claim discussed in [Milne’s errata for p. 82](https://www.jmilne.org/math/Books/add/ADT2006.pdf#page=3).

For field transport, the finite-level Weil pairing transports with its roots of unity. Local Brauer invariants commute with field isomorphisms, by normalized valuation and residue Frobenius, and $c$ permutes the places. Hence the Cassels–Tate pairing is invariant on transporting both entries. The polarization $\theta$ descends to $K$ on the twisted varieties, giving $b(cx,cy)=b(x,y)$. The skew map used for the branch kernels in §10.3 does not define this form. Functoriality gives
$$
b(lx,y)=-b(x,ly)
$$
from $\lambda^\vee\theta=-\theta\lambda$ on $J(C)$ and $\lambda_B^\vee\psi=-\lambda_A\psi=-\psi\lambda_B$ on $B$. [Milne, I.6.9–10](https://www.jmilne.org/math/Books/ADTnot.pdf#page=87), [I.1.6(b)](https://www.jmilne.org/math/Books/ADTnot.pdf#page=27) Also $cl=-lc$ by the scalar computation above. The bound on $X(B)[l]$ follows by applying $\psi_*$ and using $\varphi\psi=\lambda_B$.

A sign error here would be fatal to the finite group argument. On $\mathbf F_3^2$ with its standard alternating form, take $le_1=e_2$, $le_2=0$, $c=\operatorname{diag}(1,-1)$. Then $l$ is skew-adjoint, $l^2=-3$, $cl=-lc$, and $\dim\ker l=1$, yet the group is nonzero. In this example $c$ **negates** the form. This is a counterexample only to the weakened assertion, excluded by the actual field transport.

For a direct check under the actual hypotheses, if $H=X(P)$ is nonzero then $l$ is nilpotent and $|H/lH|=|H[l]|=3$. Lift a generator to an eigenvector $x$ of $c$ by averaging. Iterating $H=\mathbf Zx+lH$ shows that the $l^i x$ generate. Take the last nonzero $z=l^j x$. It annihilates $lH$ by skew adjunction. If $j$ is odd its sign is opposite to that of $x$, and invariance gives $b(z,x)=0$. If $j$ is even then $l^j$ is self-adjoint, so antisymmetry gives the same vanishing. Perfectness is contradicted. This confirms §11.4 independently of the module structure theorem.

Finally the first Picard torsor is killed by three by pullback from the line. The corrected class $R=P_1-\pi^*q_1$ has norm $p$ and $3R-\pi^*p$ belongs to $B$, so $3\xi_p=0$. Both torsors are everywhere locally trivial and the vanishing just proved applies. A rational Picard class has trivial local Brauer obstruction at each local point by evaluating its descent isomorphisms on the fibre there. Global Brauer injectivity then gives actual degree-one divisors. [Milne, I.4.20(a), with the trivial module $\mathbf Z$](https://www.jmilne.org/math/Books/ADTnot.pdf#page=73) Moving the second divisor off the excluded finite set allows the given incidence in (30) to multiply degree by $N$, followed by the field trace multiplying by $[k:F]$. The additional quadratic extension and scalar twists introduce no factor of three.
