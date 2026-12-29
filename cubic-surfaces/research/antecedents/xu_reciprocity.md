> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 3915–4041*

## 61. Removing proper translation spaces on the totally ramified cyclic tower

This is a different construction. It requires no partially ramified supports and no first-digit matrix letters in the primitive first conditions. The main geometric input is the local deficit construction of [e8-initial, §45](e8-initial.md). The elementary random choice below concerns finite matrices over $\mathbf F_3$ and can be replaced by exhaustive finite search.

Use $k,K=k(\zeta_3),\chi,A,M,M_s,\beta$ as in [e8-stop, §§1–2,23](e8-stop.md), with $d_0=\dim M=8$. Let $L_0/k$ be the residual field including $K$, with group $G$. One may include the line and ordered-label fields. Use an arbitrary prescribed $j\ge2$, $n=3^j$, $K_n=K(\mu_n)$, and write
$$
                 \Delta_n=G_{L_0 K_n}.
$$
A signed character $\alpha:G_K\to\mathbf Z/n$ is to be anti-invariant under $K/k$. Write $a$ for its reduction, viewed as a cocycle on $G_k$ with values in $\chi$. The original places include three, all bad reduction and residual ramification and all archimedean places, and $\alpha$ must split there. Elsewhere it will be ramified only at good split places of $k$ split in $L_0 K_n$ and totally ramified over $K$.

For each primitive conductor at least nine in this tower, over both orientations, the signed first spaces $S_s$ have the following conditions. Old local first conditions remain at the split controls, the conditions are unramified elsewhere off the new support, and at each fresh prime they are the pure line graph
$$
                   x(F)=a(F)x(\tau),\qquad a(\tau)=1.              \tag{150}
$$
Here inertia coordinates are chosen in the residual scalar convention. In fact the old Tate displacement at that prime starts at order at least three in the primitive uniformizer, whereas inertia has displacement of order one with scalar leading term. Its fixed primary torsion is precisely the first kernel. Division of that kernel proves (150). This is a condition on $M_s$-valued coordinates and the scalar line is repeated in every coordinate. Similarly the torsion subspace of $S_s$ is $aM_{s\chi}^{G_k}$. We use both signs over $k$. Put
$$
 I_s=S_s\cap\ker(\operatorname{res}_{\Delta_n}),\qquad
 W_s=S_s/( I_s+aM_{s\chi}^{G_k} ).
$$
In the definition of $I_s$ the extension is the old $L_0K_n$, excluding $\alpha$. The restrictions to $\Delta_n$ are literal additive readings, independent of coboundaries. Since $L_0K_n$ is unramified at the new support, the sum in the denominator is direct. At a fresh prime every class in $I_s$ is zero.

**Claim.** The axis and signed field can be fixed using §45 of the cited note independently of $j$. For each $j$ one can choose such an $\alpha$ such that, after choosing arbitrary lifts of bases of $W_s$ to $S_s$, simultaneous evaluations on $\Delta_n\cap\ker\alpha$ give the whole space
$$
                    \bigoplus_s\operatorname{Hom}(W_s,M_s).          \tag{151}
$$
Only products of conjugates of the new tame inertias with cancelling first scalar readings, adjusted by third powers of such inertias, are needed. In particular the evaluations in (151) are available with zero old first matrix. One may require all Frobenius first matrices on the old $A$ at the new places invertible, provided the image of the old first matrices on $\Delta_n$ is spanned by its invertible members and is nonempty in invertibles. The number of new primes admits a bound independent of $j$ for fixed initial data. This assertion concerns first spaces. There is no presumption here about a primary pairing or a point.

### 61.1. A bounded list of coefficient modules

Use
$$
 B=M_+^{h_+}\oplus M_-^{h_-},
 \quad 0<h_++h_-,\quad 0\le h_s\le d_0,\quad
                          d=\dim B\le 2d_0^2.
$$
Call a $G$-submodule $N\subset B$ diagonal here if it is $M\otimes W$ for a subspace $W$ of the multiplicity space which is graded by sign. At each old place give $N$ the preimage of the direct sum of the old first conditions on $B$, and its Cartier dual $N^\vee$ the annihilator conditions. Denote these Selmer spaces by $S_N,S_{N^\vee}$.

We can require, for any fixed $b_0$,
$$
        \dim S_{N^\vee}-\dim S_N>b_0
                       \quad\text{for every nondiagonal }N.          \tag{152}
$$
Indeed repeat §45 of [e8-initial](e8-initial.md) with the same multiplicities at the contacts. At an isolated split contact of root $r$ use the operator $P=P_r\otimes 1$. Unramified Kummer values lie in $\ker P$, and all inertia values lie in $\operatorname{im}P$. The local Wiles contribution is bounded above by
$$
             \dim(N\cap\ker P)+\dim(N\cap\operatorname{im}P)-\dim N.
$$
It is strictly negative unless $PN\subset N$. Stability under all these projectors would give stability under $\operatorname{End}(M)\otimes1$ by the root algebra, so $N=M\otimes W$. A negative group element then forces the sign grading on $W$, since its residual $M$-matrix can be cancelled by the available endomorphism algebra. All other bounds of §45.1 scale by replacing eight by $2d_0^2$, and the positive proportion of branches guaranteed by §45.2 is unchanged. This proves (152) on the finite list by taking sufficiently many contact primes per root simultaneously.

Use a common bound $c_0$ for the dimensions of all $H^1(\operatorname{Gal}(L_0K_n/k),V)$ on these subquotients and duals. One may take $(|G|+1)2d_0^2$ by inflation-restriction and cyclicity over $L_0$. This is bounded before the axis choice using the residual group bound from the line, ordered-label and sign fields. At the ordinary isolated contacts the inertia first matrices include nonzero multiples of every $P_r$ even on $\Delta_n$. If they span all self-adjoints, the additional invertibility condition in (151) holds. The identity is invertible, and so is $1+P_r$, since $P_r$ is an idempotent in odd characteristic. Their differences suffice.

### 61.2. References and a cyclic lift

Use the regular sources of [e8-stop, §3](e8-stop.md) over $L_0$. Enlarge the controls to include places killing the class groups of $L_0$ and $K$ at three. For every $B,N$ choose enough references $\delta\in\Delta_n$ to detect, modulo classes inflated from $\operatorname{Gal}(L_0K_n/k)$,

* all $H^1(k,B/N)$ classes unramified outside the controls,
* every class of $S_{N^\vee}$.

Only finitely many evaluations are needed, bounded in number by dimensions of the fixed spaces before adjoining $K_n$. One may insist on invertibility of the first matrices under the condition above. Indeed any additive reading on $\Delta_n$ is detected on the inverse images of the spanning subset, since the differences in a single nonempty fibre include the kernel of the first matrix. Include at least one type. The private inertias of §3 at further good places do not affect any of these evaluations, the old matrices or the cyclotomic requirements. Keep the original unramified local condition there. In the paired construction include also all old unrestricted $B$-valued cocycles ramified only at this enlarged set, in the data prescribed on the final references.

Here are details ensuring a cyclic lift without requiring the individual references to split all control unit roots. Denote by $S$ the enlarged set. For each type use an even number of fresh primes divisible by three. In addition to the §3 data prescribe one common oriented reading per type on
$$
        K_n\big( \sqrt[n]{\mathcal O_{K,S}^\times}\big)
$$
using the given reference itself. While choosing cross readings in §3 all previous fresh inertias preserve these data. In triples within a type prescribe inertia weights $1,1,-2$ modulo $n$. These are units congruent to one and sum to zero. At the conjugate primes prescribe the anti-invariant translates on actual tame inertia groups.

By local reciprocity the weighted inertia characters annihilate the diagonal $S$-units, since the order-$n$ residue symbols of each such unit agree in the chosen orientations. This also holds after the conjugate translation by applying it to the conjugated unit. Thus there is an anti-invariant global character $\alpha$ as required. In detail, the idèle class quotient with $S$ split and unramified condition outside $S$ and the designated primes is obtained on its three-primary part from the product of units at the designated primes modulo the diagonal $S$-units. This follows by killing the $S$-ideal class group at three. One may project to the negative sign since two is invertible. Reduction of $\alpha$ gives exactly the sum of the signed scalar sources of §3, by matching all inertia readings, splitting at $S$ and the same class group condition. The source sum is split at $S$ by the multiplicities. We orient tame generators so that those scalar residues are one.

### 61.3. The effective equations

On $k_1$ pairs of fresh primes choose a pair-constant raw matrix $C$ over $\mathbf F_3[G]$ with zero diagonal and independent uniform off-diagonal entries above the diagonal, setting $C_{ji}=C_{ij}^\#$ for $g^\#=\chi(g)g^{-1}$. Write $\chi$ on the group ring for the linear scalar evaluation. At the two primes of a pair the fresh scalar Frobenius readings are
$$
                         c_i=\sum_j\chi(C_{ij}).
$$
A change to the old Frobenius lift by its own inertia adds a scalar to both this number and the corresponding raw diagonal, and drops out of (150). On the pair-antidiagonal make $C^-_{M_s}-\operatorname{diag}(c_i)$ invertible in both signs. This is exactly the paired construction of §3, with a scalar diagonal shift in the symmetric matrix used there. The freedom to change the Frobenius lift gives any required scalar diagonal. Take enough copies of each type for that construction, bounded independently of $n$, as the group ring is fixed.

Thus all fresh residues of every first class are pair-constant. Write $m=(m_i)\in B^{k_1}$ for them, and subtract the regular sources with these residues. The old unrestricted cohomology class $z$ obtained in this way must satisfy the translated local conditions at $S$, depending only on $m$ and the fixed protected columns, and
$$
 \begin{split}
                 (L_C m)_i&=-z(\delta_i),\\
                 (L_C m)_i&=\sum_{j,g} C_{ij,g}
                               \big(\rho_B(g)m_j-\chi(g)m_i\big).
                                                                    \tag{153}
 \end{split}
$$
All these equations are before a choice of any Frobenius-lift shift. The use of fixed columns and the whole old unrestricted cohomology in the Frobenius data makes the allowed list of $(m,z)$ before (153) independent of $C$. Each such choice of $C$ is realized by some actual primes. The private places keep their ordinary local conditions on the original class.

Put
$$
      N(m)=\operatorname{span}\{\,\rho_B(g)m_j-\chi(g)m_i:
                                                  g\in G,\ i,j\,\}.
$$
This is a $G$-submodule. In $B/N(m)$ the $m_i$ have a common value $v$ transforming by $\chi$. In particular the projected sum of regular sources is exactly $a v$. The quotient of a surviving first class by this last cocycle is unramified at all fresh primes and zero there. Its old unrestricted representative is the projection $\bar z$ of $z$. It is unramified even at the private places outside the initial set, since both the original first class and $a v$ are. By the choice of references, $\bar z$ is inflated from $\operatorname{Gal}(L_0 K_n/k)$.

### 61.4. Counting the fibres

Fix $N=N(m)$ and fix $v,\bar z$ as above. There are at most $3^{d+c_0}$ choices of the latter two data. Consider the pairs $(m,z)$ satisfying the old local conditions, with these data fixed, before imposing (153).

The number of possible arrays $m$ is at most
$$
                   3^{k_1\dim N-\dim S_{N^\vee}+c_0}.              \tag{154}
$$
Indeed two such solutions differ by a global $N$-valued cohomology class, by the exact coefficient sequence. One can use any common realization of the regular sources to take the difference, since the data currently imposed depend only on the protected columns. Its local conditions away from the fresh places are the preimage conditions on $N$, by subtraction. At a good unramified place outside the protected set this follows also by injectivity on inertia. At the fresh places the residue of any preimage is the given residue difference, because the residual action is trivial there. Pair with all of $S_{N^\vee}$ by global reciprocity. Only fresh readings remain, equal to the sums of the pairings of the differences with the old dual evaluations, with the common factor two for the pairs. Their rank on $N^{k_1}$ is at least $\dim S_{N^\vee}-c_0$ by the reference choice. This proves (154), including when the set of possible arrays is empty. In particular there is no need for the dual classes on $N^\vee$ to lift to the dual coefficient module on $B$.

For each fixed $m$, at most $3^{\dim S_N}$ choices of $z$ occur. Two such choices again differ by an $N$-valued class, now with unramified conditions also at every fresh place, proving the bound. No injectivity of $H^1(N)\to H^1(B)$ is being assumed.

For fixed $m$, choose a base position $b$ and at most $d+1$ anchor positions including $b$ such that the vectors
$$
           \rho_B(g)m_j-\chi(g)m_b\qquad(j\text{ an anchor})
$$
span $N$. They exist by the definition, first taking all $j$ and then keeping a basis. For every nonanchor row $i$, the span with $m_i$ in place of $m_b$ is still $N$, since it includes $m_b-m_i$. Condition on all edges except those between the anchors and the nonanchor rows. The values of $(L_Cm)_i$ on the nonanchor rows are independent and uniform on $N$, including in the presence of the signed transpose. Hence the probability of (153) for the fixed pair is at most $3^{-(k_1-d-1)\dim N}$.

Combining with (154), the expected number of surviving pairs for a nondiagonal $N$ is at most
$$
             3^{d+2c_0+(d+1)d+\dim S_N-\dim S_{N^\vee}} .
$$
Take $b_0$ in (152) large enough to make the sum of these bounds over the entire bounded list less than one. This proves the existence of a single raw matrix for which every surviving tuple has diagonal $N(m)$.

### 61.5. Joint evaluation

Take a tuple of classes, independently linearly independent modulo $I_s+aM_{s\chi}^{G_k}$ in each sign, using at most $d_0$ per sign. Its $N(m)$ must be all of $B$. Otherwise a nonzero scalar combination in one sign annihilating the indicated diagonal multiplicity space has every fresh difference zero. Its residual array is then constant and transforms by $\chi$. Subtracting the associated torsion class leaves an old class inflated from $\operatorname{Gal}(L_0K_n/k)$ by §61.3, contradicting independence.

The evaluations of the whole basis on products of fresh inertia conjugates with cancelling first scalar readings therefore fill (151). Indeed they include the displayed differences by the cocycle identity, since the fresh inertias act trivially on $B$. If the image were proper a nonzero functional annihilating it would, by basis change in each sign, involve at most $d_0$ basis members per sign. This contradicts the result on the smaller tuple. Any remaining high scalar reading of such a product is divisible by three and can be cancelled using a third power of a designated fresh inertia, without changing the first readings. All these products kill the old first matrix by good reduction and fix the cyclotomic field. This proves (151).

The numbers of types and pairs per type in the construction are bounded independently of $j$. The simultaneous old cocycles come from fixed finite-dimensional spaces. For the private places, the number and field of definition may be chosen before adjoining any additional unit roots needed in §61.2, since the new primes avoid all previous ramification. Their number is bounded by the number of types. The antidiagonal construction uses fixed dimensions, and the triples of weights lift to every $n$. The finite auxiliary lists of candidates used in the colour argument add no ramification to the resulting scalar.

This argument uses the large deficits for all proper submodules with a bounded number of multiplicities. Using only separate full images for single first classes would not establish (151) in general.


---

*Original lines 8380–8464*

## 121. Killing the torsion extension in the compact rank-one calculation

Use scalar_h3 §63, in particular the compatible finite limits there with $H=1$, and write $R=O[[t]]$, $t=x-1$, $M=I\subset R$ as in (299) there. The proof below does not require $I$ to be principal. The only module property used for cancellation is injectivity of $t$ on $M$. The primary torsion both upstairs and downstairs is $T$, killed by $\lambda$ and fixed pointwise by the tower group. We use ordinary degree-one Kummer classes on $K$ in this section. Sign descent, if wanted, is by the two projectors.

Require a mixed good place with decomposition generated by inertia $x^s h^d$, with $s,d$ units and residue degree one, and at least one additional good $x$-only place with the following conditions along the defining sequence.
$$
     I_* \mapsto x^{s_*},\quad F_* \mapsto h^{d_*},\qquad
     3\nmid s_*d_*,\qquad
     \rho(F_*)\equiv1\bmod\lambda^{L},\qquad L\to\infty .           \tag{295}
$$
Frobenius is normalized by inertia. The extra place replaces none of the earlier places. It can be included in a bounded packet as in §121.4. The crossed local argument of scalar_h3 §63 at such a place only inverts the unit $x$-inertia displacement over the Laurent ring, so the high congruence in (295) causes no new denominator. No invertibility of the first matrix is asserted there.

### 121.1. A full-precision assertion at $t=0$

Let $X$ be the canonical cochain on the $tB$ lattice as in exchange_deep §93.2. Then at the mixed place
$$
                         X(I_{\rm mix})\in t M\otimes\mathcal T
                                                                  \tag{296}
$$
in the limit. This is stronger than divisibility after reduction modulo $\lambda$. Verify it at arbitrary fixed finite precision, using a cyclic $O/\lambda^b$ factor of $M/(t,\lambda^L)$ for a fixed $L$ and $b\le L$. Now take the defining towers sufficiently far, with the exponent in (295) greater than $b+1$. Throughout this calculation the projected coefficient action of $x,h$ is trivial on the indicated quotient, so this is an ordinary cocycle with values in $A[\lambda^b]$.

On restriction to the full tower field, the projected class is the Kummer of a torsion point. Indeed the projection functional on $(tB)^\vee$ amounts to a vector of $tB$ modulo $\lambda^b$, written $tP$ for $P\in B$. It vanishes on $t(tB)^\vee$, so $tP=0$ in $B/\lambda^b B$, using the isomorphism $B\to tB$ and the adjoint displacement $x^{-1}-1$, an associate of $t$. Consequently the canonical point lifting $tP$ differs by torsion from a $\lambda^b$-multiple on the tower. This is the restriction assertion for the full cyclic coefficient, with no saturation loss.

Subtract that old torsion Kummer globally. By inflation and restriction the remaining class is the inflation of a homomorphism $G\to T$, since $A[\lambda^b]$ on the tower field is exactly $T$. At (295), the canonical map $tB\to A(L_{\rm tower})^\wedge$ is locally zero. Indeed $x$ acts as inertia and fixes the whole primary reduction, and at good places away from three this reduction identifies the completed local points. Thus the map and its Kummer class vanish locally with the original coefficients too. One can take all divisions of its local image in the prime-to-three part, where they are unique. More explicitly, on ordinary points whose reduction has order prime to three, multiplication by $\lambda$ is bijective on that reduction subgroup and also on the formal group. The resulting local divisions are equivariant, and give the same assertion on completing.

At (295) the projected ordinary coboundaries vanish on both inertia and Frobenius. So does the subtracted torsion Kummer since division of a point of $T$ by $\lambda^b$ uses at most $A[\lambda^{b+1}]$. The homomorphism is therefore zero on both generators and hence zero. At every good mixed place the old torsion Kummer and all ordinary coboundaries have zero inertia. This gives (296) in each finite quotient, hence in $M$ by closedness of $tM$.

### 121.2. The local point of the canonical map at a mixed place

Identify $(tB)^\vee$ with $B^\vee$ by precomposition with $t$, first at the finite stages. Keep the primary reductions $R_{\rm mix}$ of the canonical map, as elements of the old local primary residue group tensored with $(tB)^\vee$. At the mixed place this old group is killed by $\lambda$ by the invertibility of $f(F)$ and full residual splitting. Use a frame in which $\rho(F)-1=\lambda f$ with $f$ a unit matrix. The resulting rows for $R_{\rm mix}$ therefore lie in $M/\lambda$ after passing to the limit.

The ordinary local Kummer formula, now for the equivariant lattice map, gives
$$
           \lambda X(I_{\rm mix})=(x^s H^d-1)\widetilde R
               \quad\text{with}\quad \widetilde R\bmod\lambda
                       =R_{\rm mix}.                            \tag{297}
$$
The common sign may be reversed by the division convention. Indeed identify primary reductions with elements of the rational Tate lattice modulo the integral lattice, lift each image to $\lambda^{-1}\mathcal T$, and take the differential of the resulting map. Integral local coboundaries are absorbed by adding $\lambda$ times an integral row to $\widetilde R$. This proves the equation on each finite lattice, and compactness gives it in the limit. The same argument works with the primitive orientation replaced by the inverse, since the displacement then differs by a unit.

By $H=1$ the factor on the right of (297) is $t$ times a unit. By (296) and cancellation of $t$,
$$
                         R_{\rm mix}=0\quad\text{in }M/\lambda .   \tag{298}
$$
The full precision in (296) is essential to this implication.

### 121.3. Splitting and use of the full lattice

At a finite stage choose an $O$-linear section $j$ of the point lattice over $B$. Its failure of equivariance
$$
                 e(g)=g j g^{-1}-j\in T\otimes B^\vee/\lambda
$$
is a group cocycle. Write $\Theta$ for the local reduction of $j$ at the mixed place. The map $tP\mapsto t j(P)$ is canonical. Precomposing it with $t$ in the indicated identification of the duals gives, in limit notation,
$$
   xR_{\rm mix}=e(x)-t\Theta,\qquad
   (x^sH^d-1)\Theta=e(x^sh^d).
$$

For the first formula use $xj(P)=j(xP)+e(x)(xP)$ before taking local reductions. It does not require the individual $x$ to stabilize the chosen local place. For the second use that $x^s h^d$ is local inertia, hence acts trivially on the residue group. The old torsion injects into that group by reduction.

By (298), $e(x)=t\Theta$. Applying the cocycle law to the second formula then gives $d\,e(h)=0$ since $H=1$, so $e(h)=0$. Project $\Theta$ onto the old $T$ by any linear retraction. The projection commutes with the operators on the coefficient module. Subtracting this projected row from $j$ kills the two limiting defects of equivariance. Equivalently, on any fixed finite quotient the projected torsion extension splits for all sufficiently late towers. In particular this conclusion requires no claim that the finite towers admit compatible sections on their entire point groups.

Here is a detail for use on full Kummer cochains. Take nested finite coefficient quotients $M/L$, $M/L'$ with $L'\subset L$, sufficiently far that
$$
                            (L':\lambda)\subset L .
$$
This is possible by compactness and injectivity of $\lambda$ on $M$. For instance apply multiplication by $\lambda$ to the compact complement of $L$, obtaining a compact set avoiding zero. Use these same two projections from a sufficiently late finite dual lattice $B^\vee$ and denote their kernels by $\mathcal L,\mathcal L'$. Then $(\mathcal L':\lambda)\subset\mathcal L$. Indeed the image of an element whose $\lambda$-multiple is zero on the deeper projection is already zero on the smaller one. After the preceding section change the two equivariance defects lift from $\mathcal L'$ on the dual coordinate, since the kernel after reduction modulo $\lambda$ is the image of $\mathcal L'$. By the group cocycle law so do all the defects.

In taking compatible divisions of the chosen section, subtract a division of each equivariance defect. Concretely lift each defect to $\mathcal T\otimes\mathcal L'$ before division, representing the torsion element by that lift divided by $\lambda$ in the rational Tate quotient. Use its further divisions for all the levels. The discrepancy in the cocycle law of the corrected Kummer cochain is then the differential of these lifted defects divided by $\lambda$, up to sign. This follows by applying the differential twice to the chosen divisions of the section. Its numerator lies both in $\mathcal T\otimes\mathcal L'$ and in $\lambda\mathcal T\otimes B^\vee$, so it disappears on projection to $M/L$. Use zero lifts for zero defects. At split controls the cochain is therefore still a Kummer class, and away from the support it is unramified. On the splitting field restriction the row assertion is now the full span $M/L$ by saturation of $B$, as in exchange_deep §93.2.

One immediate gain over (299) of scalar_h3 is that the $t$-torsion in $M/\lambda$ now has exponent at most one in the strict case. Keep the moving inertia reading $W_B$ of this full lattice cochain. Pass to the quotient of $M/\lambda$ by the span $k[[t]]W_B$. If the result has length at least two on any cyclic summand, project to $k[t]/t^2$. The first layer has zero normalized Frobenius at the fresh active sites by the tame relation of §117.1. It has unramified moving condition at the old contact, as does the second layer. The unknown second-layer Frobenius at the active sites gives zero against the strict formal tests. Thus the leading coefficient is radical for the perfect formal table and is a scalar inflation modulo coboundaries. This contradicts the full restriction rows. Hence
$$
                      t(M/\lambda)\subset k[[t]]W_B .             \tag{299}
$$
Since $M$ has rank one and $W_B$ has nonzero free projection by (299), the torsion claim follows. This does not yet exclude length-one summands.

### 121.4. Inserting the packet

Use §108.3 before the final relative lift, with an earlier $x$-only inertia and a mixed inertia. For each fixed $L$ take a finite extension containing the old linear and Kummer data through at least $L+2$, all the retained first data, and the fixed finite old primitives used in the height. It is important to take just the *old* extension here, on which those earlier fresh inertias act trivially. For the crossed multiplier $\widehat\chi=\kappa r^{-\widehat h}$ first choose $a$ large enough that $r=1+3^a$ is in the cyclotomic image on the kernel of this old field. Thus we can take $L$ tending to infinity arbitrarily slowly as $a$ grows. Choose the cyclotomic value $r$ in that kernel, then prescribe $\widehat h=1$ by the mixed inertia and the current residual crossed reading $a_x(F)=1$ by the earlier $x$-only inertia.

Use a single common type with that reference. Include the bounded dual readings of §108.5 and all old unrestricted first data in the Chebotarev list as there. The high field need not be the regular source field. The latter is still the bounded residual field of §108.5. The private inertia adjustments are at places unramified on the high data. In varying the raw off-diagonal entries at new probes, previous probe inertias used to effect the variation also act trivially on those high data. Consequently this extra field causes no unbounded type or multiplicity requirement.

Use a sufficiently large fixed multiple of six for the number of physical primes in the signed ground field, with pair-constant raw matrix zero and invertible antidiagonal response as in §108.5. The added low scalar has unit inertia and zero Frobenius in this frame. Thus the first switched graph has unit response on pair constants from $a_x(F)=1$. It does not use the old displacement $f(F)$. The old term after removing the sources is constant across the type. The resulting residues are therefore constant, and their protected columns sum to zero. The old strict formal classes are retained literally, scalar torsion is changed to that of the new total character, and the first pairing on the old strict list is unchanged by balance. The invariant first problem is unchanged at this $x$-only type. If the earlier old finite height through $m$ digits is to be preserved, include its primitives and both input fields through that precision in the old split data. Both old inputs and the primitive have zero readings, so the height terms of the new type vanish.

For §108.5 the bounded lifted dual tests are constant and cancel, and the exceptional one vanishes since $\widehat\chi=1$. Carry these places as earlier $x$-only places through that final step. This proves (295) with boundedly many additional primes under the same regular-source and crossed-lift assumptions as there. The high congruence is required at just one of the new types. All mixed places retain their original invertibility and residue-degree-one properties.
