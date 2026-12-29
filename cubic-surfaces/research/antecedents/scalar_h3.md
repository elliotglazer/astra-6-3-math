> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 2412–2632*

## 42. A symmetric isogeny with no rational residual vectors on either side

This construction addresses the torsion term of [origin-chart §3](origin-chart.md) and the lack of self-duality in [conductor_three §40.1](conductor_three.md). It uses two pencils. The projection of a genuine class on the new variety gives the required class on the original pencil. This implication by itself does not prove a stopping theorem for the new variety.

### 42.1. Inputs and statement

Use the original pencil $A_0$ over a number field $k$, its signed extension $K=k(\mu_3)$, and the data of [e8-initial §§13–19](e8-initial.md). In particular take the two-layer class to be the specialization at a good rational axis $s_0$ of the **function-field** lift in (16)–(17) there, for the same fixed general $z$ and $d$. Require this specialization to be locally Kummer, the three exceptional labels to carry $S_3$ independently of the lines over $K$, and the first image over the residual kernel at $s_0$ to contain all self-adjoint matrices. These are the old inputs, before making the auxiliary construction. All finite data used below may be restricted to a dense good open containing $s_0$.

Write $O=\mathbf Z_3[\zeta_3]$, $\lambda=\zeta_3-\zeta_3^{-1}$, $T=T_3A$ and $M=T/\lambda T$ for an axis. Use the perfect Hermitian form $h$ with the usual Tate multiplier, normalized in common for the two pencils. The reduction is proportional to the intersection pairing of the degree-eight lattice. Use
$$
 U=H^\perp\subset\operatorname{Pic}(\bar X)/3,\qquad
 W=U^\perp\subset M=\langle\operatorname{Pic}(\bar X),E_i\rangle_{\rm deg=0}/\langle H-\sum E_i\rangle
 \quad\text{modulo }3 .
$$
Here $U$ has dimension six, $W$ is the span of $E_i-E_j$ of dimension two and $R=M/U$ has no $S_3$-invariants. In fact $R$ is the permutation triple modulo the diagonal. Lifting a fixed element and comparing with a transposition at the remaining index proves the assertion. Use the literal first cocycle $\eta(g)=gE_1-E_1$ with values in $W$. Over $K$ identify $T/\lambda^aT$ with $A[\lambda^a]$ by dividing by $\lambda^a$ in the rational Tate module. Over $k$ this identification carries the twist $\chi^a$ where $\chi$ is the sign on $\mu_3$. We keep the two-layer class in $T/\lambda^2T$ and the auxiliary first class in the reduction of its Tate lattice. The latter convention over $k$ gives the signed first group, or one can work entirely over $K$ after constructing the objects.

The output, after another extension of $k$ of degree prime to three preserving the indicated old finite images, is a second axis $A_1$, an $O$-stable abelian variety $B$ isogenous to $A_0\times A_1$, and a residual Selmer class on $B$ mapping to $\eta$ under $B\to A_0$. The primary Tate lattice of $B$ has a perfect Hermitian pairing. Neither $B$ nor its dual has nonzero rational three-primary torsion over the new $K$. The pairing comes from a symmetric homomorphism to the dual of degree prime to three, with a negative coefficient on one factor. Positivity is not asserted.

### 42.2. Matching the finite data and defining the lattice

Use the open plane of axes through $z$, denoting the moving pencil by $A_1$. On each side put
$$
 T_{\rm lo}=\{x\in T:\bar x\in U\},\qquad
 T_{\rm mid}=\{x\in T:\bar x\in W\},\qquad
 C=T_{\rm mid}/\lambda T_{\rm lo}.
$$
Thus $C$ has length four, with quotient $W$ and kernel $\lambda R$. The chosen two-digit cochains $X_i$ lie in $T_{{\rm mid},i}/\lambda^2T_i$. Make a finite étale base change with lifted rational point over $s_0$ on which there are common identifications of the residual labels and of $C$, preserving the pairing on representatives of $C$ modulo $\lambda^2$. Require also that the two $X_i$ coincide as cocycles in $C$.

Here are precise conventions for this base change. Base the fundamental group at the original axis and use the same geometric fibre there on both sides. Include the identification of labels, the linear action on $C$, and the affine action on $C$ obtained by adding the projected cocycle. Take the equalizer of the two representations on this finite list, using the corresponding connected cover. In the affine comparison include the linear part. The equalizer is an open subgroup containing the arithmetic section at $s_0$, since the moving lift specializes to the fixed one in these very frames. This gives the rational point on a geometrically connected cover. The pairing on $C$ is well defined modulo $\lambda^2$ since $\lambda T_{\rm lo}$ pairs into $\lambda^2O$ with $T_{\rm mid}$. The two affine actions in this description are actions of the fundamental group on finite sets, so no extension of a frame to a global trivialization of $T$ is being assumed.

Define
$$
 L=\{(x_0,x_1)\in T_{{\rm mid},0}\oplus T_{{\rm mid},1}:
                  q_0(x_0)=q_1(x_1)\in C\},\qquad
 h_L=\lambda^{-2}(h_0-h_1).                                      \tag{239}
$$
The length of the index in $T_0\oplus T_1$ is $6+6+4=16$. Integrality of $h_L$ follows from the pairing on $C$, and its determinant is a unit since the rank is sixteen. Also $\lambda^2(T_0\oplus T_1)\subset L$. The isogeny $B\to A_0\times A_1$ with lattice $L$ is realized by quotienting the product by the subgroup $L/\lambda^2(T_0\oplus T_1)$ in its $\lambda^2$-torsion and factoring multiplication by $\lambda^2$. The pairing is the indicated pullback of the difference of the polarizations divided by $-3$. Integrality on the Tate lattice gives divisibility of this pullback by $3$ in the homomorphism group, since it kills the full $3$-torsion. Equivalently use the symmetric quasi-isogeny localized at $3$. Good primes away from the finite set needed for these constructions can be used on all the factors.

### 42.3. The specific geometric inertias that must survive

For each ordinary pair of intersecting lines $\ell,m$ let $p=\ell\cap m$ and take the axis through $z,p$. The two incidences on the ordered basepoint cover with $p_i=p$ are transverse. Take valuation one on the $\ell$ coordinate and two on the $m$ coordinate. This is a divisorial valuation after two point blowups, with variable nonzero unit ratio on the exceptional divisor. At the general point the labels are distinct and all the other incidences are avoided. Use [quartic_centralizer §39](quartic_centralizer.md) and [e8-monodromy](e8-monodromy.md) for the two transverse collisions and [e8-initial §§14–17](e8-initial.md) for the common normalization of their coefficients. On the residual kernel the matrix of the moving pencil is a common nonzero multiple of
$$
 F=r_{\ell i}(r_{\ell i}\cdot-)-r_{mi}(r_{mi}\cdot-),
                   \qquad r_{\ell i}=\ell-E_i.                     \tag{240}
$$
The original pencil is constant on geometric inertia. On $W$, $F$ is the nonzero functional $r_{\ell i}\cdot-$ times $\ell-m$, so its image there lies in $U$. Hence this inertia acts trivially on $C$. In the frame with origin $p_j$ for $j\ne i$, the lower class $-B_j$ of (17) in e8-initial is unramified. The change of frame uses the coboundary of a lift of $E_j-E_1\in W$, so the affine translation of inertia in the original frame vanishes in $C$ as well. This proves that the equalizer cover is unramified along these divisorial valuations. It suffices to take one branch per pair, without prescribing which index maps to that pair.

Choose a smooth projective model of the finite cover including general points of those divisors. On a smooth geometrically connected curve through $s_0$ take one transverse intersection per selected branch with a general closed point as follows. Its residue field can be required to contain the splitting fields of the labels, the lines, the fixed two-layer data, $\mu_3$, and the unramified value of $B_j$ at the crossing. Indeed the latter data for $j\ne i$ are evaluated away from all their root divisors and depend only on the original closed crossing and the ordering. First prescribe the residue field of the unit ratio using a primitive element of a large enough number field, then take a point above it in the finite cover. Avoid the finitely many exceptional points. Use a high very ample system and Bertini with these finite points and prescribed transverse first jets. This keeps the indicated meridian unchanged. The chosen curve may be taken of positive genus.

It follows that the geometric inertia of the moving pencil on this curve supplies (240), and will still do so after any further covers unramified at the selected points. At the rational basepoint the common arithmetic action contains the old full first image diagonally. Both of these image statements concern finite data and can be kept by Hilbert irreducibility.

Write $N=L/\lambda L$. The first projection gives
$$
 0\longrightarrow\lambda T_{{\rm lo},1}/\lambda^2T_{{\rm lo},1}
 \longrightarrow N\longrightarrow T_{{\rm mid},0}/\lambda T_{{\rm mid},0}
 \longrightarrow0 .                                                \tag{241}
$$
Over $K$ the left term has no fixed vector. Its projection to $U$ must vanish because for every nonzero $u\in U$ some old self-adjoint first matrix carries $u$ outside $U$, and the remaining subspace is $R$ with no fixed vector. The same first-matrix argument on the right term forces a fixed element there to project to zero in $W$. Thus any fixed vector of $N$ would project on the right to some $\lambda m$ with $m\in M/W$. Represent a lift by $(\lambda\tilde m,\lambda\tilde m)$ with matching residual representatives, plus an element on the left of (241). The inertia (240) changes its second coordinate by $\lambda^2 Fm$ modulo $\lambda^3T_1$, and changes the added element by $\lambda^2 Fu$ with $u\in U$. Thus for fixedness one needs $F(m+u)\in U$. The correction $u$ is **one common vector** over all the selected inertias. Pairing with $W$ shows that $m+u$ is orthogonal to all $\ell-m'$ for ordinary intersecting pairs $\ell,m'$. These differences span $U$ by e8-initial §17. Consequently $m+u\in W$.

There is a further condition on $u$. Use the diagonal arithmetic first matrices in (241). For any such matrix $F_0$, the change in the equal residual pair $(\lambda\tilde m,\lambda\tilde m)$ is zero in $N$, because $(\lambda^2\tilde v,\lambda^2\tilde v)$ with matching residual entries belongs to $\lambda L$. Hence $F_0u\in U$ for every $F_0$, forcing $u=0$. Now $m=0$ in $M/W$, and the assertion for the left term finishes the proof. Since $N$ is self-dual over the residual field up to the Tate multiplier, the dual has no fixed vector over $K$ either. There is no rational primary torsion over any extension generated by inertia at good primes away from three, by the unramifiedness of all primary torsion at those primes.

### 42.4. Lifting the mark through the last two-dimensional kernel

Let $T_\Sigma=T_0\oplus T_1$. There is an exact sequence on the good open of the curve
$$
 0\longrightarrow R\longrightarrow N\longrightarrow
 J=L/(\lambda L+\lambda^2T_\Sigma)\longrightarrow0 .                \tag{242}
$$
Indeed $\lambda^2(a_0,a_1)$ represents the difference of the residual entries modulo $U$; it is zero precisely when $(\lambda a_0,\lambda a_1)$ belongs to $L$. In particular the kernel $R$ is pulled back from $k$ even across all missing points. The cocycle $(X_0,X_1)$ has values in $L/\lambda^2T_\Sigma$ by the equalizer construction. Denote its image in $J$ by $j$. Its projection to $M_0$ is $\eta$.

At the rational basepoint the class $j$ has a locally Kummer lift to $N$. Use the diagonal map from $T_{\rm mid}/\lambda^2T$ sending $a$ to $(a,a)$ modulo $\lambda L$, which is well defined since $\lambda^2(t,t)\in\lambda L$. Apply it to $X_0$. To check local Kummer over $K$, compose the diagonal homomorphism from $A_0$ to the product with the factor $\lambda$ on Tate lattices, so its image is in $L$. It gives a homomorphism $A_0\to B_{s_0}$. The image of $X_0$ on $\lambda^2$-torsion then takes values in $B_{s_0}[\lambda]$ and agrees with the indicated diagonal lift. Its image in local cohomology of $B_{s_0}$ is zero by functoriality. This proof uses the actual Kummer property of the original two-digit class.

At each selected transverse point the restriction of $j$ to the fraction field of the henselian local ring is a coboundary. Indeed in the frame $p_j$ used in §42.3 the moving two-digit class vanishes on that field, by the split unramified value of $B_j$. The correcting cochain is a zero-cochain with top in $W$. Its image in $C$ can be matched in the original factor by any lift there, since the original representation and original cocycle split over the chosen residue field. Thus this local trivialization is available in $J$. In particular it lifts to a local coboundary in $N$ by lifting the zero-cochain.

One can ensure the same local condition at **all** other deleted points, without a hypothesis on the type of monodromy there. First take a finite cover of the curve split over $s_0$ and each selected transverse point, trivializing $j$ on every branch at the remaining deleted points. At each remaining completion take a finite separable splitting extension for the finite affine representation of $j$, also including $\mu_3$ and the splitting field of $R$. Use products of that extension of common total degree at all the remaining points, and split algebras at the retained points. Weak approximation of separable polynomials realizes these local algebras by Krasner's lemma. Require Eisenstein at one more good point for irreducibility. Normalize and take a smooth projective model. A rational point above $s_0$ ensures unchanged constants, and ramification at new good points is harmless. The local assertions on completions with finite coefficients also hold over the henselizations, by the isomorphism of absolute Galois groups. Thus on the resulting curve $C_0$ with deleted set $D$ the residue fields of $D$ split $R$ and contain $\mu_3$, and $j$ is locally trivial there.

The following elementary patching argument addresses the global obstruction in (242). On the open $C_0-D$ take the connecting obstruction in degree two with coefficients $R$, together with the nullhomotopies at the punctured henselian discs supplied by the chosen local lifts. Glue with zero on the discs. This gives a class in $H^2(C_0,R)$ with zero specialization at $s_0$. More explicitly the Mayer–Vietoris cochain model for this group is the shifted cone of
$$
 R\Gamma(C_0-D,R)\oplus\bigoplus_{v\in D}R\Gamma(\mathcal O_v^h,R)
 \ \longrightarrow\ \bigoplus_{v\in D}R\Gamma(K_v^h,R).
$$
This follows by localization and étale excision. The first component of the obstruction is the differential of a cochain lift, the disc components are zero, and the overlap components are its differences from the prescribed local lifts, with compatible signs. One may equally use the torsor of lifts and its local objects, avoiding any choice of cochain resolutions. Killing this class gives a lift on the open whose differences from the prescribed lifts are unramified $R$-classes on the discs.

For a smooth projective positive-genus pointed curve take the connected pointed étale cover obtained by pulling back multiplication by $3$ under its Abel–Jacobi map. It kills geometric $H^1$ modulo three, since the map on geometric first homology modulo three to the Jacobian is an isomorphism, and kills geometric $H^2$ by its degree. Apply this twice in succession, recomputing the Jacobian on the first cover. The Hochschild–Serre filtration then puts the pulled-back class in the image of $H^2(k,R)$, and its zero specialization at the pointed lift of $s_0$ kills it. This uses that $R$ comes from $k$. The two covers are étale at all the required crossings.

Obtain the open lift as above and correct by a constant $H^1(k,R)$-class to match the prescribed diagonal class at the chosen rational point. Such a correction exists by (242). At the deleted points there remain only classes from $H^1(\kappa(v),R)$. Kill them by further covers unramified there and split at $s_0$. For example, the residue fields contain $\mu_3$ and split $R$, so a finite list of cube roots of nonzero residue values suffices. Lift the functions by weak approximation, prescribing value one at the chosen rational point, and use a simple zero at another good point for each connected cover. The resulting smooth projective pointed curve has a residual class $X_B$ over its good open, matching the diagonal at the pointed origin and locally trivial on every deleted punctured disc. The selected geometric inertias still survive.

### 42.5. Specialization and scope

Spread the curve, its good open, the abelian schemes and finite data away from a finite set of base places, including the archimedean places and those over three. At each deleted point, the finite torsor for $X_B$ has a point over the punctured henselian field. Its normalization over the curve has a branch there with ramification index one and residue degree one. On that branch the morphism is étale. These facts spread after enlarging the finite set. Thus a specialization reducing to the deleted point away from that set has trivial local class by Hensel's lemma, regardless of how close it is. For a specialization reducing to the good open, good reduction and an unramified class give the Kummer condition. At the finite set require the specialization to lie sufficiently close to the pointed origin for local Kummer there, using local constancy of finite étale classes and openness of the Kummer condition in a smooth family. Concretely a local point realizing a finite Kummer class extends on a sufficiently small analytic neighbourhood by smoothness, and the corresponding finite division torsor retains its local class there. The local condition will be used also over finite extensions.

Take a high-degree rational function with unique pole at the origin of order $n$ prime to three, by Riemann–Roch. Take a parameter of sufficiently large local absolute value at each of the finitely many old places. All points of its fibre then lie in prescribed neighbourhoods of $s_0$ over their completions. The preceding local analytic argument is uniform under extension of the local fields: use an étale chart through the chosen smooth point, an invertible Jacobian minor for Hensel's lemma, and a finite étale isomorphism torsor through the given isomorphism at $s_0$. The same analytic neighbourhood works under extension. Over $K$ perform this argument at every place above the finite set. This avoids imposing complete splitting of a fibre in a linear system.

Choose a rational parameter by Hilbert irreducibility with these local conditions, retaining the finite joint image on $N$, the original and moving two-digit data, the lines, labels and the quadratic sign. Indeed take a connected finite Galois cover of the good open realizing this finite image and require its composite with the rational function to have irreducible fibre. The intermediate fibre is a single closed point of degree $n$ and realizes the joint image over its residue field. This gives the claimed auxiliary Selmer class, since $\mu_3$ can be adjoined after specializing and the index remains prime to three.

The projection to the original factor sends the class to $\eta$ over the new $K$. If this class on $B$ is genuine, so is $\eta$ on the original factor over that field, by functoriality of the maps into the abelian varieties. All residual projections also commute with simultaneous scalar twists of the two factors. Local Kummer on an arbitrary twist and a rank-one or formal-curve criterion on $B$ are **additional** assertions. In particular the absence of rational residual torsion does not give the full first matrix algebra for $B$, and the projection to the original point space has a positive-dimensional kernel. Any use of this construction in a stopping argument must account for these facts.


## 43. Residual image and simultaneous old-class detection

Use §42 and the optional full joint image of $(f_0,\xi_0)$ on the kernel $\Gamma$ of the residual surface, labels and indicated cyclotomic data, as in [e8-initial §22](e8-initial.md). The valuation-one places and geometric meridians there can be used with cyclotomic constants unramified at the indicated finite places. For the final Hilbert step choose a prime degree larger than the finite image order to preserve disjointness from further pro-three constants.

Write $\eta_B$ for the class of §42 and $Q=M/W$. In coordinates adapted to the flag on $N$, write
$$
 N=R\oplus Y\oplus W,\qquad W=R^*,\qquad Y=Q\oplus U.
$$
A middle vector is represented by $(\lambda\tilde m,\lambda(\tilde m+\tilde u))$ for $m\bmod W\in Q$, $u\in U$. The pairing of two middle vectors is up to sign $m\cdot u'+u\cdot m'+u\cdot u'$, hyperbolic after changing $m$ by $u/2$. Use also a Witt splitting on the outer pair. The orthogonal unipotent action on $\Gamma$ has form
$$
 n(A,K)=
 \begin{pmatrix}
 I&-A^\dagger&K-\tfrac12 A^\dagger A\\
 0&I&A\\0&0&I
 \end{pmatrix},
 \qquad A:W\to Y,\quad K\in\bigwedge^2R.                            \tag{243}
$$
The translation has coordinates $(r,y,0)$ since the top is the original $\eta$. All these linear and affine entries occur.

Indeed the additive coordinates $(A,y)$ on the diagonal arithmetic section give in $Q$ the projection of $f_0|_W$ and of $\xi_0$. Every bilinear form on $W\times U$ extends to a symmetric form on $M$ since the intersection has dimension one. Keep $f_0$ itself as an additional additive coordinate with this compatibility. The selected meridians (240) have zero $Q$ component in the original middle coordinates and $U$ components
$$
 A_i(w)=(r_{\ell i}\cdot w)(\ell-m),\qquad y_i=\pm\delta_{i1}(\ell-m)
$$
up to common nonzero normalization. This follows for the translation by the residue of $-B_1$ in e8-initial (13), (17). Changing a lift in (242) affects only the bottom. All three versions occur by conjugating by diagonal arithmetic elements permuting the labels independently of the lines. The cocycle conjugation changes the translated value by subtracting the changed linear displacement applied to the conjugating element's top $\eta(g)$, precisely the change of origin above. The three functionals on $W$ span $R$ and sum to zero whereas the translations sum to a nonzero multiple of $\ell-m$. By e8-initial §17 this supplies the full remaining $U$ coordinates. Commuting an $A$ and a pure middle translation gives all bottom translations $-A^\dagger y$. Commuting two $A$'s gives all $B^\dagger A-A^\dagger B$ in the central line. These arguments use only lifts of the given additive data as remaining coordinates are central, and the commutators leave $f_0$ zero.

### 43.1. The tests on both sides

Let $z\in H^1(K,N)$. Suppose that for all $\delta\in\Gamma$ with
$$
 \eta_B(\delta)\in(\delta-1)N,\quad f_0(\delta)\text{ invertible},
 \qquad\text{one has}\qquad z(\delta)\in(\delta-1)N.               \tag{244}
$$
Then $z$ is a scalar multiple of $\eta_B$. The same holds for the dual via the perfect pairing over $K$.

One may omit invertibility. On the affine kernel the space of $f_0$ is precisely the self-adjoint forms with zero rectangle on $W\times U$. Its invertible elements span it and every prescribed rectangle admits an invertible completion by [e8-affine §72.1](e8-affine.md). Indeed take $M=kH\oplus U_0\oplus W_0\oplus kJ$, $U=kH\oplus U_0,W=kH\oplus W_0$ with $k=\mathbf F_3$. Make $U_0\oplus W_0$ nonsingular using the free diagonal entries and multilinearity of the determinant, make $J$ pair to one with $H$ and zero otherwise. For the zero rectangle one can vary all remaining $J$ entries, the nonzero $H,J$ pairing and each invertible middle block, which span the asserted space by diagonalization. Thus testing on the affine kernel kills the restriction of $z$ there by comparing lifts with fixed invertible $f_0$ and then by linearity. Every remaining affine element admits an invertible completion.

On the pure translations $R\oplus Y$, $z$ is now an equivariant linear map to $N$. Compare two lifts of $n(A,0)$ with translations zero and $t$ in the image of $n(A,0)-1$. Both qualify, hence $z(t)$ lies in that same image. For $A=y\otimes r$ of rank one this image is precisely $\langle y,r\rangle$. Intersecting such planes shows that $z$ is scalar on each of $R,Y$. Equivariance under $-A^\dagger$ gives the same scalar on both. Subtract that multiple of $\eta_B$.

Every linear element admits zero translation. The resulting cocycle on (243) takes a central generator into $R$, so kill that value by the coboundary of $w\in W$ since a nonzero alternating map $W\to R$ is invertible. The middle value is now linear in $A$ and lies in $AW$, hence equals $Aw'$ for fixed $w'\in W$: at fixed $r$, $y\mapsto z_Y(y\otimes r)$ preserves every line and is therefore scalar with scalar linear in $r$. On interchanging $A,B$, the cocycle identity gives $(B^\dagger A-A^\dagger B)w'=0$ since the centre is killed. Thus $w'=0$. The bottom value is linear in $A$ and at rank one is in $kr$. The same argument now gives $-A^\dagger y_0$, a coboundary.

The remaining inflation takes values in $N^\Gamma=R$. The independent label group has $R^{S_3}=H^1(S_3,R)=0$ by the permutation exact sequence, Shapiro and $H^2(S_3,k)=0$ by restriction and inversion. Thus inflation–restriction through this group finishes the proof. This treats every surface image including central type 3A. A finite set of tests suffices on a fixed finite-dimensional old space. This calculation concerns **old** classes. New ramified classes, ray conditions and any shallow condition on the auxiliary lattice still require separate arguments.


## 44. Keeping the old local isogeny conditions, and the component constraint

### 44.1. An optional last cover after §42

The following refinement removes new local discrepancies between the two old isogenies. Choose the first compactifying curve in §42 avoiding the finite set of nongeneric discriminant strata except for the chosen ordinary two-line contacts. In making this choice one may first blow up the exceptional valuations, including their finite-cover resolutions. Avoid all the remaining exceptional divisors over irrelevant isolated strata by choosing the curve downstairs in a sufficiently large very ample system on the blown-up parameter plane, then normalizing the pullback to the equalizer cover. Equivalently work over the smooth open of the blown-up parameter plane away from the finitely many undesired points and apply Bertini to a general ample pullback on the finite normal cover, imposing the indicated finite jets. The normal surface is smooth off finitely many points. Each of the selected branches is an ordinary point of that normal cover. Extra divisors removed just to define the finite classes cause no problem when the Prym is smooth there.

On this curve the geometric inertia of the **Prym** at each deleted point is finite of exponent dividing six. The line and ordinary tangent contacts are the elliptic tails in e8-monodromy. Independent simultaneous line contacts use disjoint tails. For the cusp use [quartic_centralizer §34, (77)](quartic_centralizer.md). At the cusp $a,b$ are coordinates, and on the eight-cover they read
$$
 a=2my-m^4/3,\qquad b=y^2-2m^3y/3+2m^6/27 .
$$
A general line through the cusp has equation $a+\nu b+O((a,b)^2)$ for some $\nu$. The preimage has an ordinary node with quadratic form $2my+\nu y^2$. The involution $(m,y)\mapsto(-m,-y)$ preserves both tangent branches. Thus the vanishing cycle is invariant and the Picard–Lefschetz operator is trivial on the anti-invariant Prym. These are the generic boundaries by quartic_centralizer §34.2.

After the covers of §42.4 take a further degree-six cover by adjoining a sixth root of a rational function which has a simple zero at each remaining deleted point and at an extra good point and value one at the chosen rational origin. The extra good point is unramified in **all** finite joint data whose image is to be preserved. Total ramification there ensures disjointness from their joint Galois extension, since the defining polynomial remains Eisenstein at any prolongation of that valuation. Thus the previous joint image, including the meridian elements used in §§42–43, is preserved as an abstract image even though the new geometric inertias at the boundary are trivial. The same argument works after extension of the constants.

By the good reduction criterion the abelian schemes now extend over the entire smooth projective curve. The finite kernel $C$ and the comparison of its two realizations extend as well, since they are unramified. Spread out away from finitely many places including those above three. Outside this finite set all specializations have good reduction on both pencils. At the remaining places impose the same open conditions near the diagonal origin as in §42.5. Include the finite local Kummer images in the data that must agree there, as detailed below. This specialization is compatible with Hilbert preservation of the entire finite image.

A technical point on the local approximation is that bounded degree of the final fibre is fixed **before** choosing the neighbourhoods. There are only finitely many completion extensions of that bounded degree over any given old local field, up to isomorphism. Over each such completion local Kummer images for the finite isogenies are locally constant in these families. Inclusion of the old image follows by smooth lifting and local constancy of the finite division torsors. Apply the same inclusion for the dual isogeny, and use local Tate orthogonality for the reverse inclusion. Thus the required matching neighbourhood exists also for these images.

### 44.2. Isogenies and local dimensions

Let $A'_i$ have lattice $T_{{\rm lo},i}$, and $A_i^{\rm mid}$ have lattice $T_{{\rm mid},i}$ in the same rational representation. They are dual under the old pairing after a scalar change. The homomorphism $A'_i\to A_i^{\rm mid}$ with lattice map $\lambda$ has kernel identified with the common $C$ of §42 (up to the scalar twist over $k$). On $K$ the presentation is
$$
 B=(A'_0\times A'_1)/\Delta C,\qquad
 0\longrightarrow A'_i\longrightarrow B
     \longrightarrow A_{1-i}^{\rm mid}\longrightarrow0 .
$$
Use the inclusions with lattice $\lambda T_{{\rm lo},i}$ and the original projections onto $T_{{\rm mid},1-i}$. Set
$$
 V_i=A'_i[\lambda]\subset N,\qquad
 N/V_{1-i}=V_i^*,\qquad T'=(V_i^*)^{G_K}=Q^{G_K},\quad t=\dim T'.
$$
The assertions follow from (239)–(241) and the diagonal first image. In particular $V_0^\perp=V_1$ and $V_0\cap V_1$ has dimension three. Indeed in $Y$ the two images are $(u,-u)$ and $(0,u)$ in the original middle coordinates, with intersection generated by $H$, and both contain the bottom $R$. Here the first entry means $u\bmod W$.

At old places use the ordinary first Kummer condition on $N$ and pull back to $V_i$ or push forward to $V_i^*$. The pullback contains the first Kummer condition of $A'_i$ by functoriality. The excess dimension equals the codimension of the image of
$$
 B(K_v)/\lambda\longrightarrow A_i^{\rm mid}(K_v)/\lambda
$$
by local duality. With $D_i$ the connecting image of $A_i^{\rm mid}(K_v)$ in $H^1(K_v,C)$ this is the minimal number of generators of $D_i/(D_i\cap D_{1-i})$ over $O$: the image of $B(K_v)$ is exactly the preimage of the other connecting image. Outside the finite controls both connecting images are unramified and equal, by good reduction away from three. At the finite controls the two connecting images agree by the diagonal approximation in §44.1. Thus the total old excess $d_i^{\rm old}$ is zero with that refinement. The following calculation allows arbitrary nonnegative $d_i^{\rm old}$.

Work over $K$ with two independent characters $a,b$ split at controls, and with disjoint active supports, each split on the other support. Use at a new place the pure condition of zero Frobenius up to coboundary and arbitrary compatible inertia. Choose a Frobenius lift with both characters zero and take norm one modulo three. For the residual action $F$ set
$$
 D_{i,v}^{\rm new}=((F-1)N\cap V_i)/(F-1)V_i,\qquad
 d_{i,v}^{\rm new}=\dim D_{i,v}^{\rm new}.
$$
This is the excess in the pullback to $V_i$ over its own pure condition. The inertia condition is unchanged, and the displayed quotient is the remaining freedom in the Frobenius coordinate. On the dual the inertia coordinate is the image of $N^F$.

The pairing of $D_{0,v}^{\rm new}$ and $D_{1,v}^{\rm new}$ given by
$\langle x,(F-1)^{-1}y\rangle$ is perfect. The choice of inverse is immaterial by orthogonality to $N^F$. Changing representatives by $(F-1)V_i$ is harmless since $V_0\perp V_1$. For nondegeneracy, the preimage of $V_1$ under $F-1$ has annihilator $(F^{-1}-1)V_0=(F-1)V_0$ by linear duality, and likewise on exchanging the factors. Write $d^{\rm new}$ for the sum of the common dimensions.

A character multiple $a t_0$ or $b t_0$ with $t_0\in T'$ in $V_i^*$ satisfies the projected local condition precisely when at its active sites $t_0$ lifts to $N^F$. Represent $t_0$ by the diagonal middle element $n_{t_0}=(\lambda\tilde m,\lambda\tilde m)$ for $m\bmod W=t_0$. Its differential lies in $R$. The obstruction to the fixed lift is the class of $(F-1)n_{t_0}$ in $D_{1-i,v}^{\rm new}$. These obstruction subspaces on the two sides are orthogonal to each other by the perfect pairing just computed, since $R$ pairs trivially with every such middle element. Consequently if $c_i$ is the codimension retained as a loss in the $2t$-dimensional space of character multiples on side $i$, then
$$
                          c_0+c_1\le d^{\rm new}.                  \tag{245}
$$
The multiples are independent in global cohomology by their inertia at the disjoint supports.

### 44.3. A compulsory dimension lower bound

Use $S$ for the resulting Selmer space on $N$, $S_i$ for the pullback on $V_i$ and $S_i^*$ for the pushforward on $V_i^*$. The latter two local conditions are dual since $N$ is self-dual and the conditions on $N$ are self-annihilating. Let $n_i$ denote the dimension of the image of $S_i$ in $S$. Its kernel is the image of $T'\subset V_{1-i}^*$ under the connecting map and has dimension $t$ since $N$ has no invariants. Poitou–Tate dimension comparison gives
$$
 n_i=\dim S_i^*-2t+d_i^{\rm old}+d^{\rm new}.                     \tag{246}
$$
Indeed the global invariant correction for $V_i,V_i^*$ is $-t$, and the sum of local dimensions minus invariant dimensions is zero for the ordinary first condition. At places above three the logarithm contributes $4[K_v:\mathbf Q_3]$ since $\lambda^2=-3$ in dimension eight, exactly compensated by the complex places. New pure conditions before pulling back have the same dimension as unramified ones.

Use the connecting obstruction pairing between $S_i^*$ and $S_{1-i}^*$ for lifting through $N$. Its left radical is the image of $S$ in $S_i^*$, with kernel of the projection from $S$ exactly the image of $S_{1-i}$. To recall the proof, lift a cocycle on $V_i^*$ to a global one-cochain on $N$, and take local cocycle lifts in the local conditions, correcting by coboundaries so their projections coincide literally. The differential and differences are a degree-two class for $V_{1-i}$ with its pullback conditions, dual by Poitou–Tate to $S_{1-i}^*$. Its vanishing is equivalent to correcting the lift by a global cochain with the required local discrepancies.

The projected mark on either side gives zero in this pairing whenever $\eta_B\in S$. For the second side this follows also by pairing the global lift cochain with the genuine Selmer cocycle on $N$ and using local isotropy. The retained character multiples on the two sides pair to zero with each other. Indeed lift $a t_0$ by the cochain $a n_{t_0}$. Its differential is bottom-valued and pairs identically to zero with a second lift of this form since both middle lifts are perpendicular to $R$. At every active prime choose a fixed lift of the corresponding $t_0$ for the local cocycle. The local difference is the character times the difference of lifts, and pairs trivially with the other retained class. For different characters this follows from disjoint local splitting, and for the same character the scalar cup is zero by alternation in odd characteristic. The scalar pairing coefficient is constant under the local group since the second $t_0'$ is invariant and the two chosen global and local lifts differ on conjugation by a bottom element. At split controls there is no local correction, and away from the list unramified cups contribute zero.

Assume the original $\eta$ is nonzero in $H^1(K,M)$ and all active sites preserve $\eta_B$. Each projected mark is independent of the retained character multiples by projection to $M$ and by inertia. Thus the obstruction pairing has a zero subrectangle of dimensions $1+2t-c_i$ and $1+2t-c_{1-i}$. Bounding the rank out of the first subspace by the codimension of the second gives
$$
\begin{split}
 \dim S
 &\ge n_{1-i}+1+2t-c_i-\{\dim S_{1-i}^*-(1+2t-c_{1-i})\}\\
 &\ge 2t+2+d_{1-i}^{\rm old}.                                     \tag{247}
\end{split}
$$
In particular the auxiliary construction cannot reduce this pure space to the mark and one additional vector if $t>0$, even using arbitrary coupled residual Frobenius actions. This bound is for the total space over $K$, or the sum of the two signs. It does not give the dimension surviving along a nonconstant formal branch.


**Convention for §§42–44.** In the affine equalizer and its cohomology over the signed ground field use $T^+=T_3 A\otimes\chi$, so its reduction has the geometric Picard action and its second term has the lower sign of e8-initial. Equivalently twist both entries of the affine comparison together over that ground field. The lattices of the actual abelian varieties carry their ordinary Tate action. The sublattices are unchanged by a common sign, and the identifications with points, the local Kummer comparisons and the dimension assertions are over $K$.
