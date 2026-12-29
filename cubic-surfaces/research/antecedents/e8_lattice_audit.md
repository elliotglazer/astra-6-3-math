> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 5–195*

## 1. The integral pencil lattice and its two visible sublattices

Let $X/k$ be a smooth cubic surface in characteristic zero. Use a line cutting out three distinct points away from all surface lines, whose pencil has twelve singular plane cubics, all irreducible and nodal. These conditions hold on a nonempty open. Indeed the Gauss map is finite by ampleness, the reduced dual has generic ordinary one-point contact by reflexivity and separability, and pullback of its hyperplane bundle gives degree $2^2\cdot3=12$. A general line of planes cuts the dual transversely on this open and avoids all planes containing lines on the surface.

Let $p:S\to B=\mathbf P^1$ be the blown-up pencil with fibre $F=H-E_1-E_2-E_3$, where $H=-K_X$ denotes also its pullback. Write $E$ for the generic Jacobian. Over geometric constants a base point section trivializes the degree-zero Picard obstruction. Every divisor on the generic fibre extends by closure. If trivial there, subtract the divisor of the generic principal function to leave only vertical divisors, all multiples of $F$ in the Picard group. Thus restriction gives a canonical equivariant identification
\[
 R=F^\perp/\mathbf Z F=E(\bar k(B)),\qquad M=R/3R.
\]
In a plane model $h_0,e_1,\ldots,e_9$ of this blowup $F=3h_0-\sum e_i$. The span of $F$ and $E_1$ is unimodular, so $R$ is unimodular of rank eight. The classes $e_i-e_{i+1}$ for $1\le i\le7$ and $h_0-e_1-e_2-e_3$ have the negative $E_8$ Cartan matrix of determinant one and are a basis. In particular there is no geometric function-field torsion.

There is a potential factor of three if the two visible root lattices are split too early. Write $R_X=H^\perp\subset\operatorname{Pic}(\bar X)$ and $R_E=\{\sum a_i E_i:\sum a_i=0\}$. The orthogonal sum $R_X\oplus R_E$ has index three in $R$. The quotient is given by $\deg_X D=H\cdot D\bmod3$ for $D+\sum a_i E_i\in F^\perp$, with a generator $r=\ell-E_1$ for any surface line $\ell$. In fact
\[
             3r=(3\ell-H)+(\textstyle\sum E_i-3E_1)\pmod{\mathbf Z F}.
\]
Each summand injects separately modulo three. Their images intersect in the isotropic line spanned by $H=\sum E_i$ in $M$, and their sum has dimension seven. Here reduction in $F^\perp$ commutes with taking the kernel of degree, since intersection with $F$ is surjective integrally. The two marked cocycles $g\ell-\ell$ and $gE_1-E_1$ differ by the coboundary of $r$. This identification uses the extra generator of the full lattice. It need not hold in the direct sum. The same calculation gives
\[
 V=(\operatorname{Pic}(\bar S)/\mathbf ZF)/3,\qquad
 0\longrightarrow M\longrightarrow V\xrightarrow{F\cdot-}\mathbf F_3\longrightarrow0.
\]
The affine space of centres in [e8-initial §1](e8-initial.md) is exactly the fibre of $1$ here.

## 2. The Hecke operator before and after reduction

Geometric inertia on $E[3]$ at each node is a transvection by the local multiplicative model with Tate parameter of order one. These inertias generate geometric monodromy, since $B$ has no nontrivial connected finite étale covers. Their fixed lines cannot all coincide by the torsion-freeness just proved. Two distinct fixed lines give upper and lower elementary matrices in a basis of those lines, so the group is $\mathrm{SL}_2(\mathbf F_3)$. The normalized nonzero-label cover $D$ and its quotient $D_+$ by negation $\iota$ are geometrically connected. The local cycles have lengths $(1,1,3,3)$ and $(1,3)$ respectively. Riemann–Hurwitz gives genera $17,9$, hence $D\to D_+$ is étale and the Prym $A$ has dimension eight.

Fix a primitive cube root $\zeta$ and define $U$ by pullback along the second projection and pushforward along the first for $e_3(T,S')=\zeta$. In a symplectic basis $e,f$ of labels use representatives $e,f,e+f,e-f$. On odd-valued functions in these coordinates the matrix is
\[
 U=\begin{pmatrix}
 0&1&1&-1\\ -1&0&-1&-1\\ -1&1&0&1\\ 1&1&-1&0
 \end{pmatrix}.
\]
It is skew and $U^2=-3I$. The fibre sum pairing on odd functions is **twice** the ordinary dot product. Transposing the correspondence changes $\zeta$ to $\zeta^{-1}$, as does cyclotomic conjugation. These identities hold on the Jacobian anti-part by moving divisors off the branch locus. The Smith factors of this matrix over $\mathbf Z$ are $1,1,3,3$, by its determinant, a unit minor of order two and the square relation. Modulo three the image and kernel are both the two-dimensional plane of functions
\[
                T\mapsto \log_\zeta e_3(v,T).
\]
Indeed the $i$th column reduces to that function for $v=-T_i$. The cokernel in characteristic three identifies with the label space by $a\mapsto-\sum_i a_i T_i$. For a nodal inertia fixing $e$ and taking $f$ to $f+e$, the invariant vectors are $(a,b,b,-b)$, on which $U(a,b)=(3b,-a)$. In particular the induced cokernel still has dimension one and maps to the fixed label line. There is no further local factor of three.

The matrix $(U-1)/2$ on free odd functions is generally half-integral. On the actual abelian variety it is integral. Write $\pi:D\to D_+$. The three partners over a label select one in every other pair, so $U\pi^*=-\pi^*$ on $\operatorname{Jac}D_+$, by factoring the sum over all pairs through $\operatorname{Jac} B=0$. For a geometric $x\in A[2]$, the associated line bundle on $D$ is $\iota$-invariant. Rescaling an isomorphism to its transform by a square root makes it a linearization, so it descends to $D_+$. Its degree downstairs is zero. Thus $U-1$ kills the entire étale kernel of $[2]$ on $A$. Unique factorization through $[2]$ gives $h=(U-1)/2\in\operatorname{End}(A_{k(\zeta)})$ with $h^2+h+1=0$ and $h^\dagger=h^{-1}$. The convention of [e8-initial](e8-initial.md) uses $\sigma=h^2=(-1-U)/2$, the reciprocal twist orientation. Neither operator is being asserted to be an automorphism of the curve.

The actual Tate lattice $T_0=T_3A$ is free of rank eight over $\mathcal O=\mathbf Z_3[U]$, a DVR with $U^2=-3$. Indeed it is torsion-free there by the field action on $T_0\otimes\mathbf Q_3$. In a basis $v_i,Uv_i$ of the underlying $\mathbf Z_3$-module the blocks of $U$ are $\left(\begin{smallmatrix}0&-3\\1&0\end{smallmatrix}\right)$. Equivalently the lattice is the odd summand of $H^1(\bar D,\mathbf Z_3(1))$, since the norm sequence splits at three by pullback and division by two. If $\chi$ is the mod-three cyclotomic sign, then $gUg^{-1}=\chi(g)U$. Thus
\[
   (T_0\otimes\chi)/U(T_0\otimes\chi)\ \simeq\ A[U],
   \qquad \bar v\longmapsto U(v\bmod 3).
\]
Division by $U$ gives the negative of this convention. Without the twist on the lattice this formula is equivariant only up to $\chi$. Over $k(\zeta)$ or on geometric monodromy the distinction disappears. Over $k$ the isogeny is $U:A\to A^\chi$ in descended notation. Changing the cubic scalar does not change $A[U]$, since $h-1=-h^2U$.


## 3. The mark as an actual line-bundle class

For $P\in R$, take its three-division torsor on the generic elliptic curve over $\bar k(B)$. Pull back to $\bar k(D)$ and evaluate against the tautological label $T$ by $e_3$. This is an unramified $\mu_3$-character. Indeed at good fibres the division cover is étale. At an $I_1$ parameter the section meets the smooth locus, which has connected geometric special fibre $\mathbf G_m$. Division by three there lifts by étaleness over the strict henselization. This applies before pulling back along any label branch. Kummer theory on the proper curve, using divisibility of the geometric constants, identifies the character with a class in $\operatorname{Pic}^0(\bar D)[3]$. It is odd and hence in the Prym, since $(1-\iota)$ has image $A$ and $2$ acts invertibly at three. This constructs
\[
              j(P)=e_3(\partial_3P,T).
\]
It is equivariant even before adjoining $\zeta$, as the target is $\mu_3$ and the pairing is canonical.

The norm over the three partners pairs the same division torsor with their sum, which is zero. Therefore $Uj=0$. For injectivity, a vanishing character also vanishes after restriction to the geometric full-level field and so do its conjugates. The labels span $E[3]$, so the division cocycle is zero on the full-level subgroup. In $H^1(\mathrm{SL}_2(3),\mathbf F_3^2)$ multiplication by $-1$ acts both trivially by centrality and by negation on coefficients, forcing this group to be zero. Thus $P\in3R$. The two dimensions are eight by §§1–2, proving the equivariant isomorphism
\[
                           j:M\xrightarrow{\;\sim\;} A[U].
\]
On divisors the following construction records its precise relation to the obstruction. Let $Y$ be the smooth resolution of $S\times_B D$, with map $f:Y\to D$. It exists over $k$ by blowing up the reduced singular points. Over geometric constants the two ramified labels at each node give $xy=w^3$, resolved by one blowup into a fibre of type $I_3$. All other bad labels give $I_1$. The blowup is equivariant for $\iota$. Use the base point section $O=E_1$ over geometric constants.

For either sign put $L_{\pm}=(O\pm T)-(O)$, using the section divisors. If $P\in R$ then
\[
             t_{-P}^*L_+-L_+ \ \sim\ f^*N_P
             \quad\text{with}\quad [N_P]=\epsilon j(P),\quad
             \epsilon\in\{1,-1\}.
\]
The sign is common to the entire construction. Here is a verification. A section over the original semistable pencil lands in the identity component after this base change, so translation fixes each fibre component. To see this in the local multiplicative model with parameter $q$, a representative of valuation zero before base change has valuation zero afterwards. Translation by such a unit preserves the cyclic component labels and acts on each smooth component by multiplication. It extends across the nodes of the regular polygon model, or one can avoid this extension by using the generic translate and comparing section divisors directly. The translated section and its original meet corresponding components, hence their difference has multidegree zero in the indicated difference of divisors. On the generic fibre translation preserves degree-zero classes. A vertical divisor with every component degree zero is a sum of whole fibres by the intersection matrix. Pullback is injective by the section.

Choose $b$ on the generic elliptic curve with divisor $3L_+$ there. On $Y$ its divisor is $3L_+$ plus a vertical divisor. Thus if $\operatorname{div}q_P=t_{-P}^*L_+-L_+-f^*N_P$, the function
\[
                 d_P=\frac{b(Z-P)}{b(Z)\,q_P(Z)^3}
\]
lies in $\bar k(D)^\times$ and has divisor $3N_P$. The vertical terms cancel by the component assertion. In particular $[N_P]$ is killed by three. On the generic elliptic curve choose $a$ of divisor $[3]^*((T)-(O))$, principal since $3T=0$, and normalize $b$ so that $a^3=b\circ[3]$. The functions can be taken over $\bar k(D)$ by descent of rational principal divisors. For $3P'=P,\ 3Z'=Z$, the ratio $a(Z'-P')/a(Z')$ is invariant under translating $Z'$ by $E[3]$ since the two Weil multipliers cancel. Dividing by $q_P(Z)$ gives a cube root of $d_P$. Its conjugate ratios are exactly the Weil multipliers against $\partial_3P$, up to the convention for the pairing. This proves the formula. Replacing $T$ by $-T$ negates the result.

Set $M_O=L_+-L_-$. For every $g\in G_k$, the translation comparing the two origins is by $gE_1-E_1$. Thus in the actual Picard group of $\bar Y$ one has
\[
           gM_O-M_O=f^*\big(2\epsilon j(\eta_g)\big),
           \qquad \eta_g=gE_1-E_1\pmod{3R}.                  \tag{1}
\]
There is no correction by an exceptional class in (1). In particular this computation identifies the needed representative even without using the Hochschild–Serre edge on the label curve.

## 4. A direct zero-cycle of degree prime to three

Assume $j_*\eta$ maps to zero in $H^1(k,A)$, equivalently it is in the Kummer image for $U:A\to A^\chi$. Pick $Q\in A(\bar k)$ with $gQ-Q=-2\epsilon j(\eta_g)$ for the actual cocycle. This is possible even if Kummer equality was given only in cohomology, by adding a first-kernel point to a lift. Then
\[
                         N=M_O+f^*Q
\]
is an invariant geometric line-bundle class on $Y$. Moreover $\iota^*N=-N$. The obstruction to descending $N$ is in $\operatorname{Br}(k)$ and is functorial for $k$-automorphisms of the variety, hence killed by two. Consequently $2N$ is represented by a line bundle over $k$.

There are $24$ geometric $I_3$ fibres. At each, number the two exceptional components $C_1,C_2$ so that $O+T$ meets $C_1$. Indeed the six nonfixed labels are the Tate points with valuations $1,2$ modulo three in the ramified coordinate, and negation exchanges these components. The degrees of $M_O$ on $C_0,C_1,C_2$ are $(0,1,-1)$. The class $3M_O$ is vertical up to equivalence by restriction to the generic fibre. Since $C_i^2=-2$ and $C_1C_2=1$, its exceptional part is $-\sum(C_1-C_2)$. Whole fibres pair to zero with $M_O$, as do the pullbacks from $D$. It follows that
\[
              3M_O^2=-2\cdot24,\qquad N^2=-16.
\]
The square of the descended $2N$, pushed forward under $Y\to X_k$, has degree $-64$. This already suffices.

One can get degree $-16$ directly as well. The obstruction to descending $N$ vanishes on restriction to $k(D)$ because there it is the obstruction for $2T$, killed by three as well as by two. Hence there is a line bundle on the generic plane over $k(D)$ of class $2T$. Extend it by closing a divisor on the smooth $Y$, obtaining a $k$-class $N'$. Over geometric constants $N'-N$ differs from a pullback from $D$ by a unique sum of exceptional components with integral coefficients. Existence follows by verticality and multiplicity one of each original component, and uniqueness follows from the nonsingular exceptional intersection matrices. The chosen complement to the exceptional components, the original component in each fibre, is intrinsically specified by the blowdown. The sum is therefore Galois invariant and defines an actual divisor over $k$. Subtracting it from $N'$ gives a $k$-line bundle of square $-16$ since the remaining pullback has zero intersection with a generic-fibre degree-zero class.

Over any finite extension of the initial ground field of degree coprime to three one pushes the resulting zero-cycle down, multiplying its degree by the extension degree. A closed point of degree prime to three must occur in its support. For a cubic surface this yields a rational point by [Alexeev–Schreieder, Theorem 1.2 and Corollary 1.3](https://arxiv.org/pdf/2609.15930#page=2). The cited theorem is an external input here. No rational point search bound is inferred from it.

This proof also separates the local use of [conductor_three §§19–20](conductor_three.md) from the global implication. The special centre is useful to place the original mark in Selmer. On any good pencil the implication from a genuine **untwisted** mark needs no such centre. A class genuine only after twisting by $h^\chi$ first gives this construction over the corresponding cubic field. Its pushforward to $k$ has degree divisible by three. The equality $h|_{A[U]}=1$ does not enter the untwisted descent of $Q$.


## 5. Comparing the residual form with the intersection form

There is an intrinsic comparison using only the given pencil. Use the cup-and-trace convention for the Weil pairing on all geometric Jacobians, including the fibres. See [Bleher–Chinburg, (1.1)–(1.2)](https://arxiv.org/pdf/2101.00329#page=1). Trivialize the coefficients by $\zeta$ over geometric constants. Reversing one pairing convention can change an overall sign.

Write $u:B^\circ\hookrightarrow B$ for the smooth-pencil open, $\mathscr E=u_* E[3]$ and $\mathscr W=((D\to B)_*\mu_3)^-$. For this paragraph all curves and surfaces are geometric. With the notation of §2, let
\[
  i(v)(T)=\det(v,T),\qquad l(a)=-\sum_i a_i T_i.
\]
These are independent of choices of representatives and equivariant geometrically. There is a short exact sequence on the **whole** base
\[
           0\longrightarrow\mathscr E\xrightarrow{i}\mathscr W
                 \xrightarrow{l}\mathscr E\longrightarrow0,\qquad U=i l.
\]
At a bad point use $(a,b,b,-b)$ of §2 to check exactness on inertia invariants. Both $H^0(B,\mathscr E)$ and $H^2(B,\mathscr E)$ vanish. The former follows by monodromy, the latter from compactly supported duality on the open and the dimension-zero support of the quotient by $u_! E[3]$. Finite direct image and Kummer theory identify $H^1(B,\mathscr W)$ with $A[3]$. Consequently the quotient by $U$ on this group identifies by $l_*$ with $H^1(B,\mathscr E)$, and $i_*$ is injective. The class $j(P)$ is $i_*\alpha_P$, where $\alpha_P$ is the division character in $H^1(B,\mathscr E)$. Indeed it is locally zero near the singular fibres and has the prescribed generic restriction.

On the sheaf $\mathscr W$, the trace pairing with $U$ in the second variable satisfies
\[
                    \operatorname{tr}(a\,Ub)=2\det(l(a),l(b)).
\]
Check this on the smooth open from the matrix. The equality extends as a sheaf identity since the target is constant and restricts injectively to the direct image from the open. In the ramified stalk the finite trace counts the three colliding labels with multiplicity three. Thus for $x,y\in A[3]$ projecting under $U$ to $j(P),j(Q)$ the Jacobian pairing satisfies
\[
               e_D(x,Uy)=2\int_B\det(\alpha_P\smile\alpha_Q).       \tag{2}
\]

For the Leray calculation of $p:S\to B$, one has $R^1p_*\mu_3=\mathscr E$. At an $I_1$ fibre its first cohomology maps isomorphically to the invariant line, since pinching a primitive vanishing circle gives the nodal fibre and dualizing gives the annihilator of that circle. The second-direct-image trace is an isomorphism for integral fibres, as seen also from the section of degree one. The degree-zero classes in $H^2(S,\mu_3)$ modulo the fibre class are therefore $H^1(B,\mathscr E)$ by Leray. In bidegree $(1,1)$ there are no possible higher differentials. The image of a degree-zero divisor $P$ is $\alpha_P$ up to a fixed convention sign. One can check on the smooth open by taking local third roots of the relative degree-zero class and using their differences as the mixed component of its Kummer Chern class. Such lifts exist étale locally, and rigidification by the section removes pullbacks from the base. Restriction from $H^1(B,u_* E[3])$ to the open is injective. The same calculation consequently applies on the compact base.

The Leray product of two classes of bidegree $(1,1)$ picks up a minus when the first fibre degree crosses the second base degree. Fibre cup-and-trace is the determinant pairing. Hence
\[
                   P\cdot Q=-\int_B\det(\alpha_P\smile\alpha_Q).
\]
Together with (2) this identifies $e_D(x,Uy)$ with $-2(P\cdot Q)$ modulo three for the restricted Jacobian polarization. The principal Prym form is half of this, giving $-(P\cdot Q)$. Swapping the location of $U$ negates the form. In particular the residual pairing used in arithmetic is a nonzero scalar multiple of the intersection form even if the coefficient and polarization conventions differ. The computation does not use irreducibility of the residual action.

As an additional check independent of the sign, (2) detects the same orthogonal hyperplanes as the vanishing directions of [e8-monodromy](e8-monodromy.md). For a collision at a line $\ell$ with the $i$th base point on it the root is $r=\ell-E_i$. The two sections coincide in the limiting pencil away from the collision. Thus their Kummer difference is zero on the exterior of the two colliding branch values. Any class orthogonal to $r$ has multidegree zero on the limiting two-component plane, since $r$ is the component with $\ell$ on the blown-up special pencil. A local third in the relative Picard identity component exists by divisibility of the special torus and étaleness, giving a zero character over the shrinking discs. Orthogonality in $R$ reduces onto the orthogonal hyperplane in $M$ by primitivity and unimodularity. This verifies both the direction and the kernel.


## 6. Boundary actions and the full geometric congruence subgroup

Here is a check on the geometric inputs to [e8-monodromy](e8-monodromy.md), [e8-initial §§14, 22](e8-initial.md) and [conductor_three §§25–26](conductor_three.md). The lattice computation permits a direct comparison of the orientations of the two meridians. Work geometrically over $\mathbf C$, hence also on the algebraic Tate module by comparison at each finite level.

Consider first axes through a general $z\notin X$. The discriminant in the net of planes through $z$ is an irreducible plane curve. It is the general plane section of the reduced dual. The crossing points are the planes spanned by $z$ and one of the surface lines. Their sections are the line and a smooth conic meeting twice transversally, since restricting the residual conic pencil to the line gives a separable morphism of degree two. The two node smoothings are independent by evaluation at the two points. The other singularities of the discriminant are ordinary cusps as in [quartic_centralizer §34.1](quartic_centralizer.md). In particular a reduced irreducible cuspidal cubic has a versal two-parameter smoothing here. On the full space of planes the point evaluation and evaluation to first order along the double tangent are independent, and a general net cuts the resulting cusp stratum transversally.

The dual plane of pencils has three kinds of boundary divisors, with worse incidences of codimension at least two.

* A pencil through a crossing with simple incidence of its axis with $\ell$ has two parallel primitive vanishing cycles. Both are positive nodal monodromies. The two singular values separate linearly in a transverse parameter.
* A pencil simply tangent to the smooth discriminant has the very same nodal monodromy at both nearby singular values, with separation proportional to the square root of the transverse parameter up to a unit. This contact exchanges exactly two base points. The axis is an ordinary tangent by the first variation of a node and generic avoidance of order-three tangent lines. The latter family has dimension at most two, by the two asymptotic directions at an ordinary point, the unique such direction at a rank-one parabolic point and finiteness of points with second form identically zero. The last finiteness follows from finiteness of the Gauss map in characteristic zero.
* A pencil through a cusp, transverse to the cusp tangent, has trivial inertia on the Prym. In the coordinates of [quartic_centralizer (77)](quartic_centralizer.md) the two smoothing coordinates are $a=2my-m^4/3$, $b=y^2-2m^3y/3+2m^6/27$. These equations follow by imposing a triple root in the Weierstrass tangent equation. A line with linear term $\alpha a+\beta b$, $\alpha\ne0$, has inverse image with a node of tangent cone $y(2\alpha m+\beta y)$ at the sole point over the cusp. Negation sends $(m,y)$ to $(-m,-y)$ and preserves each branch. The vanishing circle is therefore invariant, so a power of its Dehn twist acts trivially on odd homology.

The axis incidence of the three points is transitive since its total space is an open in $X$ projected from $z$. The simple tangent gives a transposition, making the residual group $S_3$. The identification by $j$ carries this action to the exceptional indices. On the ordered cover the residual group is trivial.

### 6.1. Common orientation without a global residue calculation

At either of the first two divisors, after ordering the points in the tangent case, both singular values separate to order one. In the pencil disc the two nodal loops act by the same transvection $f\mapsto f+c e$ in a symplectic basis with $e$ the vanishing class. The sign $c=\pm1$ is common to **both** types. One can compute it in a single positive Tate smoothing by following the cube root of the Tate parameter. Reversing both basis vectors has no effect. Equivalently positive Dehn twists about primitive circles on an oriented torus are all conjugate symplectically.

There are two trivial sheets and the mutually negative triples $T_i=f+ie$ and $-T_i$, $i\in\mathbf F_3$. The capped pieces on the triples have equations
\[
                         w^3=x^2-s^2
\]
after analytic centering, reparametrizing and taking the cube root of a unit. The covering exponents are the same at both branch values. These are once-punctured tori before capping, by the connected boundary and Euler characteristic $-1$. The homology of each capped piece splits integrally and orthogonally, since its boundary separates. The exterior capped family is smooth across $s=0$. Taking the odd part at three therefore splits off one unimodular rank-two moving lattice. In particular there is no index-three ambiguity from averaging a projector over the order-three local action.

Let $R$ shift the label $T_i$ to $T_{i+1}$ on the first triple. The deck transformation multiplying $w$ by a fixed positive cube root of unity is $R^c$ when the local generator is chosen by the positive loop. For $T_i$ the two partners lying in the triples are $T_{i-1}$ and $-T_{i+1}$, since $\det(T_i,T_j)=i-j$. The other partner is on a trivial sheet. On odd cohomology of the moving piece this gives
\[
                 U=(R^*)^2-R^*,\qquad h=(R^*)^2 .
\]
Indeed pullback through either trivial sheet contributes zero there, and $1+R^*+(R^*)^2=0$ on the capped elliptic piece. The local correspondence on the two triples is just a sum of graphs of these shifts, also across the branch points by normalization. To see the moving piece is preserved, it is the rational image of monodromy minus one and is already integrally split.

The rescaling $x=sX,\ w=s^{2/3}W$ gives the same physical return map $w\mapsto\zeta^2 w$ in both cases. Thus with either cohomological transport convention the local rotations are multiplication by the **same** one of $h^{\pm1}$ on their respective lines. Before ordering, the simple tangent has additionally a sign on this line from $x=s^{1/2}X$. This checks the relative meridian signs required for (14) in e8-initial independently of the divisor relation on the ordered $K3$ surface. It also shows directly that the two rotations are nontrivial modulo $U^2$.

The moving direction at the ordered tangent is $u_{ij}=E_i-E_j$ by the original transposition. At a line contact it is $r_{\ell i}=\ell-E_i$ by §5. In either case $r^2=-2=1$ modulo three. The complementary lattice reduces to $r^\perp$ for the residual form. Consequently, with one common normalization by a unit sign, the first coefficient $(g-1)/U\bmod U$ is
\[
                           P_r(v)=r(r\cdot v).
\]
An axis family through the fixed $z$ already has all these directions by full permutation monodromy. On the full Grassmannian the codimension-one boundary types are the same by the incidence description of tangents at smooth points and lines meeting the singular curves of the dual. A finite set of exceptional dual points gives only codimension at least two in the Grassmannian.

### 6.2. Integral group

Write $\mathcal U$ for the group of $\mathcal O$-linear automorphisms of $T_0$ preserving the alternating polarization pairing, and $\mathcal U_i$ for its kernel modulo $U^i$. For either axis family the ordered geometric image is precisely
\[
               \{g\in\mathcal U_1:\det_{\mathcal O}g\in\mu_3\}.       \tag{3}
\]
Here $\mu_3$ is in $\mathcal O^\times$. Indeed before ordering the determinants belong to $\mu_6$ because the ambient parameter plane or Grassmannian is simply connected and the meridians above normally generate. One can contract a loop and put its contracting disc transversally to the smooth divisors, avoiding their exceptional loci. On ordering, reduction of the determinant is one.

For the reverse inclusion, first the $P_r$ span the self-adjoint space. Test a quadratic form $q$ on their $84$ vectors. For $i\ne j$ the differences between $r_{\ell i},r_{\ell j}$ give $u_{ij}$ in the radical if $q$ vanishes on all these vectors and the $u_{ij}$. Indeed the two sets with indices $i,j$ span $M$ by the differences of the lines and the two independent exceptional coordinates modulo the diagonal. The descended form on $\operatorname{Pic}(\bar X)/\langle 3,H\rangle$ vanishes on all lines. In the plane basis let $a=q(h_0)$ and $b_i=b_q(h_0,e_i)$ for the polarization $b_q$. Then $q(e_i)=0$, $b_q(e_i,e_j)=b_i+b_j-a$ from the pair lines. The conic missing $e_i$ gives $2\sum_{j\ne i} b_j=0$. This forces the $b_i$ equal, hence zero since $5$ is a unit. Orthogonality to $H$ gives $5a=0$. Thus $q=0$.

For any $i\ge1$ the coefficient in grade $i$ of the unitary filtration is self-adjoint for $i$ odd and skew-adjoint for $i$ even. To see this for the actual pairing $e$, use the perfect $\mathcal O$-valued Hermitian form $e(x,Uy)-U e(x,y)$, linear in $x$, conjugate-linear in $y$. The determinant-one condition imposes trace zero in each grade. Commutators of grade-one terms yield all skew terms in grade two. Commutators of skew and symmetric matrices span the trace-zero symmetric matrices, and commuting the latter with symmetric matrices again spans the skew matrices. In an orthogonal basis these statements follow by using a single diagonal idempotent against one off-diagonal pair, and using the skew and symmetric versions of the same pair to generate a difference of diagonal idempotents. The factor two is a unit. All these commutators have determinant one. Successive approximation, using closedness of the geometric image, supplies the entire determinant-one subgroup of $\mathcal U_2$. The first grade already spans everything, and a determinant in $\mu_3$ congruent to one modulo $U^2$ equals one. This proves (3).

In particular the scalar $hI$ actually occurs in the ordered geometric image at all finite levels. It does not follow that an arbitrary scalar twist is induced by specializing the axis. Formula (3) is a monodromy statement.
