> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 1065–1958*

## 19. An Euler characteristic test on a whole family

There is also a different reduction to a single abelian variety. It uses the order-three point of the generic Jacobian directly, without choosing any one of its three flex triples. All dimensions below are absolute. It does not use the fixed-prime contact hypotheses in paper 8.

### 19.1. Vanishing of one line-bundle obstruction suffices

Let $D$ be a smooth projective geometrically integral curve over a number field $k$ of degree prime to three over $\mathbf Q$. Let $s:D\to\check{\mathbf P}^3$ have degree $d'=\deg s^*\mathcal O(1)$ prime to three. Suppose that the generic plane section $C$ of $X$ is smooth and that the singular fibres are above closed points of degree divisible by three. The latter condition is automatic on a negative input if the planes avoid the tritangents. An irreducible singular cubic has a rational singular point, and a line plus a conic has a rational line.

Suppose $T\in\operatorname{Pic}^0_{C/k(D)}(k(D))$ is a nonzero torsion point. Write
\[
 b=\partial T\in\operatorname{Br}(k(D))
\]
for the obstruction to representing $T$ by an actual line bundle, from the usual Picard–Brauer exact sequence. Then
\[
                              b=0\quad\Longrightarrow\quad X(\mathbf Q)\ne\varnothing .
                                                                    \tag{47}
\]

Indeed let $S_0\subset X_k\times D$ be the incidence surface. The exact sequence of its defining divisor gives
\[
 \chi(\mathcal O_{S_0})=\chi(\mathcal O_X)\chi(\mathcal O_D)
      -\chi(\mathcal O_X(-1))\chi(s^*\mathcal O(-1))=d' .
\]
Here $\mathcal O_X(-1)=\omega_X$ and both surface Euler characteristics are one. The family is flat, by the relative Cartier divisor criterion, and integral by the generic fibre. Resolve the surface, without changing it above the smooth-family open. For the resulting smooth projective $S$ the difference in Euler characteristics is a multiple of three, since the cone of the map of structure sheaves to the derived pushforward is supported over the finitely many bad parameters. Coherent Euler characteristics with such support are integer combinations of the residue degrees, by pushing further to $D$.

If $b=0$, extend a representing divisor by closure to obtain a line bundle $\mathcal L$ on $S$. On every smooth fibre it is nontrivial of degree zero. In fact it induces a section of the relative Jacobian on that open, killed by the order of $T$ by separatedness. The kernel is finite étale there since the base is a curve over a characteristic-zero field. The zero section and this section never meet. Both cohomology groups of $\mathcal L$ vanish on every smooth fibre. Hence $\chi(\mathcal L)\equiv0\bmod3$ by cohomology and base change and the same support calculation. Surface Riemann–Roch now gives
\[
       \deg\big(c_1(\mathcal L)\cdot(c_1(\mathcal L)-K_S)\big)
                   =2\big(\chi(\mathcal L)-\chi(\mathcal O_S)\big)
                   \equiv -2d'\not\equiv0\bmod3.
\]
Push this zero-cycle to $X$ and use prime-to-three descent. This proves (47). Torsion is important. For a nontorsion section its extra intersections with the identity on the smooth open would also have to be counted.

### 19.2. An all-input class in the Tate–Shafarevich group of dimension at most fourteen

Take a general centre $z$ of §1 over its field $k_0$, avoiding all tritangent planes. In its plane of hyperplanes intersect with the equianharmonic equation $c_4=0$. The invariants $c_4,c_6$ of a varying plane section are forms of degrees four and six on dual space, with the convention $y^2=x^3-27c_4x-54c_6$ for the Jacobian. This follows from their determinant weights on the rank-three bundle of planes, as in [geometry.tex](../reductions/geometry.tex). The quartic is not identically zero since a general tangent plane section is nodal. Indeed the Gauss map is finite by ampleness of its pullback of $\mathcal O(1)$, and generically étale onto the smooth open of the dual by characteristic zero. Biduality gives one tangency generically, so the dual surface is irreducible of degree $3\cdot2^2=12$. The degree-four locus and this dual therefore have no surface component in common. A general centre gives at most a finite intersection of these loci in its plane.

Choose a geometric component of the quartic slice, passing to its field of definition $k_1$. Both $[k_1:k_0]$ and its degree $d$ may be taken prime to three, since the sum of the orbit degrees times the component degrees and multiplicities is four. Let $B$ be the normalization. Put $D$ equal to a geometric component of the normalized cover
\[
                           y_0^2=-54c_6|_B ,
\]
taking at most one further quadratic extension $k/k_1$ for its definition. Use the degree-three line bundle power for this coordinate, that is, $y_0$ is a coordinate in the pullback of $\mathcal O(3)$. Its degree as a cover $e$ is one or two, and $d'=ed$ is prime to three. The Jacobian of the generic plane has the order-three point $T=(0,y_0)$, by its horizontal flex tangent. There is no need to descend an individual flex of the plane itself. On a negative input the hypotheses of §19.1 hold.

For this $D$ the class $b$ extends to $\operatorname{Br}(D)[3]$. Above smooth parameters the section of the relative Picard has a Brauer obstruction defined already over the smooth-family open, by the low terms of Leray for $\mathbf G_m$. At a singular parameter there is a smooth point of the special cubic over the residue field. For an irreducible singular cubic use projection from its rational singularity over the infinite residue field. For a reducible cubic use the rational line away from its intersections, since tritangents were avoided. The point lifts over the henselization, so the obstruction is zero there. Purity on the regular curve gives the assertion.

Moreover $b$ vanishes over every $D_{k_v}$. At a finite place its evaluations on **all** closed points over the smooth open are zero by §1 and compatibility of the relative obstruction with base change. These points generate the local divisor class group by moving, and the pairing of the Brauer group of a proper smooth curve over a $p$-adic field with its Picard group is nondegenerate on the Brauer side by [Lichtenbaum duality](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0007/PPN356556735_0007.pdf#page=129). At archimedean places use the odd order.

The divisor class $s^*\mathcal O(1)$ has degree prime to three. Thus the Hochschild–Serre image of $b$ gives a well-defined class in $\Sha(\operatorname{Jac} D/k)[3]$, zero exactly when $b=0$. In detail the degree sequence identifies $H^1(k,\operatorname{Jac} D)[3]$ with $H^1(k,\operatorname{Pic}\bar D)[3]$ because the degree-one torsor is killed by $d'$. The same holds locally. A constant Brauer class of three-power order injects into the Brauer group of the curve locally and globally by the prime-to-three divisor. A locally zero constant class is zero by reciprocity. One can project to the three-primary part throughout.

When $e=2$ the covering involution negates $T$ and therefore this class. It lies in the three-primary summand given by the Prym, the connected kernel of the norm to $\operatorname{Jac} B$, since pullback and norm split the Jacobian up to a power-of-two isogeny. Here
\[
  g(B)\le (d-1)(d-2)/2,\qquad
  g(D)\le 2g(B)-1+3d,\qquad
  \dim \operatorname{Prym}(D/B)\le g(B)-1+3d\le14
\]
by the plane genus bound and Riemann–Hurwitz, using at most $6d$ geometric branch points. When $e=1$ use $\operatorname{Jac} B$ itself of dimension at most three.

Thus the indicated **single** everywhere locally trivial class of order dividing three on an abelian variety of dimension at most fourteen suffices if it vanishes. If $X(\mathbf Q)$ has a point, we may also realize a zero class in this construction by using a general rational point of $X$ as the centre. Rational points are then Zariski dense by unirationality. The unwanted conditions on the centre exclude the tritangent planes and the loci where its plane contains any curve component of the fixed intersection $c_4=0$ with the dual. Each is a proper linear condition. The common point gives the generic plane a rational point and hence kills $b$. This converse allows a new centre. It does not say the class for an arbitrarily chosen §1 centre has to vanish on a soluble input.

In particular the finiteness input on abelian varieties in paper 7 gives a fixed-member descent test after representing the class, but it does not choose the centre. The Euler characteristic argument is independent of that finiteness input.

### 19.3. The fixed finite mark in the Prym

The class just obtained has an explicit lift supported on the six-dimensional root module, without choosing a geometric origin of the flex triple. Strengthen generality on $z$ as follows. Avoid all line-plus-conic tacnode planes and all concurrent tritangents. The former are finite since for any one line the tangent plane map on the line has degree two, by the two normal quadratic forms with no common zero, and tangency of the residual conic to the line gives a ramification point. At a node the invariant $c_4$ is nonzero. Thus all singular plane fibres left in this slice are irreducible cusps. At a cusp the deformation chart of [geometry.tex](../reductions/geometry.tex) uses $x^3+y^2z+p xz^2+qz^3$ with $p,q$ independent parameters on the plane space. Independence follows because the transverse derivative is a unit at the cusp and linear forms surject onto the two-dimensional local deformation algebra. Here $c_4$ is proportional to $p$ and $c_6$ has a simple zero along $q=0$ on $p=0$. A general centre makes the intersection with this smooth boundary transverse and avoids the finite exceptional parameters. For this stronger choice every component of degree $d$ has $6d$ simple zeros of $c_6$ on its normalization. In particular the orientation double cover is connected. These further open conditions apply to the §1 centres. We only need them for the explicit lift below.

Let $H_X=-K_X$, $R_X=H_X^\perp\subset\operatorname{Pic}\bar X$ and choose any geometric surface line $\ell$. For $g$ in the absolute Galois group of $k$ put
\[
               \eta_g=g\ell-\ell\bmod 3R_X .
\]
This is a cocycle in $R_X/3R_X$, independent of $\ell$ up to coboundary. Write $A=\operatorname{Prym}(D/B)$. There is a Galois-equivariant map
\[
       j:R_X/3R_X\longrightarrow A[3],
       \qquad [b]\ \text{in }\Sha(A/k)[3]\text{ is represented by }\ \pm j_*\eta .
                                                                    \tag{48}
\]
Here representation means taking the image from $H^1(k,A[3])$ to $H^1(k,A)$. No injectivity of $j$ is needed.

Work first over $\bar k$. Use the relatively minimal regular elliptic surface $f:\mathcal S\to\bar D$ of the plane family, taking the point supplied by $\ell$ as zero section $O_\ell$. Every geometric surface line supplies a section, since no plane in the family contains a line. Over each cusp the base change has the local model $y^2=x^3+u^2$ up to units, with $u$ a uniformizer. Its resolution has type IV. Indeed in coordinates $(y-u)(y+u)=x^3$ the blowup resolves the point and adds the two exceptional lines meeting the strict transform of the cuspidal cubic. All components have multiplicity one and self-intersection $-2$. The sections supplied by surface lines meet the same component, since the original cusp point is on no geometric surface line. Otherwise the tangent plane would contain that line. These facts can also be phrased by saying all their differences land in the identity component of the Néron model. Translation by such a difference is an automorphism of the minimal regular model and preserves every fibre component. Here we use uniqueness of the minimal regular model and the identification of its smooth locus with the Néron model, as in [Snowden, Lecture 9](https://public.websites.umich.edu/asnowden/teaching/2013/679/L09.html).

Write $L_\ell$ for the class on $\mathcal S$ of the section $O_\ell+T$ minus the section $O_\ell$. If $P$ is a sum of differences of the line sections, define $j(P)$ by
\[
                  f^*j(P)=t_{-P}^*L_\ell-L_\ell .
\]
The right hand side is vertical, since translation acts trivially on the degree-zero Picard group of the generic fibre. Its square is zero: $3L_\ell$ is vertical up to linear equivalence and every vertical component is fixed by this translation. Hence three times the right hand side vanishes in the Picard group. A vertical divisor of square zero is a combination of whole fibres, by the intersection matrices just described, and all fibres have multiplicity one. Thus the definition is possible and unique, since a section splits $f^*$. It gives a three-torsion class on $\bar D$. The same translation calculation proves additivity, since base classes are fixed. Replacing the origin $\ell$ by another line section translates $L_\ell$ by a difference of this kind, leaving the result unchanged. This proves Galois equivariance. Under the covering involution $T$ is negated, the line sections are unchanged and the two choices of $L_\ell$ for $T,-T$ sum to a vertical class. Therefore $j(P)$ is anti-invariant, as claimed. The line classes generate $\operatorname{Pic}\bar X$, and differences generate $R_X$ by degree. Restriction of their degree-zero classes to the generic fibre is well-defined, so this construction gives the displayed map on $R_X/3R_X$.

To verify the representation in (48), the divisors of $L_{g\ell}-L_\ell$ have the form
\[
                 \operatorname{div}(q_g)+f^*V_g,\qquad
                    [V_g]=j(g\ell-\ell).
\]
Use representatives for $L_\ell$ given by the actual indicated sections. The functions $q_g$ may be chosen over a common finite extension of constants, using the finite orbit of the line. Then $q_g\,g(q_h)/q_{gh}$ is a function on $\bar D$, representing, up to the common sign convention, the obstruction to descent of the generic line bundle. Its divisor is $V_{gh}-V_g-gV_h$. The divisor sequence for the Brauer edge to $H^1(k,\operatorname{Pic}\bar D)$ thus gives exactly (48). In particular the lift is inflated from the fixed field of the surface lines, in the image of the indicated submodule. Its being locally Kummer follows from §19.2. This gives an explicit first-level test for the varying Prym. The surrounding abelian variety, and hence the arithmetic Kummer image in this finite test, still depends on $z$.

## 20. A general pencil with the whole first kernel identified

This strengthens §19 by replacing the quartic slice by an ordinary general pencil of planes. The Prym has dimension **eight**. It has a skew-adjoint endomorphism $U$ over the field containing $\mu_3$, with $U^2=-3$, and its entire first kernel is the reduction of one unimodular root lattice. This construction applies to every smooth cubic surface, including the cyclic and Eckardt cases. The full moving Jacobian does not have to be diagonalized.

### 20.1. Pencil, sections and the two covers

Fix a §1 centre $z$ over $k_0$. Use a general line $L$ through $z$ and the pencil of planes through $L$, with base $B=\mathbf P^1$. Use $k=k_0(\zeta_3)$ for the endomorphism. We may and do choose the centre and line so that $L$ meets $X$ in three transverse points $p_1,p_2,p_3$ away from the surface lines, and the pencil has exactly twelve singular members, all with one ordinary node. Indeed the general line in dual space meets the dual surface transversely in its ordinary tangent locus, by the Gauss map calculation of §19. These are open conditions on the line in primal space, and a general centre permits such lines by the point-line incidence. The local choice works for all members since they contain the chosen centre.

Write $S=\operatorname{Bl}_{L\cap X} X$, $F$ for its fibre class, $E$ for the Jacobian of the generic plane cubic over $k(B)$. Over $\bar k$ the exceptional divisors $E_i$ above the $p_i$ supply sections, as do the geometric lines on $X$, since none meets $L$. The same letter for a surface line denotes its strict transform. We have a Galois-equivariant isomorphism
\[
 R:= F^\perp/\mathbf ZF\ \xrightarrow{\sim}\ E(\bar k(B)),\qquad
                   F=H_X-E_1-E_2-E_3 .                           \tag{49}
\]
It is restriction to the generic fibre. Every degree-zero divisor there extends by closure. A fibrewise principal extension differs from a principal divisor by a vertical divisor, whose class is a multiple of $F$ since the fibres are integral. There is a geometric section over the displayed function field, so all rational degree-zero classes have divisors. This proves (49).

The lattice $R$ is negative definite of type $E_8$. In the plane blowup basis $h,e_1,\ldots,e_9$ one has $F=3h-\sum e_i$. It is primitive of square zero and has pairing one with a section. The rank-two span of $F$ and a section is unimodular, so the quotient is unimodular of rank eight. The seven successive differences $e_i-e_{i+1}$ for $1\le i\le7$ and $h-e_1-e_2-e_3$ have the negative $E_8$ Cartan matrix, of determinant one, and give a basis. In particular there is no geometric function-field torsion.

Let $D$ be the smooth projective normalization of the cover of $B$ defined on the good open by the **eight nonzero points** $T\in E[3]$. Write $\iota$ for $T\mapsto-T$ and $D_+=D/\iota$. The geometric monodromy is $\mathrm{SL}_2(\mathbf F_3)$. Indeed the Weil pairing places the image in that group, and the twelve simple nodal inertias are transvections. One can see the inertia assertion by the local Tate uniformization, with parameter of valuation one, or the vanishing-cycle formula at an ordinary node. Inertia generators generate the geometric group, since the base is a projective line in characteristic zero. If all the fixed lines were the same, they would fix a common nonzero vector, contrary to (49). Two transvections with distinct fixed lines generate the group, by using those lines as a basis and taking powers to obtain the elementary matrices.

Thus both covers are geometrically connected. Each transvection fixes two of the eight points and cycles the remaining six in two triples. On the four pairs it fixes one and cycles three. Riemann–Hurwitz gives
\[
              g(D)=17,\qquad g(D_+)=9 .
\]
The degree-two map $D\to D_+$ is étale, also by these genera. Put $A=\operatorname{Prym}(D/D_+)$, the connected anti-invariant part of $\operatorname{Jac} D$, of dimension eight. For statements at three one can use either the canonical principal Prym polarization or the restriction of the Jacobian polarization, which is twice the principal one.

### 20.2. The operator and its kernel

Fix $\zeta=\zeta_3$. Use the correspondence on $D$ with pairs of torsion points in a common fibre satisfying
\[
                              e_3(T,S)=\zeta .
\]
Take the closure from the smooth open and normalization, and use pullback by the second projection followed by pushforward by the first. Write $U$ for this operator on $A$. Both the operator and its transpose commute with $\iota$, and the transpose changes the pairing value to $\zeta^{-1}$, so on the anti-invariant part the adjoint is $-U$. Likewise the nontrivial cyclotomic automorphism changes the sign of $U$ when there is one.

For the square, fix $T$ and count intermediate $S$ for
$e_3(T,S)=e_3(S,R')=\zeta$. The count is zero for $R'=T$, three for $R'=-T$ and one for every $R'$ independent of $T$, by the two linear equations over $\mathbf F_3$. The independent points cancel on the anti-invariant part. This computation on the smooth open gives the correspondence identity on the Jacobian, since degree-zero divisors can be moved into that open. In particular,
\[
               U^2=-3,\quad U^\dagger=-U,\quad
               \# A[U]=3^8 .                                    \tag{50}
\]
The last equality follows by squaring the degree.

For $P\in R$ take its multiplication-by-three Kummer class $\partial_3P$ on $\bar k(B)$ and on $\bar k(D)$ form
\[
                     j(P)=e_3(\partial_3 P,T).
                                                                    \tag{51}
\]
This is an unramified $\mu_3$-class. At a smooth point multiplication by three is étale on the abelian scheme. At each nodal parameter the geometric fibre is of type $I_1$ with connected smooth group $\mathbf G_m$. Any section is divisible by three over the strict henselization, by divisibility on the residue group and étale lifting. Thus the Kummer class is already zero locally there. Over algebraically closed constants (51) gives a three-torsion line bundle on $D$. It is anti-invariant by definition. Here and below one may change the common sign with the Weil pairing convention.

The map $j:R/3R\to A[3]$ is injective. If (51) vanishes, restrict to the full splitting field of $E[3]$ over $\bar k(B)$. All its conjugates vanish as well, and the conjugates of $T$ include a basis. The Kummer cocycle therefore restricts to zero on this field. It comes by inflation from $H^1(\mathrm{SL}_2(\mathbf F_3),\mathbf F_3^2)=0$, by the central involution acting by $-1$. This proves injectivity by (49). The operator $U$ kills (51) by the projection formula: with $T$ fixed the sum of the three $S$ satisfying the correspondence equation is zero, since they form an affine line in characteristic three. Norm of the pairings on the finite étale correspondence is pairing against this sum, including when the three points are not individually defined on the first field. By (50) we have proved the full Galois-module equality
\[
                  \boxed{\quad j:R/3R\xrightarrow{\sim} A[U].\quad}
                                                                    \tag{52}
\]
In particular there is no further residual factor in this construction. The Galois action on the underlying kernel is defined already over $k_0$, since (51) uses the canonical Weil pairing to $\mu_3$.

### 20.3. The exact Brauer class of the pencil

Use $b$ of (47) with the tautological point $T$ over $k(D)$. Its order divides three. The arguments of §19.2 for extension and local vanishing apply to this pencil too. At the nodal parameters the cubic has a smooth point over the residue field by normalization. On a negative input those parameters have degrees divisible by three since their unique singular points are on $X$. The degree for the Euler argument is $d'=8$. The class lies in the anti-invariant group, so again gives a class of $\Sha(A/k)[3]$.

Here the lift is the actual fixed-kernel mark
\[
   \eta_g=gE_1-E_1\in R/3R,\qquad
   \pm [b]=\text{image of }j_*\eta\text{ in }H^1(k,A).
                                                                    \tag{53}
\]
A geometric surface line $\ell$ in place of $E_1$ gives the same class, since $\ell-E_1$ belongs to $F^\perp$. In particular the description with $E_1$ uses only the permutation of the three basepoints, in the subgroup generated by their differences. The description with $\ell$ uses only the surface lines. These are representatives in the **same** integral lattice modulo three.

We give the identification in detail. Over $\bar k$ use the minimal regular model of the pencil after base change to $D$. It is obtained by resolving the nodes with local ramification index three, replacing the type $I_1$ by type $I_3$ there. This follows also by resolving $xy=t^3$. All the line and basepoint sections lie on the original smooth parts and hence on the same component at each such fibre. Every $P\in R$ specializes to the identity component, as it comes by base change from a section over the $I_1$ model. Translation by $P$ thus fixes each fibre component. With $O$ the section $E_1$, let $\mathcal L$ be the divisor of the section $O+T$ minus that of $O$. As in §19.3 define $N_P$ by
\[
                       t_{-P}^*\mathcal L-\mathcal L
                                \sim f^* N_P ,
\]
now writing $f$ for the projection of this resolved model to $\bar D$. Indeed $3\mathcal L$ is vertical up to linear equivalence and all its vertical components are preserved. The difference is vertical up to linear equivalence, killed by three and of square zero, hence a pullback. We have $3[N_P]=0$.

To see that $[N_P]$ agrees with (51), on the generic elliptic curve choose $h$ of divisor $3(T)-3(O)$. On the surface its divisor is $3\mathcal L$ plus a vertical divisor. Choose $q$ with
$\operatorname{div}(q)=t_{-P}^*\mathcal L-\mathcal L-f^*N_P$. Then
\[
                    \frac{h(Q-P)}{h(Q)\,q(Q)^3}
\]
belongs to $\bar k(D)^\times$ and has divisor $3N_P$ by cancellation of the vertical parts. Its Kummer character is exactly (51) up to sign. For a direct check choose $g$ with divisor $[3]^*((T)-(O))$ on the generic elliptic curve, which is principal since $3T=0$. Rescale $h$ so that $g^3=h\circ[3]$. For $[3]P'=P$, the ratio $g(Q'-P')/g(Q')$ is invariant under translations of $Q'$ by $E[3]$ and thus a function of $Q=[3]Q'$. This follows from the defining Weil-pairing identity for $g(Q'+S)/g(Q')$, $S\in E[3]$. Dividing that ratio by $q(Q)$ gives a cube root of the displayed constant. Its Galois differences are the Weil pairing against $\partial_3P$, proving the identification. The principal functions here can be taken over $\bar k(D)$, except for the indicated choice of $P'$, by descent for rational principal divisors.

Finally $g\mathcal L-\mathcal L$ is the translate difference for $P=gE_1-E_1$. The same divisor sequence computation as in §19.3 gives precisely (53). This proves that $j_*\eta$ belongs to $\operatorname{Sel}_U(A/k)$ and that
\[
                  j_*\eta\in \partial_U A(k)
                         \quad\Longrightarrow\quad X(\mathbf Q)\ne\varnothing .
                                                                    \tag{54}
\]
No rational homology decomposition, change of lattice at three or splitting of a second independent lifting class is needed in this implication.

If $X$ has a rational point one can instead take a general pencil whose line contains a rational point of $X$, so that the distinguished class is zero. Such pencils meet the same geometric open by density: the point-line incidence with point in $X$ dominates the line Grassmannian and is a projective-plane bundle over $X$. The point is then common to all plane sections. As in §19 this is an existence converse allowing a different pencil.

### 20.4. Scope

The §1 centres and §20 pencils give a single skew-adjoint three-isogeny test over a field of bounded degree prime to three. Using the rank statement in paper 7 for this abelian variety, the equality
\[
 \dim_{\mathbf F_3}\operatorname{Sel}_U(A/k)
      -\dim_{\mathbf F_3}A(k)[U]
             =\tfrac12\operatorname{ord}_{s=1} L(A/k,s)
\]
would suffice at any one pencil, since $U^2=-3$ and the discrepancy is $\dim_{\mathbf F_3}\Sha(A/k)[U]$. This use of the rank input is conditional on that paper. The lattice, local and Euler arguments above do not require it. Although the kernel action is controlled by the surface lines and the three basepoints, the surrounding Prym and its higher torsion vary with the pencil. No uniform realization of (54) has been proved here.

## 21. A zero first moment for simultaneous initial lifts

This is a refinement of [e8-initial.md](e8-initial.md), using that note's geometric hypotheses, the fixed odd parity arrangement in its §10 and the **full symmetric first digit** of [e8-monodromy.md](e8-monodromy.md). We use the notation there, including $\chi$ for the cyclotomic sign and $\beta$ for the perfect symmetric form on $M$. Write $k$ for the fixed field after the parity adjustment. We keep the same finite residual and first-digit images through this adjustment. The proof below concerns the initial two digits. It does not assume an untwisted two-digit **Selmer** lift.

**Claim.** The axis and field can be fixed so that for each $r\ge2$ there are $r$ independent cubic twisting characters, assembled as a cocycle $a$ with values in $U\chi$ for $U=\mathbf F_3^r$, with the following property. For every $i\in I=U^\vee-\{0\}$ we have a two-digit Selmer lift $x_i=\eta+\lambda\xi_i$ on the twist by $i(a)$, with the **literal cochain equality**
\[
                       \sum_{i\in I} i\otimes \xi_i=0 .                \tag{55}
\]
Every twist has a new ramified prime split in the fixed data to any prescribed finite precision. The parity and first-digit conclusions in e8-initial.md hold. The weights can all be taken to be $-1$ in (55), so they sum to $1$ in $\mathbf F_3$. No bound polynomial in $r$ on the number of places is asserted. The argument does not guarantee (55) for the genuine lifts after a later change of scalar.

### 21.1. A finite list of untwisted tests

Use coordinates in which the Weil form on $T/\lambda^2$ is
\[
 e(x,y)=\beta(x_0,y_1)-\beta(x_1,y_0),\qquad
               x=x_0+\lambda x_1,\quad y=y_0+\lambda y_1 .
\]
An isotropic section of the Lagrangian quotient gives such coordinates as in [e8-parity.md, §6](e8-parity.md). Thus all $f_g$ are self-adjoint, where the untwisted first-digit action is $(1+\lambda f_g)\rho_g$ with the sign on the lower digit. On the kernel of the finite residual data, which include $\chi$, the lines and the basepoints, the map $f$ is additive and surjects onto the self-adjoint matrices. In particular each residual element has a lift with $f_g=0$.

We need a restricted version of the linear test in §§3–6 of e8-initial.md. Use the untwisted affine extension given by the lifts $x=\eta+\lambda\xi$, with $B=-\xi$ and
\[
            dB=C,\qquad C(g,h)=f_g\rho_g\eta_h\in M\chi.
\]
Let $y$ be a cocycle in $M=M^\vee$ via $\beta$, inflated from the residual data, such that
\[
       y_g\in(\rho_g-1)M
         \quad\text{whenever }g\text{ fixes a centre }E_1+w .     \tag{56}
\]
Use $b=\langle B\cup y\rangle$, whose differential inflates from the finite first-digit quotient. At a divisor as in §4 there, the comparison of two centres has zero residue for this $b$. Indeed choose zero second coordinates in the lifts of the centres. Their $B$ values differ by the ordinary cocycle $f_g\rho_g z$ for $z=w'-w$ fixed by the local residual image. We can first separate the colliding pair by an extension of degree two. The cocycle $y$ is then unramified. On tame inertia $\tau$ the other cocycle reads $f_\tau z$, which is fixed by the residual action without a sign, since $\tau$ conjugates by the cyclotomic power and $\chi$ accounts for exactly that power. Equivalently $f_\tau$ is scalar on the stable summands of split inertia. The residue of the cup therefore evaluates on each residue element $g$ as $\pm\beta(f_\tau z,y_g)=0$ by (56). This proves the needed comparison. Normalized lifts of a centre with other second coordinates give the same result up to coboundary.

Thus the construction and specialization in §§5–6 of e8-initial.md apply with scalar zero throughout and with this finite list of $b$. The ingredients used there are the comparison just proved, a section at any inertia divisor with a fixed centre, and an unramified lift at a good divisor. All three are available on the untwisted affine extension. Use §10 there for parity, so that no ramified scalar is needed at any old place. Include this finite list before specialization. In particular the chosen untwisted local classes $x_v$ satisfy the zero invariant sums for these tests. This persists over the fixed quadratic extension by restriction and compatibility of invariant sums, since the list in (56) depends only on the unchanged residual image.

We obtain a global untwisted $B_0$ with $dB_0=C$ by strict Poitou–Tate duality just as in §7 there. In fact every everywhere locally trivial $y\in H^1(k,M)$ factors through the residual data and is locally trivial on every cyclic subgroup there by Chebotarev. Hence (56) holds. The obstruction, locally zero by the chosen $x_v$, pairs to zero with all such $y$. We also obtain
\[
           \sum_v \operatorname{inv}_v
                    \langle(B_v-B_0)\cup y\rangle=0              \tag{57}
\]
for every $y$ of (56), since one can now choose the global primitive $\langle B_0\cup y\rangle$. Here $B_v$ denotes the untwisted local cochain from $x_v$. No Kummer property of the global cochain $B_0$ has been used.

### 21.2. The simultaneous module and its allowed residues

Set
\[
 \mathcal L=\ker\!\left(\mathbf F_3^I\longrightarrow U^\vee,\
                       m\longmapsto\sum_i i m_i\right),\qquad
 V_r=U\oplus(\mathcal L\otimes M),\qquad D_r=V_r\chi .
\]
Constants and the linear functions $i\mapsto i(u)$ belong to $\mathcal L$, since $r\ge2$ and $\sum_i i\otimes i=0$. This last identity follows by summing coordinatewise over the whole vector space. On $V_r$ the action is
\[
             g(u,(m_i))=(u,(\rho_g m_i+i(u)\eta_g)).
\]
The affine coordinate is $B=(a,(i(a)\eta-\xi_i))$. It satisfies $dB=(0,(C)_i)$, and membership in $D_r$ is precisely (55). Use the constant baseline $(0,(B_0)_i)$ and constant old local cochains $(0,(B_v)_i)$. The constant block $M\hookrightarrow V_r$ is $x\mapsto(0,(x)_i)$. More generally the even block consists of $(0,(x_i)_i)$ with $x_i=x_{-i}$.

At residual split places use the following columns, writing $P_u=\{i:i(u)\ne0\}$ for $u\ne0$,
\[
         c=(u,b),\qquad b\in\mathcal L\otimes M,\qquad
                            \operatorname{supp} b\subset P_u .     \tag{58}
\]
The affine action preserves these columns. They span $V_r$. To see this, first use $b=0$, then use differences. For every projective pair $p=\{i,-i\}$ write $e_p$ for its indicator. These supply all even functions by choosing $u$ nonzero on $p$. Odd functions in $\mathcal L$ correspond to relations among representatives of the projective points of $U^\vee$. Those relations are generated by $p+q-(p+q)$ interpreted as a three-term relation on distinct projective points, with $p,q$ independent vectors and sign conventions adjusted to the representatives. Indeed subtract such relations to express each representative as a linear combination of a fixed basis, one coordinate at a time. Each such triple is active for some $u$, by taking $p(u)=q(u)=1$.

We give two lists of allowed new local choices for the support argument of §7 of e8-initial.md. Away from three at a good unramified place, prescribe Frobenius $g$ on the fixed data, the baseline and all arithmetic tests under consideration. The vector scalar has inertia $u$ and Frobenius zero. We specify the lifts by giving their affine coordinates on inertia and Frobenius.

* Suppose the residual data are split and $f_g=H$ is any self-adjoint matrix. Use inertia $(u,b)$ as in (58) and Frobenius $(0,m)$ with $m\in\mathcal L\otimes M$ satisfying
\[
                         m_i=i(u) H b_i \quad(i\in P_u).           \tag{59}
\]
On $P_u$ use the centre $w_i=i(u)b_i$ with zero second coordinate in (1) of e8-initial.md. On the inactive indices the scalar is zero, the residual class is zero, and **any unramified second digit is admissible** by good reduction. This proves the assertion for every $m$ for which (59) holds. In particular such choices exist with $H=0$ and $m=0$ for all the spanning columns.
* Suppose $f_g=0$ and the residual element fixes a centre $E_1+w$. Use for each index any centre $w_i=w+z_i$ with $z_i\in M^g$ and such that $b_i=i(u)w_i$ belongs to $\mathcal L\otimes M$. Use inertia $(u,b)$ and Frobenius zero in the affine coordinate, as given by (1) with zero second coordinate. This includes $z_i=0$ everywhere. It also includes, for a pair $p\subset P_u$, the change $b\mapsto b+e_p x$ for any $x\in M^g$. In fact take $z_i=i(u)x$ on that pair and zero elsewhere.

In both lists the inertia column is fixed in $V_r$ by the residual Frobenius, giving the correct cyclotomic action on $D_r$. Both signs of a residue test can be realized while retaining its Frobenius data, by replacing $(u,b)$ by $(-u,-b)$. The chosen local lifts satisfy (55) because their affine coordinates do so on the two generators, and the simultaneous module is stable.

### 21.3. The residue tests and the even block

Fix a finite old set as in §7 of e8-initial.md, with the class group and ramification conditions there. For an equivariant alternating form $\Omega:D_r\times D_r\to\mu_3$ and an old cocycle $y\in Z^1(k,D_r^*)$, unramified off this set, use the test
\[
            \tfrac12\Omega(Z\cup Z)+\langle Z\cup y\rangle ,
           \qquad Z=B-(0,(B_0)_i).
\]
At any of the new choices the invariant, up to common convention, is
\[
     \Omega\big((u,b),(0,m-(B_0(g))_i)\big)+y_g(u,b).               \tag{60}
\]
This follows by writing the local $Z$ as an unramified part plus a scalar of residue one times the Frobenius-fixed column in $V_r$. Its square on that column is zero by alternation. The two mixed terms coincide in cohomology.

Suppose (60) vanishes on every choice. Then $\Omega$ vanishes on **the even block paired with itself**. In this calculation we suppress the scalar zero coordinate of vectors in the block.

First take distinct pairs $p,q$, and choose $u$ active at $p$ but inactive at $q$. Use the first list with $H=0$, vary $b$ from zero to $e_p x$, and vary $m$ from zero to $e_q z$. All four choices are allowed. The mixed difference gives $\Omega(e_p x,e_q z)=0$.

For a single pair $p$, take $x\ne0$ and $z$ orthogonal to $x$ under $\beta$. Choose $y_1$ independent of $x$ and a self-adjoint $H$ with $Hx=0$, $Hy_1=z$. This is possible by prescribing the rows of a symmetric form in a basis beginning with $x,y_1$. Lift $H$ by the full first-digit hypothesis. Take representatives $p,q$ of independent pairs with $p(u)=q(u)=1$ for some $u$. Define $b'$ on $p,q,p+q$ by $y_1,y_1,-y_1$, extend by oddness and set it to zero elsewhere. This lies in $\mathcal L\otimes M$. The corresponding $m'_i=i(u)H b'_i$ is even, so also belongs there. Use the four choices with $(b,m)$ equal to zero, $(e_p x,0)$, $(b',m')$, and their sum. All satisfy (59). The mixed difference gives $\Omega(e_p x,m')=0$. By the distinct-pair case this is $\Omega(e_p x,e_p z)=0$.

For each fixed $p$ the alternating form on its copy of $M$ consequently vanishes on all $\beta$-orthogonal pairs. Its representing operator for $\beta$ sends each vector into its span, hence is scalar. An alternating scalar multiple of $\beta$ is zero. This proves the assertion on the even block.

### 21.4. The constant linear test

Let $y^0\in Z^1(k,M)$ be the restriction of $y$ to the constant block, using $\beta$. For $g$ trivial on the residual data put $H=f_g$. For every $x\in\ker H$ test the choices $(e_p x,0)$ and $(0,0)$ of $(b,m)$ from the first list, activating the given $p$. Subtracting (60) eliminates the term with $B_0$ by the even-block calculation. Thus $y_g(e_p x)=0$ for each pair, giving
\[
                            y^0_g\in\operatorname{im} H .            \tag{61}
\]
In particular this additive reading vanishes on the kernel of $f$ there and defines a linear map $\Phi$ on the self-adjoint matrices with $\Phi(H)\in\operatorname{im}H$.

Such a map has the form $\Phi(H)=H v$ for a single $v\in M$. Diagonalize $\beta$ and write $H=B\beta$ in matrix coordinates with $B$ arbitrary symmetric. On the matrix $E_{jj}$ the map $B\mapsto\Phi(B\beta)$ takes value $c_j e_j$. On $E_{jk}+E_{kj}$ it takes some $a e_j+b e_k$. Test the rank-one matrices $(e_j\pm e_k)(e_j\pm e_k)^t$. The two proportionality conditions give $a=c_k$ and $b=c_j$, since two is invertible. This proves the formula with $v=\beta^{-1}(c_j)_j$.

Conjugation of these readings shows $\rho_g v=\chi_g v$ for every $g$, since $f$ contains the identity. Consequently $p_g=f_g v$ is a cocycle on the whole group, and $y'=y^0-p$ inflates from the residual data. For any residual element fixing a centre choose a lift with $f_g=0$. Subtract (60) for the two choices in the second list differing by $e_p x$ for any $x\in M^g$. The even-block calculation again kills the $B_0$ term. Sum this conclusion over $p$, choosing the activating $u$ afresh when needed. We obtain $y'_g\perp M^g$, which is exactly (56).

At the old places $Z$ takes values only in the constant block. Hence the quadratic term vanishes and the linear term uses $y^0$. The contribution from $y'$ sums to zero by (57). The remaining $p$ is the reduction of a global two-layer torsion Kummer class $Y$ by [e8-parity.md, §6](e8-parity.md) with scalar zero. Explicitly, take a lift of $v$ with second coordinate zero and use division by $\lambda$ of its Galois difference for the lattice action multiplied by $\chi$ as in that formula. The reduction is $f_g v$. Up to sign the local cup of $B_v-B_0$ with $p$ is therefore the Weil cup of $x_v-x_0$ with $Y$, where $x_0=\eta-\lambda B_0$. Local Kummer duality kills the $x_v$ term and reciprocity kills the global $x_0$ term in the sum. Terms outside the old set are unramified. We have proved vanishing of the old invariant sum whenever all (60) vanish.

### 21.5. Completion of the initial interpolation

The preceding annihilator statement puts the negative of the old invariant sum in the span of (60). Realize the needed finite linear combination at distinct places by Chebotarev, reversing inertia when necessary. This supplies the set $Q_0$ and its local lifts. For the linear tests alone Poitou–Tate now gives the global $Z^0$ with the old classes and new inertia as in §7 of e8-initial.md. The remaining discrepancies are unramified at $Q_0$. For the final split-prime calculation of §8 there use (58) for the spanning columns. At these final primes require splitting of the baseline and the original action to the fixed precision. The arithmetic used for this choice allows these additional data, since the prescribed readings come from inertias over $Q_0$, where all these data are unramified.

The final Frobenius target is proportionality to the chosen inertia column. This suffices even on inactive indices, where it makes the local lift zero. The calculation of mutual readings needs only a spanning list, with repeats and the indicated action of the finite group. Its annihilator is an equivariant alternating form as in §8 there, and the corresponding original invariant sum including $Q_0$ vanishes by construction. Thus the target can be imposed, giving the simultaneous global lifts. Changing a local class by a $D_r$-coboundary only changes each scalar frame and its bottom coboundary, exactly as for a single twist. Membership in $D_r$ gives the literal equality (55).

One may pad this final list by any prescribed finite collection of (58), with zero old localized scalar tuples. In particular these protected split inertia readings span $V_r$, proving independence of the vector scalar coordinates. Over the joint kernel of the residual data, $f$ and $a$, the reading $(\xi_i)_i$ surjects onto $\mathcal L\otimes M$. Indeed the split inertias have $f=0$ and reading $(a,\xi)=(u,-b)$. On the kernel of the residual data all these readings are additive. Take linear combinations with zero scalar part. This last assertion is convenient for subsequent switches.

One may also prescribe any finite list of examples of the two types in §21.2 at $Q_0$, including ones with $H=I$ and zero scalar Frobenius. Realize each three times with the same Frobenius on all finite tests, so their total invariant sum vanishes. For $H=I$ the active data in (59) admit a completion on inactive indices precisely when $\sum b_i=0$. Indeed the inactive moment contributions fill $\ker(u:U^\vee\to\mathbf F_3)\otimes M$, and projection of the active sum along $u$ gives $\sum b_i$.

### 21.6. A restriction on extending the moment requirement

At any new place of good original reduction away from three, with the residual mark unramified, the lower-digit inertia reading vanishes whenever $i(a)$ is unramified there. Hence if one also required
\[
               \sum_i d_i\,i^{\otimes 2}\otimes \xi_i=0 ,
                  \qquad \sum_i d_i=1 ,                              \tag{62}
\]
then $\sum_i d_i\xi_i$ would be unramified at each such place. Indeed on an inertia element with vector reading $u$, its value equals the sum weighted by $d_i i(u)^2$. Contract (62) with $u$ twice. With the additional ordinary moment $\sum_i d_i i=0$, the average is a global untwisted second digit. If at the protected places the scalar is zero and all lifts use the common local data, this would already give an untwisted two-layer Selmer lift. The first moment (55) is deliberately weaker and the proof above does not assert (62).

## 22. Killing the total third-digit pairing on inflated classes

One can further arrange that the untwisted two-digit average $\bar x=-\sum_i x_i$ of §21 lifts through $\lambda^3$ as a **global cocycle**. Moreover one may make the sum of the third-digit pairings with a specified space of common inflated classes vanish. The argument does not prove higher unramifiedness at new places. The use of the sum, including for classes locally nonzero at old places, was suggested in discussion with the author of [scalar_h3.md](scalar_h3.md).

Write $E_j=T/\lambda^j$ and $N=M\chi$, so $N^*=M$ by $\beta$ with the signs included. We use the two sequences
\[
 \begin{split}
 0&\longrightarrow M\longrightarrow E_3\longrightarrow E_2\longrightarrow0,\\
 0&\longrightarrow M\longrightarrow E'_2\longrightarrow N\longrightarrow0,
          \qquad E'_2=E_2\otimes\chi .                              \tag{63}
 \end{split}
\]
The second is the restriction of the first over $\lambda E_2\simeq N$. Denote the two boundaries by $o,\delta$ respectively. The second sequence identifies up to signs with its Cartier dual by the prime-to-three polarization, since $E'_2=A[3]$.

Take a finite set $S_*$ containing the original bad primes, all residual ramification and the primes over three. Use the old local data with scalar zero from §21 throughout. Let $\mathcal Y$ consist of residual inflations $y\in H^1(k,N)$ trivial on every cyclic subgroup of the residual finite group, which are in the first opposite Selmer condition at $S_*$. They are locally trivial outside $S_*$ and thus are first opposite Selmer classes for all the twists used here. This finite space includes the strict group $\Sha^1(k,N)$, the kernel of all local restrictions, by Chebotarev. We claim that the lifts can be chosen with
\[
             \sum_{i\in I} q_i(x_i,y)=0\qquad (y\in\mathcal Y),       \tag{64}
\]
where $q_i$ is the pairing for the first sequence of (63) on the corresponding twist, using the ordinary cochain formula and its local Kummer lifts.

### 22.1. Averaging the pairings

For each twist let $o_i$ denote the corresponding boundary on two-digit classes. Use common underlying modules. For any family satisfying (55),
\[
                      o(\bar x)=-\sum_i o_i(x_i).                   \tag{65}
\]
Indeed take arbitrary cochain lifts to the third digit and use their negative sum for the untwisted lift. In the differential the change of action is multiplied by
\[
           \sigma^{i(a_g)}-1
               =\lambda i(a_g)+\lambda^2 i(a_g)^2/2
                                      \pmod{\lambda^3}.
\]
The linear term on the common top digit sums to zero since $\sum i=0$, and the quadratic term since $\sum i\otimes i=0$. On second digits use (55), including the common residual action and sign. Coefficients of a multiple of $\lambda$ need only be summed modulo three. This proves (65) directly on the boundary cochains. The same calculation applies locally. Local Kummer lifts on each twist lift another digit by division of the same target point. In particular $o(\bar x)$ belongs to $\Sha^2(k,M)$.

At $S_*$ the averaged local three-digit lifts can be taken Kummer. The local changes allowed by the $D_r$-coboundary are transport of the common untwisted lift by $\sigma^{i(z)}$ for some $z\in U$, and lower coboundaries with parameters $d_i\in M$ satisfying $\sum_i i\otimes d_i=0$. This follows by taking the scalar and lower coordinates of the single simultaneous coboundary. Use these same transports on a common third-digit local Kummer lift, and lift the lower coboundaries by arbitrary lifts of $\lambda d_i$ through the third digit. The transported common lift averages to itself by the same expansion and $-|I|\equiv1\bmod 9$. The coboundaries average to an ordinary coboundary since their twist error is proportional to $\sum_i i(a_g)\rho_g d_i$ with a common sign. In particular the averaged local two-digit classes differ from the old ones by bottom coboundaries.

For such $\bar x$ define $q(\bar x,y)$ by the untwisted formula with arbitrary local cocycle lifts outside $S_*$ and Kummer lifts at $S_*$. Explicitly, choose a global one-cochain $\widetilde x$ lifting $\bar x$, a global two-cochain $p$ with $dp=\langle d\widetilde x\cup y\rangle$, and local lifts $\widetilde x_v$ as above projecting literally to $\bar x$. The pairing is the sum of the invariants of
\[
                     p-\langle(\widetilde x-\widetilde x_v)\cup y\rangle .
\]
The choices outside $S_*$ do not affect it because $y$ is locally zero there. At $S_*$ use ordinary local Kummer duality. Take data unramified almost everywhere. The global primitive exists by the cohomological dimension at three. By (65) and the preceding local calculation
\[
                         q(\bar x,y)=-\sum_i q_i(x_i,y).
\]
For strict $y$ this is, up to sign, the Poitou–Tate pairing of $o(\bar x)$ with $y$. Consequently (64) gives the claimed global lifting by strict duality.

### 22.2. Variations of the average

First additions of the same $\lambda z$ to every $x_i$, with $z\in\Sha^1(k,N)$, are free. They preserve the local classes, the moment condition and the split inertial readings. Local lower coboundaries can be taken constant in $i$. On the average this adds $\lambda z$. The resulting change of $q$ is the Poitou–Tate pairing of $z$ with $\delta^\vee y$, up to sign, where $\delta^\vee$ is the boundary of the dual of the second sequence of (63). Indeed $\delta^\vee y$ is strict by local Kummer lifting. To see the formula choose arbitrary global lifts $\widetilde z,\widetilde y$ through that sequence and its dual. A primitive of $\langle d\widetilde z\cup y\rangle$ is the sum of $\langle\widetilde z\cup\widetilde y\rangle$ and a primitive of $\langle z\cup d\widetilde y\rangle$. At each place write $z=d z_{0,v}$ and take the coboundary of a lift of $z_{0,v}$ for the local lift of $z$. Substitution leaves the second primitive less $\langle z_{0,v}\cup d\widetilde y\rangle$ up to coboundary, giving the asserted strict pairing.

By perfect strict duality it suffices to obtain (64) on the kernel $\mathcal Y_0$ of $\delta^\vee$ in $\mathcal Y$. Fix a linear choice of global dual lifts $Y_y$ for $y\in\mathcal Y_0$, using inflated normalized cocycles for $y$. Via the polarization use the coordinates of $E'_2$ for these lifts, rescaling the identification by a fixed unit if needed. Thus in lower coordinates the product rule for $Y_y=(y,z_y)$ is
\[
        z_y(gh)=z_y(g)+\rho_g z_y(h)+\chi_g f_g\rho_g y_h .         \tag{66}
\]

Apply §21 once, and use its untwisted average $x^0$ as the new global baseline in a second application. Enlarge the old set for all the new finite data, including $Y_y$. The difference $\bar x-x^0$ is $\lambda\Delta$ for a cocycle $\Delta\in Z^1(k,N)$, locally a coboundary at $S_*$. At all other places let $\widehat z_{y,v}$ be a lower local lift representing $Y_y$ after subtracting a coboundary killing its top, possible since $y$ is locally trivial there. Then
\[
              q(\bar x,y)-q(x^0,y)
                 =\pm\sum_{v\notin S_*}\operatorname{inv}_v
                         \langle\Delta\cup\widehat z_{y,v}\rangle .
                                                                        \tag{67}
\]
Indeed choose a global cochain lift $\widetilde\Delta$. A primitive is given by $\langle\widetilde\Delta\cup Y_y\rangle$ since $Y_y$ is now a cocycle. The pairing reduces to the sum of the local cups of the local cocycle lifts of $\Delta$ with $Y_y$. Such lifts exist by subtracting the local third-digit lifts. At $S_*$ use a coboundary lift for the difference. At the other places only the bottom coordinate of the adjusted $Y_y$ matters, proving (67). The adjustment is immaterial because $\Delta$ lifts locally.

### 22.3. No new annihilator

Include (67) as additional linear functionals with prescribed target $-q(x^0,y)$ in the support step. They can be evaluated on local choices in advance. The average of the second coordinates of the simultaneous affine change is $-\Delta$, since $\sum i=0$. At all places off $S_*$ its local liftability holds for every allowed choice by the local version of (65). At the new places with residual data split, the local class $\widehat z_{y,v}$ is unramified with reading $z_y(g)$ at the chosen Frobenius $g$. Final auxiliary split primes can also be required split in the $Y_y$, since the enlarged old set includes all their ramification. Thus (67) introduces no new condition at the final auxiliary primes.

Consider a combination of the old tests $(\Omega,Y)$ of §21 and one additional test indexed by $y\in\mathcal Y_0$ whose combined values vanish on all new choices. As before $Y$ denotes an old dual cocycle on $D_r$. On the first list in §21.2 the extra term is a fixed nonzero multiple of
\[
                            \beta\big(\textstyle\sum b_i,z_y(g)\big).
\]
In particular it is linear in $b$ and independent of $m$. The mixed differences of §21.3 are unchanged, so the even block of $\Omega$ vanishes. By the same kernel argument as in §21.4, for every $\delta$ in the kernel of the residual data we now have
\[
                  Y^0_\delta+c\,z_y(\delta)=f_\delta v               \tag{68}
\]
for one $v\in M$ and a fixed $c\ne0$. Here $Y^0$ restricts $Y$ to the constant block. The factor $|I|$ from summing the even-pair contributions is nonzero modulo three. The reading on the left is additive there since $y_\delta=0$.

Conjugate (68) by an arbitrary $g$. By (66), with $\delta'=g\delta g^{-1}$,
\[
   z_y(\delta')=\rho_g z_y(\delta)- f_{\delta'} y_g,\qquad
   f_{\delta'}=\chi_g\rho_g f_\delta\rho_g^{-1}.
\]
The first identity follows by comparing $g\delta$ and $\delta'g$. The old term transforms without the correction. Hence
\[
             f_{\delta'}\big(v-\chi_g\rho_g v+c\, y_g\big)=0 .
\]
Taking an identity reading shows that $y$ is a coboundary. Our test space uses a linear choice of cocycle representatives on cohomology, so the additional test is zero. For the old tests alone the annihilator vanishing has already been proved in §21.

Consequently the support construction realizes the prescribed additional invariants simultaneously. The negative of an allowed new invariant vector is again available by reversing inertia, since $Y_y$ can be taken unramified there. This also permits all the tripled prescribed supports of §21.5. The class construction, the correction at the final split primes and the local comparison go through as before. At the new places outside the assigned support where all data are unramified, the summands of (67) are zero. This gives (64) on $\mathcal Y_0$, and a final strict adjustment as in §22.2 gives (64) on $\mathcal Y$. At places split in the residual data the strict adjustment vanishes literally. The full split-inertia assertion of §21.5 is preserved.

### 22.4. Limiting the cyclic test to stabilizers of centres

The same result holds if $\mathcal Y$ requires cyclic triviality **only** at residual elements fixing a centre, still imposing the local Selmer condition throughout $S_*$. This refinement was pointed out by the author of scalar_h3.md. Indeed, outside $S_*$ at a Frobenius without a fixed centre, all twists and two-digit lifts are unramified by construction. In §22.1 take unramified local three-digit lifts there. Their average is unramified and Kummer for the original variety. If such a place is added to the old set because some $Y_y$ is ramified, use the first average $x^0$ itself for the local diagonal data at that place. This does not alter §21.1 or (57), since the relevant finite tests are unramified there. In (67) omit the places with no fixed centre. At any such place in the enlarged old set the difference is locally a bottom coboundary, allowing a coboundary lift. At all others all the local cochains in the difference calculation can be taken unramified. Thus the omitted terms are zero. All new ramified choices of §21.2 already have a fixed centre, so the proof of §22.3 is unchanged. Strict adjustments do not change these local conclusions.

## 23. Retaining any prescribed finite number of moments of the second digits, given an untwisted lift

Here we instead use the untwisted lift proposed in [e8-initial.md, §§13–19](e8-initial.md). The assumptions differ from those of §21. The degree-two case is already of interest because it places the averaged second digit in Selmer at all places. We use the first stopping construction of [e8-stop.md, §§9, 12](e8-stop.md). As in its §12, what is retained through this stopping is a family of **specified Selmer lifts**. We do not identify them with the particular second digits of points without the extra pairing condition.

### 23.1. Precise hypotheses and assertion

Take the signed first modules, full residual geometric $S_3$, nonzero mark and odd parity as in that stopping argument, with a fixed two-digit **untwisted** Selmer cocycle $X^0=\eta+\lambda\xi^0$. In the kernel $\Gamma_0$ of the residual data require that
\[
        \mathcal B_0=\{f(\delta):\delta\in\Gamma_0,\ \xi^0(\delta)=0\}
\]
contain nonzero multiples of the self-adjoint rank-one operators on all
\[
                r_{\ell2}=\ell-E_2,\quad
                r_{\ell3}=\ell-E_3,\quad u_{23}=E_2-E_3.            \tag{69}
\]
Use the residual identification of the symmetric form with the intersection pairing up to a unit. In the proposed untwisted construction this condition follows by retaining the finite image of both $f$ and the cocycle $X^0$ at specialization. Indeed the geometric meridians with basepoint 1 neither incident nor colliding have zero reading on (13) of that note and on its constant adjustment, and the indicated first digit on the ordered cover. This applies also to the collision of 2 and 3, since the ratio of differences occurring for the first point is a unit there.

Let $U=\mathbf F_3^r,\ I=U^\vee-\{0\}$, and $1\le m<2r-2$. Define
\[
 \mathscr K=\left\{ w\in M^I :
       \sum_i p(i)w_i=0
           \text{ for every polynomial }p\text{ of degree at most }m\right\},
 \qquad \mathscr K_b=\mathscr K\cap M^{P_b},
\]
where $P_b=\{i:i(b)\ne0\}$ and vectors on the patch are extended by zero. The constant polynomial is among the tests. The claim is that one can choose a vector scalar $a$ with independent coordinates giving all the conclusions of the simultaneous first stopping of e8-stop.md, §9, and retaining the condition
\[
            \Xi'(g)=(\xi_i(g)-\xi^0(g))_{i\in I}\in\mathscr K
                          \qquad (g\in G_k) .                       \tag{70}
\]
In particular $-\sum_i x_i=X^0$ literally, and each positive-degree homogeneous moment up to degree $m$ vanishes. Here and below the finiteness input used at the end of the first stopping is as in that note.

### 23.2. Linear algebra of patches and first readings

The $\mathscr K_b$ span $\mathscr K$. More generally for fixed $i$ the spaces with $i(b)=0$ span the vectors of $\mathscr K$ zero on $i,-i$. To prove both statements, cover the index set in question by the active patches for a basis of $U$ or a basis of $\ker i$, respectively. It suffices by duality to show that a function given by a polynomial of degree at most $m$ separately on these patches comes from one such polynomial. Use the coordinates of a basis extending the chosen one. A basis of reduced polynomials is formed by products of one of
\[
                          1,\quad x_j,\quad x_j^2-1
\]
for each variable. The degree filtration is the sum of the indicated degrees, by triangularity and $x_j^3=x_j$ on the ground field. Restricting to the $j$-th patch deletes precisely the products with last choice at $j$, and the remaining products are a basis there. On two patches the surviving coefficients must therefore agree. Take the common coefficients wherever they occur, and zero elsewhere. This proves the gluing assertion, including for functions with vector coefficients.

For any nonzero $b$ and $c\in\{1,-1\}$ a constant vector on the flat $i(b)=c$, extended by zero, lies in $\mathscr K_b$. Indeed the flat has dimension $r-1$, and each monomial in those coordinates of degree less than $2(r-1)$ has zero sum. Likewise the complete tuple $(i(b)v)_i$ lies in $\mathscr K$, since multiplication increases the test degree by one, and the omitted origin contributes zero. Thus the transport terms used in §12.1 of e8-stop.md preserve (70) whenever all prescribed new lower inertia tuples belong to $\mathscr K_b$.

For $b\ne0$ write $c_i=i(b)$ and use the slopes $L_i(B,z)=(B+i(z)I)/c_i$ on the active indices. The full product algebra of §9.1 there is generated already with $B\in\mathcal B_0$. In detail, the roots $r_{\ell2}$ span the image of the surface lattice modulo three by $D\mapsto D-(H\cdot D)E_2$. That map is injective since a multiple of the fibre has equal exceptional coefficients. Adding the roots $r_{\ell3}$ supplies the independent difference $u_{23}$. The rectangles with indices 2 and 3 give connectivity by the minimal-dependency argument in §1 there. Each root line has nonzero norm. Thus squaring the active tuple $B/c_i$ for one of these rank-one $B$ gives a nonzero scalar multiple of the common tuple $B$. Products of common tuples supply every common matrix. Multiplying $B/c_i$ on both sides by common matrices and summing gives $I/c_i$, even if $I\notin\mathcal B_0$. Together with the slopes for $z$, these distinguish every active index including its sign-reversed index. The two signed actions then separate the two systems as before.

### 23.3. Initial data and subsequent independence

For the initial construction use the split sources of e8-stop.md, §§3–4, one direction $b$ at a time. Choose primes with reference trivial on all previous data, including all the marked second digits and the original first digit. Use a multiple of three pairs, raw pair-constant matrix zero and arbitrary admissible antidiagonal completion. For each desired $w\in\mathscr K_b$ choose the lower-digit inertia tuple $w$ constant throughout this block. It is balanced by the multiplicity. The lower-digit local equations (21) there have zero right side, zero diagonal digit and zero pair-constant raw matrix, so these choices solve them. At inactive indices leave the cocycles unchanged. This creates simultaneous Selmer lifts by the affine transport formula, preserving (70). No control of the sizes of the first spaces is required at this initial step. In particular these switches need no invertibility or prescribed kernel on the pair-constant part.

Use $w=0$ as well as spanning choices. The new inertias with readings
\[
                        (f,a,\xi^0,\Xi')=(0,b,0,w)
\]
then span the free factors $U\oplus\mathscr K$ by §23.2. Preserve these readings by protecting the corresponding places. At all stages the full readings on $\Gamma_0$ are therefore
\[
             (B,z,\xi^0,\Xi')\in
                 \operatorname{im}(f,\xi^0)\oplus U\oplus\mathscr K   \tag{71}
\]
with the factors in the displayed order understood. All the entries are additive there, since $\eta$ vanishes. In particular the free factors can be set arbitrarily over any fixed $(B,\xi^0)$.

As in §12.1 of e8-stop.md record the simultaneous image including the first readings and protect probes for the whole image, so a missing reading obtained by an invertible switch strictly enlarges it. The initial parity is unchanged at all the new good split places. Use all subsequent preliminary switches only with $\xi^0$ zero on both references. Then the lower outputs are the new $\Xi'$ readings, since $\xi^0$ is unramified at their primes.

First take both $\Xi'$ zero and use every slope from $\mathcal B_0\oplus U$. The resulting lower readings are zero. By (14) there and §23.2 here the kernel of the reading projection to (71) is stable under the full product matrix algebra. Thus it is the direct sum of the whole Hom spaces on quotients of the first groups by some subspaces $Z_{i,s}$. A class $x\in Z_{i,s}$ reads as a linear function of the data in (71). By the same two-reference argument as (22) there, first on the slice $\xi^0=\Xi'=0$, its expression at termination must be
\[
           x(\delta)=(B+i(z)I)v+H_1(\Xi')+J_1(\xi^0).                \tag{72}
\]
The last map is defined on the image of $\xi^0$ on $\Gamma_0$ and need not yet vanish.

Take now the references $(0,0,0,w),(0,b,0,0)$ with $w\in\mathscr K_b$. The new lower readings are $0,w$. At an inactive $i$ the second inertia has first reading zero, so $H_1(w)=0$. By patch gluing $H_1$ therefore depends only on $w_i,w_{-i}$. For the third family take $L_j=B/j(b)$ on active indices, zero elsewhere, and $w$ a fixed vector on one flat $j(b)=c\ne0$, zero off it. Then $w,Lw$ are both in $\mathscr K_b$. The references
\[
              (B,0,0,(L-I)w),\qquad (0,b,0,w)
\]
give lower inertia tuples $w,0$. Comparing the second first-class output to (72) gives $H_1(Lw)=L_iH_1(w)$ at all active $i$. Taking the flat through $-i$ shows that the contribution of $w_{-i}$ anticommutes with each $B\in\mathcal B_0$. A matrix anticommuting with a nonzero scalar multiple of an idempotent annihilates its image, since the negative of one is not an eigenvalue of the idempotent. The images in (69) span $M$, proving this contribution zero.

Taking the flat through $i$ shows that the other contribution commutes with all $B\in\mathcal B_0$ and is therefore scalar. Thus $H_1(\Xi')=c'\Xi'_i$. These deductions are simultaneous at termination since every missing reading gives a strict enlargement and the dimensions during the preliminary stage are fixed.

Conjugation gives the formulas
\[
 \begin{split}
 B'&=\chi_g\rho_g B\rho_g^{-1},\qquad z'=\chi_g z,\\
 (\xi^0)'&=\chi_g\rho_g\xi^0-B'\eta_g,\qquad
 (\Xi'_i)'=\chi_g\rho_g\Xi'_i-i(z')\eta_g .
 \end{split}
\]
Here primes on the left denote the conjugated reading, and $\Xi'$ always denotes the difference tuple. If $c'\ne0$, conjugating pure tuples $\Xi'$ forces $s=\chi$. Then conjugating a pure $z$ reading gives $c'\eta_g=v-\rho_g v$, contradicting nontriviality. Thus $c'=0$, and the pure $z$ comparison shows $v$ is a torsion parameter of sign $s\chi$. Subtract its torsion cocycle.

It remains to eliminate $J_1$. Conjugate readings with $\xi^0=0$ using the basepoint permutations and (69). This forces $J_1(B'\eta_g)=0$. For $g$ the transposition of 1 and 2, use the operators on $r_{\ell2}$ and $u_{23}$. The results $B'\eta_g$ are nonzero multiples of $r_{\ell1}$ and $u_{13}$ respectively. These span $M$ by the same exceptional-coordinate argument as before. Thus $J_1=0$ on its entire domain. This proves the needed independence of first complements from (71), with the classes inflated from the residual data treated exactly as in §12.1 of e8-stop.md.

### 23.4. Completion and remaining condition

Use references with $\xi^0=\Xi'=0$ in §12.2 of e8-stop.md. The product algebra needed there is available by §23.2 and the mixed rows killing the mark are available by the independent residual $S_3$. With zero affine translation the lower inertia tuples are zero for all insertion blocks, so (70) persists. For the last changes, commutators inside $\Gamma_0$ preserve all additive readings in (71), so (70) again persists. The parity and first-pairing conclusion of §§7 and 9 there gives genuineness of the **first** marks. This proves the assertion of §23.1. The author of scalar_h3.md has also suggested a variant of stabilization allowing nonzero $\xi^0$ on the references. The present argument uses the geometric hypothesis (69) so as to work entirely with zero $\xi^0$ on these references.

For inflated $y$ common to all systems, locally trivial outside the old set and Selmer there, the constant total of the third-digit row is now necessarily the original untwisted row. More precisely $-\sum_i q_i(x_i,y)=q(X^0,y)$ by §22.1 whenever the old local simultaneous transports are used. These transports are available for the changes above by the regular affine source formula with (70). Therefore retaining sufficiently many moments of **genuine** second lifts requires addressing at least the untwisted pairing on this space. The variation in §22 that uses the freedom of the average no longer applies when that average is prescribed in advance.

## 24. Independent check on the common inflated opposite classes

Let $P=\operatorname{Pic}\bar X/3$, $H=H_X$ and $P_0=H^\perp$. Let $G_X$ be the joint image on the lines and the cyclotomic sign $\chi$, which is assumed nontrivial. Assume the full independent $S_3$ on the basepoints. Suppose $y\in H^1(G_X\times S_3,M\chi)$ is trivial on each cyclic subgroup generated by $(g,1)$ for $g$ in one Sylow three-subgroup of $G_X$. Then
\[
               y=[\gamma H]\qquad
                      \text{for some }\gamma\in H^1(G_X,\chi).     \tag{73}
\]
This is the scalar formulation requested by the author of e8-initial.md. The calculation below independently verifies the finite count in [e8-affine.md, §6](e8-affine.md) and includes the degree-zero lattice as well. The sign can depend on the lines.

In fact $H^1(S_3,M)=0$ and $M^{S_3}=P_0$. To see this, solve the surface degree using a fixed degree-one surface vector, then eliminate $H$ in $P_0$ using the fibre relation. This gives a permutation triple and five trivial coordinates as $S_3$-module. Use Shapiro for the triple and abelianization for the trivial summands. The six-dimensional space of invariants is identified by the natural inclusion of $P_0$. Thus $y$ comes from $H^1(G_X,P_0\chi)$. This group injects into $H^1(G_X,P\chi)$ by the degree sequence since $H^0(G_X,\chi)=0$. Its image is cyclically trivial on a Sylow subgroup $J$, since on $G_X$ one has $M=P\oplus\mathbf F_3$ by the injection $D\mapsto D-(H\cdot D)E_1$ and the extra independent direction $E_2-E_3$.

For a three-subgroup $J$ the sign is trivial and the projection to $W(E_6)$ is injective. The finite calculation below shows that all cyclically trivial classes of $H^1(J,P)$ come from ordinary characters times $H$. Corestrict to $G_X$, including the sign in the coefficients downstairs, and divide by $[G_X:J]$. The projection formula supplies a global $\gamma$ giving (73) in $P\chi$. Both sides come from $P_0\chi$, so the injection proves (73) there as well.

This representative is cyclically trivial in $P_0\chi$. Indeed for $g\in J$ with $\gamma_g\ne0$ there is some $v\in P$ with $(g-1)v=H$. Taking squares gives $2v\cdot H=-H^2=0$ modulo three, so $v\in P_0$. Use conjugacy and restriction to a Sylow subgroup of each cyclic subgroup to conclude. In particular $\gamma$ restricts trivially in cohomology to every line stabilizer, by pairing with the fixed line of degree one on that subgroup and using cyclic triviality. For the final step note that a sign-valued cocycle trivial on all cyclic subgroups vanishes on the sign kernel, then inflates from a group of order at most two.

### 24.1. Finite calculation

In the basis $h,e_1,\ldots,e_6$ with intersection matrix $\operatorname{diag}(1,-1,\ldots,-1)$, take the three root pairs
\[
 (e_1-e_2,e_2-e_3),\quad (e_4-e_5,e_5-e_6),\quad
 (h-e_1-e_2-e_3,h-e_4-e_5-e_6).
\]
Let $a,b,c$ denote the products of the two reflections within each pair in the order written. Take $t$ the linear map fixing $H=3h-\sum e_i$ and cycling the displayed pairs with respective signs $-1,-1,+1$. This specifies a rational matrix since the roots span $H^\perp$ over $\mathbf Q$. Direct multiplication gives the integral matrix of §6.1 of e8-affine.md. It is a root-system automorphism of order three, hence belongs to the Weyl group since the diagram group has order two.

Use the 81 elements $a^i b^j c^k t^l$, with exponents from zero to two. The rotations commute and generate the product of the three indicated rotations, normalized by the cycle. This gives a Sylow subgroup by $|W(E_6)|=51840$. Enumerate its subgroups by closing the trivial subgroup under adjoining one element at a time, keeping one ordered generating list for each new subset. On $P_0$ use the basis $h,e_i-e_6$ for $1\le i\le5$ modulo three. The following gives the linear-algebra test used for both modules, with $n=6$ or $7$ respectively.

    For each nontrivial subgroup J with generators s[1],...,s[d]:
        Introduce n-vector variables X[j]. Put Z[id]=0.
        Traverse the Cayley graph using right multiplication by the generators.
        On an edge g to g*s[j], form T=Z[g]+g X[j].
        Set Z[g*s[j]]=T on first visit, else impose equality to T.
        For every g in J impose L Z[g]=0 for all rows L with L(g-I)=0.
        Let K be the solution space, and D the image of v -> ((s[j]-I)v)_j.
        Let C send d scalars b[j] to the d vectors b[j]H.
        Compute dim K - dim D, then dim(D + (K intersect im C)) - dim D.

The edges impose precisely the cocycle condition, and each row test is cyclic triviality. The two outputs are the dimension of the cyclically trivial subspace and of its subspace represented by characters times $H$. In the calculation I used the nullspace of the transposed difference matrix for the rows at each $g$, then intersected the resulting kernel with the block character image. Both dimensions agree for every subgroup, and agree also between the two modules. The counts by this common dimension are

| Subgroup order | Dimension zero | Dimension one |
|---:|---:|---:|
| 1 | 1 | 0 |
| 3 | 22 | 0 |
| 9 | 15 | 7 |
| 27 | 2 | 2 |
| 81 | 1 | 0 |

For an additional check write an element as its four exponent digits $ijkl$. The nine exceptional generating pairs, sorted here by type, were
\[
 \begin{gathered}
 (1100,1010),\ (1100,2010),\ (2100,1010),\ (2100,2010),\\
 (1110,0001),\ (1110,2101),\ (1110,1201),\\
 (2100,1001),\ (2100,2001).
 \end{gathered}
\]
For each of the first seven the dimensions of $K,D$ were $5,4$ on $P_0$ and $6,5$ on $P$. For the last two each of those four dimensions increased by one. Thus (73) leaves at most one independent common class.


## 25. An untwisted third Selmer digit by moving the axis

28 December 2026. This argument uses the inputs of [e8-initial.md, §§13–23](e8-initial.md), in particular **both** the full joint image of §22 and the inflated pairing result of §23 there. It also uses the geometric local monodromy and complementary-summand statements in [e8-monodromy.md](e8-monodromy.md) and [quartic_centralizer.md](quartic_centralizer.md). It concerns an actual untwisted Prym, without a scalar character.

**Finite-level assertion.** Under these inputs and the hypotheses giving the initial untwisted pencil, either the surface already has a point of degree prime to three or, over a number field of degree prime to three, there is an ordinary axis with
\[
                        \eta\in\operatorname{im}
               (\operatorname{Sel}(E_3)\longrightarrow\operatorname{Sel}(M)).
                                                                        \tag{74}
\]
The notation is that of (63), with the relevant local Kummer conditions. The field and the axis in (74) may differ from those in the two-digit input. The construction only uses finite-level duality. It does not conclude that the mark is genuine.

### 25.1. The allowed local errors

Let $k$ and $o$ be the field and axis of the input. We retain the residual line, sign and basepoint data. Let $\Gamma_0$ be their joint kernel. In the coordinates of §21.1 take the given untwisted class $x_2=\eta+\lambda\xi$ and write $B=f(g)$ on $\Gamma_0$. Then $(f,\xi)$ has full image in the direct sum of the self-adjoint matrices and $M$. By scaling the first digit consistently we use the common meridian coefficient $1$ of [e8-initial.md, §14](e8-initial.md). In computations over fields splitting the residual data we write $v\cdot w$ for the intersection form on $M$ and $P_r$ for $v\mapsto r(r\cdot v)$. Thus the roots of the axis contacts have square $1$ modulo three and the meridian at such a contact reads $P_r$. The normalization is harmless if the first digit originally has a common nonzero coefficient, by rescaling the uniformizer by a unit sign.

Let $S_-=\operatorname{Sel}(N)$, with $N=M\chi$. For the first sequence of (63) write $q(x_2,y)$ for the finite-module obstruction pairing with $y\in S_-$. It vanishes on the inflated classes in $S_-$ by the input and on opposite Kummers of global torsion by duality. At a sufficiently large good place split on the residual data permit a tame last-digit error $a\in M$ if
\[
       a\cdot a\ne0,\qquad \ker B=\langle a\rangle,\qquad
       a\cdot \xi(g)=0,\qquad g=\operatorname{Frob}.                      \tag{75}
\]
A choice of local orientation identifies $\mu_3$ with the scalar field. We may use either nonzero multiple of $a$. The corresponding functional on $S_-$ is $a\cdot y(g)$ up to a fixed unit from local duality. Every absolute $g\in\Gamma_0$ with these properties is available on the required finite data by Chebotarev.

We check that these functionals span the functional $q(x_2,-)$. Suppose $y$ vanishes on all the tests. On $\Gamma_0$ all readings are additive. Changing $g$ by any element of the kernel of $(f,\xi)$ at fixed data in (75), and varying $a$, shows that $y$ vanishes on that kernel. Indeed every nonisotropic $a$ occurs and these span $M$. Write
\[
                            y(g)=L(B)+D\xi(g).
\]
For every nonisotropic $a$, $D$ preserves $a^\perp$, hence its adjoint acts by a scalar on the line of $a$. This forces $D$ to be scalar. For instance in an orthogonal basis each vector and the sums of basis vectors having equal square are nonisotropic. To compare opposite squares take two of one square and one of the other, whose sum is again nonisotropic.

For a fixed nonisotropic $a$, the self-adjoint matrices with kernel exactly its line span all those killing $a$, by working on $a^\perp$. Nonsingular symmetric matrices span the symmetric matrices over $\mathbf F_3$, by diagonalizing each symmetric form by congruence and using sign diagonals. Hence $a\cdot L(B)=0$ whenever $Ba=0$. On a rank-one $B=v(v\cdot-)$ the nonisotropic vectors in $v^\perp$ span that space, also if $v$ is isotropic. In the latter case add a radical vector to a vector of nonzero square to obtain the radical by a difference. Thus $L(B)\in\langle v\rangle$ on these rank-one matrices. The rank-one calculation of §21.4 gives $L(B)=B w$ for a single $w\in M$.

Write $D=cI$. Comparing the conjugation of $y$ on $\Gamma_0$ with that of $(f,\xi)$ gives
\[
                           \rho_h w-w=-c\,\eta(h)
\]
up to the convention of the affine origin. Indeed $f(hgh^{-1})=\chi_h\rho_h f(g)\rho_h^{-1}$, while $\xi(hgh^{-1})$ is $\chi_h\rho_h\xi(g)-f(hgh^{-1})\eta(h)$, and the possible matrices include the identity. If $\eta$ is a coboundary §20 already gives a point of degree prime to three. Otherwise $c=0$, so $w$ is fixed. The global cocycle from the boundary of $w$ through $E_2$ is an opposite torsion Kummer and restricts to $f(g)w$. Subtract it from $y$. The remainder is inflated and still in $S_-$. Consequently $q(x_2,y)=0$, proving the spanning assertion.

Realize a linear combination by distinct good places satisfying (75), with orientations and signs chosen using local duality. As in §§16–18 the finite-module pairing with the relaxed local conditions, followed by Poitou–Tate on the kernel $M$, gives a global cocycle $x_3$ over $k$ lifting $x_2$, Kummer off these places and having precisely the prescribed tame errors there. More explicitly, relaxing to the inverse image of the Kummer condition on $E_2$ at these places restricts the obstruction pairing to dual classes locally zero there. The lift thus exists by the left kernel theorem. Its residue errors give the original obstruction functional. The difference from the prescribed errors annihilates $S_-$ and can therefore be supplied by a global class of $M$ locally Kummer away from the chosen places. We use here that at each of them a lift projecting to the prescribed unramified $E_2$ cocycle has inertia values in the last digit, while a last-digit class is locally Kummer exactly when unramified.

At such a place put $F=k_v$. The local cocycle has the form
\[
                    x_3=d v_0+\lambda^2 a\,\psi,
                    \qquad \psi\in H^1(F,\mathbf F_3)
                              \text{ ramified}.                          \tag{76}
\]
Indeed $x_2$ is locally a coboundary since $\operatorname{im}B=a^\perp$ and the top digit is zero. After lifting its trivialization, the remaining unramified last digit can be changed by $B w$ by changing $v_0$ by $\lambda w$. The nonisotropic condition gives the direct sum $M=\langle a\rangle\oplus\operatorname{im}B$. The tame error is nonzero and on the first summand. No splitting of a higher division field has been used.

### 25.2. The local equations on a parameter line

Work at one such $v$, with residue field $\mathbf F_Q$ containing $\mu_3$. All these places can avoid any fixed finite set and be arbitrarily large. On the ordered-axis variety use the open of pairs of distinct first and second basepoints on $X$ whose secant is not contained in $X$. It is an open of $X\times X$. The third point is given by the residual root. We shall use a rational curve on this open through $o$ at $p=\infty$, transverse to the ordinary boundary divisors and otherwise avoiding the excluded strata, also in reduction. Boundary here means those divisors with nontrivial local monodromy. Write $B_{\rm ct}$ for the resulting contacts, all distinct and rational in reduction, and $\theta$ for their Hensel lifts on the affine parameter line. Their labels are
\[
            r_{\ell i}=\ell-E_i\quad(1\le i\le3),\qquad
                       u_{13}=E_1-E_3,\quad u_{23}=E_2-E_3.
\]
The contact $E_1=E_2$ is omitted since the first two points stay distinct.

On this line the first digit, a self-adjoint matrix of characters, is
\[
               f=B_{\rm ur}+\sum_\theta P_{r_\theta}\log(t-\theta).
                                                                        \tag{77}
\]
Here $B_{\rm ur}$ is the unramified character of value $B$ on arithmetic Frobenius. Fix the same Kummer convention for residues and unit logarithms. The sum of the $P_{r_\theta}$ is zero by the residue relation on the projective line. Subtracting the indicated terms thus leaves a constant character, evaluated at infinity by the unit leading coefficients. These assertions use good integral reduction of the selected contacts and the geometric first-digit monodromy.

Seek a last-digit cocycle
\[
        Z(t)=\sum_\theta c_\theta r_\theta\log(t-\theta),\qquad
                       -\sum_\theta c_\theta r_\theta=a.                 \tag{78}
\]
Its residue at $p$ is $a$. At a contact $\theta$ set
\[
 \begin{split}
 k_\theta={}&-c_\theta\,r_\theta\cdot B r_\theta\\
 &+\sum_{\phi\ne\theta}
    \big(c_\phi\,r_\theta\cdot r_\phi
           -c_\theta(r_\theta\cdot r_\phi)^2\big)
                             \,\mathfrak l(\theta-\phi),
 \end{split}                                                           \tag{79}
\]
where $\mathfrak l$ denotes the residue unit Kummer value on Frobenius. This is the radial value of $Z-c_\theta f(r_\theta)$ after the residue cancels. If all $k_\theta=0$, then $\lambda^2 Z$ is Kummer on every ordinary point away from the reduction tube of $p$, over **every** finite extension of $F$. Off the indicated contact tubes the class is unramified at good reduction. In a contact tube subtract the coboundary of $\lambda c_\theta\widetilde r_\theta$ using a lift of the root. In the last digit this subtracts exactly $c_\theta f(r_\theta)$. What remains is unramified with zero moving projection by (79), as unit logarithms depend only on the reduction. This also holds after arbitrary finite extension. The integral complementary summand has trivial inertia, and its unramified classes are locally Kummer by the argument of [e8-initial.md, §16](e8-initial.md). At contacts of order divisible by three the full inertia is already trivial.

There is a vector identity
\[
                             \sum_\theta k_\theta r_\theta=B a=0.        \tag{80}
\]
In fact $B+\sum_{\phi\ne\theta}P_{r_\phi}\mathfrak l(\theta-\phi)$ preserves the line of $r_\theta$. The local linear action at this boundary preserves the moving summand and its complement by normalization of monodromy, and taking the first digit in a frame with split residual action gives this assertion. One can also use a parameter with contact order one and leading unit one. Thus multiplying the second, radial term of $Z-c_\theta f(r_\theta)$ by the vector $r_\theta$ recovers the full vector of $-c_\theta f_{\rm ur,\theta}(r_\theta)$. In the sum the pairwise logarithms cancel against the first terms since $\mathfrak l(-1)=0$. The remaining term is (80).


### 25.3. Moving labelled roots over the finite field

We verify that a parameter line and coefficients in (78) can be chosen with all (79) zero. The degree and number of branch points used in this verification are bounded independently of $Q$. The argument uses the split reduction of the surface lines. Choose one blowdown to the plane with six exceptional lines, the same for the first and second points. This exists over the residue field, for example by reducing a fixed blowdown over the line splitting field. The point $o$ is away from all lines and the excluded loci.

For each of the two points use three binary forms of degree $d$, with $d$ sufficiently large, say $100$. Require the map to the plane to take a prescribed value at infinity from $o$. For each of the six blowup centres choose four distinct labelled finite parameters of that value. All these parameters are free to vary, distinct also between the two maps on our eventual open. Impose simple passage through the centres and no additional such passages. More precisely, work on the bundle of sections with the indicated values, allowing independent nonzero scalings of the vectors of values or fixing them in affine coordinates. Independent interpolation is valid even after prescribing a bounded number of further values and jets. The open avoiding basepoints and extra passages is dense by the two conditions at an unspecified parameter. The maps lift to the blowup by the universal property. At a designated parameter the exceptional direction is the projectivized first derivative in local coordinates at the centre. Its value and the next jet on the exceptional line can be varied by the first and second derivatives, with the normal derivative nonzero. Hence the two maps, including the marked exceptional contacts, have independent general evaluations and first jets at the extra points needed below.

On the product the labelled divisors are $D_{\ell i}=(p_i\in\ell)$ and $D_{i3}=(p_i=p_3)$ for $i=1,2$, together with $D_{\ell3}=(p_3\in\ell)$. The first two points stay distinct, off the locus of common contained lines, by avoiding codimension two. Each $D_{\ell3}$ is geometrically integral since on its dense open one can use the pair $p_1,p_3$ instead. In more detail, the locus with $p_3=p_i\in\ell$ has codimension at least two by the tangent plane condition at that point. Each tangency divisor is integral since the general tangent section on $X$ is integral and all tangent sections have dimension one. Its equation is the first polar at $p_i$ evaluated at the other point. At a general tangent line of this kind the contact is simple on the ordered space. The degrees for either first-index map are $4,d-8,2d-20$ on the exceptional, pair and conic lines, and $h=3d-24$ on a hyperplane. For the third index the degrees are $2h$ minus the sum of the two degrees for that same line, by pulling back the condition that the secant meets the line, of bidegree $(1,1)$ in the two surface coordinates. For each tangency the degree is $3h$. In particular every label has at least four copies. Incidence and jet interpolation show that on a nonempty open all contacts are distinct and simple and all excluded strata are missed, including the additional codimension-two exclusions in the monodromy computation. At the special parameters already required to lie on an exceptional divisor the other point and the exceptional direction can be general, so these exclusions apply there too.

Pass to the finite étale parameter space marking **all** the remaining roots individually. It is geometrically integral. Here is the monodromy argument. For an unmarked label the incidence of two distinct ordered parameters of that label is geometrically integral over the geometric base of maps, in the sense that its total space over the parameter space is integral. One works where neither parameter is among the exceptional markings or infinity. This suffices on the transverse open. Vary the two parameter values and their evaluations in the indicated integral divisor, away from exceptional lines for the two maps. The remaining choices form opens of interpolation bundles, with vector scalings if used. Thus the monodromy on that label is doubly transitive. A single ordinary double contact gives a transposition on that label and the identity on all the others. Indeed prescribe the value in the smooth open of the divisor, a tangent first derivative and general second jet. The order is then exactly two and its smoothing parameter can be varied independently by the value. The remaining roots can be kept simple and disjoint by the same interpolation, with avoidance at one more arbitrary point. This proves the presence of the transposition by tame quadratic inertia. Conjugating gives the full symmetric group on the label alone. Doing this for every unmarked label proves the assertion on the full marking. All the arguments are in sufficiently large characteristic.

On the marked space adjoin cube roots of all differences $\theta-\phi$ of distinct contacts, using one ordering for each pair. The geometric monodromy of this abelian cover contains the vector adding $1$ to the three pairwise logarithms of any triple of copies with labels as follows, and zero to the remaining logarithms:
\[
 \begin{array}{ll}
       r_{\ell1},r_{m2},r_{n3}, & \ell+m+n=H\text{ a tritangent},\\
       r_{\ell i},r_{\ell3},u_{i3}, & i=1,2 .
 \end{array}                                                            \tag{81}
\]
To see this, in the first row prescribe at one extra parameter a general first point of $\ell$ and a general second point of $m$. The third point is on $n$. The three divisors meet pairwise transversely along this codimension-two stratum. Indeed any two of the three points give coordinates, and the two line conditions are independent. This works also for concurrent tritangents by choosing the secant away from the concurrence. In the second row take a general point $x$ on $\ell$ as $p_i$ and a general different point on the residual conic of $T_xX\cap X$ as the other point. The secant through the two points is ordinarily tangent at $x$, distinct from $\ell$. The line condition on $p_i$ and tangency are independent, by varying the other point. The same holds using $p_3$ instead. In coordinates near this pair the difference of the two line equations on $p_i$ and $p_3$, in common local frames, is divisible by the difference of the two roots on the secant, with unit quotient since the secant is transverse to the line direction at $x$. Thus the three normal linear forms are pairwise nonproportional there as well.

In either case choose the map derivative transverse to all three and vary the map in a second direction so that the two normal coordinates have independent differentials in the source parameter and the variation. The three roots remain individually simple and their differences vanish to order one in the variation. This is a divisor on the parameter space, since meeting the stratum at a variable parameter imposes one condition. All other roots can be kept apart. At most one of these three labels is a designated exceptional contact, since two different exceptional lines are skew. In that case use its own designated parameter, varying the other condition independently. The exceptional tangent data described above allow the requisite derivative. Ordering the three roots is unramified at this collision because the labels are different and each contact is simple. The Kummer inertia therefore gives the stated simultaneous change of the three logarithms. It gives this for any specified copies by the full symmetric monodromy, and for any designated exceptional parameter by making the construction there.

For each triple there are signs $s_j=\pm1$ on its three labels such that $\sum_j s_j r_j=0$ and the pairwise products of the signed roots are all $1$. Take all plus in the first row, and the signs of $r_{\ell i}-r_{\ell3}+u_{i3}=0$ in the second. Choose the coefficients in (78) so that every label takes **all three** scalar values among its copies. This is possible by reserving three copies for these values, then using at least one further copy per label to obtain the required sum, since the labels span $M$. By (79) the change in the $k$-vector for the inertia just constructed is
\[
                 \left(\sum_j s_j c_j\right)
                         \left(\sum_j s_j e_j\right),                     \tag{82}
\]
where $e_j$ is the unit vector at that copy. The vectors (82) span the entire kernel of $(k_\theta)\mapsto\sum k_\theta r_\theta$. First, for two copies of a fixed label take one of the displayed triples containing that label. Choose copies of the other two labels with signed coefficient sum avoiding the at most two forbidden values for the first copies. Both resulting relations are available and their difference after rescaling yields the difference of these two copies. Then pass to one generator per label. The second row of (81) expresses $r_{\ell i}$ as $r_{\ell3}-u_{i3}$. The first imposes
\[
                          p_\ell+p_m+p_n=u_{13}+u_{23}
\]
on the remaining symbols $p_\ell=r_{\ell3}$. This quotient has dimension at most eight. In the blowup presentation let $p_i'$ be the symbols of the six exceptional lines, $p_{ij}'$ those of pair lines, $q_i'$ those of conics missing centre $i$, and $b=u_{13}+u_{23}$. The triples give $p_i'+p_{ij}'+q_j'=b$ for every $i\ne j$, so $q_j'-p_j'$ is a single constant $c$ and all pair symbols are determined. Three pair lines of a partition into pairs give $\sum p_i'+b=0$ in characteristic three. This leaves at most eight generators after that relation. Conversely the map onto $M$ is surjective, as differences of line classes generate the surface degree-zero lattice and the exceptional differences and one line direction supply the rest modulo the fibre. This proves the asserted equality of spans.

Finally the geometrically integral labelled space has a rational point over $\mathbf F_Q$ for all sufficiently large $Q$ by Lang–Weil. At one such point take the vector of Frobenius logarithms. By (80)–(82) an element of the geometric Kummer monodromy changes it to one satisfying every $k_\theta=0$. This is again attained by a rational point, by the same finite-field point estimate applied to the corresponding twist of a geometric component of the Kummer cover. Explicitly the Frobenius value at the first point carries the component to its arithmetic conjugate, and multiplying by a geometric monodromy element does not change that property. Twisting by the inverse value makes the component defined over the ground field. The finite-field estimates here are uniform as $Q$ grows. Degrees, number of variables and equations, the finite ordering degrees and Kummer degrees are bounded in the fixed interpolation family, and the twists can be written by rescaling the cubic equations by units. One may equivalently spread the finitely many geometric components and their stabilizers in characteristic zero before choosing these good primes. Lifting the resulting parameters by interpolation over $\mathcal O_F$, prescribing the exact pair $o$ at infinity, gives the required local parameter curve. All open conditions persist by the good reduction and the projective parameter line.


### 25.4. A projective parameter space for the lift

Here are the geometric details for passing from these local curves to a single closed point. The parameter space is larger than the one in §18 since the linear monodromy of the Prym need not be cyclic.

Over $k$ twist the ordered-axis variety by the permutation action on the three basepoints of $o$, as in [exchange_split.md, §13.1](../alternative-endpoints/exchange_split.md). This descent works also for the full $S_3$. The ordered roots model is finite away from contained axes and is smooth where at least two roots differ, by using those two points of $X$ as coordinates. Take the finite normalization of the projective Grassmannian in this twisted function field. It is geometrically integral by the pair model. Use its open $W$ where the ordinary pencil family and the generic good boundary descriptions hold. We can and do take the omitted set to have codimension at least two, since the map is finite, the contained axes and triple roots are excluded in codimension at least two, and the monodromy inputs hold off codimension two. Write $W^o$ for the ordinary open. The residual module and the marked first torsor on $W^o$ are constant with the prescribed arithmetic action, by the relative lattice identification using the line classes and marked exceptions. In particular the latter torsor is identified with a fixed torsor $Z_0$ for $M$, of class $\eta$.

Let $T_o=E_{3,o}$. On $W^o$ take the cover of linear identifications of $T_o$ with the varying $E_3$, respecting the given residual identification and the signed $\lambda$ structure. Use the geometric component through the identity at $o$, which is defined over $k$ by that rational point. It is a torsor under the geometric image $G$ in the frame group, viewed as a finite étale group scheme over $k$ by conjugation. This follows by translating frames from the pointed fibre. The elements of $G$ act trivially on $M$. Denote by $\overline W'$ the normalization in this component, with the extended $G$-action. The varying Prym extends to an abelian scheme on a $G$-stable smooth open $W'$ containing the ordinary cover with complement of codimension at least two in $\overline W'$. Indeed at every codimension-one boundary point the full Tate inertia was trivial or the order-three rotation on a single Eisenstein line. The latter already acts faithfully on $E_3$, so the cover kills full inertia. The good reduction criterion at the divisorial discrete valuation rings gives the extension there. Spreading over open neighborhoods and uniqueness at the generic points give the assertion after deleting codimension two. The descent isomorphisms for $G$, the signed isogeny and the frame identifications extend in the same way by uniqueness for abelian schemes over those valuation rings. In making the constructions of §§25.2–25.3 avoid the images of these final codimension-two exclusions too. All this is fixed independently of the defect places.

Form the finite étale group scheme $H=T_o\rtimes G$. Its action on $Z_0$ is by translation via $T_o\to M$. For a sufficiently large sum $V$ of regular representations let $V^{\rm fr}$ be the open of $\mathbf P(V)$ with trivial projective stabilizer. Use
\[
       \bar Y=(\overline W'\times Z_0\times\mathbf P(V))/H,\qquad
             Y=(W'\times Z_0\times V^{\rm fr})/H .
\]
These have the properties used in §18.3. The quotient is projective, the free open smooth and geometrically integral, and its complement has codimension at least two. On $Y$ the linear cover descends the abelian scheme and its signed isogeny. The translation cocycle of the $H$-torsor defines a universal class $x$ in the varying $E_3$, since the frame cover identifies that module with the linear twist of $T_o$. Its first projection is the specified mark via the map to $Z_0$. Over $W^o$ it is the actual Prym and actual first mark. There is a rational point $P$ over $o$ giving $x_3$, by the identity frame, the quotient identification with $Z_0$, and the linear projective-coordinate choice as in §18.3. Choose also a closed point $R_0$ over a different ordinary axis with $x(R_0)=0$ over its residue field. For instance take a finite Galois field splitting a chosen ordinary geometric frame and the mark there. Pick the projective coordinate over that field so the quotient point has distinct conjugates, by avoiding the finitely many equalities under conjugation and finite translates. This can be done by weak approximation at a completely split place. Then the point retains the full field and the torsor is split there.

### 25.5. Removing the local errors

At each of the chosen places take the line already constructed, with coordinate $t$ and $p=\infty$. Take a Kummer cover $C$ of degree three branched at $p$ and every $\theta$, with exponent $1$ at $p$ modulo three. A product $H_0(t)=\prod(t-\theta)^{e_\theta}$ with $e_\theta\in\{1,2\}$ and sum $-1$ modulo three suffices, since there are at least two contacts. The normalized curve has good reduction by the distinct simple sections of the branch locus and tame ramification. Twist it to
\[
                             z^3=h\,H_0(t),\qquad \log h=-\psi .          \tag{83}
\]
Write $C^*$ for the resulting smooth curve. It has a single rational point $P_C$ above $p$. It acquires the indicated good model over a cyclic totally tamely ramified cubic extension of $F$, with descent by the deck action, since $\psi$ is ramified.

On the ordinary parameter open away from $p$ the linear frame torsor together with translation cocycle $\lambda^2 Z$ gives an $H$-torsor. Indeed the translation lies in the last digit, on which the geometric frame group acts trivially and the residual arithmetic action here is split. It has the specified map to $Z_0$ upon choosing a section of this split torsor. At each contact inertia has order dividing three, since its linear projection has this property and the translation is in the fixed last digit. At $p$ inertia acts by translation by $\lambda^2a$. Thus the pullback to (83) extends étale over the entire normalized curve, with the maps to $W'$ and $Z_0$ extending by normality. The linear image over $P_C$ has the identity frame, and the translation there is $\lambda^2 a\,\psi$. In fact the leading units of all the Kummer functions written in powers of $1/t$ are one, and the Kummer value of that uniformizer after removal of its triple valuation on (83) is $-\log h$. By (76) the fibre identifies with that of $P$ as an $H$-torsor with maps to $W'$ and $Z_0$. Use the translation by the trivialization in (76) and choose the section of $Z_0$ to match that identification. This explains why the coboundary in (76) need not itself have zero first coordinate.

By the projective-coordinate interpolation of §18.4 this gives a closed immersion $C^*\hookrightarrow Y_F$ through $P$, avoiding $(R_0)_F$. On ordinary points outside the tube of $P_C$ every specialization of $x$ is Kummer by (79) and (83). The preimage of the reduction of $p$ on the good model is just the reduction of $P_C$. If any exact boundary points were excluded from this Kummer assertion, they can be avoided in every section divisor used below, being a finite subset on each local curve. No torsor splitting over every residue fibre at a ramification point is required.

Now use §§18.5–18.6 at all defect places simultaneously. To specify the choices, take sufficiently high common hypersurface degrees. At each place the local complete intersection through $P,R_0$ is the union of $C^*$ and the smooth residual component, with transversal intersections outside the indicated tube. The determinant proof there applies with the cyclic cubic tame model (83), with roots of unity present. Use a common sufficiently large $N$ prime to three and $M'$ divisible by three on the line bundle $\mathcal O(NP+M'R_0)$, with the section on the residual component equal to $1$. On $C^*$ impose the node values as in §18.5, avoiding the finitely many exact boundary points by the choice of scalar and the nonvanishing on the tube. All zeros are thus locally Kummer, and the high degrees give the required vanishing of $H^1$. Weak approximation and Bertini give a single smooth projective curve in $Y$ through $P,R_0$ with those sections approximable at every defect place. Kummer openness holds by the smooth covering for the finite isogeny defining the local condition, exactly as for multiplication in §18.5.

At the remaining finitely many places required for spreading the smooth projective curve, its abelian scheme and its finite class, use the section $1$ with zeros at $P,R_0$. They are Kummer there by construction. Real places impose no condition at three. At all other places good reduction and the étale extension of the torsor give unramified Kummers over all finite extensions. Approximate the indicated sections globally, avoiding the finite complement of the ordinary open on the curve. The zero divisor of degree $N+M'[k(R_0):k]$ gives a closed point of degree prime to three and establishes (74).

This proves only a third digit on a possibly changed field and axis. The construction gives no bound on the order of the new Tate–Shafarevich group. The local step has a useful higher-level feature: whenever an old error at level $j$ is cohomologous to $\lambda^{j-1}a\psi$ with (75)'s kernel condition, the very same equations (77)–(82) and the same cubic deck twist work at that level, using the higher frame cover. Obtaining exactly these errors at the next step requires a separate argument.


## 26. Iteration to arbitrary prescribed finite depth

The same hypotheses as §25 give, for each integer $n\ge2$, an **untwisted** ordinary axis and a field of degree prime to three with
\[
                 \eta\in\operatorname{im}
                 (\operatorname{Sel}(E_n)\longrightarrow\operatorname{Sel}(M)).
                                                                         \tag{84}
\]
The field and axis are allowed to depend on $n$. We give the additional steps needed for the iteration, in particular the transport of the inflated row of the next pairing through the projective construction.

Write $M_i=M\chi^i$ and $S_i=\operatorname{Sel}(M_i)$ for the first Kummer group of that sign. For $E_j=T/\lambda^j T$ with $T=T_3(A)\otimes\chi$ the sequence
\[
                0\longrightarrow M_j\longrightarrow E_{j+1}
                         \longrightarrow E_j\longrightarrow0             \tag{85}
\]
has the opposite test module $M_{j+1}$. Its finite obstruction pairing on the Kummer groups is denoted $q_j(x,y)$. The restricted sequence on the last digit of $E_j$ is the two-digit sequence for the sign $M_{j-1}=M_{j+1}$. We use its first pairing and call its kernel the first radical of that sign. This radical is exactly the image of the corresponding two-digit Selmer group. All sequences are taken with the isogeny local conditions, so the local right-hand Kummers lift and the local preimage on the left is the Kummer subgroup.

The inductive data at level $j\ge2$ are as follows.

* We have a genuine axis with the full retained residual data $G_0$ of the initial field and a Selmer cocycle $x_j$ projecting to $\eta$. Its next row $q_j(x_j,y)$ vanishes for every $y\in S_{j+1}$ inflated from $G_0$.
* The joint image of the first digit and the second coordinate of $x_j$ on $\Gamma_0$ is full as in §25.1. Moreover the affine representation $(R_j,x_j)$ on $\Gamma_0$ contains all pure translations by $\lambda E_j$. Here $R_j$ is the linear representation on $E_j$.

At level two these are exactly the data of [e8-initial.md, §§22–23](e8-initial.md), since $R_2$ is determined by the first digit on $\Gamma_0$. For the induction we assume throughout that $\eta$ is nonzero in residual cohomology, since otherwise the point test has succeeded.

### 26.1. Simultaneous readings for two adjacent pairings

At the additional split places of (75) impose also
\[
                         x_j(g)=(R_j(g)-1)v
                          \quad\text{for some }v\in E_j .                \tag{86}
\]
The test calculation of §25.1 is unchanged, even with any fixed finite collection of extra additive readings on $\Gamma_0$. Indeed solve (86) first through two digits by (75). The discrepancy then lies in $\lambda^2 E_j$. Choose an element of $\Gamma_0$ with first digit $I$. Commuting it with the pure translations on $\lambda E_j$ produces all pure translations on $\lambda^2 E_j$, since its linear action minus the identity is $\lambda$ times an invertible matrix on the required digits. These commutators are invisible to all additive readings. Multiplying by one corrects the discrepancy without changing the linear action.

Consequently the argument of §25.1 gives a global lift $x=x_{j+1}$ of $x_j$, locally Kummer except for prescribed bottom errors at finitely many such places. At each error place (86) and the last-digit adjustment by $(R_{j+1}-1)\lambda^{j-1}w$ give
\[
                      x=d v_0+\lambda^j a\,\psi                         \tag{87}
\]
as in (76), with a ramified cubic character and a nonisotropic $a$.

Let $\mathcal Y$ be the inflated subspace of $S_{j+2}=S_j$. For $y\in\mathcal Y$ use a cocycle on $G_0$ to represent it. Define $q_{j+1}^{\rm rel}(x,y)$ by the usual formula with local Kummer lifts off the exceptional places and **no comparison term** at the exceptional places. More precisely, take a cochain $\widetilde x$ lifting $x$ through (85) one level further, let $O=d\widetilde x$ and take $dp_y=\langle O\cup y\rangle$ over the number field. Sum the local invariants of
\[
                p_y-\langle(\widetilde x-x_v^+)\cup y\rangle,            \tag{88}
\]
using just $p_y$ at an error place. Here $x_v^+$ is a local Kummer lift reducing literally to $x$. This prescription works because $y$ vanishes **as a cocycle** on the split decomposition groups. Changes of the cochain lift and primitive cancel by the differential formula and reciprocity. Local Kummer choices give the same invariant by local duality. We fix linear representative choices on the finite inflated space.

We can impose
\[
                         q_{j+1}^{\rm rel}(x,y)=0                        \tag{89}
\]
on all of $\mathcal Y$ except possibly an $\eta$ direction if $j+1$ is odd. In that case we impose it on a complementary subspace as specified below. To see this, first take $\mathcal R$ the intersection of $\mathcal Y$ with the first radical of its sign. If $j+1$ is odd then $\eta\in\mathcal R$ by the two-digit hypothesis. Drop its line from $\mathcal R$ by choosing a complement $\mathcal R'$. Otherwise set $\mathcal R'=\mathcal R$. Choose linearly for $y\in\mathcal R'$ a Selmer lift $Y_2$ of that sign through two digits. Its second coordinate $\xi_y$ on $\Gamma_0$ is additive.

If a global class $z$ of $M_j$ is locally Kummer outside further places of type (75)–(86), with prescribed inertia $a_v$ there, adding it in the bottom of $x$ changes (88) on $\mathcal R'$ by
\[
                   \text{a fixed unit times }
                            \sum_v a_v\cdot \xi_y(g_v).                  \tag{90}
\]
In (90) we include only the new defects of $z$, disjoint from the old ones. Indeed choose a cochain lift of $z$ through the signed two-digit sequence. A primitive for the change of the boundary paired with $y$ is its Weil cup with $Y_2$, up to a fixed unit. At all places where $z$ is Kummer the contribution is a cup of local Kummers. This also holds at the old defects of $x$ since $y$ is literally zero there, so subtracting the comparison with a Kummer lift of $z$ costs nothing. At the new places $Y_2$ is unramified with top digit zero, so the remaining cup gives (90).

For any required right side of (90), there is such a $z$. Indeed simultaneously impose on the prescribed inertias the zero sum of the functionals
\[
                         a_v\cdot s(g_v),\qquad s\in S_{j+1},             \tag{91}
\]
which is precisely the Poitou–Tate condition for $z$. Suppose a combination with $y\in\mathcal R'$ and $s\in S_{j+1}$ annihilates all single-place tests. By the commutator observation above the extra condition (86) can be dropped when testing the additive reading $s+\xi_y$. The calculation of §25.1 through the rank-one matrices then gives on $\Gamma_0$
\[
                        s(g)+\xi_y(g)=f(g)w+c\,\xi(g).                   \tag{92}
\]
Conjugate by arbitrary $h$. The left transforms by the signed residual representation on $M_{j+1}$ and the extra term $-f(hgh^{-1})y(h)$. The last term on the right transforms by the signed residual representation on $M_1$ and $-c f(hgh^{-1})\eta(h)$. If the signs differ, a negative $h$ and variation of $\xi(g)$ at fixed $f(g)$ force $c=0$. In either case comparison of the $f$ coefficients gives
\[
                       y(h)=(\chi_h^j\rho_h-1)w+c\,\eta(h)
\]
up to the common origin convention. Thus $y$ is cohomologically zero or a multiple of the omitted $\eta$. By the definition of $\mathcal R'$ this means $y=0$ in the test space. Finite linear duality proves that the desired pair of values for (90) and (91) is spanned. Take new primes by Chebotarev, reversing inertia if needed. Poitou–Tate then gives $z$ with the required residues, without a condition on its unramified readings. Unramified changes at earlier defect places are absorbed in (87) by the same adjustment using $B$.

After this correction add an ordinary class of $S_j$ in the bottom of $x$. Its change of (88) is exactly the first pairing, by restriction of (85). The first pairing induces a perfect pairing on the quotient by its radical. Hence we can achieve (89) on a chosen complement of $\mathcal R$ in $\mathcal Y$ also, retaining the preceding correction. If the line of $\eta$ was omitted, take the required subspace to be the direct sum of this complement and $\mathcal R'$.

### 26.2. Moving all these defects

Use §§25.2–25.5 with $T_o=E_{j+1,o}$, replacing $\lambda^2 Z$ by $\lambda^j Z$. In the local calculation use the coboundary of $\lambda^{j-1}c_\theta\widetilde r_\theta$. All other coefficients in (77)–(82) are unchanged. The full linear inertia is still killed by the same cubic cover. The translation on the last digit is fixed by geometric monodromy and the local arithmetic residual data are split. Thus (83) still has the required lift through the point with (87).

This gives the projective parameter space $Y$ with its universal $E_{j+1}$ class and the smooth projective curve $V_0\subset Y$ through $P,R_0$ in §25.5. Take the field of $R_0$ to split the residual data. In particular all inflated $y$ vanish there and we may trivialize $x$ there. At each defect place we have a section of $\mathcal O(NP+M'R_0)$ on $V_0$ with all zeros locally Kummer. Write $u$ for the global section with divisor $NP+M'R_0$. We shall use a basepoint-free pencil
\[
                              u+s v,\qquad s\in\mathbf P^1,               \tag{93}
\]
where $v$ is chosen globally so that $u+v$ approximates the good local sections at the defects and $v$ is nonzero on the support of $u$. This uses weak approximation and high degree. Write $\pi:V_0\to\mathbf P^1$ for the resulting finite map, and $D_s$ for its fibre. At places outside the defects in any finite additional set we may take $s$ as close to zero as needed. At the defects we take $s$ close to one. This choice, with $s$ integral outside the control set, will preserve (89) as an ordinary value of the next pairing.


### 26.3. A trace comparison for the next row

Here is the cochain verification for (93). It uses constancy of the **last** module and of the test $y$ over the parameter variety. The higher linear action itself need not be constant. Use the sequence
\[
                       0\to D\to E_{j+2}\to E_{j+1}\to0,\qquad
                                      D=M_{j+1}
\]
on the whole projective curve $V_0$, with the class $x$ there. Its restriction at $P$ is the corrected $x$ of §26.1. Take a cochain lift at $P$ and denote its boundary by $O_P$. Use a primitive $p_P$ in (88).

Over $k(s)$ use the finite set of sheets of $\pi$. On their direct sum take the induced representations, the induced cocycle $X$ of $x$, and a cochain lift $\widetilde X$. Here the cocycle can be taken directly by choosing an origin of the finite torsor on each geometric sheet and measuring transport of these origins. Put
\[
                       O_{\rm tr}=\operatorname{Tr}(d\widetilde X)
                                     \in Z^2(k(s),D)
\]
using the sum on the induced last module. The representations, torsor and chosen cochains factor over finite data. At every finite closed point $b$ of the parameter line one has locally on its henselization
\[
                      O_{\rm tr}=O_b+d C_b                               \tag{94}
\]
with $O_b$ unramified. In particular at $b=0$ we can take $O_0=N O_P$.

For details, over the henselization the inverse image under the finite map is a union of henselian local schemes. All the finite étale systems on $V_0$ there come from the reduced fibres. Thus one can choose sheet coordinates in which inertia only permutes the sheets, with the same fibre data on the sheets over each geometric reduced point. Choose torsor origins and cochain lifts over those reduced points first and repeat them on the corresponding sheets, using the residue group for transport. The resulting adapted lift $\widetilde X_b$ has traced boundary equal to the sum of the residue boundaries with their multiplicities and residue transfers. This is $O_b$. At zero the point $P$ has multiplicity $N$ and we take zero class and zero lift at $R_0$. In the common coordinates the two cocycles differ by a coboundary $X_b=X+d t$. Thus
\[
                  C_b=\operatorname{Tr}(\widetilde X+d\widetilde t
                                                   -\widetilde X_b)
\]
is a last-module cochain for any lift of $t$, proving (94). For a local Kummer lift $L_b$ of $X_b$ the corresponding one for $X$ is $L_b-d\widetilde t$. Consequently the same $C_b$ is added to the **traced discrepancy** when changing back from the adapted lift to the original one. These formulas apply also at a branch value with wild permutation of the sheets in a finite-place application, since the étale data are taken on the source curve.

By (94) the class of $O_{\rm tr}$ is unramified on the entire affine line over $k$. Localization and homotopy invariance on that line, with the pulled-back finite module $D$, give
\[
                         O_{\rm tr}=N O_P+d A                            \tag{95}
\]
for a cochain $A$ over $k(s)$. To identify the constant one can restrict at zero, since inflation from the residue field into the henselian field is injective in unramified degree two. The difference $A-C_b$ has unramified differential, so its restriction to inertia is a homomorphism giving an element of $H^0(k(b),D(-1))$. Correct $A$ so that all these residues vanish at finite $b$. There are only finitely many relevant $b$, using the original étale coordinates away from the branch and cochain ramification. For a nonzero residue $w_b$, subtract
\[
                     \operatorname{Cor}_{k(b)(s)/k(s)}
                                    (w_b\log(s-b)).
\]
This has exactly that residue at the indicated prime and no other finite residue. This is the affine version of the adjustment in [e8-initial.md, §23](e8-initial.md), with no restriction on $H^0(k,D(-1))$. A cochain with unramified differential and zero inertia values factors through the residue group, by the inhomogeneous differential formula. Thus $A-C_b$ is unramified in the adapted coordinates. At zero its specialization is a global one-cocycle because $O_0=N O_P$. Subtract the inflation of this one-cocycle from $A$, so that
\[
                           (A-C_0)|_{b=0}=0                               \tag{96}
\]
as a cochain on the residue group.

For an ordinary étale fibre at a good specialization $s\in k$, the primitive for the **traced** next pairing is
\[
                            N p_P+A_s\cup y                               \tag{97}
\]
with the pairing of coefficients understood. Indeed its differential equals $O_{{\rm tr},s}\cup y$ by (95). We use the usual induced-module form of the finite-module pairing. To see the trace rule directly, restrict to a sheet stabilizer and use its cochain lift, then transfer the resulting formula for (88) over all sheets. Choosing coset representatives gives the induced transport formula for the cocycle and its lifted cochain, and transfer is the sum over target sheets. The constant test $y$ pairs with this sum by the projection formula. Changing the chosen lift adds its last-digit difference both to the primitive paired with $y$ and to the discrepancy. Different primitives contribute only a global two-cocycle with zero sum of local invariants. This gives (97) for a product of fields or a single field, with local discrepancy the sum of the sheet discrepancies. Transfer to the ground local field preserves the invariant.

We spell out the local choices.

* At the defect places the representative of $y$ is zero. Thus the comparison is exactly $N$ times the old relative contribution, regardless of the new local Kummer lift.
* At any specified finite list of other places take $s$ sufficiently close to zero. In the adapted coordinates at zero the last cochain in (96) specializes to zero, and the repeated sheet data are the old data at $P,R_0$. Local Kummer lifts of the old cocycles can be used on all their nearby sheets. To justify this uniformly over finite extensions, transport the finite étale data by a small neighborhood of each residue point in characteristic zero. A Kummer witness at that point persists by the smooth local lifting argument of §18.5, applied now to the higher isogeny. The representative can be chosen literally in the transported coordinates by the same lift of any changing coboundary. At a nonrational point shrink using Krasner's lemma. The sum of the adapted discrepancies is therefore $N$ times the discrepancy at $P$ and zero from $R_0$. The original discrepancy has additionally $C_0$, which cancels the change of primitive by (96).
* Outside a fixed finite list, assume $s$ integral and away from the finitely many forbidden parameters over $k$. If its reduction misses all branch and auxiliary divisors, the schemes, representations, torsor and cochains spread with good reduction and unramified data. Choose unramified local Kummer lifts. If its reduction meets one of these divisors, use (94) there. The adapted data come from unramified data on the local base for the corresponding reduced points, with only a permutation on the extra sheets. The adapted adjacent lift can be compared with an unramified Kummer cocycle over each sheet field by lifting the Frobenius value, since the abelian scheme is good. More explicitly one can choose these cocycle lifts on the unramified reduced-point data before repeating on the sheets. Their adapted differences after trace are unramified, with multiplicities. The possible extra $C_b$ cancels against the same term in $A$ by (94)–(95). The invariant is again zero.

For the last two assertions all adapted identities are finite. At each of the finitely many special $b$ take an étale neighborhood realizing the finite unramified residue data, together with the identifications on the inverse image for the finite étale systems of the source curve and the cochain identities on the punctured neighborhood. This is possible by the definition of henselization and finite presentation, shrinking the neighborhood if necessary. After removing finitely many arithmetic primes these choices, the branch points and the identities spread. At a reduction meeting $b$ the relevant neighborhood is reached by Hensel lifting, since the chosen point above $b$ has the same residue field and the distinct branches are separated. Over an unramified residue extension one may equivalently make the computation on the corresponding orbits of sheets and transfer. This justifies the stated comparison even at primes where the parameter field extension is ramified.

Taking the finite list large enough for these requirements and for all the finitely many tests gives, whenever the moving class and the restricted test are Selmer,
\[
                q_{j+1}(x(D_s),y|_{D_s})
                           =N\,q_{j+1}^{\rm rel}(x(P),y).                 \tag{98}
\]
Here the left side denotes the sum over the fibre if necessary. Notice that merely transporting a local third or higher lift near the good old places would not by itself establish this relation. The integral parameter, the trace of the obstruction cochain and the correction at all finite branch values are used together.


For an exact cochain convention in the trace rule, use homogeneous cochains on the free contractible simplicial set with $i$-simplices $G_k^{i+1}$. This is also a resolution for an open sheet stabilizer $J$. Evaluation in the identity coordinate identifies cochains in the induced module with $J$-equivariant cochains on this same simplicial set. The inverses are translates, including the coefficient actions. The constant test is simply the $G_k$-equivariant cochain now regarded as $J$-equivariant. Differential and cup commute with this identification. A primitive on this resolution therefore induces a primitive before trace, and summing components gives exactly the traced primitive up to a global two-cocycle. At a decomposition group decompose the finite sheet set into orbits and apply the same convention on each stabilizer. Restriction of this resolution to the usual one computes the same classes and the same cocycle of (88). Equivalently one can perform the calculation on finite quotients carrying the data, enlarging them for the primitives. This avoids any requirement of a literal cochain projection formula between different choices of coset representatives.

### 26.4. Keeping the inductive images and choosing the parameter

We can require the chosen point of $D_s$ to have the entire degree of (93), still prime to three, preserving the residual data and the required affine image. Here are details since higher linear disjointness is relevant.

Over a fixed finite Galois field $L/k$ splitting the residual data, the old linear data at level $j+1$ and the old first torsor, choose one point of $Z_0$. The corresponding component of the covering construction in §25.4 is the product of $\overline W'$ with the projective representation space. It is geometrically integral and over $Y$ is a torsor for
\[
                             H^0=\lambda E_{j+1,o}\rtimes G.
\]
The inverse image of $V_0$ in this component can be taken geometrically integral. Indeed choose the global hypersurfaces of §18.5 generally, retaining the required local neighborhoods. On the component their pulled-back systems away from the preimages of $P,R_0$ have generically finite image maps, since the original map is finite and the high original systems through the fixed finite set separate points off that set. Bertini irreducibility applied successively over characteristic zero until the resulting dimension is one gives the assertion. On the punctured systems the image dimension before each cut is at least two. The finite base set cannot contribute a separate component of a complete intersection of that dimension, and the preimage of the resulting curve is smooth by the free cover. This argument only requires normal projective compactifications, since the final curve was chosen in the smooth free open. The finite étale degree on that curve is $|H^0|$ over $L$.

The composite finite map of this integral curve over $L$ to the parameter line over $k$ has generic degree
\[
                          [L:k]\,|H^0|\deg D_s .
\]
Hilbert irreducibility keeps this degree at a single point over $k$, with the local approximations just specified and integrality off the control set. For the last form of the choice, take one preliminary $s_0$ integral outside the finite set and satisfying all finite local approximations, and replace it by $s_0+c m$ with $c$ a sufficiently divisible nonzero integer and $m$ a rational integer. Apply integer Hilbert irreducibility to the integral finite cover in the variable $m$, viewed over $\mathbf Q$ including the degree of the constant field. We can exclude finitely many parameters, including all fibres meeting a nonordinary axis and the branch values. Real places impose no conditions.

It follows by degrees in the tower that $D_s$ itself is a single point, of field $k'$ disjoint from $L$, and that the covering retains its full group over $k'L$. In particular over the residual kernel we have every pure affine translation on $\lambda E_{j+1}$. The geometric linear image $G$ has full first digit on this marked variety. Indeed over a geometric field passing to ordered axes is exactly passage to the kernel of the basepoint permutations, and [e8-monodromy.md](e8-monodromy.md) gives the full first digit there. This also gives the joint first-digit and second-coordinate hypothesis of §26.1 at the next stage.

The specialization is locally Kummer everywhere by §25.5 with the choices of (93). No new inflated first tests can qualify. To verify this last assertion, include the old bad and residual primes in the finite list. At good primes without residual ramification inflated tests already satisfy the old Kummer condition. Elsewhere outside the defect set there are sheets as close as needed to $P$ whose total degree is $N$, prime to three. At least one has local degree prime to three. If a fixed inflated test failed the old Kummer condition, take a dual local Kummer witness with nonzero local pairing. It stays a Kummer witness on all sufficiently close sheets by the same smooth lifting argument with the finite torsion frames. The invariant on a close sheet is multiplied by its local degree and is nonzero on a sheet of degree prime to three. Thus the test could not have become Selmer. These are finitely many open conditions, and all defect places had split residual data anyway.

Apply (98) and (89). If the line of $\eta$ was omitted, its row vanishes automatically on the actual new Selmer group. In fact at odd level $m=j+1$ the source of the finite pairing maps to the ordinary $A$ and the image of the first mark is $\lambda^{m-1}x_m=(-3)^{(m-1)/2}x_m$ in the Weil–Châtelet group. The finite pairing is the Cassels–Tate comparison for that isogeny sequence. With the self-dual Prym polarization its pairing of these two classes is zero by skew symmetry at three. The mark itself is first Selmer, so the complementary subspace suffices. This completes the induction.

The result concerns any specified **finite** level of the actual eight-dimensional Prym. The change of the field and the change of axis both matter. In particular (98) controls the finite set of inflated tests, while §26.1 meets newly arising noninflated tests by new local errors on the next field. No assertion of bounded order in this moving family follows from finiteness for any one abelian variety over any one number field.


---

*Original lines 3219–3488*

## 45. A one-dimensional simultaneous parity adjustment at the first scalar

Here the target after the operation is the residual lift through $R_2$. Both first spaces, including the old proper-image test from [e8-initial.md, §50.2](e8-initial.md), can be tracked exactly. The conclusion does not prescribe a pairing on the surviving classes.

Use the first signed scalar $a$, with all its supports deeply split on the fixed old data. Use pure first conditions in both signs there, namely zero Frobenius with arbitrary inertia, with the Frobenius lift on which $a$ is zero. At the old split controls use the usual first Kummer conditions. Denote these spaces by $S_s$, for the two signs $s$. Use a first lift
\[
                    Z=\eta+t z_1\pmod {t^2}
\]
with the indicated local conditions. Require a positive residual-trivial total inertia $\tau$ with $a(\tau)=1$, $z_1(\tau)=0$, split on the specified old linear, two-layer and terminal data. Use
\[
                   u=E_2-E_3,\qquad
               P_u=(1-(23))/2 \quad\text{on }M.
\]
This is the orthogonal projector onto the nonisotropic line of $u$. Indeed the label-transposition minus space is exactly that line.

Suppose a positive reference $d$ splits the same data, with $a(d)=0$, $Z(d)=0$, and the two functionals
\[
             \phi_s(x)=\beta(u,x(d)),\qquad x\in S_s               \tag{145}
\]
are nonzero. These are cocycle-independent since the residual action there is trivial. In the setting of [e8-initial.md, §49](e8-initial.md) choose one auxiliary class per sign which can be spent. Take a root $r$ with $\beta(u,r)\ne0$, possible since the roots span. Multiply the two elements $d_{r,i}$ for the chosen coordinates. Then (145) is nonzero on each designated auxiliary class and zero on the other auxiliary classes. The operation may be placed after one or more balanced continuations preserving these readings, using the new representatives. Only this nonvanishing and the specified reference splittings are needed below.

### 45.1. Raw operation

Take two types $\delta_0=\tau$ and $\delta_1=\tau d$ in the splitting kernel of the residual, sign and label field. Use this latter field as regular source field, without the first scalar in its group ring. Keep the prescribed reference readings as extra finite data, including all old first representatives and all old unrestricted readings after enlarging the protected set for the regular sources. As usual private modifications of a reference are by inertia at additional good places, retaining the previously specified readings. In particular both types have $a(F_q)=1$ and $Z(F_q)=0$.

Use physical pairs as in [e8-stop.md, §3](e8-stop.md) and enough type multiplicity divisible by three. On the roles choose one of each type and let $c$ be the indicator of the second chosen role minus that of the first. Use equal multiplicities of unit size modulo three on these two roles. Thus $c$ is orthogonal to the constant array and $c\cdot c\ne0$, with the physical dot product. On role-constant arrays prescribe
\[
                     C=-1+P_c\otimes P_u,                         \tag{146}
\]
where $P_c$ is the orthogonal projector onto $c$. The second projector is taken in the residual group ring with a positive lift of the pure label transposition. It is self-adjoint there, with the same projection on both signs. Use $-1$ on the copy complements and invertible pair-antidiagonal completions on both first modules. This is a signed self-adjoint prescription with raw constant-column action $-1$. It is available by the paired completion cited above.

The scalar projection of the regular sources has inertia one, Frobenius $-1$ on these frames and old localization zero. Denote it by $\theta$. Thus $a'=a+\theta$ has zero Frobenius on the chosen frames and unit inertia at these new primes. Their first matrix is zero, so the new first equations are exactly zero total Frobenius there. The former first local conditions elsewhere are unchanged.

If a high lift through $3^J$ is desired, include $\mu_{3^J}$ in the reference splittings, repeat each type a multiple of $3^J$ times and keep the readings at the two references on all tests of the high lift. This is before the private modifications. More explicitly use the Poitou–Tate argument of §44.2, taking the old split set for $\theta$ to include the previous scalar supports and places killing the class group modulo three. The dual tests are unramified away from that set and their evaluations at the distinguished new primes are constant within each type, with a common choice of inertia orientation and compatible higher residue. The repeated evaluations therefore sum to zero. The conjugate places have the same cancellation. Thus the new cubic character admits the signed lift, and its reduction is the constructed character by the unramified class group argument. Adding the preceding high scalar gives a high $a'$. Adjust a Frobenius by a third-power inertia to make its new high scalar zero there, without changing first readings.

### 45.2. Exact first spaces

For a new first class of sign $s$ remove the regular sources with its fresh residue array $m$. The remainder $x$ is unramified outside the enlarged protected set. Its fresh readings
\[
                         X_q=x(F_q)
\]
are constant within types by the finite prescription. No first conditions on $x$ at the protected set are assumed yet. By the local equations $C_{M_s}m=-X$. Hence $P_c\otimes P_u$ kills $X$, and
\[
                        m=X+b\,c\otimes u,\qquad b\in\mathbf F_3.
\]
Indeed all copy and pair complements are invertible. Pair the new global class by reciprocity with an old first class $y$ of the opposite sign. At the old places the unchanged first conditions are orthogonal, and elsewhere away from the new primes both are unramified. At the new primes $y$ is unramified. The resulting sum is
\[
               0=\sum_q \beta(m_q,y(F_q))
                   =b\,n_0\, \beta(u,y(d))
\]
up to a common unit, where $n_0$ is the multiplicity of one chosen role. The type-constant terms vanish by multiplicity. Taking $y$ with (145) nonzero forces $b=0$.

Now the residues are balanced by type. The removed sources have locally zero cohomology class at every protected place. Thus $x$ satisfies the old first conditions and the remaining solvability criterion is exactly $\phi_s(x)=0$. Conversely every such $x$ continues using $m=X$, preserving all the old localizations. This proves
\[
                          S'_s\simeq\ker(\phi_s|S_s).              \tag{147}
\]
In particular the dimension falls by exactly one in **each** sign. There is no introduced proper-image mode on the distinguished line.

The mark and torsion satisfy (145) with zero right side because the reference splits $\eta,f,a$. The continuations of $aT$ are the corresponding $a'T$ and those of $(f+a)T$ are $(f+a')T$, with the same normalizations as before. On the designated earlier inertias and the isolated residual-split contacts the continuing cocycles have unchanged readings by the local coboundary property. Thus the two inputs of [e8-initial.md, §50.2](e8-initial.md) persist if they held previously. Equivalently, this parity operation can be inserted before a later operation needing those first visibility properties, with the two spent auxiliary dimensions allowed for.

### 45.3. First residual comparison

Project the regular source to the affine module for $\eta$ with common $w=(1,0)$, obtaining $(\theta,n)$. By (146) the new inertia and Frobenius readings in this module are $w,-w$. Consequently
\[
                   Z'_g=x^{\theta_g}Z_g-t n_g\pmod{t^2}
\]
is a lift for $a'$ by the first-block equation of §43, with zero local values at these new primes. At the protected places the affine change is a coboundary. In particular all the earlier residual-trivial inertial readings of $z_1$ are unchanged since $\eta$ is zero there. At the split controls the coefficientwise Kummer comparison is retained, as in (133). This proves preservation through $R_2$. The nonsingularity of the first pairings and preservation through $R_3$ do not follow from (147).

## 46. Joint visibility and two independently missing second coefficients

Here is a joint version of the first-image condition of [e8-initial.md, §50](e8-initial.md). It allows both the scalar residual lift and the genuine point to choose their second coefficient. Everything below is conditional on the two required first pairings, as well as the old height, contacts and deep-support conditions in that section.

### 46.1. Counting on several copies simultaneously

Run the proper-image exclusion of [prime_values.md, §80](prime_values.md) also on
\[
                \mathcal M_s=M_s\oplus M_-\oplus M_-,
                          \qquad s=+,- ,
\]
using exactly the same raw matrix acting on each module. Use the product local conditions. No independence of the three matrix actions is asserted or required. Call a subspace rectangular if it has the form $M\otimes L$, for a subspace $L\subset\mathbf F_3^3$ of the multiplicity space. A Galois-stable subspace of this form has $L$ stable under the sign action, since the action on $M$ is invertible.

For every nonrectangular Galois submodule $U$ of dimension $d$ require the dual-minus-primal deficit $D_U$ and the two invisibility bounds $b$ of that count with
\[
                               D_U>2b+860 .                       \tag{148}
\]
This only costs a larger fixed number of initial contacts in [e8-initial.md, §45](e8-initial.md). In fact the projectors $P_r$ generate $\operatorname{End}(M)$, and a subspace stable under all $P_r\otimes1$ is rectangular by applying the matrix units. Thus some $P_r\otimes1$ does not preserve $U$. At a split contact of this root the two allowed readings of $U$ lie in its intersections with $r^\perp\otimes\mathbf F_3^3$ and $\langle r\rangle\otimes\mathbf F_3^3$ respectively. Their dimension sum is strictly below $d$, since the second subspace is the image of the projector and the first its kernel. Every such contact has nonpositive local contribution, with the strict deficit at that root. Elsewhere the estimates of that section hold with $24$ replacing $8$, including at pure scalar supports.

Its argument for the invisible bounds is linear in the module dimension: the specified 65 residual-kernel readings and at most five Sylow generators give $70\dim U$ or $70\dim(\mathcal M_s/U)$, before any fixed auxiliary bank. The extra splittings for a fixed bank can be counted as in §49 of the same note. As there, this requires the fixed-quotient hypotheses, not arbitrary further deep splitting.

The probability estimate (166) of [prime_values.md](prime_values.md) is unchanged with $d=\dim U$. Its proof uses just the span of the translates of the residue columns and bounds the annihilator by alternating forms on that span, even when the representation has repeated factors. Likewise (167) applies to this module, since a triple of first solutions is exactly a first solution on the sum. The union bound for the two modules is at most
\[
              2\cdot3^{576}\cdot 3^{-860+24\cdot23/2}<1.
\]
Thus on the conjugated differences within the designated collections, the simultaneous image for **every** triple $(w,u,v)$ of classes, of signs $(s,-,-)$, is rectangular. The word image here means the image on the subgroup generated by those differences and their conjugates, where every reading is additive. Lower multiplicities follow by including zero classes. These are images of ordinary first classes, not of arbitrary cochains on a deeper module.

The count also permits the variant where every reference is $\tau d_i$, $a(\tau)=1$, $d_i\in\Delta$, with one $\tau$ type per collection, instead of the references $d_i$, and $C\mathbf1_j=-\mathbf1_j$ instead of (165). Here $C$ is uniform on the indicated affine space of raw matrices, and the $d_i$ and their detecting properties are as in the original count. In this variant increase $860$ in (148) by $24b_0$ for $b_0$ collections. To check the count subtract the residue at a chosen anchor in each collection, using its regular source constant on the whole collection. This leaves at most $3^{24b_0}$ choices for the removed vector values. These sources have locally zero class at the protected places, although now their new Frobenius readings are the negatives of the removed vectors on their own collections. The normalized first cochain thus has fixed constant Frobenius readings there. Its projection modulo the span $U$ is unramified at the new primes and has the same reading at $\tau$ and $\tau d_i$. Hence the projected old class is invisible on the $d_i$. For fixed removed vectors the differences in one projected fibre satisfy all the same residue tests (167): against an unramified old dual class only inertia matters, and at an equal residue array a difference has unramified new local conditions. The ranks of these tests use the evaluations at $\tau d_i$ and $\tau$, which span at least the evaluations at $d_i$. The random part of the matrix on the quotient by the collection constants is unchanged. This proves the claimed count.

The simultaneous property persists under taking subspaces with the same designated readings and under adding modes with zero designated readings. If subsequent unbalanced regular corrections as in [prime_values.md, §82](prime_values.md) have, in residual coordinates, pure unramified localization at a fixed old $\tau$ and zero elsewhere on the earlier protected set, one can also make the count in advance with the old first condition relaxed at that one place. Removing those corrections gives classes in the relaxed space with the same designated differences. This costs at most $24$ in the deficit and requires the analogous detection data for the relaxed spaces. The earlier inertial readings still agree. This observation assumes $\tau$ was outside the random collections and that the contacts used for the old radial restrictions are unchanged.

### 46.2. The two corrections

Use the setup of [e8-initial.md, §50](e8-initial.md), including the isolated root pairs for the old second digit $\xi^0$, the old terminal first test $y$, and $z_1$. Thus the initial data are a residual lift $\eta+t z_1$ through $R_2$ for $a$ and a genuine point on the first cubic scalar whose first reduction is $\eta$. We also require the old two-layer Selmer lift $\eta+\lambda\xi^0$. All scalar supports have the deep splittings there.

Suppose the negative first pairing for the **scalar alone** on the pure first space has radical exactly $aT$ with the appropriate sign on $T$, and that $a$ has a signed lift through order nine split at controls. Then the residual lift through $R_2$ can be changed by $t v$, $v\in S_-$, to one lifting through $R_3$ with the required local conditions. Indeed the one-step obstruction is a functional on $S_-$ by Poitou–Tate: at a total scalar place with split residual module, Frobenius zero and arbitrary top inertia are precisely the differences allowed by extending a local primitive, since $x^a-1$ has valuation one there. The annihilator of this pure condition is the opposite pure condition. At split controls use the first Kummer conditions in the top digit. Changing by $t v$ changes the obstruction by the row of the scalar first pairing on $v$, since the last two digits have the two-layer scalar action. The obstruction vanishes on $aT$: the dual test itself extends through three digits by $(x^{\widehat a}-1)T/t$ with the signed order-nine lift and the appropriate dual sign. For the comparison use the perfect pairing by coefficient of $t^2$ with inversion in the other argument. The global lift of the test gives a primitive by cupping with a cochain lift of our class. The local contributions are zero since at scalar supports our local lifts are coboundaries, at split controls the lifted dual class is zero and elsewhere the data are unramified. This proves the assertion.

Write the actual first Kummer through two digits as
\[
              X_1=\eta+\lambda(\xi^0+z_1+w_x).
\]
By §50.1 there, $w_x$ is an ordinary pure negative first class. Set
\[
          u=w_x-v,\qquad \widetilde\xi=\xi^0+u,\qquad
                         \widetilde z_1=z_1+v.                    \tag{149}
\]
Then $\widetilde\xi$ is the augmented second coefficient for the combined comparison with the corrected scalar class, and the sum of the two corrected coefficients is the actual second coefficient of $X_1$.

### 46.3. Separating the two readings

Let $\mathcal D$ denote the subgroup of designated differences in §46.1. Require that $a,z_1,\xi^0,y$ and the fixed old Tate data vanish there, and also that the designated differences can be made with scalar zero at the desired finite precision. This holds for new good inertia differences with equal first scalar and $z_1$ readings, after choosing powers with equal higher scalar. Use the second hypothesis of [e8-initial.md, §50.2](e8-initial.md) on **all** negative first classes vanishing on $\mathcal D$. In particular they have common torsion readings on the initial full inertia family and vanish on the isolated $\xi^0,z_1$ pairs. The initial family has unit scalar, with $z_1$ spanning $M$ affinely and with $\xi^0,y$ and the old Tate data trivial.

We have
\[
                       (u,v)(\mathcal D)=M\otimes L
\]
for some $L\subset\mathbf F_3^2$. Each linear combination from $L^\perp$ is zero on $\mathcal D$. On the initial family its common torsion value depends linearly on this combination. Extend this map linearly from $L^\perp$ to the whole multiplicity dual to get two invariant torsion vectors $T_1,T_2$. We can subtract $aT_2$ from $v$ by the coboundary of the constant $-T_2$ on the scalar class, through all its current digits.

At the same time change $X_1$ by the coboundary of a lift of $-(T_1+T_2)$, retaining the exact first cocycle. This changes $w_x$ by $-(f+a)(T_1+T_2)$ on the residual kernel. The extra $f$ term is zero on the initial good inertia family, on $\mathcal D$ and on the isolated contact differences. The signs here are compatible since the scalar $a$ has negative sign and $u,v$ are negative first classes, so the torsion parameters have positive sign. The changes are legitimate on integral Kummer representatives. Thus on the initial family and on the isolated $\xi^0,z_1$ pairs the vector of corrections now takes values in $M\otimes L$.

Multiplying each such element by a suitable element of $\mathcal D$ therefore sets **both** correction readings to zero, without changing the original four readings there. This recovers the full scalar inertia family with prescribed $\widetilde z_1$ and zero $\widetilde\xi$, and separate isolated pairs for these two slots. In particular differences of full-inertia products now give pure arbitrary $\widetilde z_1$ readings, with all other specified old readings zero. To isolate $y$ also, cancel the two residual readings on the $y$ contact pairs by the $\widetilde\xi,\widetilde z_1$ pairs. All these products use the additivity of the indicated first readings on the residual kernel. For the old linear data the contact-pair manipulations need only the same first matrix, determinant and multiplier conditions as in §50. The elements used for full scalar adjustments are products of good inertias, not products using the bad contacts.

The affine image and first-matrix arguments which ask for the independent additive slots consequently work with (149). For instance the full inertia of zero $\widetilde z_1$ has zero $\widetilde\xi$ and hence $X_1\equiv0\bmod\lambda^2$ there. This does not claim that the raw value of $\widetilde z_1$ at an individual old contact still equals its pre-adjustment value.

### 46.4. Invisible classes in the later first spaces

Assume the hypotheses of [e8-initial.md, §§45.3, 50.4](e8-initial.md) for the corrected data. In particular after removing higher readings, an invisible class $w$ of sign $s$ in a later pure first space has, on the residual kernel, the expression
\[
       w=a p+C\widetilde z_1+B\widetilde\xi
                         +D y+L_0(f,\det R,\nu).                 \tag{150}
\]
As in §50.4 of that note it is also a first class for the initial scalar: all the indicated readings are unramified outside its supports and the old controls, and the first local conditions there agree.

On $\mathcal D$ the image of $(w,u,v)$ is the graph of $(u,v)\mapsto Bu+Cv$ over $M\otimes L$. By §46.1 this graph is rectangular. Therefore on $\mathcal D$ we have
\[
                              w=\alpha u+\beta_0 v
\]
for two scalars. Indeed projection of its multiplicity subspace onto $L$ is an isomorphism since projection of the graph is, and the first-coordinate functional extends from $L$ to the whole multiplicity plane. When $s=+$ the graph is stable under opposite signs on the first and other two entries, so one can take both scalars zero.

Subtract this linear combination of the first classes from $w$. The result is zero on $\mathcal D$ and remains first Kummer at the isolated contacts. Evaluate it on the adjusted $\xi^0,z_1$ pairs of §46.3. Its value equals that on the original contact pair since adjustment used $\mathcal D$. It lies on the corresponding root line because the original pair consists of contacts of this root. On the adjusted elements $u=v=0$, so (150) gives respectively $Br$ and $Cr$. Thus both matrices preserve every isolated root line and are scalar by the root calculation of [e8-initial.md, §44.1](e8-initial.md).

Conjugating the residual-kernel element with $f=1$ (identity endomorphism), $a=\widetilde z_1=\widetilde\xi=y=0$, by positive $g$ now shows $B\eta_g$ is a coboundary. Such an element uses the full first matrix input and the independent slots just restored. Indeed the identity first matrix, determinant and multiplier do not change, and the only varying term is the affine conjugation of $\widetilde\xi$, by $-\eta_g$. Nontriviality of $\eta$ gives $B=0$. Likewise conjugating the normalized full scalar inertia gives $C\eta_g$ a coboundary, so $C=0$ and $p$ is the torsion parameter in the appropriate sign. This proves the same reduction as §50.4 with both coefficients corrected. For later auxiliary banks reserve a further 84 dimensions if needed to kill the radial readings of $\widetilde z_1$ on dummy contact products, just as for $\widetilde\xi$.

This section concerns first images and individual residual corrections. An independent input is still needed for the simultaneous scalar and actual first radicals. Also, any later test depending on an individual isolated contact rather than the adjusted contact products must use a separate local argument.

### 46.5. Restoring the root argument for the first residual extension

Here is a replacement for the isolated-$z_1$ steps of [e8-initial.md, §§41.2–41.3, 46.2–46.3](e8-initial.md) after (149). Keep the hypotheses of the indicated commutator and deep-splitting arguments, and use the corrected $\widetilde z_1$ as the first coefficient, unchanged since the initial scalar. Write $H$ for the kernel of the residual action, signs, specified finite cyclotomic constants and the high scalar $\widehat\Theta$. Take $e=3^j$, $j\ge1$. Use $N=M R_e$ and a full positive scalar generator $\tau$ with $z(\tau)=0$. The normalization by a coboundary on $N$ is possible by the zero first coefficient of §46.3. Its primitive may be taken divisible by $t$, so it preserves the augmented cocycle and the first coefficient on the residual kernel.

For later use, suppose an ordinary residual cocycle $w$ is first Kummer at the split controls and satisfies
\[
                          w(h)=A\widetilde z_1(h)
                                      \qquad(h\in H)              \tag{151}
\]
for some matrix $A$. It is first Selmer on the **initial** pure scalar system. Indeed away from controls and scalar supports all inertia lies in $H$. At a later scalar support the old representation is unramified on inertia, and a generator $I$ has $\widehat\Theta(I)$ divisible by three. Replace $I$ by $I\tau^{-\widehat\Theta(I)}$ in (151). This leaves both readings unchanged since both are additive on the residual kernel and have exponent three there. Since $\widetilde z_1$ is unramified at these later places, $w(I)=0$. At initial supports choose high scalar-trivial Frobenius in $H$ as in the split hypotheses. Its $\widetilde z_1$ reading vanishes by the given residual coboundary, so $w$ has the initial pure condition there.

In (151) the matrix $A$ must be scalar. If $v(\mathcal D)=0$, use the original isolated $z_1$ contact pairs, on which $\widetilde z_1$ has unchanged difference by §46.2 and the initial hypotheses. These differences lie in $H$, and every $w$ reading there is on the appropriate root line, giving the assertion. Otherwise $v(\mathcal D)=M$. On $\mathcal D$ we have $\widetilde z_1=v$, so the joint image of $(w,v)$ there is the graph of $A$. It is rectangular by §46.1, proving the assertion again. Here the powers representing the designated differences have been normalized with the current high scalar, which leaves all first readings unchanged.

For the alternating calculation of §41.2 of the cited note this applies immediately. In the notation there, the projected test $s$ can have a nonzero differential before subtraction of the alternating terms. Its differential is supported on the last slot, since it contracts the bottom alternating form with the lower part of $(0,C)$ and that form uses only the augmentation of $N$ in both variables. Equivalently the resulting functional on $N$ annihilates $tN$, so lies in $t^{e-1}N$ by the coefficient duality. Thus $s_0$ is an honest first cocycle. The old final-coefficient variations give the required local first conditions at the controls. The commutator formula there, with the deep correction when required, gives (151) with $A$ the adjoint of the alternating residue form up to sign. A scalar skew-adjoint endomorphism is zero.

For the linear calculation suppose now $s$ is a cocycle on $N$ with coefficientwise first Kummer conditions at split controls. After the previously removed scalar terms suppose
\[
             s(H)\subset t^kN,\qquad
             [t^k]s(h)=A\widetilde z_1(h)\quad(h\in H)
\]
for $0\le k<e$. At $k=0$ use (151) as before. The sign of the first coefficient of $z$ differs from that of the constant coefficient of $s$, so conjugation by a negative element makes this scalar zero.

At $k\ge1$, conjugation on $H$ and the surjectivity of $\widetilde z_1|_H$ show that $A$ intertwines the two residual actions with signs $\chi$ and $\chi^k$. In particular $A|_{D_0}=c\cdot1$ by the independent label action over $K$, and $c=0$ unless $k$ is odd.

For the following **auxiliary calculation on the projection only**, put
\[
                         h_g=\tau g\tau^{-\chi_g}g^{-1}.
\]
This lies in $H$ for every $g$: $\tau$ fixes the residual and cyclotomic constants, and the signed high scalar cancels. Taking the constant coefficient of $s(h_g)$ shows that $p=s_0(\tau)$ satisfies $p=\chi_g\rho_{0,g}p$ for all $g$, with $\rho_0$ the ordinary residual action. Thus we can subtract from $s$ the cocycle
\[
                         p(x^{\widehat\Theta}-1)/t
\]
and then a coboundary to obtain $s^*$ with $s^*(\tau)=0$. The divided scalar uses the fixed higher scalar lift, whose order exceeds $e$, and both subtractions vanish on $H$. The former is locally trivial at split controls, in the chosen scalar trivialization. The second is possible since the remaining value at $\tau$ has augmentation zero and $x-1$ generates $(t)$.

Now $s^*(h_g)=(x-1)s^*(g)$ and $z(h_g)=(x-1)z(g)$ by the respective normalizations. Since $(x-1)/t$ has constant one, this gives globally
\[
                         s^*-c t^{k-1}z\in t^kN
\]
pointwise. If $c\ne0$, $k-1$ is even, so the difference is a cocycle. Its leading degree-$k$ coefficient is an ordinary residual cocycle with sign $\chi^k$, locally first Kummer at the split controls. On $H$ it satisfies (151) with matrix $A-c\cdot1$. That matrix is therefore scalar, and zero because it vanishes on $D_0$.

Consequently the degree-$k$ matrix of the original projection on $H$ is scalar, zero unless $k-1$ is even. Return to the original affine dual test. Only the canonical even-polynomial self-pairing term with multiplier $c t^{k-1}$ is subtracted there, as in §41.3 of the cited note. This releases that coefficient for the next step of the induction, or equivalently one can subtract the terms successively in the projected calculation and combine the even polynomial once at the end. No lift of the auxiliary normalization of $s$ to an affine test is needed. This proves the coefficient assertion wherever the indicated factorization on $H$ is available, in particular through the penultimate slot in the deep version of §46.3 of the cited note.
