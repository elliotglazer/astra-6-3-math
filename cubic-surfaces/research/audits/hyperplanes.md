# Hyperplane sections and the large line groups

## Scope and conclusion

This mathematical audit checks the passage from locally soluble smooth cubic hypersurfaces to locally soluble smooth cubic surfaces, and from the large line groups to the torsor condition. The companion [source and application record](../../verification/sources/sections.md) identifies the reviewed versions in HS-01 and gives the external references, editions and supporting arguments. The checks below concern the deductions and the precise premises they use. They do not independently certify the proof of the surface criterion.

Write $K$ for a number field. The input needed for a smooth cubic hypersurface of dimension at least three over $K$ is the following implication **over that same field**.

> If a smooth projective cubic surface with full line group $W(E_6)$ has a torsor of identity type under its Picard torus, soluble at every completion and of zero evaluation on a line section, then it has a $K$-point.

For the application over $\mathbf Q$, the implication over $\mathbf Q$ alone suffices. There is no need for weak approximation on the surface, a prescribed rational point on a dense open subset, a bound on its height or a surface theorem over auxiliary number fields. The even subgroup is unnecessary for the hyperplane argument. The group check below also covers it, as used in the separate reduction of the decision problem.

Both deductions hold under the stated input. Two short replacements below handle a uniformity issue at finite places and a possible ambiguity concerning the branches of a tangent section. The sufficiency of the torsor condition for surfaces is a separate premise. An assertion about the existence of an algorithm deciding surface solubility would by itself give no such local-to-global implication.

## 1. Exceptional places can be chosen before the hyperplane

A bound on the primes of bad reduction of one chosen section would involve a quantifier in the wrong order. In fact the following stronger statement holds.

**Finite-field claim.** Let $Z\subset\mathbf P^{n+1}$ be a smooth cubic hypersurface over $\mathbf F_q$, $n\ge3$. Every rational hyperplane section has a smooth rational point.

The partial derivatives define a morphism on the geometric hypersurface. Their common zero locus on it is empty by smoothness, and they pull the hyperplane bundle back to $\mathcal O_Z(2)$. A positive-dimensional projective fibre would contain a curve on which this ample bundle had degree zero. Therefore the fibres are finite. This argument works for an inseparable polar map as well. The singular points on a given section lie in the fibre of its hyperplane. No hyperplane can be a component of $Z$, since a linear and a quadratic factor meet over the algebraic closure and would give singular points there.

Write the section as a cubic in $n+1>3$ variables. It has a nonzero rational zero. Indeed the sum of $1-f(x)^{q-1}$ over the affine space counts zeros in the prime field. Each monomial has some exponent below $q-1$, and summing in that variable gives zero, including for exponent zero. Thus the number of zeros is divisible by the characteristic, and the origin cannot be the only zero.

If the point is singular, put it at $[1:0:\cdots:0]$. The equation becomes
$$
                 x_0 Q(x_1,\ldots,x_n)+C(x_1,\ldots,x_n)=0
$$
with $Q$ quadratic and $C$ cubic. If $Q\ne0$, choose $u\in\mathbf F_q^n$ with $Q(u)\ne0$. Testing coordinate vectors and their pairwise sums detects every coefficient even over $\mathbf F_2$. Then $[-C(u)/Q(u):u]$ is smooth by the $x_0$ partial. If $Q=0$, the section is a cone over the cubic $C=0$ in $\mathbf P^{n-1}$. Its base is smooth, since any geometric singular point of the base would give a singular line. For $n>3$ the same counting argument gives a point on the base, and for $n=3$ the base is a smooth plane cubic. A point on this base gives a smooth point on the cone.

Here is a direct verification for the last plane cubic $D$. Work over the algebraic closure. The cubic is integral since distinct components would meet. Denote by $a*b$ the residual point of the chord, using the tangent on the diagonal. This is a morphism on $D\times D$. Near a diagonal point choose affine coordinates with the partial in $y$ a unit. Subtracting the two equations by polynomial divided differences expresses $y'-y$ as $x'-x$ times a regular slope, with the tangent value on the diagonal. Thus the lines vary regularly there. Locally choose an infinity on these lines avoiding the three intersection points in the given fibre. The line restriction can then be made monic, and the sum of its roots minus the two given coordinates supplies the residual coordinate, including repeated roots. For fixed $a$, the map $b\mapsto a*b$ is an involution by the intersection divisor, hence has invertible differential.

Choose any geometric $r\in D$, and let $\varphi$ raise homogeneous coordinates to the $q$-th power. The morphism
$$
                    p\longmapsto (r*\varphi(p))*p
$$
has nonzero differential, since $d\varphi=0$ and the partial differential in the second argument is invertible. It is a nonconstant map of an integral projective curve to itself, hence surjective. At a preimage of $r$ we get $r*\varphi(p)=r*p$ by applying the involution with fixed $p$, then $\varphi(p)=p$. This proves the finite-field claim in every characteristic.

For a fixed smooth hypersurface over $K$, discard the finite places where its chosen projective equation has bad reduction, along with any places needed to make it integral and primitive. At every other finite place, scale the hyperplane equation to have integral coefficients with a unit entry. Eliminate that coordinate over the local ring. The claim gives a smooth point of the reduced section, which lifts on an affine chart by Hensel's lemma. This holds for **every** hyperplane over the local field, even if the particular section has singular reduction. No lower bound on the residue characteristic is required by this proof.

At the remaining places, including the infinite ones, choose a hyperplane through a given local point whose differential on the hypersurface is nonzero there. The implicit function theorem gives an open set of hyperplanes having a local point. Approximation is in the dual projective space. One can avoid proper closed parameter sets since nonempty local opens are Zariski dense. For dimensions above three, choose a smooth section satisfying the prescriptions and repeat. At each step the exceptional set can be computed afresh for the fixed new hypersurface. There is no requirement that it stay the same during the induction.


## 2. The monodromy of the final cut

There are two possible losses in a pencil argument. Rational generation of vanishing homology leaves an integral index undetermined. Also one must identify the arithmetic group on the actual 27 lines. Both checks can be made for each fixed smooth cubic threefold.

**Geometry of the pencil.** Embed $K$ in $\mathbf C$. The polar map on the threefold is finite onto a hypersurface. In characteristic zero it has full differential rank three on a dense open. Remove the image of the rank-drop locus and the singular locus of the dual hypersurface, each of dimension at most two. If a remaining hyperplane $L$ is tangent at $p$, differentiating $L(p)=0$ gives $\dot L(p)=0$. The tangent space at $L$ to the dual hypersurface therefore determines $p$, so only one point of contact occurs. In local graph coordinates the differential of the polar map has the rank of the Hessian of the graph. The contact is an ordinary quadratic singularity. A general pencil meets the dual transversely in this open and has smooth plane cubic base $B$. For the first assertion the pencils meeting a discarded surface or tangent to the smooth dual form subsets of dimension at most five in the six-dimensional space of pencils. For the second, two successive general sections are smooth by the tangent-space dimension count. The base is connected since any two positive-degree components of a plane curve meet.

**Integral kernel.** Write $Y$ for the blowup along $B$, $E$ for the exceptional divisor and $S$ for a smooth fibre. Near the exceptional divisor the ratio of the two pencil coordinates is a submersion after blowing up along their common smooth zero locus. The transform of $S$ is unchanged since $B\subset S$ is Cartier, and $E|_S=B$ has hyperplane class $H$. Integral weak Lefschetz, applied to the cubic as a hyperplane in the Veronese embedding, identifies $H_2(Z,\mathbf Z)$ with $H_2(\mathbf P^4,\mathbf Z)$ by inclusion. The degree here uses the original linear hyperplane in $\mathbf P^4$. One also has $H_1(S,\mathbf Z)=0$.

For an integral verification, $U=Z\setminus B=Y\setminus E$ has $H_2(U)\simeq H_2(Z)$ since the removed centre has real codimension four. In the sequence for $(Y,U)$, the map $H_2(U)\to H_2(Y)$ is injective by composition with pushforward to $Z$. The relative group $H_2(Y,U)\simeq\mathbf Z$ measures intersection with $E$. An exceptional fibre has intersection $-1$. Thus a class vanishes in $H_2(Y)$ exactly when its pushforward and its exceptional intersection vanish. On $S$ both tests measure $H$-degree, giving the integral kernel $H^\perp$.

**Integral generation and reflections.** The thimble argument in [HS-04 and HS-05](../../verification/sources/sections.md) supplies generation over $\mathbf Z$. In particular the local model $z_1^2+z_2^2+z_3^2=\rho$ has a vanishing sphere of multiplicity one. For real $\rho>0$, real and imaginary parts give a disk bundle on that sphere after cutting by a small ball. The total space over a small critical disk inside the ball is contractible. The boundary of its real thimble therefore supplies the integral generator. The exterior and a boundary collar are trivial fibrations over the critical disk. Cutting the large disk into a central disk, strips and critical disks gives the relative generators by excision. The remaining regular disk adds no degree-two relation, since
$$
     H_3(S\times D^2,S\times S^1;\mathbf Z)=H_1(S,\mathbf Z)=0 .
$$
Thus the signed vanishing cycles generate $H^\perp$ without an index ambiguity. Each sphere has square $-2$, with the negative sign coming from the normal orientation in the complex surface. Local monodromy negates its class and is the identity modulo the span of that class, so preservation of intersection gives its reflection.

One can bypass classification of root subsystems. Negate the form on $H^\perp$. Express any norm-two vector $r$ as a shortest sum of signed vanishing cycles. Unless the length is one, some summand $v$ has positive inner product with $r$, and it must be one by integrality and Cauchy–Schwarz. Reflection sends $r$ to $r-v$, a shorter sum of norm two. Induction and conjugation give the reflection in $r$. In particular the six simple reflections of $E_6$ belong to geometric monodromy.

**Arithmetic upper bound.** Use the integral blowup basis $h,e_1,\ldots,e_6$ with squares $1,-1,\ldots,-1$ and $H=3h-\sum e_i$. As detailed in [HS-03](../../verification/sources/sections.md), the 27 line classes span the lattice. The line classes are distinct because two distinct curves intersect nonnegatively. The incidence matrix including diagonal $-1$ records all intersections. A permutation preserving it preserves integral relations, since its images span and the lattice is nonsingular. It also fixes $H$, which pairs to one with each line.

For a check on possible extra isometries, write the image of $h$ as $a h-\sum b_i e_i$. The two equations $\sum b_i=3a-3$ and $\sum b_i^2=a^2-1$ imply $1\le a\le5$. For $a=1,2,3$ the unordered entries are respectively all zero, three ones and three zeros, or $2,1,1,1,1,0$. This follows by summing $b_i(b_i-1)$ and using the prescribed sum. Replacing $b_i$ by $2-b_i$ sends $a$ to $6-a$ and gives the other two cases. When $a>1$ the sum of the three largest entries exceeds $a$. Permute them first and reflect in $h-e_1-e_2-e_3$ to decrease $a$. Once $h$ is fixed the remaining isometry permutes the $e_i$, since fixing $H$ rules out sign changes. This proves the upper bound $W(E_6)$, excluding a larger diagram symmetry. Both arithmetic and geometric monodromy are therefore the full group.

## 3. Obtaining one surface over the original field

Use the finite étale torsor of incidence-preserving markings over the smooth hyperplane locus. Arbitrary orderings would give multiple components. A line on a smooth cubic surface has normal bundle $\mathcal O(-1)$ by the normal sequence. This gives an invertible Jacobian in the four line equations on a Grassmannian chart. Projectivity and finiteness of the fibres give the finite étale line family. Intersection is constant under local transport. On markings, full geometric monodromy acts transitively, so the marking torsor is geometrically connected and, by smoothness, geometrically integral.

Apply specialization with the finitely many local open conditions of §1. For an explicit alternative to Hilbert irreducibility with approximation, [HS-06](../../verification/sources/sections.md) uses a different good prime for each conjugacy class $g$ of the finite marking group. At a sufficiently large residue field, a point of the Frobenius twist of the marking torsor prescribes $\operatorname{Frob}(m)=mg$ on a marking $m$. The checks needed here are as follows.

* One first fixes the threefold and shrinks to a nonempty affine parameter open. The marking equations, multiplication and action extend outside finitely many primes. A separating element on the generic fibre gives an absolutely irreducible hypersurface after further shrinking. Absolute irreducibility persists outside a finite set, by clearing a certificate that no factorization of the homogenization of any given degree exists.
* Twisting preserves geometric integrality. Use coordinates closed under the finite group, and split each permutation cycle by a finite-field basis. The change over the algebraic closure is linear and invertible. The complexity of equations is bounded independently of the prime. The affine estimate in HS-02 therefore gives a rational point on these four-dimensional twists for all sufficiently large residue fields. The good-prime exclusions here depend only on the fixed marking cover. This use of a point estimate is separate from the elementary local argument in §1.
* Finite étaleness gives the same Frobenius class for any sufficiently close lift of the parameter, by unique lifting over unramified extensions. Approximation in the dual affine chart now imposes these congruences together with the earlier conditions. A subgroup meeting every conjugacy class is the full group. Otherwise in its transitive action on cosets the average number of fixed cosets is one, the identity fixes more than one, and some element has no fixed coset. Such an element meets no conjugate of the subgroup.

This gives one locally soluble smooth surface over $K$, cut out by $K$-linear equations and with full line group. No arithmetic property of the particular complex pencil is needed after its role in proving monodromy.


## 4. Integral cohomology for the two line groups

Let $X/K$ be a smooth cubic surface with line field $L$, Picard lattice $\Lambda=\operatorname{Pic}(\bar X)$ and line group $G=\operatorname{Gal}(L/K)$ equal to $W=W(E_6)$ or $W^+$. Here $W^+$ means the determinant-one subgroup on the lattice. Parity in the permutation representation on the lines would be a different test. In fact a transposition of two exceptional indices exchanges six pairs of lines and the simple reflections are conjugate, so every element acts by an even permutation.

Let $\alpha_i$ be the five adjacent differences $e_i-e_{i+1}$ and the sixth root $h-e_1-e_2-e_3$. They form a basis of the primitive summand $H^\perp$. Indeed subtracting a multiple of the sixth root kills the $h$ coordinate and leaves coefficients summing to zero. The degree map is onto by any $e_i$. Since the lattice is unimodular, the six pairings with the roots can be prescribed arbitrarily over $\mathbf Z$, and also over $\mathbf Q/\mathbf Z$. Although $H^\perp$ is a direct summand as an abelian group, replacing the complementary vector by $H$ would give index three. This replacement would endanger the calculation at three.

Put $s_i z=z+(z,\alpha_i)\alpha_i$, $g_i=s_1s_i$ for $2\le i\le6$. The $g_i$ generate $W^+$ by pairing consecutive letters in any even word. The formula
$$
   (g_i-1)v=(v,\alpha_1)\alpha_1+(v,\alpha_i)s_1\alpha_i
$$
uses a primitive pair since $s_1\alpha_i-\alpha_i$ is an integral multiple of $\alpha_1$. Every integral cocycle becomes a coboundary with $v\in\Lambda\otimes\mathbf Q$ by averaging. Its values at the $g_i$ force all six pairings integral. Match them by an integral vector. The difference is fixed by the reflections, proving $H^1(G,\Lambda)=0$ for both groups.

Put $A=\Lambda\otimes\mathbf Q/\mathbf Z$. The connecting isomorphism $H^1(G,A)\simeq H^2(G,\Lambda)$ commutes with restrictions. For a cocycle $b$ with values in $A$ and trivial class on every cyclic subgroup, the full-group case follows by matching all six multipliers of $b(s_i)$ on $\alpha_i$. In the even case write
$$
 b(g_i)=c_i\alpha_1+d_i s_1\alpha_i .
$$
Existence follows from cyclic triviality and uniqueness from the primitive pair. For distinct $i,j>1$,
$$
 b(s_js_i)=g_j^{-1}(b(g_i)-b(g_j))
          =s_j\big(-(c_i-c_j)\alpha_1+d_i\alpha_i-d_j\alpha_j\big).
$$
The left side belongs to the span of $\alpha_i,\alpha_j$ by cyclic triviality. The coefficient of $\alpha_1$ on the right is $-(c_i-c_j)$, so all $c_i$ agree. Prescribe that common value and the five $d_i$ as pairings to give one coboundary on the generators. Consequently the kernel of restriction to cyclic subgroups in $H^2(G,\Lambda)$ vanishes. This proves the exact kernel assertion needed in [HS-07](../../verification/sources/sections.md). It gives no analogous claim for arbitrary smaller groups.

## 5. Local triviality and simultaneous twisting

Denote the kernel of localization at all places by $\mathrm{Sha}^i$. We have $H^1(K,\Lambda)=0$, since a cocycle restricts over $L$ to a continuous homomorphism into a discrete free lattice and this is zero. We also have $\mathrm{Sha}^2(K,\Lambda)=0$. Represent a locally trivial class by a cocycle in $A$ using the same connecting isomorphism, now for the absolute group. Rational acyclicity still follows by averaging on finite quotients. Over $L$ the cocycle is a locally trivial homomorphism with finite image, hence zero by Chebotarev over $L$. It thus descends to $G$. Each cyclic subgroup of $G$ occurs up to conjugacy as an unramified decomposition group, by Chebotarev over $K$. A coboundary on the absolute local group remains a coboundary on its image because the action factors through that image. Apply §4.

Let $T$ be the torus with character lattice $\Lambda$. Two different duality steps are needed. The exact statements used and source conventions are given in [HS-08](../../verification/sources/sections.md).

1. The torus sequence has successive terms
   $$
    H^1(K,T)\longrightarrow\bigoplus_v H^1(K_v,T)
     \longrightarrow H^1(K,\Lambda)^\vee
     \longrightarrow H^2(K,T)\longrightarrow\bigoplus_v H^2(K_v,T).
   $$
   The distinguished subgroups in the restricted product in degree one are zero at good places. An integral torus torsor there has a point on the special fibre, since Frobenius minus identity is surjective on the geometric torus, and lifts by smoothness. In split coordinates the matrix of that endomorphism has eigenvalues $q\zeta-1$ for roots of unity $\zeta$, hence nonzero determinant. Thus the displayed direct sum is appropriate. The middle term vanishes, giving surjectivity on the left and $\mathrm{Sha}^2(K,T)=0$.
2. For $m=[L:K]$, the map $H^1(K,\Lambda/m\Lambda)\to H^2(K,\Lambda)$ is injective and compatible with localization, so $\mathrm{Sha}^1(K,\Lambda/m\Lambda)=0$. Finite-module duality gives $\mathrm{Sha}^2(K,T[m])=0$. Restriction to $L$ kills $H^1(K,T)$ because $T$ splits there. Corestriction then shows that $m$ annihilates this group. Therefore the connecting map $H^1(K,T)\to H^2(K,T[m])$ is injective and $\mathrm{Sha}^1(K,T)=0$.

Suppose $X(K_v)\ne\varnothing$ for all $v$. The obstruction to a torsor of identity type lies in $H^2(K,T)$. In the description by descent of dual frames the automorphisms over $\bar X$ are constant translations, since geometric global units are constants. Over each completion choose a geometric point in the fibre over a local point. Normalize the descent isomorphisms to transport it. Their composition defects then vanish. Hence the obstruction belongs to $\mathrm{Sha}^2(K,T)$ and is zero.

For such a torsor, arbitrary local choices of surface points have evaluations of finite support. Outside a finite set the torus and torsor extend to integral models and the points extend by properness. The same integral argument as above gives zero evaluation. Surjectivity in step 1 gives a single global constant twist cancelling these local evaluations. This is the simultaneous choice required in [HS-09](../../verification/sources/sections.md). There is still a separate line trace to normalize.


## 6. The final line trace, including tangent lines

Write $e$ for the evaluations of the torsor just chosen. Over any infinite characteristic-zero field of definition the value on a line section is independent of the line, provided the line is not contained in $X$. The evaluation counts local intersection lengths. For clarity, [HS-10](../../verification/sources/sections.md) establishes this by joining two lines by pencils with centres off $X$, using the line joining the two chosen centres as an intermediate step. Every member has finite intersection, given locally by a monic cubic with the centre at infinity. The norm of the pulled-back torsor to the parameter line commutes with base change. In split coordinates this is the determinant norm on invertible modules, with the determinant of the trivial module cancelled. The filtration by powers of the maximal ideals on an Artin fibre counts each residue-field norm with its length. A torus torsor on the parameter line is a twist of a cocharacter applied to the dual frames of $\mathcal O(1)$, by its geometric type and constant geometric units. It therefore has constant evaluation. This also proves compatibility with field extension. Put $d=e(H^2)\in H^1(K,T)$ using a line defined over $K$.

Here is a direct way to avoid any hypothesis on the rationality or distinctness of branches of a tangent section. At a place $v$, write $F=K_v$. There is a nonempty analytic open of liftable points by smoothness at a lift. Choose $P$ in it off the 27 geometric lines. In the tangent plane at $P=[0:0:1]$ the equation is
$$
                z Q_2(x,y)+Q_3(x,y)=0 .
$$
The quadratic is nonzero since otherwise the plane section would consist of geometric lines through $P$. Its projective roots cannot be roots of $Q_3$, since a common root gives a contained line through $P$.

* Take a root of $Q_2$ over an extension $F'/F$ of degree one or two. The corresponding line cuts out $3P$ over $F'$. Thus $\operatorname{res}_{F'/F}d_v=3\operatorname{res}_{F'/F}e(P)=0$. Corestriction gives $2d_v=0$ in either case.
* Take an $F$-direction where $Q_2\ne0$. Its line cuts out $2P+Q$ with $Q\in X(F)$. Hence $e(Q)=d_v$.

Step 2 of §5 now gives $2d=0$ globally. Adding the constant twist $-d$ leaves the type unchanged, gives local lifts at the new points $Q$, and changes line evaluation by $-3d$ to $-2d=0$. The local points for this last twist may differ from the first ones. The degree-two extensions used in the calculation involve only restriction and corestriction of a known evaluation.

## 7. Scope of the application

The linear inclusion sends every $K$-point of the resulting surface to a $K$-point of the original hypersurface. Sections 4–6 verify exactly the torsor hypothesis in the opening implication. Thus over $\mathbf Q$ the needed surface statement is only sufficiency of condition (1) of the surface proof for the full line group. The same calculations for $W^+$ check the second group in hypothesis (W) of the separate affine reduction if sufficiency is available there also. No use is made of a surface implication over the line field, any completion or any field of a tangent direction.

An effective bound for specialization is unnecessary in the smooth projective application over $\mathbf Q$. Given the implication, search concurrently for a rational point and for a prime power $p^r$ for which there is no solution modulo $p^r$ with a unit coordinate, after clearing denominators. Existence of such solutions for all $r$ at a fixed $p$ gives a primitive $p$-adic point by compactness, whether or not particular witnesses were compatible. A real projective point follows from odd degree by a path on the unit sphere between opposite vectors. The two searches therefore suffice for this application.

The mathematical boundary is the surface implication itself. In particular this audit provides no proof of its arithmetic or geometric inputs and no verification of the separate singular or affine reductions. The section lemma alone promises a projective point. The next check explains why a single omitted hyperplane creates no further surface premise. All conclusions here concern the texts identified in HS-01 and the type and trace conventions in HS-09–11.


## 8. Avoiding one hyperplane in the smooth case

One might ask whether passing back to an affine cubic inadvertently requires the surface implication to produce a point off a prescribed hyperplane. The answer is negative. Here is a direct check for smooth hypersurfaces. It even covers an initial rational point with a triple tangent-plane section.

Let $Z\subset\mathbf P^{n+1}$ be smooth cubic, $n\ge2$, over the infinite characteristic-zero field $K$. Suppose $P\in Z(K)$ and fix a $K$-hyperplane $D$. Choose a general $K$-line through $P$. Its residual pair $R,R'$ is defined over a quadratic étale algebra. Indeed in coordinates at $P=[1:0:\cdots:0]$ the cubic is $x_0^2 L+x_0Q+C$, with $L\ne0$ by smoothness. After extending constants to $\bar K$, this quadratic is separable over the function field of directions by irreducibility of the cubic and characteristic zero. The projection to directions is finite of degree two over an open. Thus both residual points can be required to belong to any specified dense open of $Z$, by excluding the images of the bad set on this finite cover.

Over the algebraic closure put $U=T_R Z,\ V=T_{R'}Z$ and write $A=Z\cap U,\ B=Z\cap V$. We can assume that $U,V,D$ are distinct and that $A,B$ have ordinary double points at their centres, by the polar-map argument in §2 in dimension $n$. Each section is integral. In dimension at least three this follows from the isolated singularities, since factors would meet in positive dimension. In dimension two choose the centres off the 27 lines. A singular point of a reducible plane cubic lies on a line component, since a conic singular at that point itself splits over the algebraic closure. Each section is rational over the field of its centre, by residual intersection with lines through the double point as in §1. On directions where the quadratic term is nonzero this construction is inverse to projection.

For general $a\in A,\ b\in B$, the point $\overline{ab}\cap D$ varies densely in $D$. To see this, take $a,b$ smooth, outside $D$ and outside $J=U\cap V$. Their projective tangent spaces to $A,B$ span the ambient projective space for a general pair. Indeed each cuts a hyperplane on $J$, and these two hyperplanes are generically distinct. Otherwise independence of $a,b$ forces a fixed $\mathbf P^{n-2}\subset J$ in all tangents to $A$. The directional derivatives of its defining cubic along that vector subspace vanish on $A$, hence vanish identically by degree and integrality. In characteristic zero the cubic is independent of those coordinates. For $n\ge3$ this gives a positive-dimensional singular locus. For $n=2$ the cubic would be binary and split. Both are impossible.

Now represent the intersection with $D$ by $\lambda a+\mu b$ in vector coordinates, where both coefficients are nonzero. Modulo $\langle a,b\rangle$ its derivative has image given by $\lambda\,da+\mu\,db$, which fills the quotient by the spanning assertion. This quotient identifies with the target tangent space after choosing the displayed representative, since $D$ cuts the joining line in one point. Thus the map has full rank and is dominant. In particular there is a nonempty open of pairs with $\overline{ab}\cap D\notin Z$.

Use the rational parametrizations of $A,B$ with conjugate choices over the quadratic algebra. In the split case take independent parameters over $K$. In the field case write each affine parameter as $s+\theta t$ in a $K$-basis $1,\theta$, using $s+\theta' t$ on the other side. Over the algebraic closure this is an invertible change to independent parameters. Since $K$ is infinite the nonempty open above is attained by some $K$-values of all the coordinates $s,t$. The line joining the pair is defined over $K$, meets $D$ outside $Z$ and hence is not contained in $Z$. Its degree-two divisor $a+b$ is rational over $K$, so the residual intersection is a $K$-point of $Z$ outside $D$. This uses no rational-point theorem over the quadratic algebra.

This argument applies after any smooth projective conclusion in the required dimension. It makes no assertion for singular hypersurfaces.

