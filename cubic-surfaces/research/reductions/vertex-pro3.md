> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# The geometric pro-three group of the ordered vertex surface

Proposed continuation of §7 of [the vertex-slice note](vertex-slice.md). All fundamental groups below are geometric. Work over the complex numbers, use topological cohomology with $\mathbf F_3$ coefficients, and pass to finite covers by comparison. This argument takes the mod-three calculation and local geometry in §7 as hypotheses. In particular it has the same restrictions on the cubic surface. It gives no arithmetic descent by itself.

**Proposition.** With $B,B',S_c,S_g$ as in that note and $A$ any of their smooth projective blowups, the maximal pro-three quotient of $\pi_1(A)$ is elementary abelian of rank five. The connected elementary abelian cover of degree $3^5$ has vanishing first cohomology with $\mathbf F_3$ coefficients.

## Input from the ordered surface

Write $V=H^1(B,\mathbf F_3)$ and $\rho=(123)$ for the cyclic permutation of the vertices. Each transposition acts by $-1$ on $V$. There are $54$ isolated fixed points of $\rho$, in pairs indexed by the lines $L$ of $X$, with tangent representation $(\zeta_3,\zeta_3^2)$.

Choose a fixed point $p$ on the line $e_6$ in a geometric blowup marking $h,e_1,\dots,e_6$. For $a\in V$ lift $\rho$ to the cyclic torsor of $a$ by fixing the fibre over $p$ pointwise. The resulting shift $a(q)$ on a fibre over another fixed point is constant on each pair. The map to the shifts is injective. The code in §7 says that its image consists precisely of
\[
 a(q)=D\cdot L_q-D\cdot e_6,\qquad
 D\in H_X^\perp\otimes\mathbf F_3 ,
\]
where $H_X=-K_X$ and $L_q$ is the line indexing $q$. Indeed the code calculation gives containment, both dimensions are five, and the radical contributes only constants.

The geometric monodromy with a fixed choice of $p$ maps to a subgroup of index at most two in the stabilizer $W(D_5)$ of $e_6$. This follows from full monodromy on lines and the two choices of tacnode on one line. The action on $V$ is the standard signed five-dimensional representation restricted to that subgroup. The $D_5$ root sublattice perpendicular to $e_6$ has determinant four and so maps isomorphically to the five-dimensional quotient modulo three. Its simple roots can be taken to be the successive differences of $e_1,\ldots,e_5$ and $h-e_1-e_2-e_3$.

In particular $\bigwedge^2 V$ is irreducible for this monodromy and has no nonzero equivariant homomorphism to $V$. To see this, the subgroup contains all even sign changes and $A_5$. Indeed all index-two subgroups contain the commutator subgroup, and commutators of two-coordinate sign changes with permutations generate all even sign changes. The five coordinate characters and ten pair characters are distinct, also across the two lists, since two subsets giving the same character must be equal or complementary in the five labels. The sign-change group has order prime to three and $A_5$ is transitive on each list. This proves the assertions, including irreducibility of $V$.

## No lift to a cyclic group of order nine

Suppose a nonzero $a\in V$ lifts to $u:\pi_1(B,p)\to\mathbf Z/9$. Then $\rho^*u-u=3b$ for $b\in V$, independent of the lift. A transposition $s$ fixes $p$ and satisfies $s\rho s=\rho^{-1}$. Since $s^*u=-u+3c$ for some $c\in V$ and $\rho^*$ is the identity on $V$, evaluating the difference under $s\rho s$ gives $3b$ again. Under $\rho^{-1}$ the difference is $-3b$. Hence $b=0$.

The pointed lift of $\rho$ to the cyclic nine-cover then commutes with the deck group and has order three. Its shift at any fixed point belongs to the order-three subgroup of $\mathbf Z/9$, reducing to zero in $\mathbf F_3$. This contradicts the injective offset map. Equivalently the mod-three Bockstein on $V$ is injective.

## No Heisenberg lift

We show that
\[
 \bigwedge\nolimits^2 V\longrightarrow H^2(B,\mathbf F_3)
\]
is injective. Its kernel is monodromy-stable, so if it is nonzero it is the entire exterior square. Assume this for a contradiction.

For any $a,b\in V$ there is then a homomorphism from $\pi_1(B,p)$ to the order-27 Heisenberg group
\[
 {\cal H}=\{(x,y,z)\},\qquad
 (x,y,z)(x',y',z')=(x+x',y+y',z+z'+xy')
\]
whose first two coordinates are $(a,b)$. Indeed the obstruction to the lift is $a\cup b$. One may use group cohomology here since $H^2(\pi_1(B),\mathbf F_3)\to H^2(B,\mathbf F_3)$ is injective by the low-degree sequence of the universal cover. Write $u$ for its third coordinate, so $u(gg')=u(g)+u(g')+a(g)b(g')$.

The function $u\circ\rho_*-u$ belongs to $V$ and is independent of the lift since $\rho^*$ fixes $V$. It depends bilinearly on $a,b$ by adding solutions of the displayed cocycle equation in either variable. For $a=b$ the choice $u(g)=a(g)^2/2$ gives zero difference. Thus the construction is an alternating map $\bigwedge^2 V\to V$, equivariant for the pointed family by functoriality. The signed permutation argument gives zero. Therefore the pointed lift of $\rho$ to any such Heisenberg cover commutes with the deck group and has order three.

Take
\[
 a\leftrightarrow e_1-e_2,\qquad b\leftrightarrow e_3-e_4.
\]
These independent characters give a connected Heisenberg cover because their image maps onto the abelianization and their commutator generates the centre. Use its intermediate cyclic cover $B_a\to B$ defined by the first coordinate. The lifted $\rho$ on $B_a$ fixes exactly the three points over each $q$ with $a(q)=0$. The tangent action is unchanged by étaleness.

The subgroup $\{(0,y,z)\}$ is abelian, so its last coordinate gives a cyclic torsor over $B_a$, with an equivariant lift of $\rho$. Its shifts at the three fixed points over $q$ are
\[
 z_q+j b(q),\qquad j=0,1,2
\]
in some order. Indeed the action on the Heisenberg fibre is left multiplication by $(0,b(q),z_q)$ in a right torsor trivialization. Changing the point in the intermediate fibre conjugates this element by a lift of $j$ in the first coordinate, giving the indicated three values with a possible simultaneous sign change of $j$.

Apply the same self-orthogonality calculation as in §7 to the action on $B_a$. Explicitly, remove invariant open balls at its isolated fixed points and quotient by $\rho$. The boundary is a disjoint union of identically oriented lens spaces for the same tangent representation. The cyclic torsor descends on that quotient. Evaluating its character cupped with its mod-three Bockstein on the oriented boundary gives zero, since it extends over the compact four-manifold. On each boundary component the Bockstein is an isomorphism $H^1\to H^2$ by the order-three fundamental group, and duality identifies the local contribution with a fixed nonzero scalar times the squared shift.

Thus, in $\mathbf F_3$,
\[
 0=\sum_{a(q)=0}\sum_{j=0}^2 (z_q+j b(q))^2
   =-\sum_{a(q)=0}b(q)^2.
\]
Yet $\sum_q b(q)^2=0$ by the original code and $\sum_q a(q)^2b(q)^2=8\ne0$ in $\mathbf F_3$. For the latter calculation the only contributing lines are $h-e_i-e_j$ with $i\in\{1,2\}$, $j\in\{3,4\}$, with two points per line. The lines $e_i$ and $2h-\sum_{j\ne i}e_j$ do not contribute. Since $a(q)^2$ is the indicator of a nonzero value, this contradicts the displayed equality.

## From the cohomology calculation to the group

The two injective images of $V$ and $\bigwedge^2 V$ in $H^2(B)$ are disjoint by their distinct irreducible monodromy types. These two summands constitute $H^2(V^*,\mathbf F_3)$ for the elementary abelian group $V^*$, by the usual cyclic group cohomology computation and Künneth, using Bocksteins and exterior products. Thus inflation from this elementary abelian quotient is injective.

For clarity, if there were a larger finite three-group quotient, take a common quotient with the map to $V^*$ by using the image in their product. Its kernel over $V^*$ is a nontrivial finite three-group. It has a nonzero invariant homomorphism to $\mathbf F_3$ since a three-group acting on a nonzero vector space over $\mathbf F_3$ has a fixed vector. Dividing by the kernel of that character yields a central extension of $V^*$ by $\mathbf F_3$. Its class inflates to zero, hence the extension splits. This would give an additional independent character of $\pi_1(B)$, impossible. Blowups at smooth points preserve the fundamental group, so the same proof applies to $B'$.

## Passage to the cyclic surface

Use §7's identification $H^1(S_c)\simeq H^1(B')$ by pullback. The branched cyclic cover $S_c\to B'$ has deck generator $\sigma$. Its two ramification curves are pointwise fixed and are joined by $54$ rational bridges, the inverse images of the exceptional curves over the tacnodes. Each bridge is preserved by $\sigma$ and joins the two fixed curves at its two endpoints.

Loops traversing one bridge, returning along another, and joining endpoints inside the fixed curves detect all of $H^1(S_c)$. Indeed after projection and blowdown the loop consists of two paths between two tacnodes inside the two transposition-fixed curves. The torsor of any class on $B$ admits the $S_3$ action with sign on the deck translations by lifting at the common fixed point $p$. Along each transposition-fixed curve the unique point in each torsor fibre fixed by that transposition gives a section, since the involution acts by negation followed by a translation. At a tacnode the two sections differ by the offset of the product of the transpositions, up to a fixed nonzero scalar. Parallel transport around a loop therefore gives a fixed nonzero scalar times the difference of the two tacnode offsets. The offset description proves detection.

The loops can be based at one fixed point on the first curve and are fixed in $\pi_1$ by $\sigma$, since each bridge is simply connected and its endpoints are fixed. Consider any central extension of the elementary abelian quotient by $\mathbf F_3$ admitting a lift of $\pi_1(S_c)$. The difference of the lifted map under $\sigma$ is a character, since the quotient map is unchanged. It vanishes on these loops and hence vanishes identically.

Consequently the action of $\sigma$ lifts to the pointed torsor commuting with the deck group. It fixes pointwise the fibres along the whole first ramification curve by connectedness. Transport across any bridge gives the same on the second fixed curve. The lifted torsor descends to an étale torsor on $B'$ since the inertia on every fibre is trivial, as can also be checked on small analytic balls. Its elementary abelian quotient is the given one on $B'$ since the pointed lift on a pullback is unique. Thus the extension already splits by the result for $B'$. The finite-group argument proves the claim for $S_c$, hence also for its geometric twist $S_g$.

Finally, if the connected elementary abelian cover admitted a nontrivial connected étale triple torsor, intersect the corresponding index-three subgroup with all its conjugates under the finite elementary abelian deck group. The resulting normal subgroup gives a strictly larger finite three-group quotient, a contradiction. This proves vanishing on that cover.

## Divisor relations after lifting the branch locus

A further consequence is an exact count of the branch relations on this cover. Use $A=S_c$ over the algebraic closure, absorbing a cube root of $c$ in the binary coordinates, and the simultaneous elementary abelian covers $\widetilde A,\widetilde B'$ compatible with $A\to B'$. Denote their common deck group by $M=V^*$. These covers are compatible by the pullback isomorphism on first cohomology. The branched triple cover $\widetilde A\to\widetilde B'$ is obtained by base change and still has deck generator $\sigma$.

The curves $R_i$ over $\Gamma'_1$ split fully on $\widetilde A$. Index the lifts by $R_{i,v}$, with $i\in\mathbf F_3$ the sheet and $v\in M$ the chosen lift of $\Gamma_1$ on the elementary abelian cover. Orient $i$ so that $\sigma$ acts by a unit translation. The following is a geometric statement.
\[
 \boxed{\quad \sum_{i,v} a_{i,v}[R_{i,v}]=0\text{ in }\operatorname{Pic}(\widetilde A)/3
 \quad\Longleftrightarrow\quad
 a_{i,v}=p(v)+ic,\quad p\text{ affine linear},\ c\in\mathbf F_3 .\quad}
\]
In particular the relation space has dimension seven. Blowups off the branch curves do not affect this calculation.

### Upper bound using intersections

Each exceptional bridge on $\widetilde A$ lies over a lifted exceptional curve on $\widetilde B'$ and meets the three $R_{i,v}$ for a common $v$, each once. Hence $\sum_i a_{i,v}=0$, or equivalently $a_{i,v}=p(v)+iq(v)$ for functions $p,q$ on $M$.

First suppose $q=0$. The relation divisor pulls back from $\sum_v p(v)\Gamma'_{1,v}$ on $\widetilde B'$. Its cube root as a line bundle on $\widetilde A$ is unique, since $H^1(\widetilde A,\mathbf F_3)=0$. Thus it is invariant under $\sigma$ and can be linearized by rescaling a lift so its cube is the identity. Twist by integral combinations of the ramification components to make its stabilizer weights trivial. Such adjustments are possible independently, since the fixed curves are disjoint, and the normal weight is nonzero modulo three. The adjusted line bundle descends to the quotient by the usual local cyclic-cover calculation. Cubing the identity so obtained, and using injectivity of pullback of line bundles here by the norm and $\operatorname{Pic}(\widetilde B')[3]=0$, proves that there exist functions $b,c_0$ on $M$ such that
\[
 \sum_v\big(p(v)\Gamma'_{1,v}+b(v)\Gamma'_{2,v}+c_0(v)\Gamma'_{3,v}\big)
 =0 \quad\text{in }\operatorname{Pic}(\widetilde B')/3.
\]

Choose zero labels on the three preimages of $\Gamma_i$ through the same lift of $p$ on $\widetilde B$. At an intersection labelled by a line $L$, the three labels are $v,v+d_L,v-d_L$, up to interchanging the last two globally. Indeed the transpositions lift at $p$, act by inversion on $M$ and have unique fixed sections above their fixed curves. The difference of two fixed sections at a tacnode is the offset of their product divided by two. This factor is just a sign modulo three. Here $d_L$ is the functional $D\mapsto D\cdot L-D\cdot e_6$. Intersection with each lifted exceptional curve now gives
\[
 p(v)+b(v+d_L)+c_0(v-d_L)=0 .
\]

The directions $d_L$ are explicit. For $D=a h-\sum_{i=1}^5 b_i e_i$ with $\sum b_i=3a$, let $z_i=a-b_i$. Then $2a=\sum z_i$ and $D^2=-\sum z_i^2$. The ten lines meeting $e_6$ give the ten functionals $\pm z_i$. The sixteen skew lines give all half-sign vectors with an odd number of negative signs, and $e_6$ gives zero. This also verifies the signed-coordinate description directly.

Comparing the equations for opposite coordinate vectors makes $b-c_0$ constant. Comparison with $d_L=0$ then gives $\sum_{r\in\mathbf F_3}c_0(v+r d_L)=0$ in every listed direction. The coordinate directions imply that the unique reduced polynomial representing $c_0$ has degree at most one in each variable. For a half-sign direction the sum picks out terms with two or four direction factors. On the set of sign vectors of prescribed parity the characters indexed by two- and four-element subsets are all distinct, since the complements have odd size. Their independence forces each second mixed derivative to vanish identically, so $c_0$ is affine linear. The same holds for $b$ and $p$.

For general $p+iq$, applying $\sigma-1$ shows $q$ is affine linear. The sheet vector $i$ is already a relation by the ratios of linear factors in §7. A deck difference by $y\in M$ has the form $\Delta_y p+i\Delta_y q$. Subtracting the constant multiple of the sheet vector shows $\Delta_y p$ is affine linear, for all $y$. Thus $p$ has degree at most two, as also follows by ordinary finite differences in each variable on the reduced polynomial. Its quadratic part is uniquely determined by the linear part of $q$ because the sheet-constant case is affine. The resulting equivariant linear map from a submodule of $V$ to $\operatorname{Sym}^2 V$ vanishes by the signed-coordinate argument. The latter space has only trivial or pair characters and $V$ has single characters. To apply this argument one may keep the tacnode above $e_6$ and the three sheet labels fixed in the geometric family. Passing to their stabilizer removes only solvable quotients of the line stabilizer, and the group of even sign changes extended by $A_5$ is perfect. Changing zero labels only adds translations on $M$, which do not affect either leading part. We have proved that $p,q$ are affine linear.

### Kummer classes and the linear part of the sheet-constant relations

Put $U=A\setminus\bigcup R_i$ and $\widetilde U$ its inverse image. A mod-three relation on the lifted curves is equivalent to a residue vector in $H^1(\widetilde U,\mathbf F_3)$. Indeed the localization sequence gives exactly the kernel of the cycle class map, and the Kummer sequence injects $\operatorname{Pic}(\widetilde A)/3$ into $H^2(\widetilde A,\mu_3)$. Identify $\mu_3$ with $\mathbf F_3$ throughout. Residue vectors determine the class uniquely because $H^1(\widetilde A,\mathbf F_3)=0$.

The generic curve over $A$ has equation $\alpha x^3+y^3+z^3=0$ with a chosen flex origin. Its twist character $a$ given by $\alpha$ belongs to $H^1(U)$ and has equal nonzero residues along the three $R_i$. In fact the order is $-2$ where the two binary vertices coalesce, orders at the other two boundary curves get multiplied by three, and the orders at the exceptional curves are zero modulo three. Write $\lambda=1-\zeta_3$ in the CM ring of the generic elliptic curve. The $\lambda$-Kummer classes of line differences in §7 span $V$. For each such class $h$, one has
\[
 a\cup h=0\qquad\text{in }H^2(U,\mathbf F_3).
\]
To check this, the extension $0\to E[\lambda]\to E[\lambda^2]\to E[\lambda]\to0$ is an extension of constant order-three modules whose class is a nonzero multiple of $a$. Indeed the twist multiplies the first coordinate by a cube root of unity, acting by a primitive CM unit on the elliptic curve, and $E[3]$ is free of rank one over $\mathbf Z[\zeta_3]/(3)$ over the algebraic closure. Each $h$ lifts via the $\lambda^2$-Kummer class of the same point. This argument holds on $U$: at each divisorial valuation there the diagonal model has good reduction after rescaling the first coordinate by a cube factor in $\alpha$. The division covers are unramified by properness and étaleness of the isogeny at that valuation, and purity extends the finite covers over the smooth open. The connecting homomorphism gives the displayed vanishing.

As in the Heisenberg calculation, take a lift of $(h,a)$ on $\pi_1(U)$. On the normal subgroup $N=\pi_1(\widetilde U)$ the third coordinate is a character, and conjugation by a deck element $y$ changes it by $h(y)a|_N$ up to the fixed choice of sign. Therefore its residue vector is $p(v)+iq_0$ with $p$ having linear part a nonzero fixed scalar times $h$ and $q_0$ constant. Subtracting the known sheet and constant relations proves that every affine $p$ is a relation.

### Excluding the mixed linear terms

For each geometric line $L$, let $\psi_L\in H^1(U)$ be the Kummer character of $g_1/g_2$ from §7. Its three residues are $i$ after labelling the sheets. The classes
\[
 \psi_L-\psi_{L'}=h_{L-L'}
\]
are, up to a common choice of the generator of $\mathbf F_3$, exactly the line-difference Kummer classes. Indeed the ratio of the two tangent equations on the elliptic curve has divisor three times the difference of their flexes. That difference generates $E[\lambda]$. The Kummer evaluation formula evaluates this ratio on a degree-zero divisor to give the character paired with this kernel generator. Equivalently, the cyclic cover obtained by taking a cube root of the ratio is the étale isogeny dual to the subgroup generated by the flex difference, up to a constant twist, which cancels on line differences. The dual isogeny is an associate of $\lambda$.

Assume that a nonconstant linear part of $q$ occurs. Subtracting affine $p$ and constant $q$ and applying geometric monodromy gives all residue vectors $i h(v)$ with $h\in V$, by irreducibility. Fix $L$ and write $\psi=\psi_L$. For each $h$ the unique corresponding character $\theta$ on $N$ satisfies
\[
 \theta(gng^{-1})-\theta(n)=h(\bar g)\psi(n),\qquad
 n\in N,\quad \bar g\in M ,
\]
with the sign of $h$ chosen according to the deck convention. Consequently $h\cup\psi$ is inflated from $H^2(M,\mathbf F_3)$. To see this directly choose a section $s:M\to\pi_1(U)$ and extend $\theta$ to a function by $\theta(ns(x))=\theta(n)$. Its coboundary is, up to sign, the cup cocycle and a function of the two images in $M$ alone. That latter function must itself be a cocycle. Applying the classifying map gives the assertion in the cohomology of $U$.

The inflation remains injective in $H^2(U)$. In fact the kernel of $H^2(A)\to H^2(U)$ is spanned by the three classes of $R_i$, all equal modulo three by §7. It has dimension one by intersection with a bridge. This monodromy-invariant line misses the two irreducible inflation summands of dimensions five and ten. Thus the exterior-square component of the unique preimage of $h\cup\psi$ defines a linear map $D:V\to\bigwedge^2 V$.

Geometric monodromy $w$ permutes the line sections, with the ordered ratios and the chosen complex cube root held fixed. We have
\[
 wD(h)-D(wh)=wh\wedge h_{wL-L}.
\]
Here the notation $h_{wL-L}$ uses the identification from the ratio, so its normalization is fixed. The natural contraction
\[
 V^*\otimes\bigwedge^2 V\longrightarrow V,\qquad
 \xi\otimes(u\wedge v)\mapsto \xi(u)v-\xi(v)u
\]
sends the map $u\mapsto u\wedge v$ to $4v$, nonzero in $\mathbf F_3$ for $v\ne0$. Contracting $D$ therefore makes the cocycle $w\mapsto h_{wL-L}$ a coboundary.

This is impossible. By the Kummer calculation in §7 the surjective map $H_X^\perp/3\to V$ has one-dimensional kernel, the radical spanned by $H_X$ modulo three. To verify this description, a stable one-dimensional subspace containing a nonradical vector would contain a nonzero root by subtracting a reflection and would then contain their entire span. A coboundary would give a class $D_0$ perpendicular to $H_X$ modulo three such that $L-D_0$ is fixed modulo $\langle H_X\rangle$. Each root reflection changes that class by a multiple of its root, independent of $H_X$, so $L-D_0$ is perpendicular to all roots modulo three. Thus it is proportional to $H_X$, contradicting $(L-D_0)\cdot H_X=1$ modulo three. The same conclusion uses only the determinant kernel: its perfection forces any discrepancy in the trivial module $\langle H_X\rangle$ to vanish, and products of pairs of simple reflections then force perpendicularity to their roots. This excludes the mixed linear terms and proves the claimed classification.

## Full relative monodromy after lifting

This verifies the geometric marked-translation assertion used in the first hypothesis of prym-243.md. On the elementary cover of $S_c$ or $S_g$ blow up the chosen marked point away from the boundary, writing $E_0$ for its exceptional curve and $A$ for the resulting surface. Use the sufficiently ample system as in vertex-slice §9, pulling the underlying line bundle up but taking the **complete** system upstairs. Subtract $E_0$ once. The projective universal divisor has a section from intersection with $E_0$ on the open of smooth members. On a generic such member $D$ the ramification points $\Omega$ are partitioned into $3^6$ blocks of size $n$ divisible by three. Put $T=H_1(D,\mathbf F_3)$, $L=\mathbf F_3[\Omega]$ and $N$ the seven-dimensional subspace of affine functions on the block labels, constant within each block.

Since $H^1(A,\mathbf F_3)=0$, the argument of vertex-slice §9 gives full symplectic monodromy on $T$. The branch monodromy is independently the direct product $G_b$ of the internal symmetric groups. For completeness, each branch curve is connected and smooth. The incidences of one and of two ordered distinct points on a specified branch curve are projective bundles over irreducible parameter spaces off finitely many excluded points by jet separation. This gives double transitivity on its block. An ordinary tangency in this block only, with a smooth member, gives a transposition supported in that block and acting trivially on $T$. Conjugate to obtain all internal symmetric groups. Together with the linear image this proves the product assertion.

Include the marked section as a relative point. The exact sequence is
\[
 0\to T\to H_1(D,\Omega\cup\{P'\},\mathbf F_3)\to L\to0 ,
\]
where the coefficient at $P'$ is chosen to bring the total degree to zero. Over the kernel of the linear and permutation actions the translation image is **exactly**
\[
                   \operatorname{Hom}(L/N,T).
\]
Here is a short proof. Write $\mathcal M\subset\operatorname{Hom}(L,T)$ for this image and $K$ for its common annihilator in $L$. The group $\mathcal M$ is an additive subspace stable under $\operatorname{Sp}(T)\times G_b$. Since the natural representation is absolutely simple, every submodule of a direct sum of copies of it is a sum of copies, with scalar endomorphism algebra. Thus $\mathcal M=\operatorname{Hom}(L/K,T)$ and $K$ is stable under $G_b$.

For a vector constant on blocks, write its integral lift as coefficients $a_{i,v}$ and put $R=\sum a_{i,v}R_{i,v}$. The third-root torsor on $D$ is that of the restriction of
\[
 \mathcal O_A\big(R-n(\textstyle\sum a_{i,v})E_0\big).
\]
Relative homology gives this root torsor by taking a third of the Abel–Jacobi integral of a chain with the given boundary. If the vector lies in $K$, the monodromy of the torsor factors through $\operatorname{Sp}(T)\times G_b$ with linear action on $T$. Such an affine action has a fixed point because the central element $(-I,1)$ acts by an affine involution with exactly one fixed point, which all other elements must preserve. Thus the root exists on the generic curve. In detail the finite étale root scheme has an invariant point, and the marked section removes the obstruction to representing a Picard point by a line bundle. As in vertex-slice §9 the universal incidence is a projective bundle over $A$, so extension of a divisor closure and removal of vertical components shows that the displayed bundle must be a cube on $A$. Divisorial vertical components are pullbacks because the generic fibre over each divisor of the parameter space is reduced and irreducible. For this last fact the discriminant is irreducible by the conormal incidence, with a general tangent member irreducible and simply nodal away from the exceptional set by the jet separation and Bertini argument in that section. Since $3\mid n$, this is equivalent to divisibility of $R$ by three. Conversely a division on $A$ gives a global root on the moving curves, so the block-constant vectors in $K$ are exactly $N$ by the calculation above.

If a vector of $K$ is nonconstant on any block, subtract a transposition to see that $K$ contains all two-letter differences in that block. As $3\mid n$, their span contains the sum of the entire block. This is not affine on the labels, a contradiction. Consequently $K=N$, proving the translation assertion.

In particular $N$ is contained in the degree-zero subspace $L^0$. Extension of linear maps from $L^0/N$ to $L/N$ gives a freely prescribed additional $T$ direction on a degree-one letter. After quotient by the simultaneous constant this gives the independent marked-origin translation on top of the translations $\operatorname{Hom}(U/F,T)$ in the notation of prym-243. The fixed lifts of the affine relations over the geometric family come from division on $A$. Such division classes are unique since $H^1(A,\mathbf F_3)=0$. The specialization of their restrictions as a linear lift of $F$ is compatible with arithmetic permutation of the labels, using the corresponding line bundles over the algebraic closure. More explicitly, for an integral lift of a coefficient vector, take the unique division of the displayed degree-zero-on-$D$ bundle. Changing that lift by multiples of three changes the division by the corresponding integral divisor bundle. Thus the resulting class in the extension does not depend on integral lifts. The diagonal vector itself has the canonical division from the defining cubic cover and goes to zero upon passing to $W$. Galois equivariance follows from uniqueness of the division classes. This last assertion is about action on geometric classes, not descent of each bundle as a line bundle over the ground field.
