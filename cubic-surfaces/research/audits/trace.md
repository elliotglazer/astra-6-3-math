# The Brauer–Manin condition, the line trace and the three labels

**Independent mathematical audit, 29 December 2026.** The reference texts are *A candidate termination argument for rational points on smooth cubic surfaces*, §§1–2 and the normalization paragraph of §3.5, SHA-256 `5672e13c59fd780bc06238e4318f7569722b5dd6b033812744301e53720dfa54`, and *What the surface criterion says about Brauer–Manin*, SHA-256 `0a361749b0cc3dc0fb9981bf9038eeeb00a4d97a6ffb23d5933fd441d6a678e8`. Equation numbers (1)–(3) refer to that version of the first text. The checks below include a cochain verification of the descent implication and a separate check of the transfer to the non-Galois cubic field.

## 1. Conclusions and scope

Let $F=\mathbf Q$, let $X\subset\mathbf P^3_F$ be a smooth cubic surface, and set $\Lambda=\operatorname{Pic}\overline X$, $T=\operatorname{Hom}(\Lambda,\mathbf G_m)$. Write $Z$ for a line section, the degree-three cycle denoted by $H^2$ in (1). For a $T$-torsor $\mathcal U$ on $X$, the class $\mathcal U_*(Z)$ is the sum of the corestrictions of its fibre classes with their cycle multiplicities. Use dual frames for the type convention of the manuscript.

The three existence conditions below are equivalent.

1. $X(\mathbf A_F)^{\operatorname{Br} X}\ne\varnothing$.
2. Some $T$-torsor of type the identity has points over every completion of $F$.
3. Some such everywhere locally soluble torsor $\mathcal T$ satisfies $\mathcal T_*(Z)=0$ in $H^1(F,T)$.

In particular, the trace-zero clause of (1) is attainable under precisely the Brauer–Manin solubility condition. The twist producing zero trace can change the local points. The argument gives no prescription for approximating a fixed adelic tuple.

For the specific label field $L/F$ in §2, the vanishing of the trace and the local conditions imply $\mathcal T(P_L)=0$ in $H^1(L,T)$. Preservation of decomposition groups at ramified places is important. The proof gives no general injectivity of corestriction for arbitrary cubic extensions.

The finite computation of (1) and the subsequent adjustment of valuations in §3.5 pass the checks below. The latter assertion assumes the stated comparison of two lifts by a constant torus translation. This audit does not establish the geometric hypotheses on the vector formulas or any of the later implications from (1) to an $F$-point. In particular the equivalence alone does not settle the Hasse principle.

## 2. Descent and the type convention

The surface is geometrically integral and geometrically rational, with constant geometric units, free finite-rank geometric Picard group and zero geometric Brauer group. The last facts follow from the description as a blowup of the plane at six points over an algebraic closure, using the standard invariance of the Brauer group of smooth proper varieties under birational maps in characteristic zero. Thus $\operatorname{Br} X=\operatorname{Br}_1 X$. These are the hypotheses needed for the existence form of universal-torsor descent of Colliot-Thélène and Sansuc in this application. The use of dual frames instead of frames changes a sign in the type map. Extension of structure group by inversion on $T$ exchanges the two conventions and preserves solubility and vanishing of a fibre class.

Here is an independent check using arithmetic duality, so that neither a local-to-global assertion about torsors nor the descent of their geometric type is implicit. Write $\operatorname{Sha}^i(F,A)$ for the kernel of localization in degree $i$. The standard global duality inputs for a torus and its character lattice used in this audit are

* perfect pairings of finite groups $\operatorname{Sha}^2(F,T)\times\operatorname{Sha}^1(F,\Lambda)$ and $\operatorname{Sha}^1(F,T)\times\operatorname{Sha}^2(F,\Lambda)$ into $\mathbf Q/\mathbf Z$, functorial for restriction and corestriction,
* exactness in the middle of
  $$
   H^1(F,T)\longrightarrow\bigoplus_v H^1(F_v,T)
      \longrightarrow \operatorname{Hom}(H^1(F,\Lambda),\mathbf Q/\mathbf Z),
  $$
  with last map the sum of local cup invariants.

Use the usual real-place convention, which agrees with ordinary cohomology in the positive degrees here. At good finite places unramified degree-one torus cohomology is zero by Lang's theorem and smooth lifting. This accounts for the direct sum.

### 2.1. The initial descent obstruction

Take a geometric torsor $P$ of the required type, obtained from a basis of $\Lambda$. Its isomorphism class is invariant and its equivariant automorphisms are $T(\bar F)$ by constancy of geometric units. Choose semilinear transports $u_g$ above $g\in G_F$ compatible with the torus action, before imposing the group law, and write
$$
                 u_g u_h = c(g,h)\,u_{gh}.
$$
Here the factor acts by translation. These data can be taken over a finite Galois field, using the basis divisors and their principal differences. Associativity makes $c$ a continuous two-cocycle. Vanishing of $[c]$ is equivalent to descent, since then the transports can be corrected by translations and the torsor is affine over $X$.

Suppose $(P_v)$ is orthogonal to $\operatorname{Br} X$. A geometric lift $p_v$ above $P_v$ gives a local one-cochain $a_v$ by $u_g(p_v)=p_v a_v(g)$. Thus $d a_v=c_v$ and $[c]\in\operatorname{Sha}^2(F,T)$. This fact alone does not give a global torsor.

Let $\chi\in Z^1(F,\Lambda)$. Use additive cochain notation for products of scalar-valued cochains. Choose $b$ with $db=c\cup\chi$, using $H^3(F,\bar F^\times)=0$ for a number field. A larger finite Galois field may be needed for $b$. There is a Brauer class on $X$ whose local class at $P_v$ is
$$
                           a_v\cup\chi_v-b_v.                  \tag{4}
$$
For clarity, use the line bundles $V_m$ with frame $e_m(p)$ satisfying $e_m(p z)=m(z)e_m(p)$ for $z\in T$. For dual frames these are the duals of the type line bundles. Their transports compose with factor $(ghm)(c(g,h))$. With indices $g,h$ multiply a local entry of $V_{\chi_g}$ by the $g$-transport of an entry of $V_{\chi_h}$ to obtain an entry of $V_{\chi_{gh}}$. The quotient of the right-associated and left-associated triple products is $c\cup\chi$. Multiply this product law by $b(g,h)^{-1}$ to make it associative. Use normalized cochains. The direct sum of these bundles, pushed forward along the finite Galois cover on which the data are defined, is a crossed product algebra. It is Azumaya since after splitting the cover its idempotents have invertible rank-one entries between any two of them, with isomorphisms for the products of composable entries. Equivalently the resulting algebra is the endomorphism algebra of one column. In the frame $p_v$ the factor set is exactly (4), by restricting to a decomposition group. Reversing the convention for the class of a crossed product negates all these invariants together and has no effect on the test.

For $\chi$ representing an element of $\operatorname{Sha}^1(F,\Lambda)$ choose $m_v$ with $\chi_v=d m_v$. Then
$$
        a_v\cup\chi_v=c_v\cup m_v-d(a_v\cup m_v).
$$
The sum of the invariants of (4) is the global duality pairing of $[c]$ with $[\chi]$, up to the common convention for sign. Indeed the local representatives for that pairing are $c_v\cup m_v-b_v$, the difference of the two trivializations of $c_v\cup\chi_v$. All these pairings vanish by Brauer–Manin orthogonality. Perfection gives $[c]=0$.

After descent repeat the calculation with $c=0$, $b=0$. The $a_v$ now represent the local fibre classes of the descended torsor and vanish in cohomology almost everywhere. Formula (4) for **all** $\chi$ and exactness of the displayed localization sequence give a global class having these localizations. Twisting by its negative makes every $P_v$ lift.

### 2.2. Reverse implication

Over $\bar F$, a universal torsor has constant units and trivial Picard group. To see both assertions, take successive punctured line bundles for a basis of $\Lambda$. Pullback to a line bundle preserves the Picard group, and deletion of the zero section divides it by the class of the bundle. The same localization sequence says that a new unit modulo old units would give an integer multiple of that class equal to zero in the previous Picard group. Each successive basis class still has infinite order. Thus no such unit occurs.

Consequently the pullback of $\operatorname{Br}_1 X$ is constant on the torsor by the low-degree Hochschild–Serre sequence. Project local lifts to $X$. Their values against any fixed Brauer class are the localizations of a common global constant, so the invariants sum to zero. Properness makes the projected tuple adelic. If adelic lifts themselves are desired, use a good integral model at almost every place and lift the residue fibres by Lang's theorem and smoothness. This proves the first equivalence.

## 3. The line norm, including multiple intersections

The geometric Grassmannian of lines in $\mathbf P^3$ has dimension four. Remove the finite subscheme of lines contained in $X$ and denote the remaining open by $U$. Over $U$ the intersection of the universal line with $X$ is a relative cubic divisor in a projective line bundle. It is finite flat of degree three. Locally for the flat topology choose a point at infinity off the divisor and a coordinate. A monic cubic then gives a free rank-three quotient, also at a repeated root.

For a finite locally free morphism $p$ in this construction use the line-bundle norm
$$
       \mathcal N(B)=\det(p_*B)\otimes\det(p_*\mathcal O)^{-1}.
$$
The denominator removes the determinant of the underlying finite algebra. Locally on the base, frames over the finite algebra exist because its stalk over a local base ring is semilocal. Frame changes act on this quotient by the determinant of multiplication by the changing unit. Hence the construction is multiplicative, commutes with duals and base change, and descends when applied character by character to the torsor. In particular this gives a torsor under $T$ on $U$.

**Test at a pole or a multiple point.** A chosen rational function describing a frame can have a pole at an intersection. The norm above uses regular local frames, so no evaluation at the pole occurs. On a finite local factor $A$ with residue field $E$, filter by the powers of its maximal ideal. A unit $a$ acts on each graded piece by its residue, and the determinant on the underlying vector space over the base field $B$ is
$$
                         N_{E/B}(\bar a)^{\ell_A(A)}.
$$
Thus the class of the norm fibre is the corestriction of the residue class with this multiplicity. This justifies both $2P+Q$ and $3P$ in the tangent calculations. Replacing the finite scheme by its reduced support would give a wrong identity in these tests.

The Plücker class generates $\operatorname{Pic}\overline U$ and is defined over $F$. Removing finitely many points has changed neither the Picard group nor the geometric units of the smooth Grassmannian. The type of the norm torsor is therefore an invariant homomorphism $\Lambda\to\mathbf Z$, that is, a cocharacter of $T$ over $F$. Remove it using the Plücker frame torsor. The remainder is geometrically trivial, and comparison of a trivialization with its transports uses only constant torus elements, since the geometric units are constant. It descends from a torsor over $F$. The Plücker term has zero evaluation at every field-valued point by Hilbert 90. We have proved that for any field extension $B/F$ and any line over $B$ in $U$ the evaluation is the restriction of one fixed class
$$
                              \alpha\in H^1(F,T).
$$
The same constant-evaluation assertion on $\mathbf P^1$ follows from the identical Picard and unit argument with $\mathcal O(1)$.

## 4. The generic retraction and removal of the trace

### 4.1. Why a Galois retraction exists here

Fix an **actual** torsor $\mathcal U$ of type the identity over $F$, as obtained in §2. Its characters give a system $\mathcal L_m$ of line bundles on $\overline X$ representing $m\in\Lambda$, with coherent, symmetric multiplication maps, Galois transport and the specified identification $\mathcal L_0=\mathcal O$. A selection of representatives of Picard classes alone would not supply this structure.

For each geometric prime divisor $D$, the rational sections of $\mathcal L_{[D]}$ with divisor exactly $D$ form a nonempty $\bar F^\times$-torsor. Nonemptiness follows by comparison with $\mathcal O(D)$. The quotient of two such sections is constant because $\overline X$ is proper, integral and normal. The stabilizer of $D$ is open, and acts on this torsor using the actual Galois transport of $\mathcal L_{[D]}$. Hilbert 90 for that stabilizer gives a fixed section. Transport one choice per orbit and extend multiplicatively on the free group of divisors, using duals for negative coefficients. This gives $s_D$ for arbitrary divisors, with $\operatorname{div}(s_D)=D$ and $s_0=1$. No Galois-equivariant splitting of the divisor class map has been used.

For $f\in\bar F(X)^\times$ the section $s_{\operatorname{div} f}$ is a rational function because its line bundle is $\mathcal L_0$. The formula
$$
             r(f)=f/s_{\operatorname{div} f}
$$
gives an equivariant multiplicative retraction to $\bar F^\times$. Here the quotient has neither zeros nor poles in codimension one. Normality extends it and its inverse across codimension at least two, and properness makes it constant. There is no specialization of $f$ or its denominator at a chosen point. All the modules are discrete with continuous Galois action. The infinite set of divisor orbits causes no continuity issue, since each divisor has finite support and each chosen section is defined over a finite extension.

Since $X$ is geometrically integral, $\bar F(X)/F(X)$ has group $G_F$. Over $\bar F(X)$ the torus splits, so Hilbert 90 and inflation–restriction give
$$
   H^1(F(X),T)=H^1\bigl(G_F,\operatorname{Hom}(\Lambda,\bar F(X)^\times)\bigr).
$$
Applying $r$ to the values of a homomorphism induces a left inverse to restriction from $H^1(F,T)$.

There is a further necessary check. A left inverse need not kill the generic value of the chosen torsor. For the required check, choose an additive section $D:\Lambda\to\operatorname{Div}\overline X$ on a basis, without requiring equivariance. The frames $s_{D(m)}$ are multiplicatively compatible. Their comparison in coordinate $m$ for $g\in G_F$ is
$$
                      s_{gD(g^{-1}m)-D(m)}
$$
or its inverse for the dual frames. The subscript is a principal divisor $B$. Since $\operatorname{div}(s_B)=B$, one has $r(s_B)=1$. Thus the retraction constructed from $\mathcal U$ takes $\mathcal U(\eta)$ to zero for the generic point $\eta$ of $X$. A single retraction cannot be presumed to kill every constant twist. Twisting by a class $b$ adds $b$ after applying this same retraction.

### 4.2. From a tangent direction to a soluble twist

The generic point avoids the 27 lines. In its tangent plane the quadratic term on directions is a binary quadratic form. It has a zero in a direction over an extension of $F(X)$ of degree at most two. If the quadratic were identically zero, the plane cubic would be a cone over a degree-three subscheme of a line and the point would lie on geometric lines. In every case needed here the chosen line is not contained in the surface, since the point avoids all geometric lines. Its entire intersection is $3\eta$.

Restrict the common line evaluation to the field of this direction. Corestrict if the degree is two and double the identity if the degree is one. This gives
$$
                  2\,\operatorname{res}_{F(X)/F}\alpha
                     =6\mathcal U(\eta).
$$
Applying the retraction gives $2\alpha=0$. A twist by $b$ adds $[E:F]b$ to the evaluation of a closed point with residue field $E$, by restriction followed by corestriction. Therefore twisting by $-\alpha$ changes the line class to $\alpha-3\alpha=-2\alpha=0$.

The twist must still have points at the bad places. At each completion, the image of local points on $\mathcal U$ contains a nonempty analytic open by smoothness. It contains points off the lines, since such an open in the smooth geometrically integral surface is Zariski dense. Choose $P$ in it and a general tangent direction there. The residual point $Q$ of the line section $2P+Q$ is rational over that completion. Since $\mathcal U(P)=0$, one has $\mathcal U(Q)=\alpha_v$. Thus $Q$ lifts to the new torsor. This proves the equivalence with (1) without assuming that $\operatorname{Sha}^1(F,T)$ vanishes or that multiplication by three on $H^1(F,T)$ is surjective.

### 4.3. Check of the separate necessity argument

An $F$-point already gives a Brauer–Manin tuple by global reciprocity. There is also a direct check of §1.1 of the manuscript. A rational point splits pullback on $H^2(F,T)$, so the type obstruction vanishes. At a rational point $P$ off all lines the tangent plane cubic is geometrically integral. Otherwise a reducible cubic singular there would contain a line through $P$. It has multiplicity two at $P$, and projection from $P$ identifies its normalization with the direction pencil $\mathbf P^1$. The fibre over $P$ has length two. In the pencil parametrization the quadratic tangent form cuts out this fibre, including a double direction at a cusp. The quadratic and cubic terms have no common projective root, since that would give a contained line. The fibre can be a nonsplit degree-two point. Constant evaluation on $\mathbf P^1$ gives $2\mathcal U(P)=2\mathcal U(Q)$ for a general rational residual point $Q$. The line class is then $3\mathcal U(Q)$ and normalization at $Q$ works.

If exactly one geometric line passes through $P$, it is rational. With exactly two such lines the third line of the tangent section is rational. A line cannot occur twice in a plane section, since the plane would be tangent along that line and the Gauss map is finite. Indeed the pullback of the hyperplane bundle by the Gauss map is the ample bundle $\mathcal O_X(2)$. Along a rational line the tangent planes vary. Only finitely many planes through the line contain any further line of $X$, so at a general rational point the residual conic in the tangent plane is smooth. It passes through the point by tangency and hence has rational points off all lines. At an Eckardt point a general line of the tangent plane through that point has triple intersection there. These checks also cover rational points on the boundary of the ordinary tangent construction.

## 5. Finiteness of the test

The computational details of the finite presentations and local decisions are recorded in the [effective-calculation checks](../../verification/sources/effective.md). The following are the points at which a finite search could miss a class or accept a spurious one.

**Descent over a finite field of definition.** Let $M/F$ be the finite Galois splitting field of the lines, $G=\operatorname{Gal}(M/F)$ and $N=\operatorname{Hom}(\Lambda,\mathbf Z)$. Six skew lines and the proper transform of a line through two of the six blown-up points give divisor representatives for an integral basis, by adding the two exceptional classes to that proper transform. Over $M$ the Picard group maps isomorphically to $\Lambda$. Surjectivity follows from these representatives and injectivity from Hilbert 90. Consequently all torsors of the specified type over $M$ are isomorphic. Principal differences of the representatives admit functions over $M$ by the same constants-and-Hilbert-90 argument as in §4.1. Comparing the transports of a split-torus frame torsor gives a two-cocycle in $T(M)$. There is a descent to $F$ exactly when its class vanishes already for this finite group, since every possible descent base changes to this same torsor over $M$. Once a reference descent exists, the group of constant twists is $H^1(G,T(M))$ by Hilbert 90. This group need not be finite.

**Splitting the valuations.** Enlarge a finite set $S$ including infinity and all ramified primes until every intermediate field $M^D$ has trivial ideal class group away from $S$. This can be done by adding primes below ideal class generators for the finitely many subgroups $D$. For $w\mid v$ outside $S$ let $D_w$ be its decomposition group and $E=M^{D_w}$. In $M/E$ the prime below $w$ has just one lift, with ramification index one, because the entire group $D_w$ fixes $w$. A generator away from $S$ of that prime of $E$ therefore has valuations outside $S$ equal to the unit vector at $w$ and is fixed by $D_w$. Its translates give a $G$-equivariant section on this orbit. Tensoring with the free lattice $N$ gives (2) with the diagonal action, equivalently with induced copies of $N|_{D_w}$. There is no requirement of a generator with prescribed signs at real places.

This proves injectivity on cohomology of the unit summand, including in degree two. In particular after putting the finitely many supports of the two-cocycle in $S$, testing it in $H^2(G,N\otimes\mathcal O_{M,S}^{\times})$ is exact. The infinite collection of other sections need never be computed.

**Local solubility cuts down the twist group.** Enlarge $S$ after descent for good integral models of the surface, torus, torsor and action. Outside $S$ the residue cubic has a nontrivial zero by Chevalley–Warning and the smooth model lifts it. Properness extends every local point to the integral model. Over that integral point the fibre torsor has a residue point by Lang's theorem and an integral point by smooth lifting. Thus any twist with a local point has *trivial* local twisting class there. Projection to each valuation summand of (2), followed by Shapiro, is restriction to $D_w$ and then valuation at $w$. This map factors through $H^1(D_w,T(M_w))$ and hence through the local cohomology group. The corresponding summand must vanish. Finite-group cochains commute with these direct sums. This leaves only $H^1(G,N\otimes\mathcal O_{M,S}^{\times})$, finite because the coefficient group is finitely generated and positive-degree finite-group cohomology is killed by the group order. Conversely unit cocycles descend integrally away from $S$ along the unramified Galois cover, so solubility at the remaining finitely many places suffices. There is no discarding of locally trivial global classes.

**The last support enlargement.** For the reference torsor choose a transverse rational line whose three points avoid the finitely many poles and zeros used to compare the chosen rational frames. Lines meeting any of these fixed curves form a proper closed locus in the Grassmannian. On the degree-three étale algebra tensored with $M$ the comparison functions are now units. The norm of their cocycle takes values in $T(M)$ and represents the trace class by §3. One can enlarge $S$ again for this single calculation. Injectivity in degree one for the enlarged set makes the test of $\alpha+3b=0$ exact for every candidate twist $b$ from the previous finite list. There is no need to restart the twist enumeration. The earlier list was already exhaustive for soluble twists as global classes.

## 6. Choosing three labels simultaneously

### 6.1. Local lines and permutation types

Start with a fixed $\mathcal T$ as in (1). Include in $S$ all the bad places for that torsor, for $T$ and $X$, and all ramification in $M$. At each place of $S$ the images of local lifts contain a nonempty analytic open of the surface. Pairs of points in that open are Zariski dense in the product. Choose a pair whose secant has three distinct intersections and misses any specified fixed finite exceptional set. The third point is rational and lifts, since the line evaluation is zero and the first two fibres have zero class. The three points vary on separate étale branches near this line, and lifting on each branch is open by smoothness. This permits simultaneous approximation by a line whose intersection algebra splits completely at every place of $S$.

Here is a count checking the auxiliary choices independently of a choice of Frobenius convention. At a sufficiently large good prime split in $M$ let the residue size be $q$. Count transverse lines in the chosen open, then such lines with one marked rational point, then such lines with two ordered distinct rational points. Each count is $q^4+O(q^{7/2})$ by Lang–Weil. Indeed the first parameter space is open in the Grassmannian, the second is open in the projective-plane bundle of lines through a point of the surface, and the third is open in $X\times X$ by taking the line through the two points. All three are geometrically integral of dimension four. The open can exclude lines meeting any of the fixed finite exceptional set. These varieties spread out from fixed models, so the constants can be taken uniformly at all sufficiently large good primes. If $a,b,c$ count the three permutation types $111,12,3$, respectively, the three counts are
$$
                       a+b+c,\qquad 3a+b,\qquad 6a .
$$
In particular $b=q^4/2+O(q^{7/2})$ and $c=q^4/3+O(q^{7/2})$. Choose the two types at different primes split in $M$, available by Chebotarev. Both prescriptions are open conditions on the line. Good integral lifting of $\mathcal T$ applies to the local factors there. The same argument works over any finite extension of a completion at another good place, even a ramified one, by base change of the smooth integral models.

### 6.2. The additional avoidance at all primes

The avoidance argument requires a fixed finite geometric set chosen before the labels, with all exceptional primes for its spread and for the chosen coordinates in $S$. It does not apply to a new set depending on the same line being chosen. Write the coordinates as two pairs $x,y$ so that $y=0$ misses this set, and use the dense chart $x=Ay$. All local neighborhoods may be shrunk in that chart. Choose an extra prime $\ell$ where $y=0$ still misses the reduced set. Put
$$
                  A_i=\frac{a_i}{D_i\ell^{m_i}},\qquad i=1,2,
$$
where $a_i$ are integral rows and $D_i$ are fixed positive integers supported on the prescribed finite primes, large enough to clear the local denominators. At each such prime the allowed numerator congruences have fixed moduli independent of $m_i$ since $\ell$ is a unit there. Also impose $a_i\equiv D_i B_i\bmod\ell$ for the rows of a fixed invertible matrix $B$ modulo $\ell$. At $\ell$ the two scaled equations then reduce to $By=0$, so the reduction is the required line. Chinese remaindering leaves a lattice with real mesh tending to zero as $m_i$ grows. Without the extra denominator this last assertion can fail.

Choose the first row so that $x_1-A_1y$ is nonzero on the exceptional geometric points in characteristic zero. In fixed algebraic coordinates these are finitely many nonzero algebraic numbers, so the first equality can occur on reduction only at finitely many further primes, allowing for the fixed primes needed to use integral homogeneous coordinates. At each such prime a point with $y\ne0$ forbids at most one affine line of second rows over the residue field, even when its own coordinates require an extension. A point with $y=0$ is missed by every integral graph. If the residue size exceeds the number of geometric exceptional points there is a permissible second row. Impose these finitely many new congruences before choosing the second row by the same approximation. A further nonempty Zariski open condition can be imposed by taking a nonzero polynomial cutting out a principal open inside it and first avoiding rows making that polynomial identically zero in the second row. This checks the order of the choices, including real approximation.

## 7. Trace on the cubic field

Let $L$ be the label algebra and $\widetilde L$ its splitting field. The residue permutation types force $L$ to be a field and $\operatorname{Gal}(\widetilde L/F)=S_3$. A nontrivial intersection $\widetilde L\cap M$ would be Galois over $F$ and contain the quadratic discriminant field. The transposition at a prime split in $M$ excludes that possibility. Hence $\operatorname{Gal}(ML/L)$ is identified by restriction with $G=\operatorname{Gal}(M/F)$, acting on the same lattice.

Let $P_L$ be the marked point over $L$. By the local choices at $S$ and the integral lifting argument at every other completion, its fibre class $z$ belongs to $\operatorname{Sha}^1(L,T)$. The class satisfies
$$
                 \operatorname{cor}_{L/F}z
                     =\mathcal T_*(Z)=0.
$$
A putative shortcut using $\operatorname{cor}\operatorname{res}=3$ would be insufficient, since this identity provides no control on three-torsion. There is also no reason for $z$ to be a restricted class.

### 7.1. All the decomposition-group tests

For a number field $B$ with a finite Galois splitting field $E$ of $\Lambda$, put $G_B'=\operatorname{Gal}(E/B)$. Over $E$ the lattice action is trivial. Its first cohomology vanishes globally and locally because a continuous homomorphism from a profinite group to a free discrete lattice has finite and hence zero image. The short exact sequence with middle term $\Lambda\otimes\mathbf Q$ gives
$$
      H^2(E,\Lambda)\simeq
       H^1(E,\Lambda\otimes\mathbf Q/\mathbf Z).
$$
Here positive-degree cohomology with trivial rational coefficients vanishes by finite-group averaging and continuity. The characters on the right have finite image. If trivial on every decomposition group they vanish by Chebotarev. Thus $\operatorname{Sha}^2(E,\Lambda)=0$.

Consequently any element of $\operatorname{Sha}^2(B,\Lambda)$ restricts to zero over $E$. Inflation–restriction in degree two, using the degree-one vanishing, identifies the kernel of restriction with $H^2(G_B',\Lambda)$. At each place, inflation from the corresponding decomposition subgroup is injective for the same reason. Therefore
$$
  \operatorname{Sha}^2(B,\Lambda)=
  \ker\!\left(H^2(G_B',\Lambda)\longrightarrow
                      \prod_{u}H^2(D_u,\Lambda)\right)          \tag{5}
$$
under inflation, where $D_u$ is one decomposition group above each place $u$ of $B$. Archimedean places are included. Vanishing on a subgroup is independent of the choice of its conjugate.

Apply (5) first to $M/F$ and then to $ML/L$.

* Any decomposition subgroup over $L$ maps into the old one over $F$. Thus no stronger test arises, even at primes ramified in $L/F$.
* All cyclic subgroups occur up to conjugacy over each field, by Chebotarev applied to a generator. In particular this deals with the archimedean tests.
* A noncyclic old decomposition group must occur at a finite prime ramified in $M$. That prime belongs to $S$ and splits completely in $L$. For each place above it the local extension of base fields has degree one. Hence the entire old decomposition group still occurs, up to conjugacy.

The two kernels in (5) coincide, and the restriction map is their identification by naturality of inflation. It is therefore onto. This last point would require new justification if one weakened complete splitting at the ramified primes to a condition giving no degree-one factor.

### 7.2. Duality and actual labels

For each $a\in\operatorname{Sha}^2(F,\Lambda)$, compatibility of global duality gives
$$
       \langle z,\operatorname{res}a\rangle_L
                =\langle\operatorname{cor}z,a\rangle_F=0 .
$$
The second perfect pairing of §2 and surjectivity just proved imply $z=0$. This proves (3), so an actual point of the fibre exists over $L$. The three conjugate fibres may be supplied with conjugates of one lift. There has been no change of the global ground field to a field of degree three for the rational-point problem.

### 7.3. The scalar field and the sign of the discriminant

Let $\Delta$ be the nonsquare discriminant class. Put $K=F(\sqrt{-3\Delta})$, with $K=F$ when this square root is rational. Since $-3$ and $\Delta$ are both nonsquares in $F=\mathbf Q$, the field $K$ does not contain $\mu_3$ and cannot equal the discriminant quadratic field. Its intersection with $\widetilde L$ is $F$. Over $K$ the discriminant quadratic extension is $k=K(\sqrt{-3})=K(\mu_3)$, as follows by dividing the two square roots.

The extension $\widetilde L K/k$ is cyclic cubic. A lift of the nonidentity element of $\operatorname{Gal}(k/K)$ acts by inversion on its Galois group and on $\mu_3$, so the corresponding Kummer class is invariant. Restriction on $H^1(-,\mu_3)$ identifies the classes over $K$ with these invariants, since the remaining group has order two. One can verify explicitly that this gives the original marked label field. Choose a 3-cycle $\sigma$ and the transposition $\tau$ fixing the marked label. For $\zeta$ a primitive cube root and $a\in LK$, set
$$
                  u=a+\zeta^{-1}\sigma(a)+\zeta^{-2}\sigma^2(a).
$$
Then $\tau(u)=u$ and $\sigma(u)=\zeta u$. The three embeddings on $LK$ are linearly independent, so $a$ can be chosen with $u\ne0$. Now $u^3=d_0\in K^\times$ and $K(u)=LK$. The other roots are its conjugates. This argument uses no assumption that $M$ and $k$ remain disjoint after the quadratic change. Under later extensions of $K$ of degree prime to three the cubic stays irreducible, since a root requires a subfield of degree three. The assertion about the cyclotomic quadratic extension also requires the stated disjointness from that quadratic extension.

## 8. Arithmetic normalization in §3.5

For the general characteristic-zero labels used in (6), suppose the ordinary vector domain has complement of codimension at least two as in §3.1 of the manuscript. The indicated lift exists on this ordinary domain. Indeed successive tangent and secant outputs on arithmetic parameters have zero evaluation by (1), (3) and the line computation. The open in projective vector space has only constant geometric units and Picard group generated by the hyperplane bundle, so removing the geometric type gives a constant torsor. Its evaluation at an arithmetic parameter is zero, since the ordinary open is nonempty over an infinite field. This kills the constant part. Pullback to vectors gives the lift with the prescribed homogeneity, using the appropriate frame convention.

For two actual lifts of the same ordinary base map, their ratio is a regular map to the torus on that ordinary vector domain. After splitting, each character of the ratio is an invertible regular function. It and its inverse extend to affine space by normality and the codimension bound, so the ratio is constant. This uses the full ordinary domain before one imposes any extra smoothness exclusions. When the starting lift and the arithmetic recipe are both defined over the local field, uniqueness makes the constant translation Galois invariant. At good places one can take integral starting lifts by properness for the base point and Lang plus smooth lifting for the starting torsor, using its stipulated integral model. The comparison is made in characteristic zero, even when the special fibre of the ordinary vector domain is smaller. Only finitely many valuations of the comparison are nonzero once the global lift is fixed and spread out. All assertions below concern the good places outside the enlarged $S$.

Retain the notation $L$ for $LK$ and let $v$ be a place of $K$ with no degree-one local label factor. The degree-three algebra there is a field, whether ramified or not. Let $w$ be its place, $M'=ML$, and choose $W\mid w$ in $M'$. This is a Galois splitting extension of $L$, unramified at $w$ since $M/F$ is unramified below $w$. The valuation of the **correcting** translation is a cocharacter $n_w$ fixed by $D_W$. Write $E=(M')^{D_W}$ and $\mathfrak q=W\cap E$. Then $n_w$ is defined over $E$ and $E_{\mathfrak q}=L_w$. The local degree follows from the equality of the degrees of $M'_W$ over these two completions. It is stronger than just a residue-degree assertion.

Choose a prime $\mathfrak q'$ in the same ideal class of $E$, away from all primes over the places under correction and the other specified exclusions, with local degree one over $K$. For existence, Chebotarev in the Hilbert class field gives positive density in the given class. Primes of $E$ having residue degree greater than one over $K$ and norm at most $B$ lie over primes of norm at most $\sqrt B$, with at most $[E:K]$ choices above each. They have density zero. Exclude the finitely many ramified primes as well. If $(x)=\mathfrak q/\mathfrak q'$, the element
$$
                             N_{E/L}(n_w(x))\in T(L)
$$
has valuation $n_w$ at $w$. In the local product defining the norm only the $\mathfrak q$ factor has nonzero valuation there and its local degree is one. Elsewhere away from the compensation prime all contributing factors are units. The place of $K$ under $\mathfrak q'$ has a degree-one factor of $L$, since the local field tower there has total degree one. In particular the monic equation of degree divisible by three has a point at infinity from a cube root of $d_0$ there. If the initial comparison was written in the other direction, use the inverse norm.

Multiply the finitely many corrections and transport this one global choice to conjugate labels. At each good place where a degree-one factor is absent the comparison now has valuation zero in every character, so after torus splitting it is an integral unit translation. Unit translations and already existing local degree-one factors persist under base change. This is why the correction does not move a pole to a new place where the local argument needs the integral recipe. A comparison of valuations alone would not guarantee a common target if the initial differences were allowed to depend on vector parameters.

## 9. Testing weaker assertions

Two simple examples isolate the assumptions doing the work. Neither is a counterexample to the stated surface criterion.

**An arbitrary torsor need not have twice its line class zero.** Over $\mathbf Q$ take the degree-five real subfield $E$ of the eleventh cyclotomic field and the norm-one torus $T_E$. The prime 2 is inert since 2 has order five modulo sign in $(\mathbf Z/11)^\times$. By the norm sequence and Hilbert 90, $2$ represents a class $b$ of order five in $H^1(\mathbf Q,T_E)$. Indeed its valuation precludes a norm, and $2^5$ is a norm. On any smooth cubic surface take the constant torsor from $b$. Its line class is $3b$ and twice that class is $b\ne0$. This torsor has type zero and is not locally soluble at 2. In particular the geometric line calculation by itself cannot replace the type-dependent vanishing in §4.1.

**Corestriction on the full degree-one group need not be injective.** Take $L=\mathbf Q(\sqrt[3]{2})$, $E=\mathbf Q(i)$ and the norm-one torus $T_E$. Set $b=\sqrt[3]{2}-4$, so $N_{L/\mathbf Q}(b)=-62$. The prime 31 splits completely in $L$, since 4 is a simple root of the cubic modulo 31 and the cube roots of unity are there. It is inert in $E$. The valuations of $b$ at the three places above 31 are a permutation of $(1,0,0)$ by integrality and the norm. Thus $a=-62 b$ has valuations $(2,1,1)$ in that order and cannot be a norm from $LE/L$, since the unramified quadratic norms have even valuation at these places. Its class in $H^1(L,T_E)$ is nonzero. Corestriction on this group is induced by the field norm by functoriality of the norm sequence, and $N_{L/\mathbf Q}(a)=(-62)^4$ is a norm from $E$. This element is outside the locally trivial subgroup. The calculation confirms the need to put the label fibre in that subgroup before applying (5).

## 10. Disposition of the objections

| Possible failure | Check or required qualification |
|---|---|
| A locally trivial descent obstruction may be nonzero. | The pairings in §2.1 use the whole Brauer–Manin condition before the global torsor is chosen. |
| A tangent line can meet with multiplicity, or a frame may have a pole. | Use the determinant norm on regular frames and the length filtration in §3. The generic retraction uses a quotient with zero divisor. |
| A retraction may leave a nonzero generic value. | In §4 it is built from the actual chosen torsor, with the principal comparison checked coordinate by coordinate. |
| A trace-killing twist may lose local solubility. | The third tangent point supplies a local lift after the twist. The earlier tuple need not survive unchanged. |
| The twist group can be infinite. | The valuation splitting and all good local tests restrict the search to the finite unit cohomology group. |
| Trace zero over a cubic field does not imply zero by division. | The complete local tests in (5) and the duality pairing in §7 give the needed injection for locally trivial classes. |
| A global change of frames may introduce new bad places. | In §8 every compensation place has a degree-one label. This uses a constant-translation comparison. |

I found no remaining obstruction in the implications from Brauer–Manin solubility through (1) and (3) under the standard facts stated above. The proof uses arithmetic duality for tori, including its cup-product description and functoriality, global reciprocity, Hilbert 90, the standard cohomology of number fields and the indicated basic geometric and local results. These are external mathematical inputs. The calculation in §8 is conditional on the constant comparison and on the fixed exceptional set being available before label choice. No conclusion about the sufficiency proof after the labels, or about weak approximation, follows from this audit alone.
