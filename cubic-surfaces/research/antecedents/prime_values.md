> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# A moving CM plane section for every cubic surface

Working note, 27 December 2026. The arithmetic conclusion below is a reduction. It does not prove termination. The geometry and local arguments are independent of the new BSD manuscripts.

For the lowest-degree reduction see §§11–14. They use a marked field of degree eight and a flex field of degree twenty-four in the noncyclic case. Sections 15–17 strengthen the local controls by keeping a fixed curve of specializations and treating all eight conjugate factors at once.

Let \(X/\mathbf Q\) be a smooth cubic surface. We use [Alexeev–Schreieder, Theorem 1.2](https://arxiv.org/abs/2609.15930) whenever a point over a field of degree prime to three completes a positive branch. Thus at each step we can stop with such a point. Equivalently we can prove all the required alternatives by arguing under the hypothesis that there is no such point. Throughout, every extension of the ground field that we retain has degree prime to three. Auxiliary fields used in residue computations need not have this property.

## 1. Statement

For an input with \(X(\mathbf A_{\mathbf Q})^{\operatorname{Br}}\ne\varnothing\), one obtains either a positive answer or the following data.

* There is a number field \(k\) of degree prime to three, which can contain \(\mu_3\), and a parametrized plane curve \(h:\mathbf P^1\to(\mathbf P^3)^\vee\), birational onto its image of degree \(d=1,2\) or \(4\). Write \(C_t=X\cap h(t)\). Its smooth members have Jacobian
  \[
       E_t:\quad y^2=x^3+D(t), \qquad D\in H^0(\mathbf P^1,\mathcal O(6d)).
  \]
  The homogeneous binary form \(D\) is nonzero. Every closed point of its zero locus has degree divisible by three, unless a positive answer is already available.
* After enlarging \(k\) once more as allowed, one obtains infinitely many everywhere locally soluble \(C_t\) with \(t\in\mathbf P^1(k)\). In the usual case these parameters require only finitely many open local conditions. The only extra case in this construction has \(d=2\) with three transverse Eckardt contacts, in which \(t\) is the projection from a positive-rank elliptic curve \(w^3=P(t)/P(t_0)\) and only finitely many local conditions on this elliptic curve are needed. Here \(P\) is a separable irreducible cubic and \(P^2\mid D\).
* Independently, using arbitrary large degrees in a fixed progression prime to three, one can impose finitely many generic-fibre Brauer tests on a single locally soluble closed member, including
  \[
       \langle \alpha_t,(1-\zeta_3)\alpha_t\rangle_{\rm CT}=0,
       \qquad \alpha_t=[C_t]\in\Sha(E_t)[3].
  \]
  Under finiteness, if \((1-\zeta_3)\alpha_t\ne0\) such a member satisfies \(81\mid\#\Sha(E_t)\). The exact marked class and what is still needed appear below.

The two parameter assertions use different quantifiers. A moving field from the third assertion does not automatically lie inside the fixed field from the second one.

The shorter construction in §7 gives a second, stronger conclusion about the mark. It realizes locally soluble diagonal sections over fields of degree at most 160. Varying the field is allowed. Section 8 tests such a section by one integral Mordell–Weil index. Section 10 describes a restriction on trying to realize that index after freezing the scalar class.

## 2. Producing a rational curve of small degree

For the ternary restriction of the defining cubic \(F\) to a plane \(H\), the invariants \(c_4,c_6\) give sections of \(\mathcal O(4),\mathcal O(6)\) on the dual space. Indeed the determinant of the dual of the tautological hyperplane bundle is \(\mathcal O(1)\), up to a constant determinant line. In the normalization of [Fisher, Theorem 4.4](https://arxiv.org/pdf/math/0610318#page=9) the discriminant satisfies \(1728\Delta=c_4^3-c_6^2\) and the Jacobian has coefficients \(-27c_4,-54c_6\). Use the quartic \(S=\{c_4=0\}\) and put \(D=-54h^*c_6\). A sixth-power change from a local trivialization has no effect on the twist.

**Quartic lemma.** Any quartic hypersurface in projective three-space in characteristic zero over a number field contains, over an extension of degree prime to three, a geometrically integral rational plane curve of degree \(1,2\) or \(4\). Here rational means rational after a possible further quadratic extension.

A geometric general quartic has 3200 rational hyperplane sections. This is the coefficient of \(q^3\) in \(\prod_{m\ge1}(1-q^m)^{-24}\), namely \(2600+576+24\), by [Beauville's count](https://arxiv.org/abs/alg-geom/9701019) and [Chen's nodality theorem](https://arxiv.org/abs/math/0011190). The finite plane-section condition is constructible, so the count holds over the geometric generic point. Deform the given quartic over a complete discrete valuation ring with residue field the ground field, choosing generic leading deformation coefficients. One may take a general pencil through the given quartic, since the good condition holds on a nonempty Zariski open of the quartic space.

Among the 3200 sections of the generic fibre there is a Galois orbit of size prime to three. Its defining field over the Laurent series field is of this degree, so its residue field has degree prime to three by the degree formula for complete discretely valued fields of residue characteristic zero. Specialize the hyperplane in the proper dual space. In that plane take the flat limit of the quartic curve by removing any common power of the uniformizer from its equation. This works even if the whole limiting plane lies in the special quartic.

All geometric components of the limit are rational. For instance, after a further extension solely for this geometric assertion, the generic normalization is a projective line. Resolve the map from the projective line over the valuation ring to the projective target by point blowups on this regular surface. Its proper image is the closure of the generic image, and the components of the geometric special source are rational. Each curve in the special image is therefore dominated by a rational curve. Equivalently use properness of genus-zero stable maps and their image cycles. This extra extension does not change the field of definition of the limiting degree-four cycle. Since the sum of multiplicity times component degree times orbit size is four, one orbit has degree and size both prime to three. Its component is defined over the corresponding extension and its genus-zero normalization splits after degree at most two. This proves the lemma. If \(c_4\) vanishes identically one can take a generic line directly.

The entire construction can also be found by enumeration of number fields and parametrizations, testing the displayed polynomial identities, geometric degree and birationality. No computation in a formal Laurent series field is required for that search.

**Singular members.** A plane section of a smooth cubic surface has no double line. If its equation in the plane is \(l^2m\), the normal quadratic derivative has a zero on \(l\) and gives a singular point of the surface. A reduced singular ternary cubic with \(c_4=0\) is either cuspidal, a line and a tangent smooth conic, or three concurrent lines. Indeed a cubic with an ordinary double point can be put in the form \(ZXY+f_3(X,Y)\). The determinant-one rescaling of \(X,Y,Z\) with weights \(1,1,-2\) specializes it to \(ZXY\), whose \(c_4\) is nonzero. The latter follows, for example, by the same specialization of a nodal Weierstrass cubic with \(c_4\ne0\). Each remaining singular type has a unique singular point, hence that point is rational over the field of the parameter. If the generic member is singular, specialize the resulting rational map to \(X\) on an open of the projective line. Otherwise every zero of \(D\) of degree prime to three gives the required point immediately.

Write an **Eckardt plane** for a tangent section consisting geometrically of three concurrent lines. All other singular types here have a rational smooth point over every infinite field of definition. A cuspidal cubic is parametrized from its singular point and the line in the second type is defined over the ground field. Away from finitely many primes the same smooth-point assertion holds over all residue field extensions, by normalization or by using the line. Smooth plane cubics have points over finite fields by the Hasse bound. These assertions spread out after excluding finitely many primes, since the bad parameter support is finite and the listed geometric types persist there. Thus only Eckardt planes without a rational line in the field of the contact need extra attention.

At an Eckardt plane both invariants vanish to order at least two on the dual space. In coordinates the central cubic is binary. Each monomial of the invariant of weight \(i=4\) or \(6\) has total exponent \(i\) in the third variable, by applying a diagonal change of variables. A single varying ternary coefficient contributes at most three. In particular every such plane is a singular point of \(S\).

## 3. Eckardt contacts

Here is a direct analysis that also applies to singular quartics \(S\) and to specializations where the limiting curve is reducible. Keep just the geometrically integral component obtained above. If \(S\) contains a plane defined over the current field, choose a generic line in that plane avoiding the finitely many Eckardt planes. Use the singular-member test again. We may therefore replace the curve whenever this alternative occurs.

Let \(f\) be the symmetric trilinear polarization of \(F\). For an Eckardt point \(p\), write \(\ell_p=f(p,p,-)\) and \(T_p=\ker\ell_p\). The quadratic term of the tangent section vanishes, hence \(f(p,T_p,T_p)=0\). Suppose the parameter plane is the plane of sections through \(z\). Then \(F(z)\ne0\), as otherwise there is a point. Set
\[
      W=\ker f(z,z,-),\qquad B=f(z,-,-).
\]
For every Eckardt contact \(p\) we have \(z\in T_p\), so \(p\in W\) and
\[
                B(p,-)=\lambda_p\,\ell_p.                 \tag{1}
\]
Whether \(\lambda_p\) vanishes is independent of the representative of \(p\).

### 3.1. Conics and quartics

Suppose an orbit of contacts lacks a rational line in the field of its Eckardt plane. The orbit of the planes, as opposed to that of the normalization parameters, has length divisible by three, since the corresponding vertices give points on \(X\). For \(d=2\), any three distinct plane points on the conic are noncollinear. For \(d=4\), if the parameter plane is not contained in \(S\), the plane section of \(S\) equals the integral quartic. Three collinear Eckardt planes would force a line component by the order-two vanishing proved above. Thus we have three linearly independent forms \(\ell_i\) for three planes of this orbit.

If the three \(\lambda_i\) are nonzero, rescale \(p_i\) to make them one. Then \(B(p_i,-)=\ell_i\) implies the \(p_i\) are a basis of \(W\). Put \(c_{ij}=B(p_i,p_j)=f(p_i,p_i,p_j)=f(p_j,p_j,p_i)\). Each \(c_{ij}\ne0\), since otherwise \(T_i,T_j\) would both contain the three independent vectors \(p_i,p_j,z\). For distinct \(i,j,l\) the vector \(p_j/c_{ij}-p_l/c_{il}\) belongs to \(T_i\). Applying the quadratic term at \(p_i\) gives
\[
             2f(p_1,p_2,p_3)=c_{ij}+c_{il}.
\]
All \(c_{ij}\) are therefore the same \(c\). In the basis \(p_i\),
\[
     F|_W=3c(x_1+x_2)(x_2+x_3)(x_3+x_1),\qquad
     T_i\cap W=\{x_j+x_l=0\}\subset W.
\]
The last intersection defines a line in \(X\) over the field of the corresponding plane, since \(W\) is defined over the ground field. This contradicts the choice of orbit.

Thus every \(\lambda_i\) in that orbit is zero. If the \(p_i\) span \(W\), then \(B|_W=0\), and the cubic has the form \(aZ^3+F_3(W)\) with \(Z\) the coordinate along \(z\). Its sections through \(z\) have \(c_4=0\) by the weight in \(Z\), giving the plane alternative. Otherwise the only remaining possibility is that \(B|_W\) has rank one. Its kernel \(U\) has dimension two and contains the orbit. The line \(\mathbf P(U)\) is defined over the ground field and is not contained in \(X\). Consequently \(F|_U\) has exactly three distinct zeros. There are exactly three planes in this orbit.

Choose coordinates \(X_1,X_2\) on \(U\) and \(T\) on a complement in \(W\). After a quadratic extension the separable binary cubic becomes \(A X_1^3+B_0 X_2^3\), with \(AB_0\ne0\). Indeed a binary cubic with three distinct roots has two distinct Hessian roots, and in coordinates adapted to them is a sum of two cubes with coefficients. This follows over the algebraic closure from the three-transitivity of \(\operatorname{PGL}_2\) and then descends. Translate \(X_1,X_2\) by multiples of \(T\) to remove the \(X_i^2T\) terms. The resulting equation is
\[
 F=A X_1^3+B_0 X_2^3+M X_1X_2 T
     +(u_1X_1+u_2X_2)T^2+aZ^3+bZT^2+cT^3,
 \qquad ab\ne0 .
\]
At each zero \((x,y)\) of \(Ax^3+B_0y^3\) on the line the polar quadratic has rank at most two, since it vanishes on the tangent hyperplane. Its binary diagonal block is invertible and its Schur complement on \(T\) gives
\[
     (u_1x+u_2y)/3=(M^2/36)\big(y^2/(Ax)+x^2/(B_0y)\big)=0.
\]
Here the coefficients come from \(f(p,-,-)\). Hence \(u_1=u_2=0\).

Over the algebraic closure rescale \(X_1,X_2\) to \(X,Y\) so the first two terms are \(X^3+Y^3\), and write \(m=M/(AB_0)^{1/3}\) with compatible choices. A plane through \(z\) in one chart has \(Y=rX+sT\). On this plane the cubic is \(aZ^3+bZT^2+A'X^3+B'X^2T+C'XT^2+D'T^3\). Its \(c_4\) is a nonzero constant times \(ab(3A'C'-(B')^2)\). The weights in \(Z,X,T\) allow only the two indicated terms, and invariance under \(X\mapsto X+\lambda T\) fixes their ratio. Nonvanishing of the constant follows by taking \(Z^3+ZT^2+X^3+XT^2\), a line and transverse conic. Substitution gives
\[
  3(1+r^3)(3rs^2+ms)-(3r^2s+mr)^2
             =(3rs+m)(3s-mr^2).                          \tag{2}
\]
Homogenize in the dual plane. If \(m=0\), this is a union of lines with multiplicities, and a line defined over an extension of degree prime to three can be used. In the present subcase the three tangent forms would also be dependent. Otherwise the components are two smooth conics. In particular the remaining orbit cannot occur on an integral quartic.

The three contacts on either conic have \(r^3=-1\) and \(s=-m/(3r)\). Each conic uses \(r\) as a local parameter there. The derivative of the plane equation evaluated at the vertex \((1,r,0,0)\) is nonzero. This is the transversality needed below. The two conics meet in these three points and one further point, by (2) or Bézout. No other orbit of Eckardt planes can occur, since all Eckardt planes are singular points of the section and a singleton would give a point on \(X\). On a contact plane the restricted equation is
\[
                 aZ^3+bZT^2+(c+m^3/27)T^3=0.               \tag{3}
\]
This binary cubic is independent of the contact and is defined over the current ground field, since \(m^3=M^3/(AB_0)\). Its roots are distinct by smoothness of \(X\). The coordinates \(Z,T\) were unchanged in the rescaling over the algebraic closure, so (3) indeed gives the line field over each contact. Adjoin the square root of its discriminant and \(\mu_3\) if necessary. Either there is a rational line in each contact field, or the three lines split in the compositum with a single cyclic cubic field \(L/k\).

### 3.2. A parameter line

Let the line of planes be a pencil with axis \(A_0\), viewed as a two-dimensional vector subspace. Its intersection with \(X\) is a reduced cubic orbit, unless a point is already available. Any Eckardt contact gives three distinct contacts, since the vertex degree is divisible by three. There are at most three by \(6=\deg D\) and the order-two vanishing. Choose \(z\) general in \(A_0\). If the \(\lambda_i\) of (1) are nonzero and the three vertices independent, the calculation with the \(c_{ij}\) above applies verbatim. It makes the three tangent forms independent, impossible in a pencil. If the vertices are collinear, \(B\) restricted to their two-dimensional span vanishes because the quadratic vanishes at three distinct points. Then all \(\ell_i\) vanish on this span, forcing all three vertices to lie on \(A_0\). This is impossible since an axis through the vertex of a concurrent triple meets the section with multiplicity three there or lies in \(X\).

Thus \(f(p_i,A_0,-)=0\) for all \(i\), by generality of \(z\) and conjugacy. The vertex span is disjoint from \(A_0\), since a nonzero vector in both would be singular on \(X\). It is therefore a two-dimensional complement. The cubic is a sum of separate binary cubics on these spaces, both separable by smoothness. Diagonalize one of them over a quadratic extension as before. The planes omitting one resulting pure cube, meaning that their equations do not involve its variable, form a plane contained in \(S\) by the weight in that variable. A general line in this plane avoids all Eckardt contacts. This deals with the pencil case.

## 4. Fixed-field local solubility

Let \(S_0\) include all small, bad and exceptional places in the spread-out arguments above. We can use \(k\supset\mu_3\), so the infinite places impose no conditions. Where every contact has a rational line in its residue field, all \(t\) outside the singular support give locally soluble cubics at every place outside \(S_0\), over arbitrary finite extensions. At \(v\in S_0\) choose a general \(x_v\in X(k_v)\) off the 27 lines. Intersect the parameter curve with the hyperplane of planes through \(x_v\). A general such intersection consists of \(d\) geometric points on smooth members. To see the generality assertion, the unwanted points of the parameter line are finite, and tangency at a moving parameter requires \(x_v\) to belong to the intersection of two planes. This gives at most a curve in \(X\) as the parameter varies, unless all those lines lie in \(X\). The latter would give a constant line by finiteness of lines on \(X\), and then the bad set is again proper. Points of ramification of the parametrization are separately avoided.

Choose one branch of degree \(1,2\) or \(4\) at each place, possible since \(d\) is prime to three. A single extension of degree four can have as its completions there copies of that local field. Approximate separable polynomials giving the desired local étale algebras and impose Eisenstein at a further place. Weak approximation and openness of local solubility then give infinitely many suitable parameters over the enlarged field. This argument also works with any finite set of additional places.

### 4.1. The conic with a nonsplit orbit

In the last case of §3.1 write \(P\) for the monic separable cubic polynomial of the three contacts, choosing infinity away from the singular support. Let \(M=k[\xi]\), \(P(\xi)=0\), and take \(L/k\) as in (3). Assume \(LM/M\) is cyclic cubic, since otherwise the preceding argument applies. Put
\[
                  \beta=(L/k,P(t)) .
\]
The incidence surface \(Y\subset X\times\mathbf P^1\) has integral smooth generic member and a generically finite projection of degree two to \(X\). The vertical class \(\beta\) extends over a smooth proper resolution of \(Y\). Its possible residues lie over the three contacts and infinity. At infinity the pole order is three. At each contact the total space is regular, including the vertex by the nonzero derivative of the plane there. The function field of the contact component contains the field of a line, hence kills the residue. Purity gives the assertion, using a resolution unchanged over the regular locus.

The corestriction of this class to \(k(X)\) lies in \(\operatorname{Br}X\). Indeed the valuations above any prime divisor have centers on the proper resolution, and residues commute with corestriction. Pull the given Brauer–Manin tuple up from \(\mathbf Q\) to \(k\). It is orthogonal to \(\operatorname{Br}X_k\) by corestriction to \(\mathbf Q\). At each of a sufficiently large finite set \(S_0\) of places, perturb its component to a general \(x_v\) as above, preserving the evaluation of the corestriction. At all other places the corestriction evaluates trivially by spreading out. On the finite étale locus the sum of evaluations of \(\beta\) on the two branches over \(x_v\) equals the evaluation on \(X\) of its corestriction.

Let \(g_v\) be the monic degree-four polynomial of the parameters over two such general nearby choices at each \(v\), with no repeated roots and no excluded parameters. Its roots carry smooth local points of the corresponding section. The resultant formula
\[
           N_{M\otimes k_v/k_v}g_v(\xi)
             =\prod_{g_v(t_j)=0}P(t_j)
\]
and the projection formula give
\[
       \sum_{v\in S_0}\sum_{w\mid v}
            \operatorname{inv}_w(LM/M,g_v(\xi))=0 .        \tag{4}
\]
Use a generator of \(\operatorname{Gal}(LM/M)\) compatible with \(L/k\).

There is \(b_0\in M^\times\) as close as desired to these \(g_v(\xi)\), integral and a unit outside the places above \(S_0\) except for a simple zero at a single prime splitting in \(LM/M\). For clarity, choose \(b_1\) by weak approximation, take the part outside \(S_0\) of its fractional ideal, and replace that ideal by a prime in the same ray class for a modulus supported above \(S_0\) large enough for both the required precision and the conductor of \(LM/M\). Multiplying \(b_1\) by the corresponding ray-principal element gives \(b_0\). Global reciprocity and (4) ensure that this ray class acts trivially on \(LM\). Existence of the prime is the ray-class prime theorem. No simultaneous prime-values assertion enters.

Enlarge \(S_0\) beforehand to make \(P\) integral with invertible discriminant and the power basis integral away from \(S_0\). Write \(b_0=r(\xi)\) with \(\deg r<3\). Then
\[
                     g(T)=(T+a_0)P(T)+r(T)
\]
approximates all \(g_v\) by choosing \(a_0\) integral away from \(S_0\) and suitably close to the local quotients. There are infinitely many such choices. Exclude repeated roots and the finitely many forbidden parameters, which is possible because \(\gcd(r,P)=1\) and the resulting rational function is separable.

Take any irreducible factor of \(g\) of degree prime to three and a root \(t_0\). At the prescribed places solubility follows by approximation. Outside them the only risky reductions have \(P(t_0)=0\) in the residue field. They give a common residual root of \(P,g\), hence a prime of \(M\) at which \(b_0\) vanishes. That prime splits in \(LM/M\), and its residue field embeds in the residue field at the chosen branch. Thus a line is defined there and a smooth point lifts. We have one everywhere locally soluble \(C_{t_0}\) over a field of degree prime to three.

### 4.2. From the first parameter to infinitely many over a fixed field

Over the field just obtained take the smooth plane cubic
\[
                   R:\qquad w^3=P(t)/P(t_0)
\]
with origin \((t_0,1)\). It acquires a point of infinite order after an extension of degree at most two. Lines through the origin supply infinitely many points of that bounded degree and the torsion among them is finite by Northcott for the canonical height. Fix this field. By taking multiples approaching zero in the finitely many compact local groups, one can keep \(t\) as close as desired to \(t_0\) at all places of \(S_0\) and all places where \(P(t_0)\) is not a unit.

At each remaining place reducing to a contact, the parameter is integral, and its displacement from the unique lifted contact has positive valuation a multiple \(3m\) of three. This follows from the equation of \(R\) and separability of \(P\) in the residue field. In integral affine coordinates near the vertex the family has equation
\[
            G(U,V)+r\,\eta(U,V,r)=0
\]
with \(r\) the parameter displacement, \(G\) a separable binary cubic, and \(\eta(0,0,0)\) a unit by transversality. Here one can take power series or regular functions in the parameter, after excluding finitely many further primes at the outset. Divide out a uniformizer to power \(3m\) after setting \(U=\varpi^m U', V=\varpi^m V'\). The residual affine equation is a separable binary cubic equal to a nonzero constant. Its smooth projective completion has genus one, with at most three points removed. Over the remaining residue fields the Hasse bound gives a smooth affine point, which lifts. This argument works over arbitrary finite extensions at all good places. The projection of \(R\) is finite and the parameters obtained are infinite in number, so we can avoid every excluded member.

## 5. The actual class and the level-nine test

Fix \(k\supset\mu_3\), \(\zeta=\zeta_3\), \(\pi=1-\zeta\) on the CM elliptic curve, where \(\zeta(x,y)=(\zeta x,y)\). For a smooth section over a field \(K\) put \(\alpha=[C]\) and let \(v\in H^1(K,E[3])\) be the class of the nine flexes \(3P\sim\mathcal O_C(1)\). The image of \(v\) is \(\alpha\) with the convention \(g\mapsto gP-P\). For a locally soluble member \(v\) is an actual 3-Selmer class. The positive test is whether \(v\) is in the image of \(E(K)/3E(K)\). A generic section of a plane family over \(\mathbf P^1\) already supplies a point of the surface by specialization.

Here is the residual representation, including the upper-right term. Choose \(s^2=D\), \(\rho^3=-4D\), and set
\[
 T=(0,-s),\qquad Q=(\rho,(1+2\zeta)s),\qquad \pi Q=T .
\]
The last identity follows from the chord formula for \(Q-\zeta Q\), using \((1-\zeta)^2=-3\zeta\). With \(g(s)=\chi(g)s,\ g(\rho)=\zeta^{a_g}\rho\), the action in the basis \(T,Q\) is
\[
       \chi(g)\begin{pmatrix}1&-a_g\\0&1\end{pmatrix}.
\]
If the flex cocycle is \(c_g T+b_g Q\), then \(b\) is a cocycle for the sign \(\chi\) and
\[
       c_g+\chi(g)c_h-c_{gh}=a_g\chi(g)b_h.
\]
Thus the two entries are not independent scalar classes. The class of \(b T\) is that of the three cosets of \(\langle T\rangle\) on the flexes, and its image in \(H^1(K,E)\) equals \(\pi\alpha\).

Over the algebraic closure a smooth ternary cubic of \(j=0\) is projectively equivalent to a Fermat cubic. Indeed all embeddings of degree three on a given elliptic curve differ by translation and projective coordinates. Its Hessian is the coordinate triangle. The intersections with each side are flexes, forming the three cosets above. A diagonal automorphism with three distinct cube-root eigenvalues has no fixed point on the curve and is translation by an order-three point. It commutes with the order-three diagonal automorphism fixing one coordinate line pointwise. The latter has linear part \(\zeta\) or \(\zeta^{-1}\) on the Jacobian, so the translation belongs to \(E[\pi]\). This proves the coset identification by descent.

When one Hessian side is defined, take a flex on it as origin for the cocycle. Then \(b=0\) and the single class \(cT\in H^1(K,E[\pi])\) maps to \(\alpha\). It is a \(\pi\)-Kummer class of a global point if and only if \(\alpha=0\). When the triangle is ordered and \(C\) has equation
\[
                A X_1^3+B X_2^3+C_0 X_3^3=0,               \tag{5}
\]
the first mark is represented on \(X_3=0\) by \(-B/A\) in \(K^\times/K^{\times3}\), using the action multiplying \(X_1/X_2\) by \(\zeta\) to identify the kernel with \(\mu_3\). The Jacobian is \(y^2=x^3-432(AB C_0)^2\), up to sixth-power scaling, by the invariants of a diagonal cubic. Altering the side changes the lift by a point class, leaving \(\alpha\) unchanged.

**A finite sufficient criterion.** Suppose \(U\subset\Sha(E/K)[3]\) is orthogonal to \(\alpha\) under the Cassels–Tate pairing. If \(\Sha(E/K)[9]\subset U\), then \(\alpha=0\). Indeed no element can have order nine, so the whole 3-primary group is its finite 3-torsion. The pairing on that primary group is nondegenerate, since the general radical is the maximal divisible subgroup. See [Poonen–Stoll, §3](https://arxiv.org/pdf/math/9911267#page=7). This step needs no finiteness conjecture. Conversely, a negative input forces a class outside \(U\) at level nine on every member for which this orthogonality was established. The extra class need not pair nontrivially with \(\alpha\) at that same level.

## 6. Forcing the CM pairing and finite generic tests

Take the rational parameter curve from §2, with \(k\supset\mu_3\). Let \(Y\) be a smooth projective resolution of the incidence surface \((x,t)\) with \(x\in C_t\), unchanged on its smooth locus. Every fibre has a component of multiplicity one, because the original plane section was reduced and its generic component points belong to the smooth locus of the fibration. The map \(Y\to X\) is generically finite of degree \(d\), since a general \(x\) gives a degree-\(d\) equation for \(t\) with distinct roots.

For the generic fibre, the image of \(\pi\alpha\) in \(H^1(k(t),\operatorname{Pic}\bar C)\) lifts to \(\operatorname{Br}_1(C)\). To check the potential obstruction, \(H^3(k(t),\mathbf G_m)=0\). By Tsen and cohomological dimension one over \(\bar k(t)\), it suffices to compute \(H^3(k,\bar k(t)^\times)\). The quotient by \(\bar k^\times\) is the degree-zero divisor module on the line, a permutation module on the geometric affine points via rational infinity. Now \(H^3(k,\bar k^\times)=0\) and \(H^3(k',\mathbf Z)=H^2(k',\mathbf Q/\mathbf Z)=0\) for every finite \(k'/k\), by [Tate's vanishing theorem, as recalled by Ribet](https://math.berkeley.edu/~ribet/Articles/korea.pdf#page=13). Apply Shapiro and Hochschild–Serre. Spread this lift and any finite list of further generic Brauer classes over a smooth open of the base, removing finitely many additional points as needed. Compatibility of specialization with the Picard boundary follows by spreading the line bundles and cocycles, or by the relative Leray edge map.

**The zero-cycle argument.** More generally let \(B\) be a smooth proper geometrically integral parameter curve over \(k\) mapping to the dual space with a smooth generic section. Suppose the pullback \(\mathcal H\) of \(\mathcal O(1)\) has degree \(d_B>0\) prime to three. Resolve the incidence surface as before. For a large integer \(m\) prime to three take \(m\) nearby general copies of the Brauer–Manin tuple on \(X\) at each place. Pull each back over the finite étale locus of \(Y\to X\). The local cycles have degree \(md_B\), with reduced pushforward on the parameter curve, all in the class \(\mathcal H^{\otimes m}\). Use separate sufficiently general choices for the copies to keep the roots distinct. Orthogonality to the proper Brauer group of \(Y\) follows from corestriction to \(X\), as in §4.1. The tuples on \(X\) may be perturbed while preserving Brauer–Manin orthogonality, since its Brauer group modulo constants is finite. Integral choices in the required open outside finitely many places are available by the finite-field bounds for a nonempty open and smooth lifting.

Apply [Harpaz–Wittenberg, Theorems 5.1 and 6.2](https://arxiv.org/pdf/1409.0993#page=14). Take \(md_B\) at least the degree of the removed support plus \(2g(B)+2\). There are no real places. The resulting divisor on the base can be chosen as one closed point \(\theta\) in a prescribed Hilbert subset. The local cycles can be taken effective everywhere. Their projections have multiplicity one at each local factor of \(\theta\), giving actual local points over all completions of \(k(\theta)\). The resulting tuple pairs trivially with the finite list. In particular for the rational parameter and the lift above, by the homogeneous-space definition of Cassels–Tate one has
\[
             \langle\alpha_\theta,\pi\alpha_\theta\rangle_{\rm CT}=0.
\]
No assertion of surjectivity onto the full specialized Brauer group occurs here.

Under finiteness, if \(\pi\alpha_\theta\ne0\), nilpotence of \(\pi\) on 3-torsion shows that \(\alpha_\theta,\pi\alpha_\theta\) are independent. They generate an isotropic subgroup of order nine. The perfect alternating pairing on the 3-primary group implies divisibility of its order by \(9^2\), using \(|U^\perp|=|\Sha[3^\infty]|/|U|\) and \(U\subset U^\perp\). If \(\pi\alpha_\theta=0\) but \(\alpha_\theta\ne0\), the same argument gives divisibility by nine.

**Persistence on an integral subfamily in the split case.** When every singular section has a smooth point over its residue field, the pairing vanishing can also be kept on infinitely many parameters over a single enlarged number field. At a singular finite parameter \(a\) the torsor is trivial over the complete local base field by smooth lifting. Its Brauer lift is thus constant over that field, so the residues on the resolution are a common base character times the component multiplicities. At a smooth but excluded member both torsors are trivial over the strict henselization, so the residue of the lift on the geometrically integral fibre is geometrically zero and thus a character of \(k(a)\). Subtract the finite sum of corestrictions of character symbols \((\rho_a,t-a)\) to cancel these residues. Purity gives a class on the model over the affine line. This operation does not change the pairing sum at any smooth closed parameter avoiding the removed points, by global reciprocity. Choose a first \(\theta\) by the preceding argument. Over \(k(\theta)\) enlarge the finite set to include the denominators of \(\theta\) and bad reduction of the adjusted model and class. Keep \(t\) integral outside it and close to \(\theta\) inside it. Outside the set all local evaluations vanish by properness over the affine line and solubility is automatic by §4. At the finitely many remaining places smooth lifting and local constancy preserve the evaluations. In the nonsplit conic case \(b=0\) already. Indeed on \(3rs+m=0\) in (2) both mixed binary coefficients vanish, and on the other conic a translation in \(X\) removes them. Intrinsically, when \(3A'C'=(B')^2\) and \(A'\ne0\), replacing \(X\) by \(X-B'T/(3A')\) does this over the field of the plane, using coordinates before the geometric cube-root rescaling.

## 7. A stronger family with a fixed flex line and bounded field degree

This second construction benefits from the suggestion of the conductor_three agent to use the ten Sylvester edges. It avoids both a moving fivefold and the need to extract a flex line by an extension of degree three. It does not require the 3200 count.

**Claim.** For any Brauer–Manin surviving input one can give a positive answer directly or find infinitely many everywhere locally soluble diagonal plane sections over fields of degree at most **160**, prime to three, containing \(\mu_3\). The fields for different members may differ. The parameter and the coefficient \(u\) of the first mark are obtained together.

A general cubic in Sylvester form is
\[
           \sum_{i=0}^4 a_i x_i^3=0,\qquad \sum_{i=0}^4 x_i=0 .
\]
The uniqueness statement in [Dardanelli–van Geemen, §1](https://arxiv.org/pdf/math/0409322#page=2) implies that the ten pairs
\[
        U_{ij}=\{x_i=x_j=0\},\qquad r_{ij}=[e_i-e_j]
\]
are Galois stable as a set. They satisfy \(f(U_{ij},r_{ij},-)=0\). Deform any given cubic to a general one as in §2 and specialize a prime-to-three orbit of pairs by properness of the product of the Grassmannian and projective space. This gives a pair \(U,r\) over a field of degree at most ten, prime to three. It can also be found directly by enumerating the closed incidence. We have \(r\notin U\) by smoothness, \(F(r)\ne0\) unless already done, and the rank of \(B_r\) is one or two.

If that rank is one the equation is a pure cube plus a ternary cubic, since all mixed terms vanish on the polar kernel. Use a general pencil through \(r\) avoiding all Eckardt planes. All its smooth sections have a fixed flex line and diagonalize over at most a quadratic extension. The local argument of §4 can here be made over the ground field itself by taking the second center of the pencil close to a local point at every bad place and then varying the plane. Equivalently use a general pencil chosen first, with \(d=1\) in §4.

In rank two, \(U=\ker B_r\). Write \(Z\) for the coordinate of \(r\) and choose \(W\) complementing \(U\) in \(\ker f(r,r,-)\). Then
\[
         F=aZ^3+b ZW^2+G(X_1,X_2,W),\qquad ab\ne0.         \tag{6}
\]
The binary cubic \(G(X_1,X_2,0)\) is separable irreducible since otherwise there is a point of degree prime to three. In the dual plane \(\Pi_r\) of planes through \(r\) the equation \(c_4=0\) cuts a nonzero quartic. Indeed, in a plane distinct from \(W=0\) use a variable \(X\) along its intersection with \(U\), and write the binary restriction as \(A'X^3+B'X^2W+C'XW^2+D'W^3\). The equation is \(3A'C'-(B')^2=0\) by §3.1. It is nonzero as a polynomial on the plane space. After diagonalizing \(G(X_1,X_2,0)\) and rescaling, the highest coefficient in the shift \(s\) of \(Y=r'X+sW\) is \(9r's^2\) in the expression of §3.1, independently of the lower terms of \(G\).

Every smooth section on this quartic, with \(A'\ne0\) and \(H\ne\{W=0\}\), is of the form
\[
                 A'X^3+aZ^3+b ZW^2+\gamma W^3=0.          \tag{7}
\]
This follows by translating \(X\), and no cube roots of coefficients are needed. In particular the side \(X=0\) is defined. The exceptional directions \(A'=0\) are avoided on any section of degree prime to three, since its intersection with \(U\) would give a point on \(X\). The remaining binary cubic in (7) diagonalizes over at most a quadratic extension.

**Potential Eckardt contacts.** Suppose an Eckardt plane through \(r\) has vertex \(p\). Then \(Z(p)=0\) and (1) applies with \(z=r\). If \(B_r(p,-)\ne0\), its plane is \(W=0\) by (6), giving a vertex over the ground field. Otherwise \(p\in\mathbf P(U)\). The full orbit consists of the three roots of \(G(X_1,X_2,0)\). The argument of §3.1 from the Schur complement through (2) now applies without needing an initial plane quartic curve of geometric genus zero. If \(m=0\) in (2), a line component defined over a prime-to-three extension of degree at most four is available. In fact this case is a sum of separate binary cubics, and one can instead diagonalize either binary over a quadratic extension and use the rank-one pencil argument. Otherwise use either of the two conics of (2), defined after at most the quadratic extension diagonalizing \(G(X_1,X_2,0)\). The contacts are transverse and the simultaneous line field is given by (3).

**No risky contacts.** Intersect the quartic in \(\Pi_r\) with a general line, the pencil through \(r\) and another point \(z\). At the finitely many bad places choose \(z\) close to a local point of \(X\) off the lines. All planes through that point have a smooth local point, over any finite extension. In the tangent case the section is a geometrically integral singular cubic parametrized from its singularity, because there is no line through the point. Openness of having a smooth point and compactness of the plane space over each local field show that all planes through \(z\) retain local solubility for \(z\) sufficiently close. Use the finitely many isomorphism classes of local fields of degree at most four. Away from the bad places every member is locally soluble, since no Eckardt plane through \(r\) without a line in its residue field occurs. This holds after excluding finitely many primes by spreading out the finite Eckardt and line configurations. Use weak approximation and choose the line general enough to avoid the isolated excluded planes. The intersection cycle of degree four has a factor of degree prime to three even if the quartic has multiplicities. If any chosen factor is singular there is an immediate positive answer. Otherwise (7) and one further quadratic extension suffice. Varying the line avoids any finite list of previous choices.

**Sharper interpolation in the conic case.** The argument of §4.1 can use degree two instead of four. At each bad place take the two members over just one general local point. In (4) use the corresponding monic quadratic \(g_v\). Choose \(b_0\) by the ray-class argument and let \(g\) be the unique polynomial of degree at most two with \(g(\xi)=b_0\). The leading coefficient may vary. All three coefficients approximate those of \(g_v\), so the degree is two and the desired local conditions hold. Include an auxiliary good place if necessary, and choose the local parameters off any prescribed finite list. A nonintegral root at a new place reduces to infinity, which was chosen away from the contacts. A root specializing to a contact is integral there and the same common-root argument applies.

No extra quadratic extension is needed for a non-Galois line field in (3). If the binary cubic is irreducible over \(M\) and has nonsquare discriminant over \(k\), it still has nonsquare discriminant over the cubic \(M\). Its splitting field over \(M\) has group \(S_3\), meeting the ray class field in at most its quadratic subextension. Either sign on this intersection can be realized by an element fixing one of the three lines, using identity or a transposition. Chebotarev in the compositum therefore gives the ray prime with a degree-one line. In this case (4) is unnecessary. The cyclic case uses (4) exactly as before. If a line is already defined over \(M\), use the no-risk argument.

Combining the bounds gives \(10\cdot2\cdot4\cdot2=160\) in the ordinary case and \(10\cdot2\cdot2\cdot2\cdot2=160\) in the conic case. The first factor two adjoins \(\mu_3\). For this moving-field count the elliptic-curve rank extension of §4.2 is unnecessary.

**A geometric parameter for (7).** On \(\mathbf P(U)\) let \(v\) be the varying vector. The rank of \(B_v\) is at most three because \(r\) is in its radical. The quadratic in the ambient variable \(x\)
\[
              f(v,v,x)^2-F(v)f(v,x,x)                     \tag{8}
\]
has rank at most two and therefore factors into two plane forms, possibly equal, over at most a quadratic extension. Generically \(F(v)\ne0\). In the splitting \(kv\oplus\ker f(v,v,-)\), vanishing of (8) on a factor says exactly that the mixed terms with \(v\) are zero on its complement there. Thus a smooth member has \(v\) as a Hessian vertex. This gives the degree-at-most-two cover of a rational base parameterizing the marked planes, followed by at most one more quadratic cover for ordering. Alternatively, to avoid base points or degeneracies of (8), normalize any component of the plane quartic in \(\Pi_r\) of prime-to-three orbit and degree. At least one exists and admits the form (7) generically unless a positive answer already follows. Indeed a component with \(A'=0\) generically supplies a fixed point of \(X\) on \(U\) over its constant field. A singular generic member has a unique singular point varying on the component, and cutting that component by a general line gives a zero-cycle of degree prime to three on \(X\). The degree of the pullback of the plane hyperplane class on an ordered component remains prime to three. Applying §6 over that curve allows an arbitrary finite collection of generic Brauer tests and a Hilbert condition, with the resulting field degree now growing with the chosen linear system.

**Converse for the bounded-degree family.** A positive input gives a successful member even if the second center in the pencil through \(r\) is restricted to \(z\in\mathbf P^3(\mathbf Q)\). Indeed smooth cubic surfaces with a rational point in characteristic zero are unirational. Choose a general rational surface point \(x\) and take \(z=x\). The pencil meets the plane quartic in degree four and a factor has degree prime to three. Every member contains \(x\). The generality requirements are legitimate since projection from \(r\notin X\) onto the space of lines through it is finite dominant. In the cyclic case take a general plane through \(r,x\) instead. In this argument one tests the unrestricted family of plane sections before imposing any preferred ray prime or a chosen small local neighborhood. This converse does not place a bound on \(z\).

## 8. An exact single saturation and regulator criterion

Let \(K\supset\mu_3\) be the field of one ordered member (5), \(d_0=AB C_0\), \(u=-B/A\), \(E=E_{d_0}:y^2=x^3-432d_0^2\), and \(\mathcal O=\mathbf Z[\zeta]\). If \(u\) is a cube we already have a flex. Otherwise put
\[
 N=K(\sqrt[3]u),\quad G=\langle\sigma\rangle=\operatorname{Gal}(N/K),
 \quad M=E(N),\quad T_N=M_{\rm tors},\quad
 S_N=(M/T_N)^G,\qquad i=[S_N:E(K)/E(K)_{\rm tors}].
\]

**Criterion.** The marked class is genuine exactly when
\[
    E(N)[3^\infty]\ne E(K)[3^\infty]\quad\text{or}\quad i>1.           \tag{9}
\]
For independent classes of \(d_0,u\) modulo cubes, there is no 3-primary torsion growth and \(i=1\) or \(3\). In this case genuineness is equivalent to the single equality
\[
              R_N(S_N)=3^{\,r-2} R_K(E),\qquad r=\operatorname{rank}E(K),      \tag{10}
\]
where \(R_N\) uses the summed heights over \(N\) on the indicated lattice. No assumption of zero rank growth over \(N\) is used.

**Proof.** Take a generator \(T\) of the rational \(E[\pi]\) and choose the generator of \(G\) so that the marked cocycle is \(\sigma\mapsto T\). It vanishes in \(H^1(K,E)\) exactly when \(T=(\sigma-1)P\) with \(P\in M\). This follows directly from the cocycle, since the restriction to the absolute group of \(N\) is zero. The finite group \(E(N)[3^\infty]\) is an \(\mathcal O\)-module and every nonzero \(\mathcal O\)-submodule contains \(E[\pi]\). Indeed multiplying any nonzero element by an appropriate power of \(\pi\) gives a nonzero element of this order-three kernel. If torsion grows, apply this fact to \((\sigma-1)E(N)[3^\infty]\).

Otherwise the \(\pi\)-primary torsion has trivial \(G\)-action. The invariant sequence for \(T_N\to M\to M/T_N\) gives
\[
  S_N/(E(K)/E(K)_{\rm tors})
     \ \cong\ \ker\big(H^1(G,T_N)\longrightarrow H^1(G,M)\big).
\]
Here \(H^1(G,T_N)=\operatorname{Hom}(G,E(K)[3])\), since the prime-to-three torsion has zero cohomology. The kernel is an \(\mathcal O\)-submodule. It is nonzero precisely when it contains the cocycle \(\sigma\mapsto T\), as claimed.

For the independent case, the explicit residual representation in §5 gives \(K(E[3])=K(\sqrt[3]{d_0})\). Indeed \(-4D=1728d_0^2=12^3d_0^2\). Thus \(E(N)[3]=E[\pi]\). The same holds for its whole 3-primary torsion, since a point of \(\pi\)-length at least two generates, after multiplication if necessary, the full \(E[\pi^2]=E[3]\). It follows that \(i=1\) or \(3\). Finally \(i^2 R_N(S_N)=3^r R_K(E)\) by restriction of the height pairing and the determinant under a finite-index change of lattice. This proves (10).

**Fixed curve interpretation.** Let \(E_0:y^2=x^3-432\), \(L=K(\sqrt[3]{d_0})\), \(L'=LN\). The change \((x,y)\mapsto(x/(\sqrt[3]{d_0})^2,y/d_0)\) identifies \(E(K)\) with the exact \(\zeta\)-eigenlattice in \(E_0(L)\) for the generator sending \(\sqrt[3]{d_0}\) to \(\zeta\sqrt[3]{d_0}\), when \(L/K\) is cubic. In the independent case the analogous identification of \(E(N)\) uses the automorphism of \(L'\) fixing \(N\). All these fields have degree at most \(160\cdot9=1440\) for §7. The integral eigenspace must be taken before quotienting by torsion. Reversing that order can change the lattice, precisely the phenomenon in (9).

Another equivalent index in the independent case is
\[
 \big[E(K)\cap \pi E(L'):\pi E(K)\big]=9.
\]
In fact the Kummer map identifies the quotient with the subspace of \(\langle d_0,u\rangle\subset K^\times/K^{\times3}\) coming from points. It always contains the \(d_0\)-line, from dividing \(T\) by \(\pi\). Thus dimension two is precisely the required extra class.

## 9. Scope of the new manuscripts and the surviving step

The supplied [number-field BSD manuscript, leading-coefficient theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L155) uses summed heights, as in (10). Under its finiteness input the [spanning certificate in the comparison manuscript](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L30445) gives a stopping criterion for a fixed point search on each fixed abelian variety. For a fixed \(K,N\) one can also use the ordinary Kummer sequence directly. Enumerate points and compare the lengths of the quotients of the \(3^m\)- and \(3^{m+1}\)-Selmer groups by their marks. When the points span and \(m\) exceeds the two finite 3-exponents, equality occurs. Conversely equality certifies spanning, since the difference is the sum of missing rank, an index contribution and a nonnegative increase of the finite-level Tate–Shafarevich terms. Saturate the point list at three, retain torsion, and compute the invariants in (9). None of (9), (10) or the geometric constructions needs a proof of BSD. The asserted finiteness only guarantees unconditional termination of such an individual comparison if that manuscript's input is accepted.

The [Artin-twist manuscript, order theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L183) determines complex multiplicities. Rank and the rational decomposition alone do not distinguish \(i=1\) from \(i=3\). In particular, the trivial Artin factor is the base \(L\)-function, with the base regulator, and using \(R_N(S_N)\) in place of the base regulator after scaling without the index assumes the answer.

The contact theorem beginning at [line 6043](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L6043) assumes absence of the starting \(\ell\)-part of \(\Sha\), a component-number condition and full residual symplectic similitude image. Here \(E[\pi]\) is already rational and the very question concerns a possible 3-primary class. The [simultaneous nonvanishing theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L7056) is for sufficiently large primes and fixed input varieties and fields. Its conclusion cannot be substituted at three. The [simultaneous prescription theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L7996) varies an auxiliary abelian extension relative to fixed data with explicit disjointness and ramification requirements. It does not prescribe the Mordell–Weil saturation in the varying fields of §7.

The missing arithmetic assertion is now specific. On a Brauer–Manin surviving input, produce one member of the bounded-degree construction passing (9), or give a separate argument that stops negatively in all cases where no surface point exists. The marked ratio \(u\) and twist \(d_0\) must come from the same plane, and the index is an integral one. The bounded field degrees do not bound discriminants, heights, the number of members or the depth of an individual Selmer calculation. Failure of (9) on a tested collection does not yield a negative answer for \(X\).

## 10. What projection to an old scalar twist preserves

This observation concerns the pointed construction in [twist_sieve.md](../alternative-endpoints/twist_sieve.md). It identifies a restriction on the version with no new ramification, and the exact place where that restriction can fail when active primes are used. Use the split sign and \(k\supset\mu_3\).

Let \(K/k\) be a finite extension of degree \(n\) prime to three. Let \(E=E_{d_0}\) over \(k\) be as in §8 and write \(E'\) over \(K\) for the twist with parameter \(d_0 q\), \(q\in K^\times/K^{\times3}\). Put
\[
            q_*=(N_{K/k}q)^{1/n}\in k^\times/k^{\times3},
       \qquad E_*=E_{d_0 q_*}.
\]
The exponent means inversion of \(n\) modulo three. Let \(T=E[\pi]=\mathbf F_3\) with its compatible identifications on all twists. Suppose a fixed \(\beta\in H^1(k,T)\) is used as the first class. If \(\operatorname{res}\beta\) lifts to \(\operatorname{Sel}_{\pi^2}(E'/K)\), there is a global lift of \(\beta\) to \(H^1(k,E_*[\pi^2])\). More precisely this is true for any cohomological lift upstairs, with local properties as follows.

Let \(P=\mathbf F_3[\operatorname{Hom}_k(K,\bar k)]\). Restriction of scalars of the torsion sequence gives
\[
        0\longrightarrow T\otimes P\longrightarrow
        (\operatorname{Res}_{K/k}E')[\pi^2]\longrightarrow
        T\otimes P\longrightarrow0 .
\]
Pull this sequence back on the right along the diagonal \(T\to T\otimes P\), then push out on the left by normalized trace \(T\otimes P\to T\), meaning sum divided by \(n\). The resulting extension is \(E_*[\pi^2]\) with its two indicated copies of \(T\). In fact choose lifts of the generator of the quotient in all copies. The upper-right entries in §5 are the Kummer exponents of \(d_0 q\) times a common nonzero scalar. After taking the diagonal and normalized trace their cocycle is the normalized corestriction of that Kummer character. This follows also by multiplying the chosen cube roots in all the copies. It gives exactly the character for \(d_0 q_*\). By Shapiro, a cocycle lifting \(\operatorname{res}\beta\) can be chosen to project to the diagonal of the actual cocycle for \(\beta\), by subtracting a coboundary. It thus maps to a lift in the displayed pullback and pushout. Different choices of a lift of the quotient generator differ by an automorphism adding a multiple of \(\pi\), a unit preserving the Kummer subspace.

Let \(S\) contain the places above three and the bad places of \(E\). Require \(q\) locally trivial above \(S\). At these places choose local cube roots, so that the projection on lifts is just the normalized sum of local corestrictions on the Kummer sequences, up to the unit just described. This preserves local point classes. At a good place outside \(S\) where the twists at all factors are unramified, the same conclusion follows because each local Kummer condition is unramified. One detail matters here if \(K/k\) itself ramifies. For an inertia element fixing an embedding of \(K\), the cocycle component vanishes, by unramifiedness on its stabilizer. To see that the projected cocycle is unramified on all inertia, choose the local torsion frames on each inertia orbit by transport from one embedding. The inertia action is then a permutation of the frames. The restricted lift with zero quotient is a cocycle in \(T\otimes P\) on inertia, trivial on the stabilizer in each orbit. It is a coboundary by Shapiro on that orbit. The normalized sum of a coboundary to the trivial module is zero.

Consequently, if \(q\) is unramified outside \(S\), locally split above \(S\), and \(N_{K/k}q=1\) modulo cubes, then
\[
  \operatorname{res}\beta\ \text{genuine on }E'
          \quad\Longrightarrow\quad
  \beta\in\operatorname{im}\big(\operatorname{Sel}_{\pi^2}(E/k)
                                    \to\operatorname{Sel}_\pi(E/k)\big).
\]
The implication uses the \(\pi^2\)-Kummer of the actual point upstairs. In particular a nonzero first Cassels–Tate pairing on the old class obstructs every such unit specialization, even if new Selmer directions arise over \(K\).

**Active places.** Suppose \(v\notin S\) has a single changing completion \(w_*\) with \(K_{w_*}=k_v\), \(q_{w_*}\) ramified, and all other \(q_w\) unramified. Assume \(\beta_v=0\). At \(v\) the local lift can be written as the image of classes \(c_w\in H^1(K_w,T)\) via the left-hand term. They can be taken in the corresponding \(\pi\)-Kummer lines. Indeed the local point whose \(\pi^2\)-class was chosen is itself a \(\pi\)-multiple, and changing a left-hand representative adds only a torsion Kummer class. A precise justification for the pullback representatives is that the kernel of \(H^1(k_v,T\otimes P)\to H^1(k_v,(\operatorname{Res} E')[\pi^2])\) is the image of \(H^0(k_v,T\otimes P)\), which gives exactly these torsion classes. The normalized sum lies in the desired local \(\pi^2\)-Kummer image if and only if
\[
         n^{-1}\sum_{w\mid v}\operatorname{Cor}_{K_w/k_v}c_w
                 \in L_v(E_*),
\]
where \(L_v\) is the \(\pi\)-Kummer line. The chosen global pullback determines the representatives here, and one cannot freely alter the different components independently after fixing it. The distinguished line is generated by the torsion character for \(d_0q_{w_*}\), as it is ramified and the local Kummer image has dimension one. The other lines are unramified. Their normalized sum need not lie in the line for \(d_0 q_*\).

A sufficient local hypothesis is that all \(w\ne w_*\) have ramification index divisible by three. Corestriction on an unramified character multiplies its Frobenius value by the ramification index, so all their contributions vanish and \(n\equiv1\bmod3\). This condition is not provided by an ordinary single simple intersection. In general the displayed local discrepancies give an element of the sum of \(H^1(k_v,T)/L_v(E_*)\) over the active places, extended by zero at all other places. It can be removed by a global \(H^1(k,T)\) correction precisely when it pairs trivially with the dual Selmer space by Poitou–Tate. The existence of such a lift still only treats the first higher descent.

## 11. Degree sixteen over a rational centre

This improves §7 by controlling only equianharmonic sections. The rank-two polar argument and the original ordered incidence are due to the [conductor_three note, §2](conductor_three.md). The refinements here are the rational centre, the degree-eight marked fibre, deformation on its ordered cover, and the lower-degree test in §14. For the rest of this note \(F_{\rm cub}\) denotes the input polynomial when the notation \(F\) is used for a field.

**Theorem.** Suppose the surface Brauer–Manin set survives. After the elementary positive exits described below, if \(X\) is not geometrically cyclic, there are infinitely many rational centres \(z\) such that the following hold.

1. Every smooth plane section through \(z\) with \(c_4=0\) is locally soluble at every place over any field of definition.
2. The marked incidence below over \(z\) is one field \(F\) of degree eight. Ordering its two remaining vertices gives one field \(K\) of degree sixteen, and \(K\) may be required to be disjoint from any specified finite extension of \(\mathbf Q\). Thus the resulting diagonal cubic over \(K\) keeps the quadratic descent from \(K(\zeta_3)\).
3. The local controls in §13 can be imposed simultaneously. In particular the field of a flex on the distinguished line can be required to have degree three over \(F\), with the exact saturation test of §14.

For a geometrically cyclic surface a rank-one polar vertex has field degree at most four prime to three. In fact a rank-one polar splits off a pure cube, and any further such vertex splits the residual ternary cubic again. A separable binary cubic diagonalizes geometrically, so there is either a unique vertex or the four vertices of a diagonal cubic. Take a general pencil through one vertex over its field, avoiding all Eckardt planes. Its members are a cube plus a binary cubic, hence admit a distinguished line, and §4 with \(d=1\) gives infinitely many locally soluble members over that same field. One quadratic extension suffices to order the other two vertices. This gives degree at most eight before adjoining \(\zeta_3\), with no claim of arbitrary disjointness of the original vertex field.

### 11.1. The exceptional planes that matter

A smooth plane cubic always has a point over a finite field. At the remaining primes of good reduction, a reduced singular cubic with \(c_4=0\) has a smooth residue point over its field of definition unless it is an Eckardt plane without a rational line. This follows from §2 and also holds over every finite residue extension. The rank-zero case of the second fundamental form and the 27 lines are finite configurations in characteristic zero, so after excluding finitely many small and bad primes there are no additional Eckardt planes and the line permutations specialize without collision.

Use [Dolgachev–Duncan, Lemma 13.2 and Table 5](https://arxiv.org/pdf/1712.01167#page=69). An orbit of Eckardt points of size prime to three gives an immediate positive answer. In characteristic zero the configurations of size nine and eighteen are geometrically cyclic. In the remaining noncyclic cases only the configurations of size zero, three or six need attention. In the six-point configuration the six points occur in pairs on three lines of \(X\) in the plane they span, with each point belonging to just one of these three lines. This follows from the proof of the same lemma. No other line can contain two of the points, since both lie in that plane. Consequently each vertex has a line defined over its field of definition.

In the three-point case we may assume the vertices form a single cubic orbit. Their tangent forms are linearly independent. Otherwise the three tangent planes are contained in a pencil whose axis is rational. If the axis is on \(X\) or its degree-three intersection is not an irreducible cubic orbit, a positive answer follows. Otherwise the three base points are distinct and none is a vertex, since a line through an Eckardt vertex in its tangent plane either lies on the surface or meets it only at that vertex. Each base point then belongs to a distinct surface line in each of the three planes. The lines through one base point are distinct since otherwise the common line is the axis. The three base points would be three additional Eckardt points.

Thus at most one orbit is risky. Its tangent equation \(H\) has coefficients in a cubic field \(M\), and
\[
                      H:\mathbf Q^4\longrightarrow M
\]
is onto. This follows by extending scalars, where its three rows are the conjugate independent forms. The three lines in this plane are either already safe, or their permutation group over \(M\) is cyclic of order three or \(S_3\).

### 11.2. Local prescriptions and one linear ray condition

Choose a sufficiently large finite set \(S\) of primes, including all denominators of \(H\) and of a rational right inverse, all stated bad primes and the ramification of the fields of the configurations. At each such prime take \(z\) close to a general member \(x_p\) of the given Brauer–Manin tuple, off the surface lines. Perturbing within the tuple's Brauer evaluations is possible by finiteness modulo constants and local constancy. All planes through such nearby centres are locally soluble. For bounded local degrees this follows from the compactness argument in §7. For the assertion with no degree bound, use the following uniform version. Over the algebraic closure of the local field the family of planes through \(x_p\) can have no singularity at \(x_p\) except at the single tangent plane. In the tangent plane there is a smooth rational local point \(y_p\) of its integral nodal or cuspidal section. In a fixed small neighbourhood of that plane use \(y_p\) and a fixed invertible Jacobian minor. Outside that neighbourhood normalize the plane form to maximum coefficient norm one. Its value at \(x_p\) is uniformly small if it vanishes at \(z\), and its exterior product with the fixed surface gradient is bounded away from zero by the distance from the tangent plane. Some two-variable Jacobian minor therefore has a uniform lower bound. Hensel's inequality for those two variables, with the absolute value extended from \(\mathbf Q_p\), gives a point independently of the extension degree. At infinity every real plane cubic has a point by odd degree.

At finitely many additional sufficiently large primes the centre may instead satisfy any prescribed open local conditions whose reductions avoid the risky planes. In the cyclic line case let \(\chi\) be the order-three character over \(M\) and \(\rho=\operatorname{Cor}_{M/\mathbf Q}\chi\). We can arrange, for chosen representatives \(z_p\), that
\[
               \sum_{p\in S}\sum_{w\mid p}
                  \operatorname{inv}_w(\chi,H(z_p))=0.       \tag{11}
\]
Include the auxiliary primes in \(S\), with integral primitive representatives there. Their terms vanish because the values are unramified units. If \(\rho=0\), take a general rational linear form \(T_0\) and the class \(\operatorname{Cor}_{M/\mathbf Q}(\chi,H/T_0)\) on \(X\). At the numerator divisors the line stabilizer kills the character, and the denominator residue is zero by the projection formula. By purity this is a proper Brauer class. Include its bad places in the original \(S\). The given orthogonality and local continuity give (11), since the \(T_0\) contribution vanishes. If \(\rho\ne0\), add a good prime with nonzero Frobenius under \(\rho\) and take an integral primitive centre avoiding the contact planes there. Scaling its representative by a suitable power of the prime achieves (11) while leaving the projective condition unchanged.

By the ray argument in §4.1 choose \(b\in M^\times\) approximating \(H(z_p)\) at all the finite controls, with ideal outside them one degree-one prime whose Frobenius fixes a line. For the cyclic case use (11). For \(S_3\) the intersection with the ray field is at most quadratic and both signs can be realized by elements fixing a line. Degree-one primes suffice by Chebotarev, since higher-degree primes over \(\mathbf Q\) have sublinear counting function in the norm bound. A right inverse to \(H\), followed by approximation in its kernel, gives \(z\in\mathbf Q^4\) with \(H(z)=b\) and the required approximations, integral outside the controls. The projective reductions there are defined even at the new prime, because the other primes of the cubic field above the same unramified rational prime have unit values. Only that one geometric tangent plane can meet the reduction of \(z\), and there it has a rational line. Thus all the equianharmonic sections satisfy assertion 1. If there is no risky orbit one uses ordinary approximation throughout.

### 11.3. Forcing a Hilbert condition

In the previous argument a prescribed Hilbert condition from a finite étale cover of an open in centre space may be imposed by finitely many of the additional congruences. Here are details that account for the ray restriction. Pass to the Galois closure and include the desired constant extension. For each conjugacy class in the arithmetic group choose a separate sufficiently large prime with its prescribed image in the constant group. Over the reduced open, finite-field Chebotarev gives a residue centre realizing that class. Equivalently twist the corresponding geometric component by the chosen element and use the Lang–Weil bound on that twist. The base open is shrunk to avoid all contact planes and any specified proper closed sets. The chosen congruence has zero contribution to (11). Every specialization satisfying all congruences has a subgroup meeting every conjugacy class. It must be the full group, since a proper subgroup misses a derangement on its coset space. Applied to the geometrically integral cover of §12 this gives connectedness even after the prescribed constant extension. Excluding finitely many more centres gives infinitely many choices.

## 12. Irreducibility and the degree count

Assume \(X\) is geometrically noncyclic. The following verifies the geometric input of §11, including the locus where an apparent extra component could arise. Work over the algebraic closure for geometric claims.

**The Hessian.** Put \(\mathcal D=\{\det B_v=0\}\). The gradient morphism of the smooth cubic is finite, since it pulls back \(\mathcal O(1)\) to \(\mathcal O(2)\). Generic separability implies the determinant is a nonzero quartic. There is no rank-one polar by noncyclicity. We reproduce a verification of the finiteness of the rank-two locus from [conductor_three, §2](conductor_three.md).

A pencil all of whose polars have rank two is impossible. Write two generators as \(ab,cd\) in terms of linear factors. If the factors span four dimensions the sum has rank four. If they span two the binary determinant has a root of rank at most one. In dimension three the ternary determinant being identically zero implies by differentiating at each end that each conic contains the singular point of the other. Thus one factor from each generator lies in the intersection of their two-dimensional spans, giving a common factor. Write \(B_w=\ell m_w\) in quadratic notation on a vector pencil \(U\). For \(0\ne v\in U\cap\ker\ell\), symmetry of the polar and independence of \(\ell,m_v\) force \(\ell(w)=0\) for every \(w\in U\). Then \(f(w,w,-)\) is always a multiple of \(\ell\) by a binary quadratic scalar, vanishing somewhere, contrary to smoothness.

If a curve of such polars existed, take a general \(v\) on it, its nonzero projective tangent \(v'\), and \(U=\ker B_v\). The first-order rank condition gives \(f(v',U,U)=0\). Thus the kernel of \(\operatorname{Sym}^2U\to(\bar k^4)^\vee\) contains a nonzero element. It contains no square by smoothness, so is one-dimensional and generated by \(u_1u_2\) with \(u_1,u_2\) independent. The vectors \(v,u_1,u_2\) are independent and pairwise polar, and each has polar rank two. On \(X\) such a vertex is an Eckardt point, of which there are finitely many. If either \(u_i\) were fixed on a component of the choice cover the curve would lie in its polar kernel line, already excluded. Thus take all three off \(X\). Complete them to a basis and translate the last basis vector to remove the \(x_i^2t\) terms. The form is
\[
             \sum_{i=1}^3 a_i x_i^3+t^2\sum_{i=1}^3 b_i x_i+c t^3
\]
with \(a_i b_i\ne0\), since a zero \(b_i\) gives a rank-one polar. Near the first vertex the polar at \((1,u,w,t)\) has an invertible principal block in coordinates 1 and 4, with the last diagonal entry of its inverse nonzero. The Schur complement in coordinates 2 and 3 has off-diagonal entry that is a unit times \(b_2 b_3t^2\). Rank two forces \(t=0\), hence \(u=w=0\) by the diagonal entries. This contradicts the curve.

At a rank-three vertex with polar radical \(r\), differentiating the determinant gives a nonzero multiple of \(f(r,r,-)\). Hence \(\mathcal D\) is smooth outside finitely many points and geometrically integral.

**The parabolic curve.** The intersection \(P=\mathcal D\cap X\) is smooth at every rank-three point \(v\). Indeed its two normal forms are \(f(v,v,-),f(r,r,-)\). If proportional, the vanishing \(f(v,r,-)=0\) gives a singular point in their span by taking a nonzero linear combination whose squared coefficients cancel. Here \(v,r\) are independent by smoothness. At an Eckardt point the curve has an ordinary node. For this, write the vertex as \([1:0:0:0]\), the tangent plane as \(t=0\), and after a linear shift write the equation as
\[
                    x^2t+g(y,z)+t\,Q(y,z,t)=0
\]
with \(g\) separable binary cubic. On the surface near that point \(t\) has order at least three in \(y,z\). The polar determinant has leading quadratic term a nonzero multiple of the binary Hessian determinant of \(g\), a pair of distinct lines. This follows by taking the Schur complement of the invertible \(x,t\) polar block.

No line of \(X\) is a component of \(P\). On such a line the Gauss map into the pencil of planes through it is given by two quadratics with no common zero. A degenerate second fundamental form there makes the direction of the line its radical, since the form vanishes on that direction. This forces a zero of the derivative of that degree-two map and cannot happen identically. Consequently \(P\) is a reduced curve, with at most six nodes in the cases remaining after §11. If it had two or more components take one \(D\) of least hyperplane degree \(e\), so \(2\le e\le6\). Write \(H_X\) for the hyperplane class. By the Hodge index theorem
\[
           D\cdot(4H_X-D)\ \ge\ 4e-e^2/3\ >6.
\]
This contradicts the nodal description, so \(P\) is geometrically integral. Its general point is off the lines and gives an ordinary cuspidal tangent section. In particular such points exist in the reduction at every sufficiently large prime by the finite-field bound on the normalization.

**The two double covers.** For general \(v\in\mathcal D\) with \(F_{\rm cub}(v)\ne0\), the quotient \(v^\perp/\ker B_v\) is a nonsingular binary quadratic space. Its two isotropic lines lift to two choices of a vector plane \(U\subset v^\perp\) containing the radical. The projective plane \(H=\mathbf P(kv+U)\) cuts a pure cube plus a binary cubic. The first double cover of \(\mathcal D\) amounts to adjoining the square root of
\[
                  -F_{\rm cub}(v)\det B'_v ,
\]
where \(B'_v\) is the ternary form modulo the radical in any rational frame. At the generic point of \(P\) choose a regular frame with unit determinant. There \(F_{\rm cub}\) has order one, so this double cover is geometrically integral.

The generic section in this incidence is smooth. Singular sections of the indicated shape are cusps or concurrent triples. A cuspidal plane is specified by a point of the parabolic curve and has a unique rank-one polar vertex off the curve, as seen from \(x^3+y^2w\). A concurrent triple has at most a one-dimensional locus of such vertices and there are only finitely many such planes. Thus singular sections cannot exhaust the surface of choices. Every smooth \(j=0\) plane comes from choosing one of the three vertices of its Hessian triangle. A rank-one polar for the restricted ternary form has ambient rank at most three, and ambient rank-two vertices off \(X\) determine just one plane, the span of the vertex and its polar radical. They contribute only finitely many planes. In addition the singular \(j=0\) planes have dimension at most one. For the line plus tangent conic case use that in the pencil through each of the 27 lines the two intersections with the residual conic coalesce only over the branch values of the degree-two Gauss map along that line. Hence the surface \(S\) of §2 has just one geometric component.

The second double cover orders the remaining two vertices. At the ordinary cusp a basis can be chosen so the section is \(x^3+y^2w\). Indeed a cubic with a unique double tangent at the cusp has equation \(y^2w+f_3(x,y)\), with nonzero \(x^3\) coefficient. A translation of \(x\), then of \(w\), and rescaling give the assertion without extracting cube roots. Generically its surviving off-curve vertex has rank-three ambient polar because the exceptional rank-two choices are finite. A local deformation chart up to coordinate change is
\[
                   x^3+y^2 w+p xw^2+q w^3 .               \tag{12}
\]
For precision, the quotient of ternary cubics by the tangent space of coordinate changes at this cusp has basis \(xw^2,w^3\), as is seen from the partial derivatives. Varying the plane multiplies its transverse derivative by arbitrary linear forms, surjecting onto this quotient since the transverse derivative is nonzero at the cusp. The implicit-function or étale Jacobian criterion therefore supplies \(p,q\) as independent parameters, with one further parameter. The equianharmonic equation is \(p=0\) by the Weierstrass invariant. This also proves generic reducedness of \(S\). The vertex \([1:0:0]\) on that chart is a branch of the first incidence over the equianharmonic plane space, and ordering the other two vertices adjoins a square root of \(3q\) by the binary Hessian. A rational splitting would pull back to this dominant chart, impossible by the valuation at \(q=0\). Thus the fully ordered surface is geometrically integral.

**The degree over \(z\).** Instead of an auxiliary plane in vertex space, require the chosen centre \(z\) to lie on the complementary Hessian side \(\mathbf P(U)\). For a fixed \(z\) this gives the three equations in \(\mathbf P^3_v\)
\[
              \det B_v=0,\qquad f(v,v,z)=0,\qquad f(v,z,z)=0.           \tag{13}
\]
For rank three and \(F_{\rm cub}(v)\ne0\), the last two conditions describe exactly the two lines through the polar radical in \(\mathbf P(v^\perp)\). Away from the radical, \(z\) determines the chosen line and therefore \(H\). Rank-two vertices are finite and their exceptional centres have dimension at most two. At rank-three \(v\in P\), the form on \(v^\perp\) has rank one, giving a line of centres, so these also sweep out dimension at most two. The radical centres and the centres associated with a singular plane likewise sweep out dimension at most two. None occurs over general \(z\).

On the remaining open the incidence is an open in a projective-line bundle over the first double cover. It has dimension three and is geometrically integral. The three positive-degree equations (13) always have a common geometric zero. Therefore the incidence dominates centre space and its general fibre is finite. The equations agree scheme-theoretically there with the incidence, since the two isotropic lines are distinct and \(z\) is off their intersection. Bézout gives degree \(4\cdot2\cdot1=8\), and characteristic zero gives generic étaleness. Ordering doubles this to a geometrically integral cover of degree sixteen by the same projective-line bundle argument. This verifies the cover needed in §11.3.

## 13. Local control and independence of the two Kummer classes

In this section the distinguished vertex is the first one. In the notation of (5) write \(A\) for its coefficient and \(B,C_0\) for the two other coefficients, using conjugate vectors for the latter. The involution \(\tau\) of the ordered field \(K/F\) fixes \(A\) and interchanges \(B,C_0\). Use the classes
\[
       d=AB C_0,\qquad u=-B/A,\qquad w=-C_0/B.
\]
Then \(u\,\tau u=d/A^3\), \(\tau w=w^{-1}\) and \(w/u=d/B^3\). The ratio for the actual \(F\)-defined side is \(w\). The ratio \(u\) in §5 uses another side and differs by a torsion Kummer class, up to the choice of kernel generator. Over \(K(\zeta_3)\) both tests are equivalent. Over \(F\) one must use the \(F\)-defined side. This convention also specifies which cubic extension occurs in §14.

### 13.1. Cusp valuations

In (12) set \(p=0,\ s^2=3q\) and write \(y=s(Y_2-Y_3),\ w_{\rm coord}=Y_2+Y_3\), where \(w_{\rm coord}\) denotes the last coordinate of that equation. The diagonal coefficients are \(1,4q,4q\). Changing the three representative vertices by scalars and the entire defining equation by a scalar does not change any of \(d,u,w\) modulo cubes. At \(s=0\) the valuation vectors modulo three are therefore
\[
 \begin{array}{c|ccc}
 \text{coefficient of the surviving vertex}&v(d)&v(u)&v(w)\\ \hline
 A&1&2&0\\
 B&1&1&2\\
 C_0&1&0&1 .
 \end{array}                                                    \tag{14}
\]
All three choices use the same geometrically integral ordered surface. These computations can be made on the local ordered charts, which map dominantly to it. A cube in the function field stays a cube on each such chart. The two classes \(d,w\), equivalently \(d,u\), are thus independent modulo cubes geometrically, including after the complementary line is added to the incidence.

For every sufficiently large prime \(\ell\) the parabolic curve has a smooth residue point off all surface lines with a cusp and the chart properties of §12. The point may be chosen outside any fixed exceptional finite set, by geometric integrality and the finite-field bound. Lift it over \(\mathbf Q_\ell\). The cusp normal form and the parameter chart work over that field. The coordinate changes and the implicit-function chart can be taken integral with invertible relevant Jacobian minors after choosing a good reduction point. For each required role of the surviving vertex take \(s\) of sufficiently large valuation \(m\equiv1\bmod 3\) and put \(q=s^2/3\). In the ordered incidence choose \(z\) general on the side complementary to the distinguished vertex. The limiting complementary lines all contain the cusp. The cusp is off the 27 lines, hence off every Eckardt plane, so the reduction of \(z\) may avoid all the contact planes. Indeed each limiting line has only finitely many intersections with them. When the two converging vertices span the complementary line, take a basis of that line regular at the limit, rather than using dependent limiting representatives.

These choices contain a nonempty local open on the smooth ordered incidence. The deformation chart has two independent parameters on the equianharmonic surface, and \(z\) adds one more. Thus they can avoid the proper closed exceptional locus of the generically étale projection (13). The local inverse function theorem gives a nonempty open of rational centres realizing the prescription at a degree-one completion of \(K\). In the last two rows of (14) the involution \(\tau\) gives the other row at the conjugate completion over the same place of \(F\). These are two distinct places. The marked and ordered branches are both local rational and the orderings are different.

It follows that one auxiliary prime in either of the last two rows suffices to make the two global Kummer characters independent. In fact
\[
   K(\zeta_3,\sqrt[3]d,\sqrt[3]w)/K(\zeta_3)
\]
has group \(C_3^2\) generated by the inertia at the two places, since the two rows restricted to \(d,w\) are independent and the cyclotomic quadratic step is unramified there. It is linearly disjoint over \(K(\zeta_3)\) from any Galois extension unramified at these places, including the entire \(3\)-power torsion field of \(E_0:y^2=x^3-432\). This last statement uses good reduction of \(E_0\) away from two and three.

At any finite list of other sufficiently large primes \(\ell\equiv1\bmod3\), one can prescribe both unramified cube classes freely at a selected split ordered completion. On an open of the ordered incidence the two cube roots form a geometrically integral étale cover by (14). Over the residue field containing \(\mu_3\), finite-field Chebotarev realizes every pair of Frobenius values on this open, again away from all risky centre reductions. Lift in the étale locus. Alternatively at ramified primes of that congruence type the table gives \(w\in\{1,d,d^{-1}\}\) modulo local cubes, according to the row. Varying the valuation and unit of \(s\) prescribes any \(d\) of valuation prime to three, since \(d\equiv 16s^4/9\) modulo cubes. The listed relations then follow from the explicit coefficients. These are local choices at specified completions, not a restriction on the entire new support.

### 13.2. The two local isogeny conditions at primes congruent to two

Write \(T\) for the distinguished direction on the actual Jacobian \(E/F\) and \(\phi:E\to E/T\) for the isogeny over \(F\). The character on \(T\) is the sign of the three flexes on the distinguished side. Indeed their permutation action is affine on the three elements of the torsor, and the linear part is the sign. In a diagonalizing quadratic field its character is cyclotomic, and over \(F\) it is the product of the cyclotomic character and the ordering character. This also follows from the binary discriminant, whose squareclass is \(-3\) times that of the ordering extension.

Let \(\ell\equiv2\bmod3\) be sufficiently large. We can force, at a selected completion \(F_v=\mathbf Q_\ell\), either of the following local conditions.

* With a rational ordering use \(s\) as above in either nonsurviving distinguished-vertex row. Then \(T=\mu_3\), the local \(\phi\)-Kummer space is all of \(H^1(\mathbf Q_\ell,\mu_3)\), and the mark there is nonzero. The local dual Kummer space is zero.
* Keep the surviving vertex distinguished. Use \(q\) of sufficiently large even valuation \(2m\), \(3\nmid m\), with \(3q\) a nonsquare unit times a square. Work on the marked incidence before ordering. The surviving vertex and its complementary line are rational, the ordering quadratic is unramified and nonsplit, and the same local openness argument applies. Here \(T\) is constant, the local \(\phi\)-Kummer space is zero and the dual one is full. The mark vanishes, already seen from the rational flex \(w_{\rm coord}=0\) on that side.

For verification, after adjoining the ordering and \(\zeta_3\), the nonzero valuation of \(d\) modulo three gives \(E[3]\) invariants exactly the direction \(T\), by the matrix in §5. There is no higher 3-primary torsion over this completion, by the \(\pi\)-length argument in §8. The quotient curve becomes isomorphic to the same CM curve over that completion by \(\pi\), with its dual direction \(T^\vee\). Therefore over \(\mathbf Q_\ell\) the two 3-primary torsion groups are exactly the rational parts of these respective directions. Away from three the cokernel size of an isogeny of degree three is computed on the 3-primary torsion subgroups, by passing through the open pro-\(\ell\) formal group. The source 3-primary torsion here is precisely its rational kernel, so the image size in cohomology is the order of the rational dual direction. The two \(H^1\) spaces each have dimension one, by local duality or Kummer theory. This proves both assertions.

All finitely many such prescriptions at distinct sufficiently large primes are compatible with §§11–12. One may impose a compatible Frobenius condition in any fixed finite Galois extension when selecting those primes. This does not by itself control other places of \(F\) above them or the places dividing coefficients after specialization.

## 14. The saturation criterion over degrees eight and twenty-four

Use the specialization of §§11–13, including the auxiliary cusp prescription and disjointness from \(\mathbf Q(\zeta_3)\). Let \(E/F\) now denote the Jacobian of the marked plane cubic over its degree-eight field, before ordering. Let \(N/F\) be the field of a single flex on the distinguished line, and \(M/F\) its Galois closure. Put \(L=K(\zeta_3)\).

Over \(L\) the flexes on that line split upon adjoining \(\sqrt[3]w\). Thus they form a transitive triple over \(F\). Their sign character is nontrivial, being the product of the two independent quadratic characters of \(K/F\) and \(F(\zeta_3)/F\). Consequently
\[
  [N:\mathbf Q]=24,\qquad \operatorname{Gal}(M/F)=S_3,\qquad
  ML=L(\sqrt[3]w).
\]
Also \(L(E[3])=L(\sqrt[3]d)\) by §8. Independence of \(d,w\) over \(L\) implies that \(E(ML)[3]\) equals the direction \(T\), and its entire 3-primary torsion equals \(T\). The flex differences lie in \(E(M)\), so \(E(M)[3^\infty]=T\). A transposition acts by negation on \(T\), hence \(E(N)[3^\infty]=0\).

Write \(E(D)_{\rm f}\) for the points modulo torsion over a field \(D\), and define the saturated sublattice
\[
       S_N=E(N)_{\rm f}\cap(E(F)\otimes\mathbf Q),
       \qquad i=[S_N:E(F)_{\rm f}]
\]
inside \(E(N)\otimes\mathbf Q\). The exact criterion is
\[
 \begin{aligned}
 C(F)\ne\varnothing
 &\quad\Longleftrightarrow\quad i=3\\
 &\quad\Longleftrightarrow\quad
       \exists P\in E(N)\setminus E(F)\ \text{with }3P\in E(F)\\
 &\quad\Longleftrightarrow\quad
       R_N(S_N)=3^{\,\operatorname{rank}E(F)-2}R_F(E).
 \end{aligned}                                                     \tag{15}
\]
There is no restriction on rank growth in \(N/F\).

Indeed the field trace of a representative of any element of \(S_N\) is three times that element modulo torsion. Subtracting an element of \(E(N)_{\rm tors}\) makes its triple belong to \(E(F)\), since multiplication by three is invertible on that finite torsion group. Such a representative \(P\) gives a cocycle \(g\mapsto gP-P\) in \(T\) for \(G=\operatorname{Gal}(M/F)\). The induced map
\[
                    S_N/E(F)_{\rm f}\ \longrightarrow H^1(G,T)
\]
is well defined. Two corrected representatives differing by torsion differ by a torsion point whose triple is rational over \(F\), hence by a rational torsion point. If the cocycle is a coboundary, subtract a point of \(T\) to make \(P\) rational. That point is then in \(E(N)[3]=0\), proving injectivity.

Now \(H^1(S_3,T)\) has dimension one. Restriction to the alternating subgroup identifies it with the invariant homomorphisms \(C_3\to T\), all of which are invariant since conjugation inverts both factors. The flex cocycle is a generator by transitivity. Every nonzero image of the injection is thus a nonzero multiple of the flex class, and maps to zero in \(H^1(F,E)\) by its construction from \(P\). This implies \(C(F)\ne\varnothing\). Conversely if \(x\in C(F)\) and \(y\) is the chosen flex over \(N\), take \(P=y-x\). Its triple is rational by the flex divisor relation, and \(P\) is not rational. The determinant relation follows from the same scaling as (10).

Formula (15) uses the Mordell–Weil lattice after saturation. Using the uncorrected lattice of \(F\)-points would miss the factor nine. The new rank and leading-term assertions apply separately to these number fields, and the finiteness input gives the individual stopping argument of §9. No uniform bound on searching for an index-three specialization follows from them. The local rows in §13 can be prescribed in arbitrarily large finite sets, but do not prescribe the integral index in (15).

## 15. A fixed curve of locally soluble specializations

The centre can move in a single rational affine line, with the field degrees of §11 attained in one arithmetic progression. The ordered cover and its two-character Kummer cover can both be kept geometrically integral over this line. Section 17 strengthens the last assertion to the simultaneous conjugate characters.

If no orbit is risky, take a general rational line of centres. Pulling the covers back to a general line preserves geometric integrality by two applications of Bertini irreducibility, since the maps are dominant and generically finite. We treat the case of one risky orbit in detail. For this case let \(r\) span the one-dimensional kernel of \(H:\mathbf Q^4\to M\) of §11.1. We may assume \(F_{\rm cub}(r)\ne0\). Then \(B_r\) has rank two. Indeed the argument of §3.1 using (1) depends only on the three independent tangent forms, their common point \(r\) and the absence of a line over the vertex field. The nonzero-\(\lambda_i\) case gives a line. If the \(\lambda_i\) vanish, the three vertices belong to the kernel of \(B_r\), forcing rank at most two. Rank one is excluded here.

Write \(T\) for the marked surface of plane sections of §12 in this section and the next two, and \(T^{\rm ord}\) for its ordered double cover. On \(T\) project the complementary side \(\ell\) from \(r\) to a line of the projected plane \(\mathbf P^2\), thus defining
\[
                   T\dashrightarrow(\mathbf P^2)^\vee.
\]
This map is dominant. To check it, work at a general ordered diagonal section \(h\) with coordinates \(X_1,X_2,X_3\), distinguished vertex 1 and transverse vector \(r\). Such a section avoids \(r\) because the equianharmonic surface is an integral quartic, by §12. Write
\[
  F_{\rm cub}=\sum a_iX_i^3+3t Q(X)+O(t^2),\qquad
  Q(X)=\sum_{i,j} q_{ij}X_iX_j,\qquad (q_{ij})=B_r|_h .
\]
An infinitesimal variation \(t=\epsilon\sum\lambda_i X_i\) stays equianharmonic exactly when
\[
             q_{23}\lambda_1+q_{13}\lambda_2+q_{12}\lambda_3=0.       \tag{16}
\]
Indeed infinitesimal coordinate changes of the diagonal form span precisely the nine cubic monomials other than \(X_1X_2X_3\). They are independent since each \(a_i\ne0\). The projected side at first order has equation
\[
 X_1+\frac{\epsilon}{a_1}\sum_{j=2,3}
                  (q_{11}\lambda_j+2q_{1j}\lambda_1)X_j=0.
\]
These two coefficients come from the \(X_1^2 X_j\) terms. Up to sign and a nonzero scalar the determinant of these two rows and (16) is
\[
                       q_{11}(q_{11} q_{23}-4q_{12}q_{13}).
\]
All \(q_{ii}\) are generically nonzero since each vertex ranges densely over the integral Hessian quartic, which is not contained in the quadric \(B_r\). All mixed entries are generically nonzero as well. A generic vanishing would imply the vanishing of all three by symmetry on the integral ordered cover. This would give ambient polar rank at most two at each vertex, contradicting §12. If the displayed determinant vanished identically, all three relabelled equalities \(q_{ii}q_{jk}=4q_{ij}q_{ik}\) would hold. But these give \(\det Q=54q_{12}q_{13}q_{23}\ne0\), contrary to rank two. This proves dominance.

For a general direction \(y\in\mathbf P^2\), the line \(L_y\) through \(r\) meets \(\ell\) away from \(r\) exactly when its projected line passes through \(y\), on the open where \(r\notin\ell\). The point of intersection is then unique. The omitted sides containing \(r\) vary in at most one dimension and thus cannot equal \(L_y\) for general \(y\). Apply Bertini irreducibility to the pullback of a general line of \((\mathbf P^2)^\vee\), first on \(T\), then on \(T^{\rm ord}\) and the finite cover adjoining \(\sqrt[3]d,\sqrt[3]w\) there. One may use a projective resolution of each map and then restrict to the open. The dominances just proved apply to all three. This proves geometric integrality on a general \(L_y\), on the finite étale locus over centre space. The locus contains the generic point of the general \(L_y\), so all three degrees are unchanged.

Now choose \(z_0\) by §11 so that its direction \(y\) lies in this good open of the projected plane. One can impose this by one extra good residue condition. Put
\[
                            z(t)=z_0+t r .
\]
Scale \(r\) to be integral and include any denominator primes among the local controls. For all integers \(t\) in a sufficiently small congruence neighbourhood of zero the imposed local conditions remain true. At the other primes \(H(z(t))=H(z_0)\), so precisely the same ray argument applies, with no new contacts. In the case of no risky orbit choose the line and its integral direction jointly with the prescribed initial point by weak approximation in the space of lines with an affine parametrization. In either case every smooth equianharmonic plane through these centres is everywhere locally soluble. The finitely many congruences forcing the initial Hilbert specialization can be kept. Further Hilbert conditions on the curve, for instance disjointness from new fixed extensions, can be imposed by the same finite-field argument as §11.3, now followed by the ordinary Chinese remainder theorem. This gives genuine variation on one fixed curve while keeping the field degrees and the local solubility. The fields themselves may vary.

## 16. Full permutation group of the degree-eight incidence

Work geometrically in characteristic zero. Denote the marked incidence of §12 by \(V\) and its ordered version by \(V^{\rm ord}\). These have generic degrees eight and sixteen over the projective space of centres. We prove that the geometric Galois group on the eight marked sheets is \(S_8\) and that ordering adds eight independent switches.

### 16.1. Absence of a pair partition

The Hessian \(\mathcal D\) is not uniruled. Here is a direct verification of the singularity issue for this use of the quartic. At a rank-two point take \(U=\ker B_v\). The quadratic term of the determinant, up to a nonzero factor, is the determinant of the binary form \(f(\delta v,-,-)|_U\). The dual map on \(\operatorname{Sym}^2 U\) has no square in its kernel by smoothness of \(X\). Thus the kernel has dimension at most one. If it is a line, its generator is a nonsquare binary tensor and the image plane in the binary forms is not tangent to the determinant conic. The quadratic term therefore has rank at least two. With isolated singularities as in §12 this gives only \(A_n\) singularities. Indeed splitting off the nondegenerate quadratic pair in the completed local equation leaves a nonzero series in a single variable, giving the form \(xy=z^{n+1}\). Successive blowups at these double points give a smooth resolution with discrepancy zero by adjunction. The quartic thus has a nonzero regular two-form on its resolution. A covering family of rational curves would give a dominant generically finite map from a ruled surface after restricting the parameter to a general curve. Pullback of the two-form, after resolving indeterminacies, contradicts the vanishing of regular two-forms on a ruled surface.

A pair partition gives a nonidentity deck involution on the function field of \(V\) over the centre field, by sending each sheet to its partner. This is a permutation commuting with the Galois group. The projection from \(V\) to the marked surface \(T\) is birationally a projective-line bundle, and \(T\) dominates \(\mathcal D\) generically finitely. A birational automorphism of \(V\) must send a general such fibre into a fibre, since otherwise it gives a covering family of rational curves on \(\mathcal D\). A deck transformation fixes each centre. Hence a general complementary line would have to be taken to the same line. But that line recovers its marked vertex uniquely. The three linear equations \(f(v,\ell,\ell)=0\) are independent, since in the above diagonal coordinates their matrix has independent contributions from \(a_2,a_3,q_{23}\). For any transverse vector the mixed coefficients are generically nonzero by the same symmetry argument as in §15. The line and vertex recover the entire flag. This excludes the involution.

### 16.2. The two cusp surfaces

At a general parabolic point \(P\) of §12 denote the ambient polar radical by \(R\) and the surviving off-curve vertex of the restricted cubic by \(A_0\). They need not be the same point. The polar of \(A_0\) has rank three, since rank-two vertices off \(X\) give only finitely many planes. Use coordinates \(A_0=e_X,\ P=e_W\) and \(T_{\rm coord}=0\) for the tangent plane. In the following local computation let \(t=T_{\rm coord}\). We may write
\[
  F_{\rm cub}=X^3+Y^2W+t(bXY+hXW+cW^2)+t^2(lX+mY+nW)+a t^3,
        \qquad c\ne0,\quad (b,h)\ne(0,0).                            \tag{17}
\]
Adding multiples of \(t\) to \(X,Y,W\) kills \(X^2t,YWt,Y^2t\). Smoothness at \(P\) and rank three at \(A_0\) give the nonvanishings. The ambient radical is \(R=A_0+\lambda P\), where \(\lambda=-h/(2c)\).

Write \(P\) also for the parabolic curve. Its tangent direction is \(e_Y\), since its two normal forms are \(f(P,P,-)\) and \(f(R,R,-)\), the latter restricting to \(X\) on the tangent plane. Choose local lifts with \(P'=e_Y\) at our point. Differentiating \(f(P,R,-)=0\) gives \(R'\equiv-\lambda e_Y\bmod\langle A_0,P\rangle\) by (17), whence \(A_0'\equiv-2\lambda e_Y\bmod\langle A_0,P\rangle\). Thus
\[
                       U=A_0+2\lambda P
\]
defines a point whose derivative lies in \(\langle A_0,P\rangle\). Its definition is unchanged projectively under rescaling the lifts with \(R=A_0+\lambda P\). It varies nontrivially, since a constant \(U\) would put the whole parabolic curve in the nonzero quadric \(f(U,-,-)=0\) by \(U\in T_PX\). This is impossible by the degree twelve and integrality of \(P\) on a smooth cubic surface. Consequently \(\langle A_0,P\rangle\) is the tangent line of the curve traced by \(U\). In fact \(\lambda\ne0\) at the generic cusp. Otherwise \(R=A_0\) generically, so \(R'\in\langle P,R\rangle\). Extend the map \(R\) to the smooth projective normalization of the parabolic curve. It cannot be constant by the same quadric argument. At every point \(P,R\) are linearly independent by the extended relation \(f(P,R,-)=0\) and smoothness of \(X\). Thus with any regular local lifts we have \(dR=\alpha P+\beta R\) with regular one-forms \(\alpha,\beta\), by taking an invertible two-row minor of the lifts. Hence
\[
                       dF_{\rm cub}(R)=3\beta F_{\rm cub}(R).
\]
The section \(F_{\rm cub}(R)\) is nonzero generically, so this equality forbids any zero by its order in a local parameter in characteristic zero. Yet the section belongs to a positive-degree line bundle, a contradiction. In particular \(h\ne0\) at the generic cusp.

The two limiting complementary sides in (14) are the following lines.
\[
 \begin{array}{c|c|c}
 \text{survivor}&\text{limiting side}&\text{surface swept out}\\ \hline
 A&\langle P,e_Y\rangle=T_P P&D_A\\
 B\ \text{or}\ C_0&\langle P,A_0\rangle=T_U U&D_B .
 \end{array}                                                         \tag{18}
\]
The first line is the complementary side of the survivor and the second is spanned by the survivor and the remaining coalescing vertex. Both curves are nonplanar. The first is integral of degree twelve on a smooth cubic surface and the tangent line to the second contains the corresponding point of the first.

For a nonplanar curve in characteristic zero the union of its tangent lines has a unique such tangent line at a general point. Indeed the tangent plane of this union is constant along a general ruling, given by the osculating plane of the curve. Infinitely many different tangent lines meeting a general ruling at general points would have to lie in the same plane, forcing planarity. The tangent-line family also recovers its curve, as the kernel of the derivative from the two-dimensional vector line to its quotient in the ambient space. For a local lift \(u\) this derivative kills \(u\) and takes \(u'\) to the nonzero class of \(u''\). Thus the two irreducible surfaces in (18) are distinct, since \(P\) lies on \(X\) while general \(U\) does not. The general tangent to the second curve meets \(X\) only at \(P\), with multiplicity three by (17). This also proves uniqueness of the corresponding cusp along a general ruling. Neither surface is the nonruled Hessian surface.

### 16.3. Local degree at a general cusp centre

At a general point of either ruling in (18), the equations (13) are smooth as equations of the total incidence. At \(D_A\) this follows from the two distinct lines for \(v=A_0\) and the centre being off their intersection. At \(D_B\) set \(v=P,\ z=P+uR\). In the differentials of \(f(v,v,z)\) and \(f(v,z,z)\), subtract twice the first from the second to cancel the centre derivative. The remaining vertex derivative is \(u^2 f(R,R,-)-3 f(P,P,-)\), independent of the Hessian normal \(f(R,R,-)\). This proves the assertion. Thus the following local fibre lengths compute the ramification on the normalization. A generically finite proper map between irreducible varieties of the same dimension cannot have a positive-dimensional fibre over the generic point of a divisor. We may work over the finite locus there.

For \(D_B\) take \(v=(X,Y,1,t)\) near \(P\) and \(z=P+uR\). The Hessian equation and \(f(v,v,z)=0\) solve for \(X,t\) with no linear terms in \(Y\). The third equation has no linear term left, since its linear part is a combination of the other two. To check its quadratic term is generically nonzero in \(u\) it suffices to specialize \(u=0\), where the same two implicit equations are nonsingular in \(X,t\). Then \(3 f(v,v,z)=Y^2+hXt+2ct+nt^2=0\) gives \(t=-Y^2/(2c)+O(Y^3)\), and \(3f(v,z,z)=ct\) has leading term \(-Y^2/2\).

For \(D_A\) take \(v=(1,Y,W,t)\) near \(A_0\) and \(z=(0,u,1,0)\). The radical of \(B_{A_0}\) is \(h e_Y-bP\). The three linear parts in \(Y,W,t\), up to scalar and ignoring multiples of \(t\) in the first and third, are
\[
         h^2 W-2bhY,\qquad (bu+h)t,\qquad u^2W+2uY .
\]
Since \(h\ne0\), these are independent for general \(u\), giving marked index one.

The cusp charts (12) recover these branches. At \(D_A\) the surviving vertex and its side are regular in \(q\). The plane is recovered regularly from the vertex and side, so \(q\) is a local parameter transverse to the marked cusp. At \(D_B\) a coalescing vertex is regular in \(s\) with \(s^2=3q\), and that choice already distinguishes the other coalescing vertex from the survivor. Here the smooth double cover of the Hessian branched along \(P\) has local parameter proportional to \(s\) up to a unit, since \(F_{\rm cub}(v)=4q\) in the diagonal frame for a coalescing vertex. Indeed in (13) the centre determines the isotropic line by spanning it with the radical, also on this branch since the centre is off the radical. These descriptions give the ordering ramification index two at \(D_A\) and one at \(D_B\).

### 16.4. Other branches

Singular equianharmonic planes apart from the cusps range over a finite set by §12. Their planes cannot contain the general point of either nonplanar surface (18). The same holds for planes coming from rank-two vertices. For smooth equianharmonic planes away from these exceptions, the marked and ordered parameter surfaces are smooth. In the notation of (16) at least one mixed coefficient is nonzero. The orderings are étale, since the three vertices are distinct.

There are only two possible ramification divisors dominating the ordered surface in its line bundle of centres. To see this directly, take \(z=X_2e_2+X_3e_3\) on the complementary line. The normal variations of \(z\) contributed by varying the section are, up to nonzero factors,
\[
  \lambda_2X_2+\lambda_3X_3,\qquad
  q_{11}(\lambda_2X_2+\lambda_3X_3)+2\lambda_1(q_{12}X_2+q_{13}X_3).
\]
Their determinant subject to (16) vanishes precisely at
\[
                   (q_{12}X_2+q_{13}X_3)(q_{12}X_2-q_{13}X_3)=0.
\]
The first point is the polar radical of the distinguished vertex and maps into \(\mathcal D\). The second point describes one irreducible locus, since it is a section over the integral ordered parameter surface. Each factor occurs simply at its general point. No divisor of ramification arises from an entire line over a curve of smooth planes, since identically vanishing would require \(q_{12}=q_{13}=0\), giving rank at most two at the distinguished vertex and only finitely many planes.

For use below, \(T\) admits no dominant rational map to the normalization of \(P\). A general plane section of the Hessian is a smooth quartic of genus three. Its preimage in the normalization of the marked double cover is a smooth connected double cover branched at twelve points and nowhere else, by §12. These curves thus have genus eleven. They map nontrivially under any dominant rational map from \(T\) to a curve, since a general plane in Hessian space meets the images of any two fixed general fibres away from exceptional sets under this generically finite double cover. But the normalization of \(P\) has genus at least thirteen by adjunction on \(X\), since the arithmetic genus of \(4H_X\) is nineteen and there are at most six nodes.

The two ramification points on the general complementary line give rational sections over \(T\). The first point is intrinsic and so is the other. Use \(Z_2\) for the closure of the image of the second. Neither section can dominate \(D_A\) or \(D_B\), since each surface in (18) has a rational projection to the parabolic curve via its unique general ruling and cusp. Thus there is no further ramification at the two generic cusp centres. Inertia at \(D_A\) switches the order above exactly one marked sheet, and inertia at \(D_B\) acts by a single transposition on the marked sheets.

In fact \(Z_2\) is a surface containing the whole parabolic curve. In the cusp chart with \(A_0\) distinguished, take the other two vertex representatives converging to \(P\) as in §13. Use the transverse vector of (17) in forming \(q_{ij}\). Both \(q_{12},q_{13}\) tend to \(h/6\ne0\). Hence the residual point \(q_{13}e_2+q_{12}e_3\) tends projectively to \(P\). This proves the inclusion. If \(Z_2\) were a curve it would be this curve, contradicting the genus bound.

### 16.5. Excluding a quadratic subfield

The degree-eight extension does not contain a quadratic extension of the geometric centre field. Suppose it did, and let \(D_0\) be its reduced branch divisor in centre space. It is nonempty, since a rational function with all valuations even on \(\mathbf P^3\) over algebraically closed constants is a square by its divisor class.

Work on the full bundle of complementary lines over a smooth open of \(T\), with its evaluation map to centre space. The pullback of \(D_0\) has even multiplicities along all prime divisors, since a defining square root belongs to the function field of the bundle. Each component of this pullback dominating \(T\) must therefore be a critical locus of evaluation. Indeed an étale point would pull back the reduced divisor with multiplicity one at the generic point of that component. On a general line the only such components are the two sections of §16.4.

The first section maps dominantly to the Hessian by the polar-radical involution. For general \(v\) its radical has rank three since the rank-two locus is finite and each such point is the radical of vertices confined to a line. But the Hessian cuts the complementary line in the divisor
\[
                        e_2+e_3+2R_v .
\]
In fact expanding the ambient polar determinant at \(z=X_2e_2+X_3e_3\) gives a nonzero scalar times \(X_2X_3(q_{12}X_2+q_{13}X_3)^2\). Thus the Hessian cannot be a component of \(D_0\), by the simple roots on a general line. Here the pullback retains even multiplicity on a general line by restricting the even divisor from the bundle.

Only the second section remains. It maps dominantly to the surface \(Z_2\), with simple vanishing of the Jacobian of evaluation by §16.4. Thus evaluation has ramification index two there, since the extension is separable on these divisors in characteristic zero. On a general complementary line the pullback of \(D_0\) is therefore a single double point. Vertical components avoid this general line. It follows that \(D_0=Z_2\) has degree two. This contradicts the inclusion of \(P\) in \(Z_2\), since no quadric contains \(P\).

Together with §16.1 this proves primitivity. Indeed a nontrivial block system would have block size two or four, and blocks of size four give a quadratic subfield. A primitive permutation group containing a transposition is symmetric, as the graph of conjugate transpositions is connected. Finally the switches from the conjugates of \(D_A\) inertia give the full group \((C_2)^8\) over the marked splitting field. This proves the claimed monodromy.

## 17. Independent cubic characters on all eight factors

Let \(B\) be the geometric function field of the centre space and \(D\) the Galois closure of the ordered degree-sixteen field over \(B\). Index the eight marked embeddings by \(i\) and choose an ordering above each. Write \(d_i,w_i\) for the conjugate classes of §13 in \(D^\times/D^{\times3}\). Changing the ordering inverts \(w_i\) and fixes \(d_i\).

**Proposition.** The sixteen classes \(d_i,w_i\) are linearly independent over \(\mathbf F_3\). The geometric Galois group after adjoining all sixteen cube roots is
\[
             (C_3\times S_3)^8\rtimes S_8 .                          \tag{19}
\]
Over the rationals the only extra constant is \(\zeta_3\). These assertions remain true on a general fixed line in §15. Thus at any finite list of sufficiently large rational primes one can prescribe arbitrary unramified factorization and ordering types, with all available unit cube residues on the separate factors, while retaining the global degrees and all local solubilities.

### 17.1. Inertia and the valuation span

At \(D_A\) and \(D_B\) the ramification index in \(D/B\) is two by §16. At either surface the parameter \(s\) in §13 has order one on the affected ordered cusp branches. Smooth branches have unit diagonal coefficients in local frames, giving valuation zero modulo three. Thus (14) yields the following valuation rows for the two groups of coordinates, with \(e_i\) the ordinary coordinate vectors.
\[
 \begin{array}{c|cc}
 &d\text{ coordinates}&w\text{ coordinates}\\ \hline
 D_A&e_i&0\\
 D_B&e_i+e_j&\pm e_i\pm e_j .
 \end{array}
\]
Every Galois conjugate row is available. The first rows give all pure \(d\) coordinates. An individual switch at \(i\) changes just one sign of the second row. Subtracting gives a pure \(w\) coordinate, hence all of them by transitivity. Any relation of cube classes would be killed by all these rows, proving independence.

To see the group explicitly normalize the three representative vectors of every plane by setting a common fixed rational linear form to one, on a general open. Evaluate the fixed ambient cubic at these vectors in defining \(A,B,C_0\). The resulting \(d_i,w_i\) are permuted with the specified inversions as actual rational functions. By independence Kummer theory gives the full kernel \((C_3)^{16}\). Permuting the chosen cube roots and inverting the roots of \(w_i\) on switches lifts the action of the ordered group without any additional relations. This gives (19). The same description bounds the arithmetic group over \(\mathbf Q(\zeta_3)\) from above by (19), so the geometric group exhausts it. Over \(\mathbf Q\) add the action of cyclotomic conjugation, inverting all the cube-root multipliers. In particular the constant field of the splitting cover is exactly \(\mathbf Q(\zeta_3)\).

### 17.2. Restriction to the fixed line

For a general line without a prescribed direction, apply Bertini directly to the geometric Galois closure including all the cube roots. In the case of lines through the fixed \(r\) use the following argument to address possible constant extensions along a generic line. Projection from \(r\) gives the two-dimensional direction space \(Y\) of §15. Both \(D_A,D_B\) dominate \(Y\). Otherwise the corresponding surface would be a cone with vertex \(r\). Its unique ruling at a general point would consist of lines through \(r\), as any other general ruling would project to a line contained in the projected curve, forcing the cone to be a plane. A curve whose tangent lines pass through a fixed point projects to a point in characteristic zero and must be a line, contrary to §16.2.

View the extension \(D/B\) over the generic line, that is over \(\overline{\mathbf Q}(Y)(t)\). Passing to an algebraic closure of \(\overline{\mathbf Q}(Y)\) in the constants retains the inertia groups of the two horizontal divisors and all their conjugates, since constant extensions are unramified there. The switches and the conjugate transpositions generate the whole ordered group by §16. The valuations above these divisors extend with the same ramification indices. Consequently all the valuation rows of §17.1 are still available and the Kummer degree remains \(3^{16}\). This proves full geometric monodromy over the generic line.

On the open where this Galois cover is finite étale, geometric integrality on the generic line persists over a nonempty open of the direction space by constructibility of geometric integrality. Finite étale degrees persist by finite local freeness. The ordered labelling and the Kummer roots still separate sheets after shrinking this open, since they do so on the geometric generic line. This proves the assertion on a general line. In particular one may impose it in §15 by a further open condition on the rational direction.

### 17.3. Arithmetic use and limitation

Fix such a rational line. At any sufficiently large rational prime \(\ell\), finite-field Chebotarev on the fixed open line realizes every conjugacy class of the arithmetic group compatible with the cyclotomic action of \(\ell\). Indeed the geometrically connected splitting cover over the cyclotomic constants has good reduction with the same geometric group outside finitely many primes. For each compatible element, twist the geometric component by that element and apply the finite-field bound. The Chinese remainder theorem combines finitely many such residue conditions with the progression and Hilbert conditions of §15.

In more detail, a permutation cycle of length \(f\) prescribes an unramified marked factor of degree \(f\). The product of the switches on it gives the ordering sign \(\delta=\pm1\), split for \(+1\). Put \(q=\ell^f\). One can prescribe the unit cube class of \(d\) freely if \(q\equiv1\bmod3\), and the unramified flex character freely if \(q\delta\equiv1\bmod3\). In the other cases the corresponding unramified classes vanish. For the first assertion use the ordinary unit group of the residue field, and for the second use that the kernel character at Frobenius is \(q\delta\), as in §13.2. To check simultaneous freedom, choose the multipliers of the two roots on the last edge of the cycle independently. The \(f\)-th power of Frobenius sends the chosen roots to
\[
                 \zeta_3^a\sqrt[3]{d},\qquad
                 \zeta_3^b(\sqrt[3]{w})^\delta
\]
for arbitrary \(a,b\) modulo three. For \(\delta=-1,\ q\equiv-1\bmod3\), squaring this action gives multiplier \(\zeta_3^{(q-1)b}\) on the latter root. This detects the whole unramified flex class since restriction to a quadratic extension is injective on it. The data are up to relabelling at the individual primes, as usual for Frobenius conjugacy classes.

In particular at primes \(\ell\equiv1\bmod3\) one may split all eight marked factors and both orderings and prescribe sixteen unit cube classes at once. Sixteen independent residue rows at sixteen new split primes force the same sixteenfold independence after specialization in the ordered splitting field, even after composition with a specified additional finite field if the primes split in that field. These unit tests alone need not give disjointness from an arbitrary unramified extension.

This strengthens the finite local input in (15) on all conjugate factors of a fixed one-parameter family. It gives no assertion that the actual global free point lattice contains the marked class. In particular the new rank identities, with their rational representation information, still require an integral saturation argument or a sharp enough upper bound on the whole first Selmer group.

## 18. Ramified conditions with all conjugate branches accounted for

We continue in the noncyclic case. The monodromy proof also isolates useful bad primes of the marked Jacobian. For any sufficiently large prime \(\ell\equiv2\bmod3\), impose any one of the following three choices by an open condition on rational centres. Write \(c_v(\phi)\) for the local ratio of the size of the cokernel of the isogeny to the size of its kernel on local points. The table records the sum of the exponents \(\operatorname{ord}_3 c_v(\phi)\) over this rational prime.
\[
 \begin{array}{c|c|c|c}
 \text{choice}&\text{affected marked factors}&
          \text{local flex class there}&\text{sum of exponents}\\ \hline
 A_+&1\text{ split ordering}&0&1\\
 A_-&1\text{ unramified nonsplit ordering}&0&-1\\
 B_+&2\text{ split orderings}&\text{nonzero at both}&2 .
 \end{array}                                                       \tag{20}
\]
Each affected factor is \(\mathbf Q_\ell\). Every other marked factor has good reduction of its elliptic curve. All choices can be repeated at arbitrarily many distinct large primes, with the local solubility and Hilbert conditions of §11.

Indeed over the generic points of the two cusp surfaces of §16 the other branches all have smooth plane sections. These assertions over dense opens spread to sufficiently large residue characteristic. The ruling constructions use a dense open of a projective-line bundle over the parabolic curve. For all sufficiently large primes there are residue points on these opens avoiding the risky planes, by the finite-field bound. Choose such a point, with cusp and ruling parameter rational. In the \(D_A\) case the marked branch is étale, so deform as in §13 with \(q\) of positive even order prime to three and choose the squareclass of \(3q\) to be split or unramified nonsplit. In the \(D_B\) case the completed marked chart has local parameter \(s\) transverse to the cusp and the local equation of the branch surface pulls back to a unit times \(s^2\). This follows from the marked index two along a smooth divisor at a general point, excluding all other critical loci. The two other parameters can be taken from the branch surface by generic separability and the inverse function theorem. The same divisor description holds in an integral chart at a good reduction point. Take a small nonzero rational local \(s\) of order prime to three on that chart. Both marked branches above the resulting rational local centre are rational, since a separable quadratic algebra with one rational sheet is split. Their parameters have the same valuation by the unit-times-square description. Each ordering is split, since the survivor and the other coalescing vertex are distinct and rational at the limit.

For both types restrict to the open where (13) is étale in characteristic zero. This is possible by the same local openness as in §13.1. The reductions of all remaining sheets have smooth sections by the choice of the residue centre. If necessary take the centre close enough to keep the local algebras and the valuations just selected. At the affected factors §13.2 applies, including its torsion calculation, which is unchanged for a split surviving vertex with nonzero \(v(d)\bmod3\). At the unaffected factors an isogeny of degree prime to the residue characteristic between good elliptic curves has equal kernel and cokernel orders on local points. This follows by reduction to the finite fields. This proves (20).

### 18.1. A fixed polynomial for all bad reductions

There is a homogeneous polynomial \(\Delta\) over the integers and a finite set \(S_0\), both fixed by \(X\) and the initial local construction, such that outside \(S_0\) all bad reductions of the marked sections lie over prime divisors of \(\Delta(z)\) for integral primitive centres \(z\). One can use the product of equations of \(D_A,D_B\) and the finitely many planes of singular equianharmonic sections other than ordinary cusps. Indeed take the projective closure of the marked incidence with the plane and the complementary line retained. A limiting singular ordinary cusp has one of the two limiting sides in (18), also at the exceptional ordinary cusps, by the local chart (12). These sides vary algebraically along the ordinary cusp locus and are limits of the general ones. The other singular planes have already been classified in §12. Properness and spreading give the assertion over the integers after enlarging \(S_0\). A smooth plane section in the residue field gives good reduction of the Jacobian over the marked field at that place.

If there is a risky orbit, write
\[
                        \Delta=\Delta_0\cdot N_{M/\mathbf Q}H
\]
up to a fixed constant and clear denominators. The only planes among the indicated finite factors passing through \(r\) are the three risky Eckardt planes. To check this, use §3.1 in the form
\[
                  F_{\rm cub}=a Z^3+b Z W^2+g(X_1,X_2,W),
                     \qquad ab\ne0,
\]
with \(r\) the \(Z\)-vertex. The plane \(W=0\) has smooth section since \(g(X_1,X_2,0)\) is separable. Any other plane through \(r\) has section
\[
             a Z^3+b Z W^2+A X^3+B X^2 W+C X W^2+D W^3 .
\]
By the invariant computation in §3.1, \(c_4=0\) implies \(3AC=B^2\). If \(A\ne0\), translating \(X\) gives a pure cube plus a binary cubic, whose singular possibilities are cusps and concurrent triples. If \(A=0\), then \(B=0\), giving an ordinary cusp for \(C\ne0\) and a concurrent triple for \(C=0\). This excludes a line plus tangent conic through \(r\). Since the risky case has precisely three Eckardt points, the statement follows.

Consequently the lines through \(r\) on which \(\Delta_0\) vanishes identically have only finitely many directions. For the two ruled surfaces this follows because projection from \(r\) is dominant by §17.2, so the locus of positive-dimensional fibres in the direction plane is finite. None of the remaining plane factors contains the point. Under the coordinate \(y=[H(z)]\) on directions the exceptional locus has dimension zero. At every prime outside a fixed enlarged \(S_0\) it has bounded cardinality over the residue field. In the three-dimensional affine lattice of \(H(z)\), this excludes at most a fixed number of lines through the origin modulo that prime.

## 19. Uniform bound on additional bad support

There is a constant \(C_X\), independent of the number and sizes of the prescribed primes in (20), with the following property. The selected locally soluble degree-eight members may be required to have good reduction at every marked place outside the fixed \(S_0\), the prescribed sites, and at most \(C_X\) additional rational primes. This is a bound on distinct prime divisors. It does not bound the residue-field class groups or the valuations at the additional primes.

We give the sieve details because an arbitrary line of centres in the risky case can have many fixed prime divisors.

### 19.1. Choosing the line

If there is no risky orbit, set \(\Delta_0=\Delta\). Fix a primitive integral direction \(r_0\) with \(\Delta_0(r_0)\ne0\), and include the prime divisors of this leading coefficient in the fixed \(S_0\). Choose the affine starting point \(z_0\) by §11. In the resulting one-variable polynomial the primes of identically zero reduction are then confined to the fixed set. A general direction can be used as in §15.

In the risky case keep the fixed integral direction \(r\) and write \(b=H(z_0)\). Use a rational right inverse for \(H\), followed by a correction in the \(r\) direction, as in §11. Outside the finite controls the primes at which the polynomial \(\Delta_0(z_0+t r)\) has identically zero reduction are among those where \(b\) reduces onto the exceptional lines of §18.1. This criterion is unchanged by a shift in the \(r\) direction. The controls include any congruences needed for §11.3 and a good direction in §15, chosen with good reduction of the marked sections at these extra primes. In the case \(\rho\ne0\) of §11.2 the one good scaling prime may be included in the fixed set, chosen with the appropriate nonzero Frobenius before the other prescriptions.

Use the [one-variable prime-element estimate with auxiliary Frobenius in the norm-plane argument](../reductions/normprimes.tex), equation labelled normprimes:eq2, in degree three over \(\mathbf Q\). In this application the imposed finite conditions on \(b\) give a fixed fractional ideal and local generator classes. Compatibility for the one allowed prime was verified in §11.2. Choose the Frobenius class there fixing a line, and a compatible archimedean sign box away from zero. The estimate supplies weights of total mass \(\gg B^3\), each \(O(\log B)\), on admissible \(b\) in a box of scale \(B\). In the fixed lattice basis the coordinates are \(O(B)\). The weights are equidistributed in the unit classes modulo \(p\) for every \(p\le(\log B)^2\) outside the imposed controls, with error \(O_A(B^3(\log B)^{-A})\) per class for any fixed \(A\). All implicit constants here may depend on the prescribed data, since \(B\) is taken large after these data have been fixed.

Outside \(S_0\) and the prescribed sites the exceptional lines cut out \(O_X(p)\) classes among \(\gg p^3\) unit classes. The implied constant is independent of the finite prescriptions, by §18.1. Enlarge the fixed \(S_0\) once at the start so that the sum of these proportions is below \(1/4\). The total accumulated errors for \(p\le(\log B)^2\) are \(o(B^3)\) by taking \(A\) large. For \((\log B)^2<p\le B\), the elementary lattice count gives \(O(B^3/p^2)\) points per prime in the undesired classes. Their total weight is \(o(B^3)\), including the logarithm in the weight. This proves that one may avoid the exceptional lines simultaneously up to \(B\).

Let \(D=\deg\Delta_0\). At least one coefficient of \(\Delta_0(H^{-1}_{\rm right}(b)+t r)\) is nonzero by the chosen direction condition. After clearing denominators supported on the finite controls, this is an integer of size \(O(B^D)\). Thus at most \(D+1\) primes greater than \(B\) outside the controls can divide the content, for sufficiently large \(B\). The removed norm factor \(N_{M/\mathbf Q}H(z_0+t r)\) is constant and has just one additional rational prime by construction. This bounds all uncontrolled fixed divisors independently of the prescribed data.

### 19.2. Sieving on the line

Keep the selected congruences by writing \(t=m n\) with \(m\) supported on the controls. Clear the fixed denominators there to obtain an integral nonzero polynomial \(G(n)\) of degree at most \(D\). Exclude from the sieve the controls, the bounded set of additional fixed prime divisors and the one norm prime if present. Outside these primes \(G\) is nonzero modulo \(p\) and has at most \(D\) residue roots. Include all sufficiently small primes in terms of \(D\) in \(S_0\) at the outset. A constant \(G\) already has the asserted support property.

For \(1\le n\le Y\) apply [Tao–Teräväinen, Lemma 5.1](https://arxiv.org/pdf/2107.02158#page=16) to sieve the remaining primes up to \(Y^{1/(3s)}\), with level \(Y^{1/3}\). Indeed the density \(g(p)\) is the number of roots divided by \(p\) on sieved primes and zero on the others. The product bound in that lemma holds with dimension \(2D\) and a constant depending only on \(D\), by Mertens and \(g(p)\le D/p\). The remainder at squarefree \(d\le Y^{1/3}\) is bounded by \(D^{\omega(d)}\) by the Chinese remainder theorem, with total \(O(Y^{1/3+o(1)})\). Choose \(s\) sufficiently large in terms of \(D\). The main product times \(Y\) dominates the remainder and there are arbitrarily large surviving \(n\), avoiding any fixed finite exclusions. Since \(|G(n)|\ll Y^D\) with a fixed constant once the line and progression are fixed, at most \(3sD+1\) further prime factors occur for sufficiently large \(Y\). This proves the uniform bound. No effectivity of the required starting scale is being asserted.

### 19.3. Consequences at three

Let \(a_+,a_-,b_+\) count the three choices of (20). Write \(E'=E/T\) in the notation of §13.2. These specializations satisfy
\[
 \left|\dim_{\mathbf F_3}\operatorname{Sel}_{\phi}(E/F)
 -\dim_{\mathbf F_3}\operatorname{Sel}_{\widehat\phi}(E'/F)
 -(a_+-a_-+2b_+)\right|\le C'_X .                              \tag{21}
\]
The kernel and dual kernel have no global rational points other than zero by the independent quadratic characters of §14. Thus [the global Selmer ratio formula, Proposition 2.1](https://lemkeoliver.github.io/papers/22-ShaElements.pdf#page=5) gives the dimension difference as the sum of the local exponents. Away from three the absolute exponent is at most one per marked place, since the local cohomology dimension of \(T\) is the sum of the invariant dimensions of \(T\) and its Tate dual. Above three add the local degree to this bound by the local Euler characteristic formula. At infinity the absolute exponent is at most one per place. The degree eight and the support bound now give (21).

This makes the dimension difference arbitrarily large in either direction, or bounds it independently of the number of controlled primes by balancing the rows of (20). It leaves the individual dimensions undetermined. In particular the formula does not force \(\operatorname{Sel}_{\phi}\) to be the single marked line. Under the finiteness input of §9, if this last equality holds and the dual group vanishes, then the mark is genuine. Indeed the exponent sum is one, so [Proposition 2.2 of the same source](https://lemkeoliver.github.io/papers/22-ShaElements.pdf#page=5) and the alternating perfect Cassels–Tate pairing give odd rank. The rational 3-torsion vanishes and the two point quotients have dimensions summing to the rank, so the first quotient then realizes the line. More generally the rank identity of §9 suffices with a rank strictly larger than the dual Selmer dimension if the first group is one-dimensional. Odd rank by itself can lie on the dual side.

## 20. A converse with a nontrivial mark in bounded degree

The local construction above does not use a rational point. For comparison the following is a necessary condition under actual solubility, expressed with the same marking and no higher-dimensional Jacobian. Keep the noncyclic assumptions of §§11–17. If \(X(\mathbf Q)\ne\varnothing\), there are smooth marked equianharmonic sections over a single field \(F\) of degree sixteen with all the following properties.

* The degree-sixteen field has symmetric Galois group on its embeddings. The ordered and Kummer closure has group (19) with sixteen factors instead of eight over the cyclotomic constants. One may require disjointness from prescribed finite extensions over those constants.
* The class of the flex triple on the distinguished side is nonzero and genuine. Its image in the quotient of the dual elliptic curve by the isogeny comes from a point of infinite order.
* One can force the Selmer dimension difference of (21) to be arbitrarily large in either direction while retaining both previous conclusions.

Conversely any genuine such mark gives a point on \(X\) over a prime-to-three field, hence on \(X\) over \(\mathbf Q\) by the theorem used in §1. In this degree-sixteen version (15) uses fields of degrees sixteen and forty-eight. The proof below establishes necessity by starting from a rational point. It does not assert that the degree-eight centres of §11 realize the same necessary condition.

### 20.1. The curve of marked planes through a point

Choose a sufficiently general rational \(x\in X\), using [Demeio, Theorem 3.1](https://arxiv.org/pdf/1808.09808#page=6) under the hypothesis of solubility. The curve of marked planes through \(x\) is smooth and geometrically integral on the normal parameter surface, as follows. Take the normalization of \(S\) in the generic marked field. This is a normal projective surface finite over \(S\), with only finitely many singular points. The pullback of the hyperplane of planes through \(x\) avoids them for general \(x\). Outside the parabolic curve on \(X\), the point \(x\) is smooth on every equianharmonic section containing it, since no tangent plane there is equianharmonic. Hence the total incidence with this open of \(X\) is smooth on the smooth part of the normalized parameter surface, by the nonvanishing of the derivative in the \(X\) variables. Generic smoothness gives smoothness of the curve for general \(x\). This pullback of a hyperplane is ample and hence connected over the algebraic closure. Denote the resulting integral curve by \(\Gamma_x\).

The general point of \(\Gamma_x\) maps to its distinguished vertex \(v\), satisfying
\[
       \det B_v=0,\qquad
       F_{\rm cub}(v) f(v,x,x)-f(v,v,x)^2=0.                         \tag{22}
\]
Indeed \(x-f(v,v,x)v/F_{\rm cub}(v)\) belongs to the complementary side as a vector. Conversely at a rank-three vertex off \(X\) the second equation says that this vector is isotropic in \(v^\perp\). Unless it is in the polar radical it recovers the side and hence the plane. The exception \(x\in\langle v,R_v\rangle\) gives only finitely many \(v\) for general \(x\in X\). For a general \(v\) the line is not in \(X\), and incidence with \(x\) on it has dimension at most two. The same bound holds on the smaller locus of \(v\)'s on \(X\), away from rank two. Rank-two vertices are finite. At \(v\in P\), (22) requires \(x\in T_v X\), again giving a finite set for general \(x\). The finite list of noncuspidal singular planes is avoided, as are the finitely many planes from rank-two vertices off \(X\).

For the last assertions one can also use the following dimension check. The projection of the cusp incidence \((P,x)\) with \(x\in T_PX\cap X\) is dominant and generically finite of degree twenty-four by the section \(f(P,P,x)\) of \(\mathcal O_P(2)\). It is not identically zero since \(P\) is contained in no quadric. The incidence is geometrically integral on the ordinary cusp open by the integral plane fibres, and is separable in characteristic zero. Thus a general \(x\) gives twenty-four distinct ordinary cusps with the conditions of §16, and no other singular plane through it. In particular none of the exceptional sets in (22) contributes a curve. On the remaining open the quadratic-space description is scheme-theoretic because the two distinct isotropic lines are disjoint away from the radical, and the isotropy equation cuts them simply. The complete intersection (22) is therefore generically reduced, birational to \(\Gamma_x\) and of degree sixteen. This supplies the degree without assuming a special choice of \(x\) on a flex locus.

### 20.2. Monodromy of a pencil on this curve

Let a general hyperplane in vertex space cut this degree-sixteen curve. The marked geometric group is \(S_{16}\). Indeed the incidence of two distinct points of the curve in a common hyperplane is irreducible over the open of distinct smooth image points, by its linear fibres. This gives double transitivity. There is a hyperplane simply tangent at one smooth point and otherwise transverse in the smooth locus. To see this, project the space curve generally to a plane, birationally and immersively at a general point. Birationality follows from the secant incidence, since general projection identifies at most finitely many pairs. In the plane use a general tangent, which has order two in characteristic zero and is tangent only once by duality. It avoids the finite singular locus. Pulling back gives a transposition, proving the symmetric group assertion.

At each of the twenty-four cusps there is one surviving marked vertex \(A_0\) and one coalescing marked branch with limiting vertex \(P\). The local parameter on \(\Gamma_x\) at the first is \(q\) and at the second is \(s\) as in §13. Indeed the cusp curve meets the hyperplane of planes through \(x\) transversely by separability above. Both points have smooth and distinct images in (22), without another preimage. At \(P\) the derivative of the second equation of (22) on the Hessian is \(f(P,x,x)dF_{\rm cub}\), nonzero there by (17) and smoothness of \(x\) on the cusp. At \(A_0\) the vertex map is locally étale on the marked surface. The possible second plane at this vertex would require \(x\) on the line joining \(A_0\) to its polar radical. The union over the cusp curve of intersections of these lines with \(X\) has dimension at most one since \(A_0\) is off \(X\). Avoid it when choosing \(x\).

A general hyperplane through just one of these points is transverse there and meets the remaining curve transversely away from the finite exceptional set. This follows from Bertini on the curve away from the chosen point, and the smoothness at that point. At a survivor the ordering therefore switches on just one of the sixteen factors. At its ordered parameter \(s\), \(d\) has order one modulo three and \(w\) has order zero. At a coalescing vertex the ordering is unramified and the row for this single factor is \((1,\pm1)\) in (14). All other factors are units. This proves the asserted signed and Kummer groups by the same valuation argument as §17. Restrict to a general rational pencil by Bertini on the geometric splitting cover. It may be chosen to separate all the indicated hyperplane conditions and to meet them in the stated opens.

### 20.3. Actual realization and signed controls

Hilbert specialization gives the degree-sixteen field and the full signed group, with prescribed disjointness, over the fixed rational pencil. The point \(x\) lies on every resulting section. For a flex \(y\) on the chosen side, \(P_y=y-x\) on the Jacobian therefore represents the primitive saturation in (15), and \(\phi(P_y)\) over \(F\) has the required Kummer class up to sign. It is nontorsion. Indeed the same torsion argument as in §14 applies verbatim by independence, and \(P_y\) has rational triple while its field has no 3-torsion. If \(P_y\) were torsion it would itself be rational, contrary to transitivity of the flexes. This is a nonzero mark even though the plane has a rational point.

For signed controls choose \(x\) also so that the degree-twenty-four cusp incidence remains a field disjoint from \(\mathbf Q(\zeta_3)\). This is possible by the Hilbert property of \(X\) applied to the geometrically integral incidence and the constant extension. Chebotarev now supplies arbitrarily many large primes \(\ell\equiv2\bmod3\) where at least one of these cusp points is rational in the reduction. Indeed the subgroup fixing one of the points still surjects on the cyclotomic constants. At the corresponding surviving-vertex value of the pencil parameter impose either \(A_+\) or \(A_-\) of (20), since the parameter is a local coordinate \(q\) up to an étale change. The other fifteen factors have good reduction there. Outside fixed primes all bad reductions occur at parameter values reducing to the finite list of cusp values of the pencil, by properness and spreading. Take the parameter infinity away from these values. The one-variable sieve of §19.2 on the product of their defining equations leaves only a bounded number of other primes. Thus the signed difference tends arbitrarily far in either direction as claimed.

This converse isolates a limitation on any strategy that tries to deduce failure of the marked Kummer condition from the size or the sign of the global Selmer ratio alone.

## 21. Exact Selmer ratio and positive rank over degree eighty

A fixed-centre version gives a stronger arithmetic result if the marked degree may increase. No sieve is needed in this version. The free evaluation argument is related to the interpolations in [twist_sieve](../alternative-endpoints/twist_sieve.md) and [conductor_three](conductor_three.md). Here the marked parameter is already over \(\mathbf Q\), there are exactly two cusp divisors, and the single moving correction prime contributes zero to the Selmer ratio.

**Theorem.** In the noncyclic case remaining in §11, suppose the surface Brauer–Manin set is nonempty. There is one fixed curve of marked equianharmonic planes over \(\mathbf Q\) with the following property. Given any integer \(m\) and any fixed finite auxiliary field, one can obtain a marked section with field \(F\) of degree eighty, with the following conclusions.

1. The plane cubic is everywhere locally soluble. Its marked field has full symmetric group and the ordered and Kummer splitting cover has full group (19) with eighty factors over the cyclotomic constants. Disjointness from the prescribed auxiliary field over those constants is available. In particular the flex mark is nonzero.
2. For the distinguished isogeny \(\phi:E\to E'\),
\[
       \dim_{\mathbf F_3}\operatorname{Sel}_{\phi}(E/F)
      -\dim_{\mathbf F_3}\operatorname{Sel}_{\widehat\phi}(E'/F)=m .    \tag{23}
\]
Outside a fixed set of places and the sites chosen to achieve the requested integer, only one additional rational prime of bad reduction is needed. Its local isogeny cohomology on the affected factor is zero on both sides.
3. Taking the finiteness input of §9, \(\operatorname{rank} E(F)\equiv m\bmod 2\). In particular odd \(m\) guarantees positive rank. The rank identity in that section then guarantees the corresponding central zero. If \(X(\mathbf Q)\ne\varnothing\), one can also construct this family with every mark genuine, using a rational point. No converse from positive rank alone is asserted.

### 21.1. A single curve with two bad divisors

Take a general rational centre \(x\) chosen by §11. Unlike (13) we do not require \(x\) to lie on the complementary side. Use all marked planes through \(x\), denoting their smooth parameter curve by \(\Gamma\). For a general \(x\) off \(X\) the arguments of §20.1 apply, now also by ordinary Bertini. The plane quartic \(C=S\cap x^\vee\) is smooth and geometrically integral since \(S\) is integral with singular locus finite by §§12 and 16.4. The marked curve is the normal degree-three cover \(f:\Gamma\to C\), with vertex model (22) of degree sixteen. In the dimension check for (22), the planes \(\langle v,R_v\rangle\) in vector notation give projective lines sweeping an incidence of dimension at most three over centre space, so only finitely many of them contain a general \(x\). The same conclusions hold with a general rational \(x\) on \(X\) if it exists. Indeed the smoothness and connectedness argument in §20.1 applies also to the unmarked plane curve.

The only singular sections of this curve of planes are the twenty-four ordinary cusps. At each the marking has one survivor and one ramified coalescing branch of index two. There is no other ramification of the triple cover. This follows from (12) and transversality, while above smooth equianharmonic planes the triangle is finite étale. Thus \(\Gamma\) has genus nineteen by Riemann–Hurwitz. Write \(A_*,B_*\) for the two reduced divisors of degree twenty-four on \(\Gamma\) given respectively by the survivor and the coalescing branch. They are both copies of the cusp scheme.
 
Require this scheme to be a single field \(M_*\) disjoint from \(\mathbf Q(\zeta_3)\). For \(x\) off \(X\) this follows by the Hilbert provision in §11 applied to \((P,x)\) with \(x\in T_P X\). This incidence is generically a plane bundle over the integral parabolic curve and projects in degree twenty-four by its equation \(f(P,P,x)=0\). For \(x\) on \(X\) use §20.3. Thus there are arbitrarily many large primes \(\ell\equiv2\bmod3\) with a degree-one place of \(M_*\) above them. At every field of definition of a smooth section, local solubility follows from the fixed centre in §11 or from the point \(x\) itself.

### 21.2. Interpolation in degree eighty

Use additive notation for line bundles on \(\Gamma\), with \(H=f^*\mathcal O_C(1)\) of degree twelve and \(V\) the pullback of the vertex hyperplane bundle of degree sixteen. There is an effective divisor \(W\) of degree eight disjoint from \(A_*,B_*\) such that
\[
              V\sim 2W,\quad B_*\sim 3W,\quad K_\Gamma\sim H+B_* .
\]
In fact \(F_{\rm cub}(v)\) has divisor \(2B_*\) by (12), including the order two in \(s\) at a coalescing vertex. At those vertices \(f(v,x,x)\) is a unit since \(x\) avoids the cuspidal axes in (18). It is also a unit at the survivors since \(x\) avoids their complementary sides. These last two exclusions still hold for a general point on \(X\). Now (22) shows that \(f(v,x,x)\) has even divisor \(2W\), and \(f(v,v,x)\) has divisor \(W+B_*\). The first two equivalences follow. The last is adjunction on the plane quartic and the ramification calculation.

A useful vanishing is \(H^0(\Gamma,V-H)=0\). Indeed \(f_*\mathcal O_\Gamma(V)\) is a rank-three bundle of degree four by Euler characteristics. At a smooth diagonal plane, evaluation of ambient linear forms on its three vertices has rank three and kernel the equation of the plane. It follows that the universal quotient on \(C\) gives an isomorphism
\[
            \mathcal O_C^4/\mathcal O_C(-1)
                     \ \simeq\ f_*\mathcal O_\Gamma(V).
\]
The map is generically invertible between bundles of the same degree, which proves it everywhere. After twisting by \(-1\), vanishing of sections follows from injectivity of the map on \(H^1\) from \(\mathcal O_C(-2)\) to \(\mathcal O_C(-1)^4\). Its dual is multiplication of quadrics by the coordinates of the plane, surjecting onto all cubics on the plane quartic.

Put
\[
        R=2H+W,\qquad \mathcal L=R+A_*+B_*,\qquad\deg\mathcal L=80 .
\]
Then \(K_\Gamma-R\sim V-H\), so \(H^1(\Gamma,R)=0\). Also \(R\) is generated at every point of \(A_*\cup B_*\) by the subsystem coming from \(2H\). Therefore
\[
 H^0(\Gamma,\mathcal L)\ \longrightarrow\
        H^0(A_*,\mathcal L)\oplus H^0(B_*,\mathcal L)               \tag{24}
\]
is onto. Its kernel allows a nonzero first derivative at each of these points. These two assertions spread over the integers after excluding a fixed finite set, using fixed bases and a rational linear splitting of (24). As a simpler alternative, degree eighty-eight works with \(4V+2H\), since the residual degree after both divisors is forty, greater than \(2g(\Gamma)\).

### 21.3. Fixing the group once

The complete linear system \(|\mathcal L|\) is very ample. The geometric group on an ordered section divisor and its Kummer roots is (19) with eighty marked factors. The proof is the hyperplane argument of §20.2 on this embedding. Hyperplanes through a single point of \(A_*\) give one independent ordering switch and a pure \(d\)-valuation on one factor. Hyperplanes through a single point of \(B_*\) give a nonzero \(w\)-valuation on just that factor. Both are transversal at a general such hyperplane, and the other seventy-nine points avoid all the cusp points. This gives the entire Kummer kernel by transitivity and (14).

Take a rational reference section \(\sigma_0\) with the full arithmetic group and the prescribed disjointness by Hilbert irreducibility. Its divisor avoids all bad points. Choose finitely many good congruences certifying this same group and disjointness for nearby rational sections, by §11.3 or by choosing Frobenius representatives on the already specialized splitting field. Choose a fixed finite \(S\) containing these primes, the primes over which the curve, the map of line bundles, (24) or the open family of elliptic curves fails to spread as above, and the primes at which the reference section meets either cusp divisor. Include 2 and 3. In fixed trivializations over \(M_*\) write the two evaluations of the reference section as \(a_0,b_0\in M_*^\times\), units outside \(S\). Enlarge \(S\) to clear denominators. At \(S\) and at infinity require the section to remain sufficiently close to \(\sigma_0\) so that the local fields and all local ratios are unchanged. This is possible by étaleness at its simple roots and local constancy for the smooth curves and isogenies. For the latter, one may keep the reduction data of integral Weierstrass equations and their quotients fixed by sufficiently high precision, using the finite steps of the local minimal-model and Tamagawa calculation and the valuation of the isogeny differential. The total local exponent at these fixed places is an integer \(m_0\). The section \(\sigma_0\) and this set can be fixed before \(m\).

### 21.4. Spending just one moving ray prime

Let \(m-m_0\) be the desired correction. Choose \(|m-m_0|\) distinct large primes \(\ell\equiv2\bmod3\), outside \(S\), each with one selected degree-one place of \(M_*\). The marked curve has a rational integral point of \(A_*\) at that place. At the selected place prescribe valuation two for \(a=\sigma|_{A_*}\), and prescribe units at all the other places over this rational prime. Keep \(b=\sigma|_{B_*}\) a unit at all these places. We may keep \(b=b_0\) exactly.

To deal with approximation at infinity choose one further fixed prime \(p_0\equiv1\bmod 3\) outside all the controls. No approximation is required there. Its total ratio exponent is always zero. In fact every completion above it contains \(\zeta_3\), the distinguished isogeny identifies with \(1-\zeta_3\) on a \(j=0\) model, and its ratio is one by cancellation on the finite torsion quotient of an open pro-\(p_0\) group. This uses that the three flex differences on a Hessian side are the fixed direction of the order-three plane automorphism multiplying the distinguished coordinate by \(\zeta_3\).

Choose a large power \(B=p_0^n\) congruent to one to the required precisions at all other finite controls. Apply the prime-element theorem to \(a'=Ba\) in \(M_*\). The prescribed fractional ideal has the indicated valuations at \(S\), valuation two at the selected degree-one places, and valuation zero elsewhere. Prescribe generating residue classes there and also at \(p_0\) for \(a'\), and prescribe \(a'/B\) close to \(a_0\) at all archimedean embeddings. By [Kai's fractional-ideal formulation of Mitsui, Theorem 3.1.1](https://arxiv.org/pdf/2209.11816#page=10) in a fixed archimedean box and at fixed modulus, \(a'\) can be taken to generate this ideal times one prime of absolute degree one for all sufficiently large such scales. Prime powers and higher-degree primes, if included, are negligible by the elementary ideal count on a compact archimedean box away from zero. Thus \(a\) has only the one additional prime \(\mathfrak q\) of valuation one, besides the unrestricted fixed \(p_0\). We can take its underlying rational prime away from all previously specified primes.

Now use (24). At the selected degree-one places, choose a derivative in its kernel so the section has a simple zero modulo \(\ell\) at the indicated point of \(A_*\). With a local cusp parameter \(q\), the zero of the section lifts to a point with
\[
                 q\equiv-\frac{\sigma(0)}{\sigma'(0)}
                                \pmod{\ell^3},
                 \qquad v_\ell(q)=2
\]
in a local trivialization. Here \(\sigma(0)\) is the prescribed evaluation times a unit. The nonzero derivative modulo \(\ell\) can be varied arbitrarily, so choose \(3q\) square or nonsquare as needed. This gives exactly the desired \(+1\) or \(-1\) by (20). At \(\mathfrak q\) likewise make the derivative nonzero at the corresponding rational residue point of \(A_*\). This time the local cusp parameter has valuation one, so the ordering quadratic is ramified. Both \(T\) and its Tate dual have no invariants there, even under inertia, and local duality gives zero first cohomology for each. Thus the additional prime costs zero in (23). At every new prime only the selected factor meets a cusp because the other evaluations are units. Simplicity of this zero leaves a single rational local factor there.

All the derivative choices, the original neighbourhood at \(S\) and the archimedean neighbourhood are simultaneously realizable by approximation in the kernel of (24). Indeed the rational splitting gives a particular lift integral outside the fixed bad places and \(p_0\). Use additive strong approximation away from \(p_0\) in the coefficient lattice of the kernel. The restriction \(b=b_0\) stays a unit away from \(S\), ensuring a nonzero reduction of the section at every other controlled integral place. Its divisor avoids the cusps in reduction wherever both evaluations are units. Any bad reduction there is excluded by the fixed model of the family. The Hilbert certificates retained at \(S\) ensure a single degree-eighty field and the full group.

This proves (23) by the same ratio formula as (21). The parity and central-zero assertions follow from the references in §19.3 and §9, since no global 3-torsion survives. The cubic mark is nonzero by the full group. If \(x\) was chosen on \(X\), its actual realization is exactly as in §20.3.

### 21.5. What still separates rank and the mark

In particular \(m=1\) guarantees positive rank under the finiteness input. Let \(s=\dim\operatorname{Sel}_{\widehat\phi}(E'/F)\) for this member. Then the first group has dimension \(s+1\). The rank \(r\) is odd and at most \(2s+1\), and the two isogeny Sha kernels have total dimension \(2s+1-r\) by the two Kummer sequences. Thus \(s=0\) suffices, as does rank \(2s+1\). For smaller positive rank the dimension equality by itself need not identify the first marked line with the image of points. Here the fields have controlled degree and the signed local ratio is exact. Neither property bounds \(s\) by zero. The missing step is to realize this one specified line in the integral point quotient, or to supply a stopping criterion detecting the opposite outcome uniformly.

## 22. The positive-rank conclusion on geometrically cyclic surfaces

The following completes the positive-rank reduction across all of the cases left by the elementary exits. For cyclic surfaces the degrees can be much smaller. As before rank parity uses the finiteness assumption in §9 and the assertion of a central zero uses its rank identity.

### 22.1. A vertex over a field without \(\zeta_3\)

Suppose a pure vertex is defined over a field \(k\) of degree at most four prime to three and \(k\) does not contain \(\zeta_3\). Write
\[
                           X:\quad a Z^3+g(X_1,X_2,X_3)=0
\]
over this field. The plane cubic \(g=0\) is smooth. Choose a general pencil of lines through a point \(p\) of the base plane. We use the planes on \(X\) obtained by adjoining the pure vertex to a line of the pencil. The line intersection on \(g=0\) is a geometrically connected degree-three cover of the pencil with six simple branch values. Indeed projection from a general point of the plane cubic's ambient plane, off the curve and its finitely many inflection tangents, has precisely ordinary tangencies as branch points, and Riemann–Hurwitz gives six. The marked planes already have the pure vertex distinguished. Their only singular sections are ordinary cusps with this vertex surviving. Choose the six branch values to form one field \(M_*\) disjoint from \(k(\zeta_3)\), by Hilbert irreducibility in \(p\) applied to the tangent-line incidence, a ruled variety over the smooth plane cubic.

There are only finitely many finite primes where a member of this pencil might be locally insoluble. Away from small and bad primes and the reductions of the incidence of \(p\) with the nine inflection tangents, every member over any extension has a smooth residue point by §2. At the original small and bad primes impose on \(p\) the following open conditions in the Hilbert choice. Take projections of smooth local points of \(X\) and choose \(p\) near such a projection. A general line through the projection has smooth section containing the chosen local point, so there is an open of parameters with soluble sections by local continuity. The projections can be taken off \(g=0\) by perturbing. At the additional large good primes where the pencil meets an inflection tangent in reduction, choose any residue line in the pencil different from those tangents, possible since there are at most nine. A local integral parametrization of the pencil suffices for this choice. This produces a nonempty local open of parameters at every exceptional prime.

Now take degree-seven section divisors on this \(\mathbf P^1_k\). At those exceptional places choose the reference divisor close to seven distinct local parameters in the indicated opens. At all other primes the uniform local solubility applies. The marked and Kummer data can be kept independent by Hilbert irreducibility. Over geometric constants the triple cover from \(g=0\) has group \(S_3\) by its simple branching and transitivity. Its sign cover is the ordering cover over those constants. Over the sign cover the flex cube root \(w\) gives the nontrivial remaining degree-three extension, unramified at the tangencies. The class \(d\) has nonzero valuation modulo three there by (14), so the two are independent. These statements persist at the generic degree-seven incidence, since adjoining the coefficients of a general section vanishing at a given parameter is a purely transcendental extension. Choose the rational reference divisor with these groups and disjointness from \(k(\zeta_3)\) by Hilbert irreducibility with the local conditions, and keep finitely many certificates for them as in §21.3.

Evaluation of \(\mathcal O(7)\) on the six tangencies is onto with kernel \(\mathcal O(1)\) on the level of residual sections. Repeat §21.4 over \(k\), using just the surviving-vertex divisor. Choose the active places of \(k\) with residue cardinality \(2\bmod3\) and a split degree-one place of \(M_*\), by Chebotarev and the prescribed disjointness. Use a rational helper prime congruent to one modulo three and allow all places above it in strong approximation. A uniformizer of the cusp transverse parameter is again the local \(q\) of (12), since the tangencies are simple. Thus every desired signed ratio exponent is attained with the single extra prime of exponent zero. The ratio calculation works over arbitrary such local fields by the same torsion and local cohomology argument. In particular an odd exponent gives positive rank on a single degree-seven marked field over \(k\), with nonzero flex mark independent of the torsion class after diagonalizing. The field degree over \(\mathbf Q\) is at most twenty-eight.

### 22.2. Four vertices with cyclotomic fields

If no pure vertex as in §22.1 exists, there are four vertices and every vertex field contains \(\zeta_3\). Indeed a size-three orbit would leave a rational vertex. The remaining orbit possibilities have sizes two and four. On each orbit the inclusion of the cyclotomic field gives an equivariant map of the vertices to its two embeddings. This partitions the four vertices into two colour classes of size two, exchanged by cyclotomic conjugation. The faithful permutation group of the vertex splitting field therefore lies in the order-eight group preserving such a partition. The subfield \(k\) fixed by a complex conjugation has degree at most four, prime to three, and does not contain \(\zeta_3\). Over it the vertices come in two pairs, each exchanged by that conjugation, and the two corresponding vector subspaces descend. Hence over \(k\)
\[
                X:\quad P_1(X_1,X_2)+P_2(X_3,X_4)=0
\]
with each binary cubic separable and its two diagonal vertices ordered over \(k(\zeta_3)\). If either binary cubic has a rational root we are done. Otherwise the two root fields \(M,L\) are cyclic cubic extensions of \(k\), since the root permutation sign is the product of the ordering and cyclotomic signs. Write
\[
 P_1=aN_{M/k}(X_1-\alpha X_2),\qquad
 P_2=bN_{L/k}(X_3-\beta X_4)
\]
with \(a,b\) nonzero after linear changes.

Use the pencil
\[
                 C_t:\quad P_1(X_1,X_2)+P_2(t,1) Z^3=0 .
\]
Its flex direction \(T\) on \(Z=0\) is constant, the dual is \(\mu_3\), and the marked root triple is the fixed field \(M\). We now produce degree-four fields over \(k\), disjoint from \(M k(\zeta_3)\), retaining the nonzero mark and allowing the total local exponent to be decreased by any nonnegative integer from a fixed starting value.

Take \(S\) containing the small primes, bad primes, ramification and the nonunit places of \(a,b\). For every finite \(v\in S\) take four distinct finite parameters close to the projection of a general local point of \(X\), keeping all four sections locally soluble. Such a projection is possible with \(X_4\ne0\) by local perturbation. Choose a reference quartic \(\sigma_0(T)\) with these local roots up to small errors and nonzero value at \(\beta\). Require its degree-four field to be disjoint from \(M k(\zeta_3)\), with the diagonal \(d\) remaining noncube even there after composing with these constants. This is a Hilbert condition since \(d\) has simple zeros at the three roots of \(P_2\) on the pencil and the generic incidence with a quartic is again a projective bundle. Retain finitely many good Frobenius congruences certifying this Hilbert condition. At these primes take integral reference polynomials with \(\sigma_0(\beta)\) a unit in every factor. They can be chosen by first selecting the congruences on the open of quartics avoiding the three bad parameters, then using approximation to choose \(\sigma_0\). We do not enlarge the controls by arbitrary prime divisors of the reference value \(\sigma_0(\beta)\).

To verify the one-prime compatibility, let \(\chi\) be the cyclic character of \(M/k\). For a soluble local member with \(P_2(t,1)\ne0\) we have
\[
               (\chi,P_2(t,1))_v=(\chi,-a)_v .
\]
Indeed if the first binary form has no local root, divide by \(Z^3\) and use the norm description. If there is a local root the extension splits. Hence at the original places the invariant of \((\chi,N_{L/k}\sigma_0(\beta))\) agrees with that of \((\chi,(-a/b)^4)\) because the leading coefficient contributes a cube to the norm, and the four parameter evaluations give the indicated product. The same equality holds at the added good congruence primes by unramifiedness and unit values. At the archimedean places the cubic character is trivial. The invariants therefore sum to zero.

Choose any number of fresh places of \(k\) split in \(M,L\) and inert in \(k(\zeta_3)\). At each make \(\sigma(\beta)\) have valuation two at a single selected place of \(L\), with unit values elsewhere above the same prime. This does not change the invariant sum. For the other finite controls keep \(\sigma(\beta)\) sufficiently close to the reference value. By the ray-prime argument of §11.2 over \(L/k\), one can choose this value with only one further prime of valuation one, of relative degree one, splitting in \(ML/L\). The compatibility just proved is precisely that for \(\chi|_L\) by the projection formula. One can keep the cyclotomic sign of the extra prime independent of the number of fresh places. Use a ray modulus containing the conductor of the quadratic character of \(L(\zeta_3)/L\) and the real places, fixing signs of the generator at those places. At the fresh places the new valuations are even and hence contribute trivially to this unramified quadratic character. At all other controlled places the values are fixed up to sufficient precision. The quadratic sign of the allowed prime is thus the same for all the choices. The class with that sign and trivial cubic projection is compatible with the ray field, since it contains both character fields. The residue degree condition ensures that the underlying prime splits in \(M\) as well.

Lift the resulting value to a quartic by evaluation at \(\beta\). Its kernel consists of \(P_2(T,1)\) times the linear polynomials. As in §21.4 make the derivative a unit at the selected place above each new prime and at the further prime, keeping the prescribed finite approximations and integrality elsewhere. At all real embeddings take the free linear polynomial large enough to dominate the particular lift, with its root away from the three distinct real roots of \(P_2\). These roots are real since the extension is cyclic cubic. This can be achieved by adding a sufficiently large positive integer multiple of one fixed linear polynomial times \(P_2\), after clearing denominators and the finite congruences. It keeps the archimedean degrees and exponents fixed. Disjointness and independence remain certified by the original congruences.

At every fresh prime there is exactly one rational local factor where \(P_2(t,1)\) has valuation two. At the further prime the valuation is one. At all other factors outside the controls the sections have good reduction. This follows from the evaluations on the three bad parameters and the simple-zero condition just imposed. Local solubility at all the new places holds since \(M\) splits there. At an affected place the local character on \(T\) is constant and the parameter \(d\) has nonzero valuation modulo three in the diagonal field, which is unramified there. Thus the local torsion calculation in §13.2 gives exponent \(-1\) for residue cardinality \(2\bmod 3\) and zero for \(1\bmod 3\). The further prime makes a fixed contribution by its fixed quadratic sign. The total exponent can therefore be decreased by any prescribed nonnegative number from one fixed starting value.

Choose an odd total exponent. The rational kernel now has dimension one, but the rational 3-torsion dimension in the parity formula of §19.3 also enters the 3-Kummer exact sequence, so the rank is again odd under finiteness. The degree over \(\mathbf Q\) is at most sixteen. The fixed cyclic mark stays nonzero by the disjointness. The saturation test is unchanged in form despite the rational kernel. In the cyclic flex extension \(N/F\), independence gives \(E(N)[3^\infty]=T=E(F)[3^\infty]\). The invariant free classes modulo the free lattice over \(F\) inject by the torsion connecting map into \(H^1(\operatorname{Gal}(N/F),E(N)_{\rm tors})=H^1(C_3,T)\), a single line. The prime-to-three part contributes nothing. This line is generated by the flex cocycle. The same proof as (15) with that connecting map gives index three exactly for a genuine mark.

The positive-rank statement is consequently uniform across the cyclic and noncyclic cases after the positive exits. It does not establish realization of the marked class on the positive-rank members.

## 23. Simultaneous odd ranks and the relative rank of the flex field

The degree-eighty construction has a further use. It gives simultaneous odd ranks in the original and reciprocal cubic characters and in their standard-representation companions. The parity inputs below use the finiteness in §9. The finite local ratio computations are independent of that assumption.

Write
\[
 E^0_u:\ y^2=x^3-432u^2,\qquad
 K=F(\sqrt{\delta})
\]
for the cubic twists and the ordering field. Let \(N/F\) be the degree-three flex field from the distinguished side. Use the rational frames of §17, so that \(d\in F^\times\) and \(\tau w=w^{-1}\) in \(K^\times\). The actual Jacobian is the quadratic twist of \(E^0_d\) by \(\delta\). Indeed the ordering involution exchanges the second and third coordinates, acting by minus one on the invariant differential of the diagonal Jacobian model. Equivalently the discriminant of the diagonalizing coordinate matrix contributes the squareclass \(\delta\) to the determinant twist. This yields the model \(y^2=x^3-432\delta^3 d^2\).

**Simultaneous conclusion.** The sections in §21 can be chosen, still with all the stated geometric group and local conclusions concerning the mark, so that for all four \(F\)-curves
\[
                E^0_d,\quad E^0_{d^{-1}},\quad
                (E^0_d)^{(\delta)},\quad (E^0_{d^{-1}})^{(\delta)}
\]
both the rank over \(F\) and the additional rank over \(N\) are odd. Here an additional prime is allowed for each of the two cusp divisors. This is a simultaneous assertion on one field and one member. The signed ratio exponent on the actual Jacobian can at the same time be set to any prescribed odd integer.

### 23.1. A rank identity

For any of \(u=d,d^{-1}\) and for either the trivial or the ordering twist of \(E^0_u\), denote the resulting \(F\)-curve by \(J\). Then
\[
           \operatorname{rank}J(N)-\operatorname{rank}J(F)
                        =\operatorname{rank}E^0_{u w}(K).              \tag{25}
\]
The conjugate curve with \(w^{-1}\) has the same rank.

To check this, first adjoin \(\zeta_3\), writing \(F_1=F(\zeta_3)\) and similarly for \(K,N\). The flex closure over \(F_1\) is \(M_1=K_1(\sqrt[3]w)\) with group \(S_3\), and the quadratic subfield is \(K_1\). On the ordinary rational point space \(J(M_1)\otimes\mathbf Q\) the difference of the dimensions of the transposition-fixed space and the full invariant space is the multiplicity of the standard representation. It equals the multiplicity of a specified nontrivial character of \(C_3\) on restriction after complexification, by induction from \(C_3\). On \(K_1\) the ordering twist disappears. The two complex multiplication eigenspaces are preserved separately by \(S_3\), since \(\zeta_3\) is in \(F_1\). On either eigenspace the two nontrivial cubic characters have equal multiplicity, by the transposition. Twisting \(E^0_u\) by \(w\) over \(K_1\) takes one of those characters on one eigenspace and the inverse on the other. The sum is therefore exactly the indicated standard multiplicity. This proves (25) over the subscript-one fields. Finally none of \(F,N,K\) contains \(\zeta_3\). Adjoining it doubles the rank of each \(j=0\) elliptic curve, since its quadratic twist by \(-3\) is isogenous by the standard rational 3-isogeny. Division by two proves (25).

### 23.2. Pairing the fixed local data

The bundle of §21 is a square. The invariant \(c_6\) of a plane section is a section of \(\mathcal O(6)\) on plane space, by its determinant weight. On \(C\) it vanishes simply at precisely the twenty-four cusps by (12). Thus \(A_*+2B_*\sim6H\) and
\[
                   \mathcal L\sim 8H-2W=2\mathcal L_0,
                     \qquad \mathcal L_0=4H-W .
\]
The latter bundle has degree forty and is very ample. Trivialize the evaluations of \(\mathcal L\) on both bad divisors by squares of frames for \(\mathcal L_0\).

Fix a finite set \(S\) containing the original bad primes of the construction, including 2 and 3, and the primes needed for integral models of all the displayed curves and isogenies away from the cusp divisors. At each of these and at infinity use a local section of the form \(\sigma_1\sigma_2\), where the two sections of \(\mathcal L_0\) are general and sufficiently close. Their simple supports are disjoint and avoid the bad divisors. They give pairs of isomorphic local field factors with the same local curve, twist and character classes up to the relevant square and cube classes. This follows by étaleness and local constancy. It remains true for sections of \(\mathcal L\) close to the product. Consequently the sums of the local exponents at each such prime for all the curves in (25), on either side of that identity, are even. Both evaluations in (24) are local squares there, by closeness in the square frames.

The finitely many further Hilbert conditions, including disjointness, can be forced at good primes on the open of simple divisors avoiding all cusp points. Thus both evaluations are units there and each local exponent is zero. The conditions are chosen before lifting the evaluations, so no additional global support of a reference section need be retained. Use (24) independently on \(A_*,B_*\) with these fixed local requirements and the active conditions below. Choose the same unrestricted helper prime as in §21.4. Allow one extra prime in each evaluation, of valuation one and degree one in \(M_*\), choosing the second away from the first. The independent prime-element argument works with the same sufficiently large scale \(p_0^n\) or with different such scales. Keeping all selected positive valuations even forces both additional primes to have rational residue characteristic congruent to one modulo three. Indeed at the original bad places and at infinity the evaluation is a local square. At all further controls away from three its valuation is even, and the helper prime splits in the cyclotomic field. Apply reciprocity for \(M_*(\zeta_3)/M_*\) to each evaluation separately. The only remaining prime in it must have trivial quadratic Frobenius. Both additional primes therefore contribute zero to every ratio in question, since all their completions contain \(\zeta_3\) and have residue characteristic different from three.

### 23.3. Moving local data

Take any number of \(A_+\) and \(A_-\) choices of valuation two as in §21.4, and in addition choose one or more new primes \(\ell\equiv2\bmod 3\) with a degree-one place on \(B_*\). There prescribe valuation two for the \(B_*\) evaluation, keeping the other evaluations units above \(\ell\). The derivative is made invertible at this place by (24), exactly as at \(A_*\). There is a single affected marked factor, with local coalescence parameter \(s\) of valuation two. The ordering splits there, because the survivor is rational and distinct from the remaining coalescing vertex. On its two orderings the classes are \(w=d\) and \(w=d^{-1}\) modulo cubes, and \(d\) has nonzero valuation modulo three, by (14). In particular for either \(u=d,d^{-1}\) exactly one of the two factors over \(K\) has noncube \(u w\), and the other has good reduction on \(E^0_{u w}\).

The following are the contributions to the total exponents of the standard 3-isogenies. Each entry in a column holds for both choices of \(u\).
\[
 \begin{array}{c|rrr}
 & (E^0_u)^{(\delta)}/F & E^0_u/F & E^0_{u w}/K \\ \hline
 A_+ & 1&1&2\\
 A_- &-1&1&0\\
 B_* & 1&1&1
 \end{array}                                                        \tag{26}
\]
Indeed at \(A_+\) and \(A_-\) the class \(w\) is a cube. In the nonsplit case the ordering field has residue cardinality one modulo three. At \(B_*\) use the single active factor just computed. The torsion calculation of §13.2 applies to all noncube valuations of \(u\) and of \(u w\). Other marked factors at these primes have unit data and smooth reduction by the fixed models. The helper prime contributes zero by construction.

Use an odd number of \(B_*\) choices and an even total number of \(A_+,A_-\). All three columns have odd sums. Their fixed contributions have already been made even. Varying the two \(A\) counts yields any requested odd total for the first column while retaining oddness of the other columns. This proves the simultaneous rank claim by (25) and the parity formula, with every field chosen just once. The interpolation is defined over \(\mathbf Q\) on the fixed genus-nineteen curve \(\Gamma\).

This gives both old and new ranks in the very extension that tests the mark in (15). The test uses the saturation of the old summand inside this enlarged point lattice. The new points given by (25) belong rationally to the complementary standard summand. The rank argument does not supply the integral gluing in (15).

## 24. Six simultaneous irreducible Artin twists of a fixed CM summand

Here is the precise interpretation of §23 for the [order theorem in the Artin-twist manuscript](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L183). Put \(n=80,\ k=\mathbf Q(\zeta_3)\), and let \(\mathcal D\) be the full splitting field in §21.3. Put
\[
 G=\operatorname{Gal}(\mathcal D/k)=(C_3\times S_3)^n\rtimes S_n,
 \qquad \widetilde G=\operatorname{Gal}(\mathcal D/\mathbf Q).
\]
Use the fixed curve \(E_0=E^0_1/\mathbf Q\). Let \(e\) be the complex idempotent over \(k\) selecting the eigenvalue \(\zeta_3\) of \([\zeta_3]:(x,y)\mapsto(\zeta_3 x,y)\).

Take \(H=\operatorname{Gal}(\mathcal D/Fk)\), the stabilizer of the chosen marked sheet, and use the projection of \(H\) onto its \(C_3\times S_3\) factor there. Write \(\chi\) for the character \(g\mapsto g(\sqrt[3]d)/\sqrt[3]d\) of \(C_3\). On \(S_3\) write \(\eta_0,\eta_1,\eta_2\) for the trivial, sign and standard representations respectively. For \(a=1,-1\) put
\[
 \rho_{a,j}=\operatorname{Ind}_H^G(\chi^a\otimes\eta_j).
\]
All six are irreducible and pairwise nonisomorphic. Indeed on the normal subgroup \(C_3^n\) of the \(d\)-multipliers a given induction has \(n\) different weights, with each weight space an irreducible module for its stabilizer, and the weights form one orbit. The two values of \(a\) have disjoint weight orbits, and the three stabilizer modules for fixed \(a\) are different. Cyclotomic conjugation exchanges the two inductions at each \(j\), since it inverts the \(d\)-multipliers and acts by an inner automorphism on each \(S_3\) factor.

In the conventions of the order theorem there are exact identities of finite Euler products
\[
 \begin{array}{rcl}
 L(E_0/k,e,\rho_{a,0},s)&=&L(E^0_{d^a}/F,s),\\
 L(E_0/k,e,\rho_{a,1},s)&=&L((E^0_{d^a})^{(\delta)}/F,s),\\
 L(E_0/k,e,\rho_{a,2},s)&=&L(E^0_{d^a w}/K,s).
 \end{array}                                                       \tag{27}
\]
For the third identity first induce the character \(g(\sqrt[3]w)/\sqrt[3]w\) of the alternating subgroup on the chosen sheet. This gives the standard representation. Transitivity of induction thus reduces the three computations to characters over \(Fk,Fk,Kk\), respectively. On \(u\) equal to \(d^a\) or \(d^a w\) the isomorphism \(E^0_u\to E_0\) over a splitting field sends \((x,y)\) to \((x/r^2,y/u)\), \(r^3=u\). Its conjugate by \(g\) is its composite with \([g(r)/r]\) on the target. Pullback on the chosen cohomology summand gives exactly that character twist. An ordering twist adds the factor \(\eta_1\). For any of the three curves in (27), its cohomology over its displayed base field is induced from its chosen CM summand over the field with \(\zeta_3\) adjoined, since that quadratic involution exchanges the two summands. This proves the identities by local Artin induction, also at ramified places using inertia invariants after tensoring.

Consequently all six orders for \(E_0/k,e\) are odd and positive for the same specialization, subject to the inputs of §§9 and 23. Their dimensions as twisting representations are \(80,80,160\) for each value of \(a\). On the rational field, \(\Theta_j=\operatorname{Ind}_G^{\widetilde G}\rho_{1,j}\) give three pairwise distinct irreducibles of dimensions \(160,160,320\). The full-cohomology factor \(L(E_0/\mathbf Q,\Theta_j,s)\) is the product of the two factors in row \(j\) of (27). This follows by conjugating the other CM summand by cyclotomic conjugation. In particular all three orders are even and at least two. The prescribed odd exponent of (23) can be retained throughout.

This supplies simultaneous positive multiplicities in the precise \(d,w\) representations recovered by the plane construction. Formula (27) also identifies the scalar leading terms in this calculation with the separate fieldwise leading terms. The missing information includes the index of the old sublattice in (15).

## 25. A limitation even with all the permutation and CM symmetries retained

This is a module calculation, with no assertion of realizability by point groups. The comparison is designed to keep the full arithmetic group of §24, its torsion action, and the simultaneous old and new positive ranks. It isolates which integral information a further argument must obtain.

We may require in §21.3 disjointness from \(k(E_0[9])\) over \(k\). Then the actual 3-primary torsion of \(E_0(\mathcal D)\) is \(E_0[3]\). The points \((12,36)\), \((0,12\sqrt{-3})\) are independent 3-torsion points over \(k\), and reduction at a degree-one prime over seven gives exactly nine points. Put
\[
  \mathcal O=\mathbf Z_3[\zeta_3],\qquad \pi=\zeta_3-\zeta_3^2,\qquad
  T_0=(\mathcal O/3)e_0.
\]
The torsion is \(T_0\) with \(e_0=(12,36)\), since this point is not fixed by \([\zeta_3]\), and \(\pi^2=-3\). The group \(G\) acts trivially on \(T_0\), and the extra cyclotomic involution \(\tau\) acts by coefficient conjugation. Use the lift of \(\tau\) which fixes the chosen cube roots and ordered frames, as in §17.

For \(b=0,1\) take the same \(\mathcal O\)-module
\[
                 U_b=T_0\oplus\bigoplus_{i=1}^n\mathcal O p_i .
\]
For the \(i\)-th factor write \(r_i,t_i,s_i\) for the \(d\)-multiplier, the \(w\)-multiplier and the order switch. Define the actions
\[
      r_i p_i=\zeta_3 p_i,\qquad t_i p_i=p_i+b\pi e_0,\qquad
      s_i p_i=-p_i .
\]
All other \(p_j\) are fixed by these three elements. The permutations relabel the \(p_i\), and \(\tau\) fixes every \(p_i\) with semilinear action. These are representations of the entire \(\widetilde G\). The commutation of \(r_i,t_i\) uses \((\zeta_3-1)\pi e_0=0\). The switch inverts \(t_i\), and \(\tau\) inverts both multipliers. The two modules have identical torsion and identical free quotient even integrally.

Add identical split free summands to both modules, one for each of the other five induced representations in §24. For these use the same induction over \(\mathcal O\), with the ordinary integral sign, trivial and standard lattices, and with \(\tau\) acting on coefficients. On the standard lattice at the chosen sheet also let \(\tau\) act by the matrix of its switch \(s_i\), so that it inverts the corresponding \(t_i\). Equivalently use the conjugating reflection on the two-dimensional standard representation before inducing. In each model all six CM multiplicities are then one. Further identical split summands can be inserted. At the rational level one may use identical invariant pairings.

Consider the first sheet. On the stabilizer \(\widetilde H\) of this sheet twist the action by \(\chi^{-1}\eta_1\), with the \(d\)-multiplier read as a semilinear cocycle on adding \(\tau\). This is the point action for \(J=(E^0_d)^{(\delta)}\) after identification with \(E_0\), by the formula before (27). The chosen flex stabilizer over \(F\) has first \(w\)-translation zero. It is generated by \(r_1,s_1,\tau\) and the factors and permutations away from this sheet, since \(s_1\) and \(\tau\) both fix the flex of label zero and reverse the other two. The twisted torsion fixed by this subgroup is zero, by \(s_1\).

The rational old point subspace on the indicated summand is \(\mathbf Q_3 p_1\), since \(\tau\) fixes \(p_1\). The other five summands contribute no old points. In both models the saturated lattice over the flex field is \(\mathbf Z_3p_1\). In \(U_0\) this is also the old lattice. In \(U_1\) the old lattice is \(3\mathbf Z_3p_1\), since the \(t_1\) translation has exact order three and cannot be absorbed in torsion. On this point the connecting cocycle in the second model takes \(t_1\) to \(\pi e_0\) and vanishes on the flex stabilizer, so it represents the required nonzero flex line. Thus the index in (15) is respectively one and three.

Even the dimensions of the two first Selmer spaces and the adjointness equations for finite alternating groups permit this ambiguity at the level of the displayed data. In the model for the dual curve \(J'\) twist further by the cyclotomic sign. The old lattice is \(\pi\mathbf Z_3p_1\) for both values of \(b\), since \(\overline\pi=-\pi\) and \(\pi^2e_0=0\). Up to units the two isogenies act by \(\pi,-\pi\). The point quotient dimensions for \(\phi,\widehat\phi\) are \(b,1-b\). For \(b=0\) take abstract alternating groups \(V=\mathbf F_3^2,V'=0\) with zero maps. For \(b=1\) take \(V=V'=\mathbf F_3^2\) with standard alternating forms, and maps \(\operatorname{diag}(1,0),\operatorname{diag}(0,1)\). These maps are adjoint, with both composites multiplication by three. Adding the kernel dimensions to the corresponding point quotient dimensions gives \(2,1\) in either case, precisely the first unresolved pattern \(m=1,\ s=1\) in §21.5. In the first case the mark can be taken in the first kernel, and in the second it comes from the point quotient.

This last check concerns the two individual alternating groups and first dimensions only. It does not construct all restriction and corestriction maps on a Selmer complex or give an arithmetic counterexample. In particular a theorem controlling actual integral extension classes, high lifts, or localized Kummer lines would add information beyond this check.

## 26. A square ambiguity in simultaneous scalar leading terms

The two models in §25 also give an elementary check on attempts to extract the index from a list of fieldwise scalar leading terms alone. Use \(\mathbf Z[\zeta_3]\) in the same formulas for integral lattices. There is an equivariant injection
\[
                   j:U_0\longrightarrow U_1,\qquad p_i\longmapsto3p_i
\]
acting as the identity on \(T_0\) and the additional free summands. The translation on \(3p_i\) is zero. Give the free spaces invariant positive definite forms for which \(j\) is a rational isometry, obtained by taking an invariant form on the source and transporting it. These forms can have the CM adjoint property by averaging also over the scalar roots of unity.

For every subgroup \(D\) of \(\widetilde G\) put \(B_D=U_1^D/j(U_0^D)\). This is a finite 3-group since the whole cokernel is killed by three and the map is injective. The torsion on invariants is unchanged, so the ratio of the regulators of the two invariant lattices, target divided by source, is \(|B_D|^{-2}\), retaining the same degree normalization in each model. The finite alternating group
\[
             B_D\oplus B_D^\vee,\qquad
             ((b,f),(c,g))\longmapsto f(c)-g(b)
\]
compensates this ratio exactly in a product of scalar BSD shape. The \(B_D\) themselves have compatible restrictions, transfers and conjugations since they are cokernels on invariants of one module map, and the dual functor has the arrows interchanged. The same calculation works after fixing one semilinear twist on a subgroup and taking all subgroups beneath it. In particular at the two twisted old groups of §25 the correction sizes \(|B_D|\) are one for \(J\) and three for \(J'\), in agreement with the orders of the alternating groups there.

The assertion is an ambiguity of formal scalar products with unknown regulator and finite-group order. It keeps the rational point-space pairings isometric across the diagram. It does not assert equality of integral cohomology determinants with all arithmetic maps specified, or imply that the finite correction functor occurs in arithmetic. Thus it leaves open methods which recover some of those maps or independently bound the finite groups.

## 27. A single pair of places comparing all three first Selmer groups

There is a stronger local comparison over the ordering field. We first give the argument in the absence of geometric Eckardt points. The new feature is that the marked ratio can cause a change of the local first Selmer condition at only **one** place for each of the two companion twists. The places for the two twists are exchanged by ordering.

Assume \(X\) is noncyclic with no Eckardt points, and the surface Brauer–Manin set is nonempty. We continue to assume the elementary positive exits have not occurred. One may work over an imaginary quadratic \(k_0\ne\mathbf Q(\zeta_3)\), with a single marked field \([F:k_0]=112\) and \([K:F]=2\) the ordering extension. The marked, ordered and cubic groups over \(k_0(\zeta_3)\) are still the full groups of §24 with \(n=112\). Put
\[
              A_a=E^0_{d^a},\qquad B_a=E^0_{d^a w},\qquad
              B'_a=E^0_{d^a/w},\qquad a=1,-1.
\]
For an untwisted-order model over \(K\), write \(X(D)\subset K^\times/K^{\times3}\) for the first Selmer space of \(D\) with kernel \(\mu_3\), and \(Y(D)\subset H^1(K,\mathbf Z/3)\) for the dual first space. Use compatible identifications of these kernels for all the cubic twists. There is a pair of degree-one places \(v_+,v_-\) of \(K\) over one place of \(F\), of residue cardinality \(2\bmod3\), with the following properties.

* The local first conditions of \(A_a,B_a\) agree everywhere except at \(v_{-a}\), where that of \(A_a\) is full and that of \(B_a\) is zero. For \(B'_a\) the exceptional place is \(v_a\).
* With \(X_{0,a}\) the kernel of both valuations on \(X(A_a)\), we have
\[
 \begin{array}{rcl}
 X(A_a)&=& X_{0,a}\oplus \langle d,w\rangle,\\
 X(B_a)&=& X_{0,a}\oplus \langle d^a w\rangle,\\
 X(B'_a)&=& X_{0,a}\oplus \langle d^a/w\rangle,\\
 Y(B_a)&=& Y(B'_a)=Y(A_a).
 \end{array}                                                       \tag{28}
\]
* The global ratio exponents are one for \(A_a/F\), its ordering twist over \(F\), and \(B_a/K\), and two for \(A_a/K\). Thus the simultaneous odd ranks of §23 hold, including the additional ranks over the flex field, with its stated finiteness input.

### 27.1. The finitely many initial conditions

Fix \(S_X\) before choosing the centre. Include 2 and 3, all bad primes of \(X\), and all primes where the geometric statements about the parabolic complete intersection and the list of possible singular sections used below fail to specialize. Include also all primes below an absolute bound on the number of forbidden vertices in the next paragraph. Choose \(k_0\) imaginary with \(\zeta_3\) present locally at all those finite places, but absent globally, by weak approximation of a quadratic squareclass and a further disjointness condition. A general rational centre \(x\) from §11 can be taken near general local points \(x_p\) of \(X\) at these places, imposing also that the cusp field \(M_*\) retain degree twenty-four over \(k_0(\zeta_3)\). We write \(M=k_0 M_*\). This is a field disjoint from \(k_0(\zeta_3)\) over \(k_0\).

At any other rational prime there are at most forty-eight forbidden marked vertices over the residue algebraic closure for a given reduced centre. Indeed a singular \(c_4=0\) section is tangent at a parabolic point \(P\), and \(f(P,P,x)=0\). The parabolic curve is integral of degree twelve and contained in no quadric. The quadric is nonzero by smoothness, so there are at most twenty-four possibilities. A cubic surface plane section has no repeated line, since the tangent plane along a repeated line would be constant, contradicting finiteness of the Gauss map. In the absence of an Eckardt point, the remaining singular equianharmonic cubics are an ordinary cusp or the tangent union of a line and a smooth conic. Any limiting marked vertex \(v\) of such a plane satisfies \(\operatorname{rank}(B_v|_H)\le1\), a closed condition. In the models \(X_1^3+X_2^2X_3\) and \(X_1^2X_3+X_1 X_2^2\), this has respectively two and one projective solutions. For the second model the polar matrix up to nonzero scalings is
\[
        \begin{pmatrix}
        v_3&v_2&v_1\\v_2&v_1&0\\v_1&0&0
        \end{pmatrix}.
\]
This proves the bound for all reductions of the centre, including where the auxiliary curve has bad reduction.

Over \(k_0\) use the curve \(\Gamma\) of §21 and \(\mathcal L=7V\) of degree 112. Its evaluations on \(A_*,B_*\) are free as in (24), with arbitrary individual first derivative in the kernel, since the residual bundle has degree 64 on a curve of genus nineteen. The argument of §21.3 gives the full group and disjointness by finitely many open good congruences, which we impose. At all other extra finite controls outside \(S_X\), including bad primes of the auxiliary data for \(x\), take the section close to \(\ell(v)^7\) for a linear form on the vertex space whose reduction avoids all forbidden vertices. Such a form exists by the bound just proved. Then every marked factor has smooth plane reduction. To see openness one may work with the proper incidence of vertices and planes and use the pullback of \(\mathcal O(7)\) under its vertex map. Alternatively the closed fibre of the indicated section has only good planes after reduction. Properness and bounded degree of its zero divisor preserve this condition on perturbation. The section is nonzero on the curve, since its vertex image is not contained in a plane by (22). At the Hilbert places the same good reduction follows from the chosen good congruences.

At the places of \(S_X\) use instead a section near \(f(v,x,x)^7\), of divisor \(14W\) in §21.2. For the limiting local centre \(x_p\in X\), the points of \(W\) are all smooth marked sections and \(x_p\) belongs to the complementary side, hence is a flex there. Indeed that side is the line joining the two other Hessian vertices. The limiting flex triple has a rational point over the field of each parameter. This implies that the local mark remains zero for all factors if the centre and sections are sufficiently close. For a direct check use the family over the good centre open of §20.1, where the marked curve, vertex map and this hyperplane section extend. Its support at \(x_p\) avoids the cusps by §21.2. A smooth flex triple is finite étale there, so Hensel lifting gives the required local points in neighbourhoods over the residue fields of these finitely many parameters. Krasner's lemma, or a local étale chart, ensures this property on nearby factors. Degrees are bounded by 112 at a fixed completion. The same argument works if the limiting section has multiple zeros. Choose all neighbourhoods around simple supports avoiding \(A_*,B_*\) by a final small perturbation. This requires no global point of \(X\).

### 27.2. Choosing the two evaluation ideals

Take the finite control set to include all integral-model exceptions and denominators for evaluation and its splitting. Outside the controls use fixed integral data. There are no real places, so neither archimedean approximation nor a helper prime is necessary. The following version of the ray prescription is useful. For either evaluation in \(M\), one may approximate its finitely many nonzero local targets with exactly two new primes of absolute degree one, of valuations one and three, prescribing in advance the cyclotomic sign of the first prime.

Indeed prescribe the local generating neighbourhoods by one reference element \(c\in M^\times\) using weak approximation. Take a ray modulus on the controls large enough that a local ratio congruent to one meets the neighbourhoods, including the conductor of \(M(\zeta_3)/M\). Write \(\mathfrak a\) for the part of \((c)\) away from the controls. Choose a new degree-one prime \(\mathfrak q\) whose cyclotomic sign makes that of \(\mathfrak a\mathfrak q^{-3}\) the requested one. The sign can be changed since the third power acts invertibly on the quadratic quotient. Next choose a new degree-one prime \(\mathfrak p\) in the ray class of \(\mathfrak a\mathfrak q^{-3}\). Both choices are available by Chebotarev, excluding any given finite list of underlying rational primes. A ray generator of \(\mathfrak p\mathfrak q^3/\mathfrak a\) times \(c\) has precisely the required properties. All four underlying rational primes for the two evaluations can be distinct.

Use the split sign for the valuation-one prime on \(A_*\) and the inert sign for that on \(B_*\). At all four new places choose the derivative to be a unit at the unique indicated residue point. The lifting of the evaluations and all the finite congruences uses ordinary additive approximation in the kernel lattice, as in §21.4. Every other factor at these places stays off the cusp set. The resulting divisor is one full-group field by the retained Hilbert congruences. The local cusp parameter on each affected factor has the valuation of the corresponding evaluation.

### 27.3. Verifying the comparison

At the initial places over \(S_X\), the mark is zero and \(w\) is a cube. All companions over \(K\) have identical local conditions there. At good places with smooth plane reduction, all diagonal coefficients are units modulo cubes over the ordering field. This follows by lifting the three independent Hessian vertices over the unramified ordering algebra in residue characteristic greater than three. The local conditions are unramified on every companion. At the valuation-three \(B_*\) place, (14) likewise gives unit classes modulo cubes. At both \(A_*\) places the mark is zero by the survivor flex in §13, and the valuation-three place also gives unit classes modulo cubes over the ordering field. On \(F\) itself the \(A_*\) valuation-three place has good \(A_a\), and the ordering twist has ramified quadratic kernel with zero local cohomology. The valuation-one \(A_*\) place contains \(\zeta_3\), so it contributes zero to all exponents.

At the valuation-one \(B_*\) place the ordering splits. The affected completion of \(F\) has rational residue characteristic \(2\bmod3\). Label its two places in \(K\) so that \(w=d\) and \(w=d^{-1}\) modulo cubes, respectively. Both classes have nonzero valuation modulo three, by (14) and the fact that all residue units are cubes. For \(A_a\) the first local condition is full at both places by §13.2. For \(B_a\) it remains full at \(v_a\), while it is the unramified space at \(v_{-a}\), hence zero since there is no unramified unit class. For \(B'_a\) exchange the places. This is the single change asserted above.

At all completions containing \(\zeta_3\) the isogeny identifies with the CM endomorphism of norm three, up to an isomorphism of the target. Outside three the ratio is one. At a completion \(D\) over three it is \(3^{[D:\mathbf Q_3]/2}\) by the determinant on the formal logarithm lattice, and at a complex place it is \(1/3\). These contributions cancel in each totally imaginary field. The remaining nonzero exponents come only from the valuation-one \(B_*\) place, giving exactly the ratios asserted. The Kummer torsion class \(d\) and mark \(w\) belong to \(X(A_a)\) for both values of \(a\). For \(w\) this follows from the local conditions just checked, including its vanishing at the initial and survivor places. Their two valuation vectors are independent. The first three equalities of (28) now follow, and the dual spaces can only increase on passage to either companion by local duality. The drop of one in the first dimensions equals the drop of one in the ratio exponents. The rational kernel dimensions are the same for the three curves. This proves equality of the dual spaces by the global formula.

### 27.4. The residual group

Write superscripts \(+,-\) for the two ordering eigenspaces. Restriction and corestriction identify the plus and minus spaces for \(A_a/K\) with the first groups of \(A_a/F\) and of its ordering twist, respectively, and likewise on the dual side. This also follows locally using that the degree two is invertible modulo three. Hence
\[
  \dim Y(A_a)^-=\dim X_{0,a}^-,
  \qquad \dim Y(A_a)^+=\dim X_{0,a}^++1 .                            \tag{29}
\]
Here \(d\) is even and \(w\) odd. The extra one in the second equation accounts for the rational dual kernel on \(A_a/F\). The groups \(X_{0,a}\) are simultaneously strict at both active places and common to both companion twists. For the actual plane it suffices that \(X_{0,1}^-=0\), by §21.5 under the finiteness input. No vanishing of this global strict group has been proved. Formula (28) shows exactly which additional directions can survive the one-place comparison.

## 28. Including all noncyclic residual surfaces in (28)

The comparison (28) also holds in the three- and six-Eckardt cases of §11, with the same degrees and ratios. At an Eckardt reduction a generic vertex hyperplane would meet two lines of bad vertices. We arrange for both intersections to specialize to the Eckardt point itself and control the orders there.

### 28.1. The two tangent cones

Let \(P\) be an Eckardt point of a good reduction, with tangent plane \(H_0\). Work over an unramified local field splitting the indicated configuration, in integral coordinates \(X_1,X_2,Z,U\) with \(H_0=\{U=0\}\) and \(P=(0,0,1,0)\). After excluding finitely many primes and completing the square in \(Z\) the ambient form can be written
\[
 aX_1^3+bX_2^3+U\bigl(Z^2+g(X_1,X_2)+U h(X_1,X_2)+cU^2\bigr),
 \qquad ab\ne0,                                                     \tag{30}
\]
where \(g,h\) are homogeneous of degrees two and one. Use the coordinates on the characteristic-zero field with the same equations and with \(a,b\) units. This follows by diagonalizing the squarefree binary cubic on the tangent plane and using smoothness at \(P\) for the coefficient of \(UZ^2\).

Write \(v=(V_1,V_2,1,V_3)\), \(x=(x_1,x_2,z,u)\) in these coordinates. The tangent cone at \(P\) of the Hessian determinant has equation, up to a unit,
\[
      Q_1=(aV_1+c_1 V_3)(bV_2+c_2 V_3)-c_3^2 V_3^2 .
\]
Indeed the polar at \(P\) is nonsingular on the \(Z,U\) block and zero on its complementary block, and the latter block varies linearly as displayed. The constants \(c_i\) come from \(g\). At a centre on \(H_0\), so \(u=0\), the degree-two term of \(f(v,v,x)^2-F_{\rm cub}(v)f(v,x,x)\) is
\[
      Q_2= V_3\left(\frac{z^2-3g(x_1,x_2)}9 V_3
                             -a x_1^2 V_1-b x_2^2 V_2\right).
\]
Here \(f(v,v,x)\) starts with \(2V_3z/3\) and \(f(v,x,x)\) starts with
\(aV_1x_1^2+bV_2x_2^2+V_3(z^2+g(x_1,x_2))/3\).

Only finitely many projective centres on \(H_0\) make these two conics share a component. The second conic is nonzero and \(V_3\) does not divide the first. If the first conic is reducible, its two linear factors are as displayed with \(c_3=0\). Proportionality of the other factor of \(Q_2\) to one of them requires one of \(x_1,x_2\) to vanish, and then a nonzero quadratic equation with nonzero \(z^2\) coefficient. These exclusions and the preceding computation persist outside a fixed finite set of primes.

### 28.2. Choosing the centre and the quadratic base

Choose the rational centre \(x\) of §27 with the additional condition that outside a fixed finite set it meets at most one Eckardt plane in reduction, and avoids the finite exclusions of §28.1 there. In particular any such plane and its vertex are rational in the residue field.

For an input without a risky orbit let \(Z_0\) be the union of the pairwise intersections of the Eckardt planes and the finite exclusions, including all conjugates. It has dimension at most one. Fix a rational integral direction \(r\) outside \(Z_0\), adding its finitely many bad primes to the initial set. Take an integral starting vector \(x_0\) satisfying the initial and good Hilbert congruences, with the projective line \(\langle x_0,r\rangle\) disjoint from \(Z_0\) in characteristic zero. This open condition is possible by projection from \(r\). The line can meet the closed model of \(Z_0\) only at finitely many primes. At each such extra prime the reductions of \(x_0+t r\) have at most a fixed bounded number of excluded residues for \(t\), since \(r\) itself is outside \(Z_0\). Also avoid the zero vector. Take all small primes in the initial set, and impose these extra conditions by ordinary congruences. The original local and Hilbert conditions are unchanged by taking \(t\) sufficiently divisible there. The final centre may avoid all the open-set exceptions of §21 by the original choice of starting vector and the exclusion of finitely many further \(t\).

For a risky orbit there are exactly three Eckardt planes. Use the ray element \(H(x)\) of §11.2, so that outside the controls only one geometric plane is met, at a single large prime. At that prime the fixed three values of \(H\) are not all zero. Varying the right inverse by a multiple of the kernel direction thus gives pairwise different projective points in reduction. Avoid the finitely many exceptions on that one plane by a congruence in this kernel direction. All good auxiliary controls in §11 hitting no Eckardt plane are harmless. The local points near which approximation was needed in §11 can be chosen general as required in §27.1.

Choose \(k_0\) only **after** the centre, requiring the local presence of \(\zeta_3\) also at every extra prime where a reduction meets an Eckardt plane. This is still a finite prescription, and a fresh ramified prime can enforce disjointness from the Galois closure of \(M_*(\zeta_3)\). The initial Hilbert condition on \(M_*\) was disjointness from \(\mathbf Q(\zeta_3)\). The condition over \(k_0\) in §27.1 follows.

### 28.3. The vertex approximation at a meeting prime

At one such extra prime write \(\nu\) for the extended valuation, \(\nu(\ell)=1\) on the rational prime \(\ell\), and set \(h_0=\nu(u)>0\). This is finite since the characteristic-zero centre avoids \(H_0\). Choose a residue hyperplane through \(P\) on the vertex space. Require that it contain neither of the two lines of possible vertices on the Eckardt plane and that it avoid every other forbidden vertex away from \(P\). On the space of directions from \(P\) require that its line avoid \(Q_1=Q_2=0\). This final set has at most four points by §28.1. All are bounded finite conditions, so a rational residue hyperplane exists at sufficiently large primes. Lift its linear form \(l\) integrally with \(l(P)=0\). Use a local section sufficiently close to \(l(v)^7\).

Any bad factor must now reduce to \(H_0\) with \(v\) reducing to \(P\). Indeed on \(H_0\) the rank-at-most-one condition on \(B_v|_{H_0}\) gives the two lines \(X_1 X_2=0\), and the lift meets both only at \(P\) in reduction. At \(P\) itself a plane through \(P\) with the rank-at-most-one condition must be its tangent plane, since any other one contains a vector with nonzero \(U\) coordinate and so has polar rank at least two. For a sufficiently close perturbation all the bad factors also have \(\nu(l(v))\ge h_0\) in the chart being used. This follows either by continuity on the finitely many local extensions of degree at most 112 or by uniform boundedness of the perturbing sections in this frame on the corresponding compact neighbourhoods.

If \(h'=\min_i\nu(V_i)<h_0\), divide the two equations (22) by the square of an element of valuation \(h'\) and reduce. The normalized direction belongs to \(Q_1=Q_2=0\) and to the prohibited direction line. In the second equation terms containing \(u\) do not affect the reduction, since the expression has no term of degree less than two in \(V_1,V_2,V_3,u\). This is impossible. Thus all three \(V_i\) have valuation at least \(h_0\). In fact \(\nu(V_3)=h_0\). Otherwise \(F_{\rm cub}(v)\) has valuation greater than \(h_0\), whereas \(f(v,v,x)=u/3\) up to terms of larger valuation and \(f(v,x,x)\) has valuation at least \(h_0\), contrary to (22). Hence
\[
                   \nu(F_{\rm cub}(v))=h_0 .                       \tag{31}
\]

For every integral vector \(y\) in the plane of this factor one has
\[
              f(v,v,y)^2=F_{\rm cub}(v)\,f(v,y,y)
\]
by the rank-one polar condition. If \(\nu(y_U)<h_0\), then \(f(v,v,y)=y_U/3+O(u)\), whereas \(f(v,y,y)=2y_Z y_U/3+O(u)\). The identity contradicts (31). It follows that \(f(v,v,-)/F_{\rm cub}(v)\) is an integral functional on the plane lattice, taking \(v\) to one. The complementary line therefore reduces to a line in \(H_0\) missing \(P\). Its projection to the two binary coordinates is an isomorphism, so the restricted binary cubic is separable in reduction. Its two diagonal coefficients are units modulo cubes after ordering, and \(w\) is a unit modulo cubes as well.

If \(3\mid h_0\), all the cubic twists over the ordering field have good reduction here. If \(3\nmid h_0\), the ordering field is unramified locally and \(d\) has noncube valuation. The field contains \(\zeta_3\) by §28.2. The local first Kummer space is the line generated by \(d\), since the isogeny has ratio one, its kernel is rational, and \(d\) is the nonzero torsion class. The plane is locally soluble by §11, so the marked unit \(w\) lies on this line. It must be zero modulo cubes. This gives equality of all the required local first conditions also in this case. Every ratio exponent at these extra primes is zero by the local cyclotomic condition. The rest of §27 is unchanged, proving (28) and (29) for all the remaining noncyclic inputs.

## 29. A cyclic analogue with a nonpure marked vertex

Now suppose \(X\) has a pure vertex over \(k\) as in §22.1, so \([k:\mathbf Q]\le4\) is prime to three and \(\zeta_3\notin k\). Write
\[
                       a Z_0^3+g(X_1,X_2,X_3)=0
\]
with \(g=0\) a smooth plane cubic. We mark a **different** vertex on each smooth plane obtained from a line in the base plane. This orders all three vertices. In the notation of §27 the comparison here holds directly over a field \(F\) without a further ordering extension. There is a construction with \([F:k]=2\cdot10\cdot16\) prime to three, \(\zeta_3\notin F\), and
\[
 \begin{aligned}
 X(A_a)&=X_{0,a}\oplus\langle d,w\rangle,&
 X(B_a)&=X_{0,a}\oplus\langle d^a w\rangle,&
 X(B'_a)&=X_{0,a}\oplus\langle d^a/w\rangle,\\
 Y(A_a)&=Y(B_a)=Y(B'_a),&
 \dim X_{0,a}&=\dim Y(A_a).
 \end{aligned}                                                     \tag{32}
\]
In this display only the subscripts have \(a=1,-1\), as in §27. The global ratio exponents are three on \(A_a\) and two on \(B_a,B'_a\). In particular the rank of \(A_a\) is odd under the finiteness input. For \(A_1\), vanishing of the common strict group \(X_{0,1}\) is sufficient for genuineness. The two first groups then have dimensions two and zero, and the first point quotient includes the rational dual torsion line \(d\). Odd rank and the point-quotient dimension formula give rank one and the whole first quotient, including \(w\).

### 29.1. A pencil meeting the nine inflection tangents under control

Enlarge \(k\) to a totally imaginary quadratic extension \(k_0\) omitting \(\zeta_3\) globally and containing it at all initially bad places as in §27. Include small residue characteristics, 2 and 3, and the bad reductions of the forms, inflections and line configurations in the initial set. Base change of the given adelic tuple is orthogonal to the Brauer group over \(k_0\), by corestriction. The following choice gives a centre \(e\) of degree ten over \(k_0\).

* At the initial places all its factors are close to projections of general local points of \(X\).
* At one large degree-one place of \(k_0\) of residue characteristic \(2\bmod3\), one split factor of \(e\) meets a single inflection tangent with valuation one. All the other factors avoid every inflection tangent. All other meetings outside the initial places are likewise single, at degree-one places of valuation one, with one of the three lines on the corresponding Eckardt plane rational in the residue field.
* The six ordinary tangencies of the pencil form one field over \(J=k_0(e)\) disjoint from \(J(\zeta_3)\). The centre avoids the plane cubic and the inflection tangents in characteristic zero.

Here the large designated place exists by Chebotarev. In the finite Galois group on the nine inflections with the cyclotomic character included, a Sylow two-subgroup maps onto the quadratic quotient. A two-element with nontrivial sign must fix some inflection, since the set has odd cardinality. At the resulting place all units are cubes, so a rational inflection also has a rational line in its Eckardt plane.

For details of the centre choice write \(L_i\) for a tangent form representing each orbit of inflections over its field \(M_i/k_0\). A cyclic nontrivial line extension on that plane gives an order-three character \(\chi_i\) and put \(\rho_i=\operatorname{Cor}_{M_i/k_0}\chi_i\). For each relation \(\sum b_i\rho_i=0\) the class
\[
                 \sum b_i\operatorname{Cor}_{M_i/k_0}
                               (\chi_i,L_i/T)
\]
is unramified on \(X_{k_0}\) by the residue argument of §11.2, for a common general linear form \(T\) in the base coordinates. Consequently the vector of invariant sums for \(L_i\) on local projected representatives annihilates every such relation. Include the bad primes of these finitely many classes at the outset. Terms at all other good places are zero on representatives with unit values on the forms. At the designated place the one nonunit value belongs to an inflection without a cyclic nontrivial line extension, since its field embeds in a completion missing \(\zeta_3\) and the binary cubic is diagonal. Thus the assertion on the sums still holds for our prescribed projected representatives. As in §11.2, scaling at finitely many good primes makes all sums zero simultaneously. Indeed evaluation vectors of Frobenius on the \(\rho_i\) span the annihilator of their relations, by Chebotarev. Use reductions avoiding the tangents at these auxiliary primes.

Choose a general line \(\Lambda\) in the base plane approximating lines through the indicated local projected points and transverse to the chosen inflection tangent at the designated place. One may ensure that its reduction never equals an inflection tangent outside the initial controls. In the dual plane this is avoidance of finitely many geometric points. Use the line-and-congruence argument of §28.2 over \(k_0\), with a projective line in the dual plane avoiding those points in characteristic zero, then avoiding the finitely many additional bad reductions by congruences. Initial good controls can also keep this exclusion. Require that \(\Lambda\) is not tangent to the plane cubic in characteristic zero and does not contain an intersection of two inflection tangents.

Use coordinates \((T_1,T_2)\) on \(\Lambda\), writing \(L_i|_\Lambda=c_iT_1+d_iT_2\). Evaluate a binary form of degree ten at the nine geometric points represented by \((-d_i,c_i)\). This evaluation is onto the product of the \(M_i\), with kernel the vanishing form of degree nine times linear forms. At the initial places take local degree-ten divisors close to ten distinct projected points on the chosen local line, each near the desired projection. At the designated place use one root meeting the tangent with valuation one and nine others avoiding all tangents. At other extra controls one can take reductions avoiding every tangent since \(\Lambda\) is not one of them in reduction. Enlarge the controls to absorb denominators and the exceptional primes of evaluation. At any such additional good place choose local coordinates of the actual projected representatives so all \(L_i\) values are units. The determinant form for a root \((t_j,u_j)\) is \(t_jT_2-u_jT_1\), evaluating exactly to \(L_i(t_j,u_j)\) in these coordinates. Thus the product gives the required compatibility for each cyclic line extension. The initial ten close roots contribute ten times the original sums, still annihilating the relations. The auxiliary projective scalings can equivalently be applied to these products.

As in §21.3 impose the field and disjointness requirements by finitely many further good congruences with unit evaluations. Indeed the tangent incidence on the open of \(\Lambda\) is the map from the smooth plane cubic sending a point to the intersection of its tangent with \(\Lambda\). It is geometrically integral of degree six. The universal root of a degree-ten section adds only independent variables to this function field on passing to its incidence. Hilbert irreducibility and finite certificates therefore apply.

For each evaluation use one new degree-one ray prime with a rational line, by the proof of §11.2. Compatibility was just checked in the cyclic case. In the nonabelian cubic case both signs on the abelian intersection are possible with a fixed line. Choose different underlying rational primes throughout. Lift the evaluations, arranging a simple zero on each indicated residue factor by the kernel and keeping the finite neighbourhoods. The field \(k_0\) is totally imaginary. This gives the centre asserted above. Away from the controls a meeting forces the corresponding evaluation to vanish in reduction, hence occurs only at the chosen prime, with the asserted degree and order. One may and does choose new primes away from reductions where the tangent on \(\Lambda\) meets its vertex or another tangent.

### 29.2. The marked curve and the fixed old places

Over \(J\) the pencil of lines through \(e\) has a double cover \(\Gamma\) choosing one of the two binary Hessian vertices \(v\) of \(g|_\ell\). Write \(y\) for the other vertex. This cover is branched at the six simple tangencies, by the binary discriminant, and has genus two. The normalization comes with a map to the plane of \(v\). On the ordinary open its equation is
\[
                f_g(v,v,e)^2=g(v) f_g(v,e,e).                     \tag{33}
\]
Here \(f_g\) is the symmetric trilinear form of \(g\). Conversely for \(v\ne e\), \(g(v)\ne0\), the decomposition on the line through \(e,v\) is recovered by taking
\[
                       y=e-\frac{f_g(v,v,e)}{g(v)}v .
\]
This formula is used on the open where its binary is smooth. In the plane spanned with the pure vertex the diagonal coefficients are \(g(v),a,g(y)\), up to cubes. Use \(d=a g(v)g(y)\) and \(w=-g(y)/a\), marking \(v\).

Let \(B\) be the reduced divisor of the six tangencies. Each value \(g(v)\) vanishes to order two there on the marked curve by the ordinary coalescence calculation in (12). These are its only zeros. Thus the vertex hyperplane class \(V\) has degree four. The equation \(f_g(v,e,e)=0\) cuts a divisor \(2W\) with \(W\) of degree two, by (33). At a branch point \(f_g(v,e,e)\ne0\), since \(e\) is away from the double root of the tangent binary. At \(W\) the other vertex is \(e\). The vertex image is an integral plane quartic, since away from \(e\) it recovers the line and the marking and has degree four.

Use \(\mathcal L=4V\) of degree sixteen. Evaluation on \(B\) and the individual derivative controls are free, since the residual degree ten is greater than twice the genus. At the initial places choose the section near \(f_g(v,e,e)^4\). There \(-g(e)/a\) is a cube by closeness to the original projected local point, and so \(w\) remains a cube on every factor by the same neighbourhood argument as §27.1. Use good Hilbert congruences for a single degree-sixteen field \(F\) disjoint from \(J(\zeta_3)\). At additional large controls where no inflection tangent is met, every singular binary has just one double root. The limiting marked vertex must be that root by the rank-one polar condition. Thus vertex hyperplanes avoiding the finitely many such vertices give smooth plane reduction as before. It remains to describe the controls at the inflection meetings and the moving ordinary tangent.

### 29.3. Three choices at an inflection meeting

Here all the indicated centre factors have absolute degree one locally. Write \(\nu\) for the valuation, with a uniformizer of value one. At the inflection use integral coordinates with
\[
          g=bX^3+U(Z^2+c X^2+d_0 UX+e_0U^2),
          \qquad P=(0,1,0),\qquad e=(1,z,u),\qquad \nu(u)=1.
\]
The coefficient \(b\) is a unit. This is the ternary version of (30). The projected centre is away from the inflection point in reduction. The following computations concern one linear factor of the section of \(4V\).

First take a vertex line through \(P\) in reduction, with local equation \(V_1=t W_1+\beta u\) for \(v=(V_1,1,W_1)\). The degree-two part of nine times the difference of the two sides of (33) in \(V_1,W_1,u\) is
\[
            u^2-2zu W_1+(z^2-3c)W_1^2-9b W_1 V_1 .
\]
Choose \(t\) with \(z^2-3c-9bt\) a unit, avoiding also all the other forbidden tangent vertices. Every solution reducing to \(P\) then has \(W_1\) of valuation one, by comparing the displayed terms. Put \(R=W_1/u\). After division by \(u^2\) the equation reduces to
\[
                  1+(-2z-9b\beta)R+(z^2-3c-9bt)R^2=0.             \tag{34}
\]
The two coefficients can be chosen arbitrarily in reduction, subject to only finitely many exclusions on the quadratic coefficient. With nonsquare discriminant the pair is one unramified quadratic factor. Alternatively choose a nonzero repeated root in reduction, and change \(\beta\) at the next digit so the value on a lift of this root has valuation one. This is possible since its derivative in \(\beta\) is \(-9bR\) modulo the prime. The degree-two local factor is then Eisenstein after translation, hence ramified quadratic. The statements about these two roots follow by Hensel factorization, or by local preparation at the indicated residues since the reduced quadratic coefficient is a unit. All other roots of the vertex line avoid singular binaries in reduction. Both pairs have \(g(v)\) of valuation one in base normalization, and \(g(y)\) a unit by the formula after (33), as \(f_g(v,v,e)/g(v)\) is integral and the first coordinate of \(y\) reduces to one. In each case the mark \(w\) is a cube if the Eckardt plane has a residue line, since \(-b/a\) is then a residue cube. The unramified quadratic pair always contains \(\zeta_3\) locally. At the designated inert place the ramified quadratic choice has noncube valuation of \(d\) in its own normalization, equal to two modulo three, and contributes \(+1\) on every curve.

For the third choice, at the designated place take a vertex line meeting the inflection tangent in reduction at \(v=(1,t,0)\), with \(z\ne t,3t\) modulo the prime. Use a general such line avoiding the other forbidden vertices. Writing \(v=(1,t',W_1)\), the first-order equation from (33) at this meeting, up to a unit, is
\[
                         (z-3t)W_1+2tu=0 .
\]
Indeed replace \(e\) by \(e-v\) in the polar determinant and use \(z-t\ne0\). Thus this is a simple rational factor with \(u-W_1\) of valuation one. In the complementary vertex formula the coefficient of \(v\) is one modulo the prime, so \(y\) has first coordinate divisible by the prime, second coordinate a unit and third coordinate of valuation one. Now \(g(v)\) is a unit and \(g(y)\) has valuation one. This gives \(w=d\) modulo cubes and a full first local condition on \(A_a\).

Use four unramified-pair choices at the ordinary auxiliary inflection meetings. At the designated meeting use one third choice, one ramified pair and two unramified pairs. Distinct factors and simple supports can be retained by perturbation, since the local factor conditions are open. These arguments only require fixed lower bounds on the residue cardinality, included in the initial controls. Every such vertex intersection used at the bad reductions is in the birational open of (33) in characteristic zero. In particular its \(v\) remains different from \(e\) and the two vertex values are nonzero by the calculation. Generic perturbations avoid all other exceptional points.

### 29.4. The second valuation and the comparison

For the evaluation on \(B\) prescribe the first new prime inert in the cyclotomic quadratic and of valuation one, and a second of valuation three, as in §27.2. The occurrence field of \(B\) is disjoint from \(J(\zeta_3)\). Choose derivatives and lift exactly as in that section. At the valuation-one factor the two binary vertices both have coefficient of valuation two by (12), with the pure coefficient a unit. Hence \(d\) has valuation four and \(w\) valuation two, so \(w=d^{-1}\) locally. At the valuation-three factor all classes are units modulo cubes.

The two single rational factors of opposite valuation slope give the independent tests for \(d,w\). At all fixed bad places the mark is zero. At every other good-reduction factor it is unramified, hence locally Kummer. At the new noncube places it is either zero or in a full local first space. Thus the actual plane is locally soluble. The ramified quadratic pair gives one additional place where \(d\) has noncube valuation and \(w\) is zero. The resulting three nonzero contributions on \(A_a\) are all \(+1\). On each companion exactly one of the two opposite-slope places is lost. All other contributions vanish or cancel exactly as in §27.3. The identical local inclusion and duality argument now gives (32), since the first kernel has no rational points and the dual kernel is rational. This proves the cyclic comparison under the pure-vertex field hypothesis of §22.1. The common strict dimension is still uncontrolled.

## 30. One central Frobenius for the whole marked Cassels–Tate row

Use the noncyclic construction of §§27–28, \(a=1\), and put
\[
       A=E^0_d,\quad B=E^0_{dw},\quad C=E^0_{d/w},\quad
       L=K(\zeta_3),\quad \Delta=\operatorname{Gal}(L/F)
                                =\langle\sigma,\tau\rangle .
\]
Here \(\sigma\) acts on the roots of unity and fixes \(K\), while \(\tau\) exchanges the orderings and fixes the roots of unity. Let \(P_A,P_B,P_C\) denote the first Cassels–Tate pairings over \(L\) for \(\pi=\sqrt{-3}\), using common identifications. Fix \(\zeta_3\) to write the classes over \(L\) as ordinary characters. Use additive notation for these characters, including \(d,w\). Put
\[
             W=\operatorname{Sel}_{\pi}(A/L),\qquad
             R=X_{0,1}\oplus Y(A),\qquad V=W^\vee .
\]
The \(X,Y\) groups on the right are over \(K\), viewed inside the character space over \(L\). Then
\[
 \begin{aligned}
 W &= R\oplus\langle d,w\rangle ,\\
 \operatorname{Sel}_{\pi}(B/L)&=R\oplus\langle d+w\rangle ,\\
 \operatorname{Sel}_{\pi}(C/L)&=R\oplus\langle d-w\rangle .           \tag{35}
 \end{aligned}
\]
Indeed restriction and corestriction give the two cyclotomic eigenspaces of the first group over \(L\). Under the ordinary character convention \(X(A)\) is the \(\sigma\)-negative part and \(Y(A)\) the \(\sigma\)-positive part. The latter identification uses the quadratic twist by \(-3\), which is the quotient curve of the isogeny up to isomorphism. The same holds locally for the Kummer images since the extension degree is two. Thus (35) is (28). At the two special places \(v_\pm\), each inert in \(L/K\), every element of \(R\) is locally zero and the restriction of \(W\) has dimension one.

**Claim.** There is a simultaneous lift of the evaluation map \(G_L\to V\) to the class-two exponent-three group on \(V\) with centre \(\bigwedge^2V\). The lift is equivariant in the sense of a map from \(G_F\) to its semidirect product with \(\Delta\). Auxiliary ramification is allowed only at finitely many further places where \(w\) splits. Let \(z\in\bigwedge^2 V\) be the central value on a Frobenius over \(v_+\) chosen as the square of a \(K\)-Frobenius lift. Then for \(x\in X_{0,1}^-\),
\[
               P_A(w,x)=0\quad\Longleftrightarrow\quad
                                 z(d,x)=0 .                         \tag{36}
\]
The **same** \(z\) works for every \(x\). Here and below \(z(d,x)\) denotes evaluation as an alternating form on \(W\). In particular the original first mark over \(F\) lifts to the multiplication-by-three Selmer group if and only if all entries on the right of (36) vanish. The finite-level assertion does not use any BSD input.

### 30.1. Constructing one equivariant lift

Write \(\kappa\) for the evaluation on \(W\). Every two characters in \(W\) have trivial cup-product class. Indeed each local Kummer space for \(\pi\) over \(L\) is self-annihilating under the local pairing using the isogeny Weil pairing and the identification of the dual isogeny with \(-\pi\). Global vanishing follows from Brauer reciprocity and injectivity. The evaluation extends to a crossed homomorphism \(\kappa:G_F\to V\) by inflation and restriction, since \(|\Delta|\) is prime to three. The class of \(\tfrac12\kappa\wedge\kappa\) in \(H^2(F,\bigwedge^2 V)\) is zero by restriction to \(L\). Choose a continuous cochain \(h\) with
\[
                     dh=\tfrac12\kappa\wedge\kappa .
\]
Thus \((\kappa,h)\), with the quotient map to \(\Delta\) understood, gives the asserted lift for the group law
\[
         (u,c)(v,b)=(u+v,\ c+b-\tfrac12 u\wedge v).
\]
Over \(G_L\) this has full image in the indicated group. The map \(\kappa\) is onto by independence of the characters in a basis, and commutators give all of the centre.

Take a finite \(\Delta\)-stable set \(S\) of places of \(L\) where \(w\) is a local cube so that outside \(S\) and the two special places, \(A,B,C\) are good away from three. This is possible by §§27–28, including the valuation-three places with good reduction, and we take the places over three and at infinity in \(S\). We can make the lift unramified outside this set and the special pair, after adding only places split in \(L(\sqrt[3]w)/L\) to \(S\). In fact that extension is ramified at the pair and therefore disjoint from the elementary 3-part of the Hilbert class field. By Chebotarev we may add primes split in it generating the ideal class group modulo three, with their conjugates. Off \(S\) and the pair the restrictions of \(h\) to inertia are additive, since \(\kappa\) is unramified. They are zero except at finitely many places. Correct them by characters of \(G_L\) with values in \(\bigwedge^2 V\), using Kummer theory coordinate by coordinate. The required valuations modulo cubes away from the enlarged \(S\) can be prescribed since the class group of the ring of \(S\)-integers vanishes modulo three. The inertia data being corrected are equivariant because on these inertia subgroups the lifted image is central over \(L\). Average the correcting character over \(\Delta\) and extend it to a crossed homomorphism over \(F\) by inflation and restriction. This gives the claimed normalization without changing \(dh\).

At either special place the local image of \(\kappa\) over \(L\) is an inertia line on which \(\sigma\) acts negatively. If \(g\) is a Frobenius lift over \(K\), \(\kappa(g^2)=(1+\sigma)\kappa(g)\) is invariant and in that line, hence zero. Thus \(h(g^2)\) is central over \(L\) and fixed by \(\sigma\), since conjugation by \(g\) fixes \(g^2\). There is no ambiguity from inertia for this choice of image. The residue characteristic is different from three, so the inertia image in the exponent-three group is cyclic and maps isomorphically to the nonzero line. Choose conjugate Frobenius lifts over the two places by a lift of \(\tau\). Their central values are \(z,\tau z\), respectively.

### 30.2. The comparison with the two torsion lines

The cochain comparison below uses [Morgan–Smith, Definition 3.2 and Proposition 3.5](https://arxiv.org/pdf/2103.08530#page=11) and the pairing comparison in [the cyclic-pair argument](../reductions/cyclicpairs.tex). Only the **second** argument of the pairing needs to vanish at the active places here.

For \(u\in W,\ x\in R\), use the component \(h(u,x)\) over \(G_L\), adjusted by the scalar cochain \(-u(g)x(g)/2\) to give a primitive \(h_{u,x}\) of \(u\cup x\). Indeed the differential of the product cochain is \(-u\cup x-x\cup u\). The adjustment vanishes locally at the pair. For the curve of cubic parameter \(m\) the extension class of the middle module in the first lifting sequence is a fixed nonzero scalar times the character \(m\). This follows because \(E_0[3]\) splits over \(L\), and twisting by \(m\) acts by the corresponding power of \([\zeta_3]\) on the middle module. Its difference from the identity on a lift of the kernel generator gives that scalar times the generator, independent of the parameter.

More explicitly, for a lift \(S_m\) of the chosen generator in \(E^0_m[3]\) use \(u S_m\) as cochain lift. Write \(r_m\) for the extension character and \(U_v\) for a local Kummer lift of \(u\). The local terms of the pairing, up to the common nonzero normalization, are the invariants of
\[
               (u S_m-U_v)\cup x+r_m\cup h_{u,x}.
\]
The two differentials cancel. At \(S\) the cube ratio identifies the curves and one may use matching lifts, changes of \(S_m\) giving a coboundary. At good unramified places use unramified lifts, giving zero. At the pair the first term is zero because \(x\) vanishes locally. Thus if \(u\) belongs also to the first Selmer group of \(B\), we obtain
\[
          P_B(u,x)-P_A(u,x)=D(u,x),\qquad
          D(u,x)=c\,(z-\tau z)(u,x),                              \tag{37}
\]
for a common \(c\in\mathbf F_3^\times\). For membership on \(C\) the difference is \(-D(u,x)\). To see the last expression in (37), the difference is the sum of local invariants of \(w\cup h_{u,x}\) times a common unit. At each special place \(h_{u,x}\) is a character. In the tame pairing the chosen Frobenius has value zero on \(w\), and the valuations of \(w\) on the two places are opposite and nonzero. The two local normalizations agree since \(\tau\) fixes \(\zeta_3\). This gives exactly the displayed difference of central values.

The classes \(d,d+w,d-w\) are respectively torsion Kummers for \(A,B,C\). Apply (37) with \(u=d+w\) and its version for \(C\) with \(u=d-w\). For all \(x\in R\) this yields
\[
             D(w,x)=0,\qquad P_A(w,x)=-D(d,x).                    \tag{38}
\]
On \(R\times R\) it also gives \(P_B+P_C=2P_A\). For \(x\in X_{0,1}^-\), \(d\) is \(\tau\)-even and \(x\) is \(\tau\)-odd. Thus \(D(d,x)=2c\,z(d,x)\), proving (36).

The first group of the actual ordering twist over \(F\) restricts to \(\langle w\rangle\oplus X_{0,1}^-\). Restriction of the pairing multiplies by the extension degree, invertible modulo three. By alternation the row need only be tested on \(X_{0,1}^-\). Its vanishing is exactly the first lifting criterion by the kernel description of the finite-module pairing for the middle 3-torsion sequence. Equivalently this follows by the isogeny exact sequence and the standard Cassels–Tate description of that kernel.

The normalization in §30.1 may involve a large field, but no new global Selmer spaces occur in (36). The test does not allow that central Frobenius to be chosen by Chebotarev at the end of the argument. Both the character space and its extension were constructed after choosing the prime. A genuine point still requires control beyond the first lift.

## 31. A single local test at all depths on one member

The use of the special pair can go further. The field, curve, active prime and auxiliary set in the next assertion are all **fixed independently of the depth**. This gives a local formulation of the remaining all-depth problem without a uniform upper bound on the exponent of \(\Sha\). It does not prove the local vanishing required by the criterion.

Keep §30, and write
\[
 T_n=A[\pi^n],\quad D=A[\pi^\infty],\quad S_n=\operatorname{Sel}_{\pi^n}(A/L).
\]
We now use the natural action on cohomology with these point coefficients. In this convention the marked class \(w\in S_1\) has eigenvalues \((+,-)\) under \((\sigma,\tau)\), since the ordinary character convention in §30 had also trivialized the cyclotomic line. The torsion Kummer \(d\) has eigenvalues \((+,+)\). Denote the two places of \(L\) still by \(v_+,v_-\). Fix once and for all a \(\Delta\)-stable set \(S\) as in §30.1, including the additional split primes killing the ideal class group modulo three. Thus \(w\) is zero at all places of \(S\).

### 31.1. Strict tests for the next lift

Assume \(w\in\pi^{n-1}S_n\). To decide whether \(w\in\pi^nS_{n+1}\), take
\[
           R_n=\ker\!\left(S_n\longrightarrow
             H^1(L_{v_+},T_n)\oplus H^1(L_{v_-},T_n)\right).
\]
It is enough to use \(x\in R_n^{(+,-)}\). For each such \(x\) choose a lift
\[
       \widetilde x\in H^1(L,T_{n+1})^{(-,-)},\qquad
       \pi\widetilde x=x ,
\]
unramified outside \(S\cup\{v_+,v_-\}\). These lifts always exist. The test is
\[
 w\in\pi^n S_{n+1}\quad\Longleftrightarrow\quad
  \operatorname{loc}_{v_+}\widetilde x=0
          \text{ for every }x\in R_n^{(+,-)}.                     \tag{39}
\]
The test is independent of the allowed lift. Its local value belongs to a group of order three, including when \(n\) is large.

Indeed, the finite-module pairing for
\[
  0\longrightarrow T_1\longrightarrow T_{n+1}
                     \xrightarrow{\pi} T_n\longrightarrow0
\]
on \(S_n\times S_1\) is the restriction of the ordinary Cassels–Tate pairing on the two classes in \(\Sha\), up to a unit. Its right kernel is \(\pi^n S_{n+1}\), using the dual sequence and \(\pi^\vee=-\pi\). See [Morgan–Smith, Theorem 1.3 and §6.1](https://arxiv.org/pdf/2103.08530). The local quotient and subspace conditions are indeed the Kummer ones, by the surjection on the local point quotients and the common map to the local Weil–Châtelet group.

There is a lift \(d_n\in S_n\) from the kernel torsion point and one can choose a lift \(w_n\in S_n\) of \(w\) with signs \(((-1)^{n-1},-)\), by projecting to the indicated eigenspace. At each of \(v_\pm\), \(A(L_v)[3^\infty]=T_1\) by noncube valuation. Hence the local point quotient for \(\pi^n\) projects isomorphically onto that for \(\pi\), since the residue characteristic is different from three. By the two independent valuation rows, \(d_n,w_n\) together map onto the two local Kummer lines. The pairing against \(w\) is zero on \(d_n\) and on \(w_n\). For \(w_n\) and \(n\) even use its opposite cyclotomic sign and Galois invariance of the classical pairing. For \(n\) odd use that \(\pi^{n-1}\) is a signed integer and the pairing is alternating. Thus only \(R_n\) remains, and Galois invariance reduces it to the signs in (39).

The obstruction to lifting \(x\) in global cohomology belongs to \(H^2(L,T_1)\) and vanishes locally everywhere by the local Kummer lifts. It vanishes globally by the Brauer injection since \(T_1=\mu_3\). At places outside \(S\) and the pair, inertia values of any lift land in \(T_1\), since the coefficients are unramified and \(x\) is unramified. As in §30.1 use Kummer characters with prescribed valuations to remove all these inertia values. The same fixed class-group condition suffices at every depth. Project onto signs \((-,-)\), retaining the projection \(x\) because \(\sigma\pi=-\pi\sigma\).

Use this global cohomology lift to compute the finite-module pairing. At \(S\) the second argument is zero. Elsewhere outside the pair the lift is already locally Kummer by good reduction. At the pair the first input \(x\) is zero, so take zero local Kummer lifts. The actual local class of \(\widetilde x\) at either place then belongs to the image of
\[
                H^1(L_v,T_1)/\langle d\rangle
                               \ \hookrightarrow H^1(L_v,T_{n+1}).
\]
Indeed the connecting image of \(T_n(L_v)=T_1(L_v)\) is the torsion Kummer line. This quotient has dimension one. Its pairing with \(w\) is nonzero on every nonzero element since \(w=\pm d\) locally, a nonzero ramified line in the two-dimensional self-dual local space. The two contributions agree by \(\tau\)-conjugacy and the signs. Thus either one detects the pairing, proving (39) and independence.

### 31.2. Combining all the tests in one group

There is an equivalent criterion with no depth parameter in its statement. Let \(\mathcal U\) consist of the classes \(z\in H^1(L,D)\) unramified outside \(S\cup\{v_+,v_-\}\) such that at every place of \(S\) the image of \(\pi z\) in \(H^1(L_v,A)\) is zero. No local condition is imposed at the special pair. Then
\[
 \boxed{\quad
  w\in\bigcap_{n\ge1}\pi^{n-1}S_n
   \quad\Longleftrightarrow\quad
  \operatorname{loc}_{v_+}(\mathcal U^{(-,-)})=0 .
       \quad}                                                       \tag{40}
\]
The group on the right localizes into \(H^1(L_{v_+},D)\) of order three. The criterion is unconditional for the all-depth image. Under finiteness of the 3-primary \(\Sha\) here, (40) is equivalent to a genuine mark. Indeed a nonzero image in the finite group cannot be divisible there through arbitrarily high powers of \(\pi\), and restriction to \(L\) is injective on the original obstruction over \(F\), by corestriction and \([L:F]=4\).

For sufficiency, each \(\widetilde x\) in (39) maps into \(\mathcal U^{(-,-)}\). At the special places the indicated one-dimensional quotient injects also into \(H^1(L_v,D)\), by the same torsion calculation. Induction from \(n=1\) proves all the lifts. For necessity let \(z\in\mathcal U^{(-,-)}\) and choose \(m\ge2\) and a representative \(z_m\in H^1(L,T_m)\) lifting it, retaining the signs. This is possible by the exact sequence for multiplication by \(\pi^m\) on \(D\) and the fact that a continuous cocycle into \(D\) has finite image. Now \(\pi z_m\in S_{m-1}\). At \(S\) this is the local assumption. Off \(S\) and the pair the unramified condition on \(z\) gives zero in \(H^1(L_v,A)\), since at good places of residue characteristic different from three the unramified Kummer image is precisely the finite-level Kummer subspace. One can also use directly that \(\operatorname{Frob}_v-1\) is surjective on \(D\) there, since the good reduction group over the residue field is finite. At the pair \(H^1(L_v,D)\simeq H^1(L_v,A)[3^\infty]\) is killed by \(\pi\), by local duality and \(A(L_v)[3^\infty]=T_1\).

Pair \(\pi z_m\) against \(w\), lifting by \(z_m\). The pairing vanishes by the hypothesis on the left of (40). Again all terms away from the special pair are zero. At the pair subtract a local Kummer lift of \(\pi z_m\). Any local Kummer in \(H^1(L_v,T_m)\) maps to zero in \(H^1(L_v,D)\) there, since the point group tensored with the divisible 3-primary group is zero. The resulting local term is therefore the pairing of the image of \(z\) with \(w\) under the same one-dimensional identification as in (39). The two terms agree and detect that image. This proves necessity.

### 31.3. The actual element being tested

There is a direct Frobenius reading of (40). Write \(\mathcal O=\mathbf Z_3[\zeta_3]\) and let \(\rho:G_L\to\mathcal O^\times\) be the CM action on \(D\), congruent to one modulo \(\pi\). On inertia at \(v_+\) it has image of order three, by the good untwisted model and the noncube valuation of \(d\). Fix a tame generator \(g\) there and a Frobenius lift \(f\). For every cocycle representing \(z\) subtract a coboundary to normalize \(z(g)=0\). This is possible since \(\rho(g)-1\) generates \((\pi)\) and is surjective on \(D\). The ambiguity in the normalizing point is killed by \(\pi\) and hence fixed by all of \(G_L\), so the normalized cocycle is unique. Its local inertia vanishes. The tame relation now gives
\[
                         z(f)\in D[\pi].
\]
This value is exactly the localization test. It does not depend on the lift of Frobenius, and a normalized local coboundary is zero.

For clarity a compact module version can be given. Take \(G\) the maximal pro-three quotient unramified outside \(S\) and the pair, which suffices since the action and the finite affine images are 3-groups. Use the universal compact \(\mathcal O\)-module generated continuously by symbols \(e(u)\), \(u\in G\), with
\[
                   e(uv)=e(u)+\rho(u)e(v),\qquad e(g)=0.
\]
It is the completed augmentation-ideal module with action specialized by \(\rho\), modulo the normalizing symbol. It is finitely generated, since \(G\) has finitely many generators by the finite dimension of its first mod-three cohomology, or directly by Kummer theory with fixed ramification. Its continuous homomorphisms into \(D\) are precisely the normalized cocycles. The element \(e(f)\) is killed by \(\pi\) by the tame relation. After imposing the local conditions and the two signs on the dual side, (40) says exactly that evaluation on this one element is zero. The sign restriction can be taken on the underlying \(\mathbf Z_3\)-module, since cyclotomic conjugation is semilinear.

This last formulation separates a finite-order element from its possible divisibility in the compact module. Being killed by \(\pi\) gives no bound on the depth needed to detect its nonvanishing. Already an element \(\pi^{b-1}\) in \(\mathcal O/\pi^b\) shows the distinction. The new arithmetic target is the vanishing of that single localized evaluation, with all the local and field data fixed as above.

## 32. An abelian class-field formulation with local conditions only at three

The criterion (40) can be expressed inside an abelian Galois module of the CM torsion tower. A tame relation gives a specific element of order at most three. There is a distinction between the reduction of this element modulo \(\pi\), which is always zero, and the actual condition on its divisibility.

### 32.1. Reducing the local conditions

Take \(S\) to include all places over three, the archimedean places and the places away from three and the active pair where \(d\) has noncube valuation. At these latter places \(w\) is a local cube by §§27–28. The curve \(E_0\) is good away from three, as follows also from its model \(y^2+y=x^3-7\), and a cubic twist by a unit remains good away from three over \(L\), since the root extension is unramified. Enlarge \(S\) by auxiliary places generating the class group modulo three, chosen with \(w\) a local cube and \(d\) a noncube unit. One can impose both conditions because each nonzero combination of \(d,w\) is ramified at one of the special places. Thus their joint extension is disjoint from the elementary unramified class field. Take all conjugates as before.

At every finite place of this \(S\) away from three the local 3-primary torsion is \(T_1\), since the action on \(T_2\) is nontrivial, and the fixed subgroup of the CM torsion module is an \(\mathcal O\)-submodule. Local duality therefore shows that the condition on \(\pi z\) there is automatic. Only the places over three still impose a local condition in \(\mathcal U\).

### 32.2. The abelian module

Use the pro-three group \(G\) of §31.3. Put
\[
 \Gamma=\rho(G),\quad N=\ker\rho,\quad
 \Lambda=\mathbf Z_3[[\Gamma]],\quad
 M=\bigl(N^{\rm ab}\widehat\otimes_{\Lambda,\rho}\mathcal O\bigr)^{\tau=-1}.
\]
Here \(N^{\rm ab}\) is the abelian pro-three quotient with conjugation action of \(\Gamma\). Thus the large module used before specialization is the abelian module over \(L(A[\pi^\infty])\) obtained from the fixed ramification set. Choose a lift \(s\) of \(\tau\) acting trivially on \(D\). Such a lift exists since over \(F(\zeta_3)\) the character still has pro-three image, the first kernel being rational, and \([L:F(\zeta_3)]=2\). It acts on \(N^{\rm ab}\) with square one and commutes with \(\Gamma\), independently of this choice of lift.

Restriction gives the isomorphism
\[
               H^1(G,D)^{\tau=-1}
                          \simeq\operatorname{Hom}_{\mathcal O}(M,D)
                                                                  \tag{41}
\]
using continuous homomorphisms. Indeed \(\tau\) acts trivially on the two outside terms \(H^1(\Gamma,D),H^2(\Gamma,D)\) in inflation and restriction. The middle character condition is exactly the indicated specialization. The compact module \(M\) is finitely generated over \(\mathcal O\), for instance by (41) and the finite first mod-three cohomology with fixed ramification. Compact and discrete duals here may use \(D\simeq\operatorname{Frac}(\mathcal O)/\mathcal O\), which separates points of compact finitely generated \(\mathcal O\)-modules by the structure theorem.

Define \(I_3\subset M\) to be the closed annihilator of the kernel of the map on the left of (41) to \(\prod_{v\mid3}H^1(L_v,A)[3^\infty]\). Equivalently this is the image of the local compact duals, using local Tate duality and the CM adjoint for the scalar action. Under (41) the group \(\mathcal U^{\tau=-1}\) is exactly the annihilator of \(\pi I_3\). This follows by applying the definition of \(I_3\) to \(\pi z\) and using the double-annihilator property.

### 32.3. A difference of two local symbols

Choose the tame generator \(g_+\) and arithmetic Frobenius lift \(f_+\) over \(v_+\), and take \(g_-,f_-\) to be their conjugates by \(s\). In \(N^{\rm ab}\) write
\[
          a=[g_-g_+^{-1}],\qquad b=[f_-f_+^{-1}].
\]
These are elements of the indicated abelian group because \(s\) centralizes the CM image. Let \(\gamma=\rho(g_+)\), \(\varphi=\rho(f_+)\) in \(\Gamma\). Use the same symbols for their scalar values in \(\mathcal O\) in the next formula. Define
\[
            u=\operatorname{pr}_{\tau=-1}
                   \left(b-\frac{\varphi-1}{\gamma-1}a\right)\in M .
                                                                    \tag{42}
\]
The scalar coefficient is integral, since \(\gamma-1\) generates \((\pi)\). Then
\[
       \pi u=0,\qquad u\in\pi M,\qquad
       w\in\bigcap_{n\ge1}\pi^{n-1}S_n
                      \quad\Longleftrightarrow\quad
       u\in\pi I_3\quad\Longleftrightarrow\quad u\in\pi(I_3[\pi^2]).
                                                                    \tag{43}
\]
In the last test one only needs an element of \(I_3\) killed by \(\pi^2\), because its multiple by \(\pi\) must equal \(u\).

To verify this, for any cocycle \(z\) representing an anti-ordering class, its normalized value at either place is
\[
        Z_\pm(z)=z(f_\pm)-\frac{\varphi-1}{\gamma-1}z(g_\pm).
\]
The common coefficient is an element of \(\mathcal O\), so this expression is independent of coboundary. It is killed by \(\pi\) by §31.3. On \(N\) the cocycle is an ordinary homomorphism. Hence
\[
                     z(u)=Z_-(z)-Z_+(z)=-2Z_+(z).
\]
The last equality follows from the anti-ordering action and our choice of \(s\). The localization over \(v_+\) has cyclotomic sign minus. Indeed take \(f_+\) to be the square of a Frobenius lift from \(K\). The normalized local cocycle vanishes on inertia and its value at \(f_+\) lies in \(T_1\), on which this lift acts by negation. It follows that the \(\sigma\)-positive part has zero localization automatically. Formula (40) and (41) now give the equivalence in (43), and the pairing against every character also proves \(\pi u=0\).

To check \(u\in\pi M\), any character on \(M/\pi M\) corresponds to a class \(z\) killed by \(\pi\) in (41). Lift it to \(H^1(L,T_1)\) by the exact sequence for \(\pi\) on \(D\), retaining the anti-ordering sign. It is unramified off \(S\) and the pair since the torsion coefficients are unramified there and the inertia map on the coefficients is injective. Cup it with \(w\). Outside the pair the invariant is zero, by unramifiedness or local splitting of \(w\). At the pair the two terms agree by conjugation. Global reciprocity implies they both vanish. This kills \(Z_+(z)\) by the local quotient calculation of §31, and proves the asserted divisibility.

The relevant finite quotient is therefore
\[
                  \frac{M[\pi]\cap\pi M}{\pi(I_3[\pi^2])}.           \tag{44}
\]
For example, absence of elementary divisors of length at least two in the torsion of \(M\) would suffice immediately. Expression (44) does not identify \(M[\pi^2]\) with the torsion in a reduction of \(M\) modulo \(\pi^2\). High elementary divisors can contribute to (44) while remaining invisible in that reduction.

## 33. What happens before the CM specialization

There is a useful obstruction to replacing (43) by a formal regular-sequence argument. Write
\[
           \Gamma=\langle\gamma\rangle\times\Gamma_0,
            \qquad \Gamma_0=\Gamma\cap(1+3\mathcal O).
\]
Indeed the torsion of \(E_0[3]\) is split, the twist contributes a cubic rotation and the selected inertia realizes this entire factor. Take \(f_+\) as in §30, so \(\varphi\in\Gamma_0\). Put
\[
 Y=\left(N^{\rm ab}\widehat\otimes_{\mathbf Z_3[\langle\gamma\rangle]}
                             \mathcal O\right)^{\tau=-1}.
\]
Thus only the cubic group has been specialized. The group \(\Gamma_0\) still acts as operators. Write \(a^-,b^-\) for the images of \(a,b\) in \(Y\). If \([\varphi]\) denotes the group operator and \(\gamma\) now denotes its chosen cubic scalar where appropriate, then
\[
              (\gamma-1)b^-=([\varphi]-1)a^-,\qquad
                             a^-\notin\pi Y .                       \tag{45}
\]
For the relation take the tame formula \(f_\pm g_\pm f_\pm^{-1}=g_\pm^q\), with \(q\) the residue cardinality in \(L\). In the abelian kernel calculation, comparing the two places gives
\[
             (\gamma-1)b=
                 \bigl([\varphi]-(1+\gamma+\cdots+\gamma^{q-1})\bigr)a .
\]
The sum is one after the cubic specialization since \(q\equiv1\bmod3\). For the second assertion the ordinary character of \(w\) restricts to a \(\Gamma\)-invariant character on \(N^{\rm ab}\), and is anti-ordering. It factors through \(Y/\pi Y\), since the scalar \(\gamma\) reduces to one. It evaluates on \(a\) as \(-2\) times its nonzero inertia value at \(v_+\), proving the assertion.

In particular \(Y/\pi Y\) has actual \(([\varphi]-1)\)-torsion in this sign. The operator is nontrivial, since the norm of the CM Frobenius scalar is \(q\). Were multiplication by that operator injective modulo \(\pi\), the first equation of (45) would give \(a^-\in\pi Y\). With injectivity of \(\pi\) on \(Y\) one might then cancel to get \(b^-=([\varphi]-1)a^-/(\gamma-1)\) with the division performed on \(a^-\). The character of the geometric mark itself forbids the first step. It is the specialized difference (42), after evaluating the \(\Gamma_0\) operators on the CM character and imposing the local condition at three, that must be controlled.

## 34. An exact test with one additional prime of the marked field

This reformulation avoids choosing generators for a class group. A single extra place suffices for a witness of **failure** at any depth. The condition on that prime depends only on the first Selmer field and a subspace of the first group. All curves in this section are over \(F\). In the noncyclic case of §§27–28 use the actual ordering twist \(J=(E^0_d)^{(\delta)}\) and its distinguished isogeny \(\phi:J\to J'\). Let \(b\) denote its mark, which restricts to \(w\) after ordering. Use additive notation and put
\[
 \begin{split}
 B&=\operatorname{Sel}_{\phi}(J/F),\\
 B_i&=[3^i]\operatorname{Sel}_{\phi [3^i]}(J/F)\subset B
                                   \qquad(i\ge0),\\
 B_\infty&=\bigcap_i B_i .
 \end{split}                                                       \tag{46}
\]
Thus \(B_0=B\). The map on kernels in (46) is \(J[\phi 3^i]\to J[\phi]\). On point quotients it is the natural projection. These subspaces give precisely the odd levels in §31 after restriction and taking the appropriate signs. They are cofinal for all-depth lifting.

Let \(q\) be the single place of \(F\) underneath \(v_\pm\). At \(q\), take the unique functional \(\ell_q\) on the first local point quotient with value one on \(b\). Good auxiliary places \(r\) in this section split in \(K(\zeta_3)/F\), have \(d\) a noncube unit and have \(b\) locally zero. Then \(J,J'\) have 3-primary local torsion equal to their first kernels there, so the first local point quotient has dimension one. Let \(\ell_r\) be either choice of nonzero functional on it. Use the same symbols for the resulting functionals on \(B\). Via local Tate duality on \(J'\), the two functionals define elements
\[
       c_q\in H^1(F_q,J')[\widehat\phi],\qquad
       c_r\in H^1(F_r,J')[\widehat\phi].
\]
These are specified local Weil–Châtelet classes, each of order three. We allow \(c_r=0\) when the auxiliary contact can be omitted.

**Proposition.** For each \(i\ge0\) the following conditions are equivalent.

1. \(b\notin B_i\).
2. At some such \(r\) there exists \(z\in H^1(F,J')[\widehat\phi 3^i]\) having local values \(c_q,-c_r\) at \(q,r\) and zero at every other place.

The place \(r\) can have absolute degree one and avoid any prescribed finite set of rational primes. A witness at one level works at all larger levels. Thus
\[
     b\notin B_\infty
     \quad\Longleftrightarrow\quad
     \text{some such two-place tuple is realized in } H^1(F,J')[3^\infty].
                                                                    \tag{47}
\]
The equivalence needs no finiteness input. With finite 3-primary \(\Sha(J/F)\), the condition on the left of (47) is exactly failure of the mark to be genuine.

### 34.1. The condition for a fixed place

For a fixed tuple \(c_q,-c_r\), the condition at level \(i\) is exactly
\[
                        (\ell_q-\ell_r)|_{B_i}=0 .                 \tag{48}
\]
Indeed apply finite Poitou–Tate duality to the kernels of \(\phi 3^i\) and its dual isogeny, with the local Kummer subspaces. The two local classes on \(J'\) canonically prescribe cosets modulo the dual local Kummer subspaces. The image of global cohomology in the direct sum of these local quotients is precisely the annihilator of the first Selmer group for \(\phi 3^i\), by the nine-term sequence, as used for example in [Morgan–Smith, §3.1](https://arxiv.org/pdf/2103.08530#page=12). Pairing one of our cosets with a local point class is evaluation on its projection to the quotient by \(\phi\), since \(\widehat\phi c_q=\widehat\phi c_r=0\). This is (48). Conversely taking the image of the resulting global finite-module class in the Weil–Châtelet group gives exactly the required global torsor. If that torsor is given first, it lifts to the finite-module group by the Kummer sequence.

### 34.2. Which functionals can be realized

Over \(L=K(\zeta_3)\), identify \(B\) with its image in \(L^\times/L^{\times3}\) by restriction and a fixed kernel identification. Restriction is injective by degree four. The subspace has negative ordering sign, while \(d\) has positive sign and is nonzero. Therefore every functional on \(B\) vanishing on \(b\) is the restriction of a Frobenius functional at an allowed \(r\). In fact apply Kummer theory to \(B\oplus\langle d\rangle\), specifying any nonzero reading on \(d\). Choose a degree-one prime of \(L\) with these readings by Chebotarev, away from the finitely many excluded reductions. Such a prime over an unramified prime of \(F\) forces splitting in \(L/F\). At good reduction the Kummer condition is unramified, and these readings agree with the functional \(\ell_r\), up to the choice of its sign. The reading on \(b\) is zero, as required.

When \(b\notin B_i\), define a functional to agree with \(\ell_q\) on \(B_i\) and vanish on \(b\), then extend it to \(B\). The preceding construction gives (48). Conversely (48) rules out \(b\in B_i\) since the two readings on \(b\) differ. This proves the proposition. More precisely the set of possible auxiliary functionals giving witnesses is
\[
       \{\lambda\in B^\vee:\ \lambda(b)=0,\ 
                          \lambda|_{B_i}=\ell_q|_{B_i}\}.            \tag{49}
\]
It is either empty or a translate of the annihilator of \(B_i+\langle b\rangle\). Formula (49) concerns functionals on one first group, regardless of how high the first failure is.

### 34.3. One test at every level from a fixed finite list

Let \(m=\dim B-1\). Choose a basis of the annihilator of \(b\) in \(B^\vee\), and realize it by \(m\) places as in §34.2. Then (48) with any linear combination of the \(m\) prescribed contacts in place of \(\ell_r\) gives a fixed list of tests detecting all failures. No further place is required as \(i\) increases. Equivalently \(b\in B_i\) if and only if there is an element of \(\operatorname{Sel}_{\phi [3^i]}(J/F)\) whose projected readings are one at \(q\) and zero at every one of these \(m\) places. The auxiliary primes can also be chosen so that the number of distinct **rational** primes is at most \(\lceil m/112\rceil\), as shown below. When \(m=0\), the empty list suffices.

The proof addresses the dependence on class-group generators in (40). It does not decide in advance which of the functionals in (49) can occur at some depth. Under the finiteness input a fixed member can be tested by the point calculation of §9, without determining such a functional first.

## 35. Independent first Selmer readings on all 112 conjugates

The following goes beyond independence of the geometric labels in §17. It allows the whole signed first Selmer group, including classes appearing over the moving field, after fixing the member. It applies with the indicated group at any \(n\ge5\). Keep the notation of §§27–28 and 34 with \(n=112\). Put \(k_1=k_0(\zeta_3)\) and let \(D_0/k_1\) be the ordered splitting field before adjoining the cube roots. Thus
\[
          \operatorname{Gal}(D_0/k_1)
                    =(C_2)^n\rtimes S_n .
\]
The degree-\(n\) field \(Fk_1\) gives \(n\) conjugate slots. Choose an ordering for each. Define \(B^{(j)}\) to be the image of \(B\) in \(D_0^\times/D_0^{\times3}\) under this choice in slot \(j\), and let \(d_j\) be the corresponding value of \(d\). Then the map
\[
            \bigoplus_{j=1}^n
                \bigl(B^{(j)}\oplus\langle d_j\rangle\bigr)
                         \longrightarrow D_0^\times/D_0^{\times3}    \tag{50}
\]
is injective and each copy of \(B\) has its original dimension.

Indeed the stabilizer of an ordered slot is \((C_2)^{n-1}\rtimes S_{n-1}\). It has no quotient of order three, so no noncube in \(L\) becomes a cube in \(D_0\). On the switch subgroup \((C_2)^n\), each \(B^{(j)}\) has character the \(j\)-th coordinate, since the original Kummer classes were negatives under ordering. These characters are all distinct and nontrivial. The \(d_j\) all have trivial switch character, and are independent among themselves by §21.3. The switch-group idempotents give (50).

Prescribe one arbitrary functional on \(B\) at each of the \(n\) slots and a nonzero reading on each \(d_j\). In the abelian Kummer extension of \(D_0\) given by (50) there is a Frobenius element prescribing all these readings. Take a prime of \(D_0\) of absolute degree one with that element, outside all excluded places. Its underlying prime of \(k_0\) splits completely in \(D_0\), which is also Galois over \(k_0\) by the group construction. The \(n\) induced places of \(F\) are distinct and realize the requested readings, up to the choices of local generators already used in §34. This proves the bound in §34.3. One need not assume that the conjugate closures under the second embedding of \(k_0\) are disjoint.

For a different use of the same observation let \(P\subset B\) be the actual point image. A failure of genuineness is equivalent to the existence of a good degree-one prime of \(k_0\), completely split as above with each \(d_j\) noncube, for which the mark has nonzero reading at **every** one of the \(n\) places of \(F\), whereas the reductions of all global points of \(J'(F)\) are in the image of the reduced \(\phi\) at every one of them. Indeed if \(b\notin P\), prescribe at each slot a functional nonzero on \(b\) and zero on \(P\). The other implication follows immediately by reduction. The quantifier over all global points here can be resolved for a fixed member by a spanning certificate if the finiteness input of §9 is used. This calculation deliberately fixes the member before choosing the prime. It does not prescribe these new classes at the time of choosing the member.

## 36. A relative order condition using the flex field and the two companion curves

The simultaneous construction gives a sufficient numerical condition for the marked point which allows nonzero primary groups on all three curves. It also gives a numerical condition for failure on a given member. These are comparisons of actual group orders. The leading-term claims in §9 can supply those orders when the regulators are independently known.

Keep the field \(L=K(\zeta_3)\) of §30, and put
\[
  A=E^0_d,\qquad B=E^0_{dw},\qquad C=E^0_{d/w},\qquad
  H=L(\sqrt[3]w).
\]
In this section \(B\) again denotes a curve. Use \(r_A,r_B,r_C\) for the ranks over the Eisenstein ring over \(L\), so the ordinary ranks are twice these numbers. Under the finite 3-primary group input, §27 and conjugacy give
\[
                 r_A \text{ even},\quad r_A\ge2,\qquad
                     r_B=r_C\text{ odd},\quad r_B\ge1 .
\]
Use \(\nu_A,\nu_B,\nu_C\) for \(v_3\) of the orders of the corresponding Tate–Shafarevich groups over \(L\), and \(\nu_H\) for that of \(A\) over \(H\). Write \(\epsilon=1\) if the mark is genuine and zero otherwise. Then
\[
            \boxed{\displaystyle
             \frac{\nu_A+2\nu_B-\nu_H}{2}
                       \ \ge\ |r_A-r_B-\epsilon|.}                 \tag{51}
\]
In particular \(\nu_H\ge\nu_A+2\nu_B\) suffices for genuineness. This forces equality of the orders in that comparison and \(r_A=r_B+1\). More generally if \(r_A>r_B\), a deficit of exactly \(2(r_A-r_B-1)\) suffices. If \(r_A<r_B\), a deficit of exactly \(2(r_B-r_A)\) certifies failure on that member.

### 36.1. The relative formula

For \(i=A,B,C\) let \(P_i\) denote the actual first point Kummer subspace of \(H^1(L,\mu_3)\), in compatible coordinates over \(L\). Thus \(\dim P_i=r_i+1\). The common field \(H\) identifies the three curves. Let \(J_*\) be the image of the first Kummer classes of the three simultaneous twisted traces of a point in \(A(H)\). These three classes agree, since the three twisted trace maps agree on the first kernel of the restriction of scalars. In particular \(J_*\subset P_A\cap P_B\cap P_C\).

Use [scalar_pairing, §20, identity (36)](../crosschecks/scalar_pairing.md) on this triple. It applies to a single cyclic cubic extension of a CM base containing the roots of unity, without the additional parameter plane of that note. In that formula the local cost here is exactly four. At places where \(w\) is locally a cube the trace on the split algebra is onto and all three local spaces agree. At the other places away from \(v_\pm\) the curves have good reduction away from three and the extension is unramified, so again the local first spaces agree and trace is onto. For the latter assertion the trace on the special fibre is onto by Lang's theorem or the vanishing of the first cohomology of the finite-field extension and the finite-group Herbrand quotient. On the formal group the extension degree is invertible. At each of \(v_\pm\) the three local first images have dimension one, two the same ramified line and the third the good unramified line, by §27. Their common intersection and the norm image are zero. Thus each costs two. The identity yields
\[
       \nu_H-\nu_A-2\nu_B
           =4-2\bigl(\dim(P_A+P_B+P_C)-\dim J_*\bigr).             \tag{52}
\]
In computing this quantity one must keep the integral lattice, including the rational first torsion, in the triple comparison.

### 36.2. Removing the two torsion coordinates

Let \(T=\langle d,w\rangle\) and use the decomposition \(R\oplus T\) in (35). The three point groups contain their torsion lines \(d,d+w,d-w\). For \(B,C\) these are their entire intersections with \(T\) by (35). For \(A\) the intersection has dimension \(1+\epsilon\), since the restriction to \(L\) detects the original obstruction. In particular \(P_A+P_B+P_C\) contains \(T\), while \(J_*\subset R\). Denote the projections of the point groups on \(R\) by \(V_A,V_B,V_C\). We obtain
\[
 \begin{aligned}
 \dim V_A&=r_A-\epsilon,& \dim V_B&=\dim V_C=r_B,\\
 \frac{\nu_A+2\nu_B-\nu_H}{2}
       &=\dim(V_A+V_B+V_C)-\dim J_*,&
             J_*&\subseteq V_A\cap V_B\cap V_C.                    \tag{53}
 \end{aligned}
\]
The dimension difference is at least the largest of these three dimensions minus the smallest. This proves (51). In particular the equality case of zero deficit requires the three projected point spaces to coincide with the simultaneous trace image. It is a genuine integral requirement. The construction so far does not give a lower bound for the order over \(H\) of the required strength.

## 37. Moving the specified line to a rank-one twist

The prime \(q\) of §34 has a further use. We can build a cubic extension adding **exactly one** rank and determine the desired old class from a single ordinary lattice index. Only one variable ramified prime is needed in that construction. All first pairings below are controlled over the fixed fields of the chosen member, without varying any of its primes first.

Write \(F_1=F(\zeta_3),\ L=KF_1\), and use \(\eta\) for the ordering character of \(K/F\). Thus \(\eta\) and the cyclotomic sign are independent. For \(h\in F^\times\) set
\[
         J_i=(E^0_{dh^i})^{(\delta)},\quad J_0=J,\qquad
         \phi_i:J_i\longrightarrow J_i',\quad i=0,1,2 .
\]
The common first kernel has character \(\eta\) times the cyclotomic sign, the dual kernel has character \(\eta\). The mark \(b\) in this section always refers to the original first class under these identifications. It need not be the class of a section on \(X\) when the twist is changed.

Put \(X=\operatorname{Sel}_{\phi}(J/F)\), \(Y=\operatorname{Sel}_{\widehat\phi}(J'/F)\) in this section only. Use
\[
    X_0=\ker\ell_q,\qquad s=\dim Y=\dim X_0,\qquad
    X=X_0\oplus\langle b\rangle,\qquad
    e=s\bmod2\in\{0,1\},\qquad s'=s-e .
\]
These properties were established in §§27–28. We may choose \(h\) with the following properties, using the finite primary group input of §9 where specified.

* At the original bad primes and over three it is a local cube, except at \(q\), where its class is \(d\). It has noncube valuation at just one further split-cyclotomic, nonsplit-ordering prime \(p\) and, when \(e=1\), at one previously chosen doubly split prime \(t\). All these primes are of absolute degree one, outside any fixed exclusions for the new primes. Disjointness of the new cubic closure from any fixed finite extension over \(F_1\) is available.
* The first point image of \(J_1'(F)/\phi_1 J_1(F)\) is exactly \(\langle b\rangle\). The dual first point image is zero. The rank of \(J_1(F)\) is one and \(J_2(F)\) has rank zero.
* For \(i=1,2\) both primary groups over \(F\) are killed by their first isogenies and
\[
           \nu(J_i/F)=\nu(J_i'/F)=s',\qquad
              \nu(J_i/F_1)=2s',
       \qquad \nu(D/U)=v_3\#\Sha(D/U)[3^\infty].                   \tag{54}
\]
The pairing calculation itself will not require finiteness. The rank conclusion uses the odd parity for \(J_1/F\) under that input.

### 37.1. Preparing the first spaces

Let \(\sigma,\tau\) act on \(L\) as in §30. On passing to \(L\) and trivializing the first direction by a generator, the resulting ordinary additive characters in \(X\) have signs \((-,-)\), and those in \(Y\) have signs \((+,-)\). They are independent by restriction and the two signs. The local spaces for both first groups at a place split in \(F_1\) and inert in \(K\) vanish if away from three and unramified in \(K\). Both coefficient lines have Frobenius minus one, and each first cohomology group is zero by local duality and Euler characteristic. Thus a prime of this type can be used to change the pairings without changing either dimension.

If \(e=1\), choose one good prime \(t\) split in \(L/F\) where evaluation at a chosen lift is zero on \(b\), nonzero on \(X_0\), and nonzero on \(Y\). This is possible by the independent characters and Chebotarev. Put \(X_*=\ker(\operatorname{ev}_t|_{X_0})\), \(Y_*=\ker(\operatorname{ev}_t|_Y)\). If \(e=0\), omit the prime and put \(X_*=X_0,\ Y_*=Y\). Both dimensions are \(s'\).

For any \(h\) of the local type in the first assertion, the two modified first pairs are exactly
\[
 \begin{array}{c|cc}
           &\phi_i&\widehat\phi_i\\ \hline
   i=1&\langle b\rangle\oplus X_* &Y_*\\
   i=2& X_* &Y_* .
 \end{array}                                                       \tag{55}
\]
Indeed at \(q\), ordering is split and the residue cardinality is two modulo three. The original first condition is full and its dual is zero. For \(i=1\) it remains so, since \(dh\) has noncube valuation. For \(i=2\) the cubic parameter is locally a cube, so the first condition becomes zero and its dual full. Changing this condition alone removes precisely \(b\) from the first group and adds nothing to the second. In fact reciprocity against \(b\), which spans the full local first condition, forces any newly allowed dual localization to vanish. At \(t\) the two new conditions for each curve are ramified lines transverse to the old unramified lines, since the orderings and cyclotomic field both split and \(dh^i\) has noncube valuation. Reciprocity against an old dual class with nonzero reading at \(t\) forces every new first class to be unramified there, hence zero there. Likewise use the selected class of \(X_0\) for the new dual group. The two classes used in this argument have already survived the change at \(q\). The other places contribute no change of local conditions.

The log ratio over \(F\) for \(J_1\) is one and that for \(J_2\) is zero by (55). Global rational first kernels vanish on both sides. The contributions at \(p\) to all these assertions are zero by the cohomology calculation above.

### 37.2. The pairing that can be prescribed

Use the alternating first Cassels–Tate pairing on each of the two groups in (55), with compatible identifications on the twists. Write \(P_i\) for the first pairing and \(P_i'\) for its dual-isogeny analogue, using the same notation for \(i=0\). One can prescribe \(P_1\) and \(P_1'\) as **arbitrary independent alternating forms**. On their common spaces,
\[
             P_1+P_2=2P_0\ \text{ on }X_*,
              \qquad P_1'+P_2'=2P_0'\ \text{ on }Y_* .             \tag{56}
\]
The two equations concern the respective restrictions to the indicated spaces. No relationship between the signs on the two equations is needed.

Here are details of the prime selection and the comparison. They are related to [the cyclic-pair argument](../reductions/cyclicpairs.tex) and [xu_tower_orbit, §43](xu_tower_orbit.md). Over \(L\) the groups \(X,Y\) restrict into the first group for \(\pi\) on \(E^0_d\). The identification of the quotient curve uses the \(-3\) twist. The two blocks are orthogonal for the first pairing by the cyclotomic signs. Local Kummer isotropy therefore permits exactly the class-two construction of §30.1 on
\[
                     W=X\oplus Y,\qquad V=W^\vee .
\]
Over \(G_F\) use the extension with group
\[
                   (V\times\bigwedge^2 V)\rtimes
                                   \operatorname{Gal}(L/F),
\]
with the group law of §30.1 and a surjective map on the geometric kernel \(G_L\). Here the term geometric kernel refers simply to the subgroup fixing \(L\). The central coordinates over \(L\) are generated by commutators. In particular multiplying a Frobenius element by an element of \(\bigwedge^2V\) does not change its image in any abelian quotient over \(F\). The comparisons are made with fixed generators, so all fixed nonzero scalar factors on the individual blocks are harmless.

Take a finite set \(S\) over \(F\) including every ramified prime of this extension, \(q,t\) when present, the places over three, all initially bad places, and a further fixed good place to be used in §38.1. Apart from \(q,t\) prescribe the class of \(h\) to be one there. At \(t\) prescribe any class of valuation one. At \(q\) prescribe \(d\). A single additional prime of exponent one modulo three suffices, with its sign as in §37.1. To see this use the finite quotient of the ideal group off \(S\) by cubes and the off-\(S\) divisors of elements that are local cubes on \(S\). This is a quotient of a ray class group and has exponent three. Ask for the class of the off-\(S\) divisor of a weak approximation element for the given local classes. The two quadratic signs are independent of this quotient. Choose a reference prime \(p_0\) with the given class and the specified signs, and a corresponding scalar \(h_0\). For the final prime \(p\) retain that same class and those signs. In the fixed class-two extension one may also retain a chosen Frobenius representative of \(p_0\) multiplied by any \(c\in\bigwedge^2 V\). Indeed compatibility on the intersection with the abelian class field holds by the commutator calculation. Chebotarev gives such a degree-one prime outside the exclusions, and the ideal class gives \(h\) with the same prescribed local classes as \(h_0\). This prime can be taken unramified in any specified fixed auxiliary field. The valuation of \(h\) there proves the required cubic disjointness over \(F_1\).

At \(p,p_0\) each character in \(W\) vanishes over \(L\), since it is unramified and the lift of Frobenius is the square of an element mapping to \(\tau\), which acts by minus one on \(V\). The central value of that square changes by \(2c\) on replacing the chosen Frobenius by its product with \(c\). This uses that \(\tau\) acts trivially on \(\bigwedge^2V\). There are two places of \(L\) over each prime. They give equal changes on the two pure blocks \(\bigwedge^2 X^\vee,\bigwedge^2 Y^\vee\), since \(\sigma\) acts trivially there too.

Now compare the pairings for \(h\) and \(h_0\) after restriction to \(L\). At every place of \(S\) the local scalar ratio is a cube. At the two new primes the two input characters vanish. At every other place the comparison uses unramified classes and lifts. Thus the cochain formula in §30.2 gives the two changes by pairing the scalar ratio with the central primitive. Its valuations at \(p,p_0\) are \(1,-1\) modulo three, so the difference on either pure block is the corresponding coordinate of \(c\) times a nonzero scalar. Restriction back to the pairings over \(F\) costs the factor \([L:F]\), invertible modulo three. Hence arbitrary alternating changes on both blocks in the first row of (55) are available independently. The same calculation comparing \(h,h^2\) with the original parameter gives (56), because at the extra places \(q,t\) **both** restricted input characters vanish, and the two scalar changes are opposite.

### 37.3. Choosing the rank-one image

On \(X_*\), choose a nonsingular alternating form \(D_X\) such that \(2P_0-D_X\) is also nonsingular there. Indeed decompose the space into the radical of the old form and a symplectic complement. Use the old form on the complement and any nonsingular alternating form on the radical, whose dimension is even. Use the same procedure on \(Y_*\) for \(D_Y\). Prescribe \(P_1\) to be \(D_X\) on \(X_*\) with radical exactly \(\langle b\rangle\), and \(P_1'=D_Y\). By (56) both other forms for \(i=2\) are nonsingular.

These pairings annihilate points. The sum of the two first point dimensions over \(F\) is the rank, since there is no rational first torsion. Thus the rank of \(J_1(F)\) is at most one and that of \(J_2(F)\) is zero. The ratio in §37.1 gives odd rank of the first curve by the parity argument of §19.3 under the finiteness input. Consequently its entire first point image is the prescribed line. Modulo the point images the first pairings are nonsingular for all four first groups. A nonzero primary class needing two consecutive isogenies to annihilate it would yield a nonzero first class lifting through the next isogeny, contradicting nonsingularity on this quotient. Iteration excludes any longer element too. This proves the first orders in (54), and the passage to \(F_1\) follows by quadratic decomposition and the quotient curve identification.

## 38. Exactly one new generator and its index

Use the scalar \(h\) of §37 and set
\[
              N=F(\sqrt[3]h),\qquad H=F_1(\sqrt[3]h),\qquad
              r=\operatorname{rank}J(F).
\]
The field \(N\) in this section is the new auxiliary cubic field, independent of the flex field in §14. Write \(\iota_i:J_{i,N}\simeq J_N\) for the usual rescaling using the indicated cube root. Use \(\epsilon\) of §36. Then
\[
 \begin{aligned}
       \operatorname{rank}J(N)&=r+1,\\
       [J(N):J(F)+\iota_1J_1(F)]&=3^\epsilon,\\
       \dim_{\mathbf F_3}J(F)/\operatorname{Tr}_{N/F}J(N)&=r-\epsilon,\\
       [J'(N):J'(F)+\iota'_1J'_1(F)]&=1.                            \tag{57}
 \end{aligned}
\]
With heights summed over places the ordinary regulators satisfy
\[
                  R_N(J)=3^{r+1-2\epsilon}R_F(J)R_F(J_1).           \tag{58}
\]
In this specific cubic extension there is no rational decomposition to extract from an arbitrarily large new summand. A generator of \(J_1(F)\) gives the only new rational direction. Its image in the quotient by the old points has index three exactly when the original class is genuine.

### 38.1. The isogeny and the torsion

The map
\[
              \Phi:\prod_{i=0}^2 J_i \longrightarrow
                                      \operatorname{Res}_{N/F}J_N
\]
is given on points by summing the three \(\iota_i\). Over \(H\) its matrix, after the natural identifications, is the order-three character matrix. Its adjoint under the product and restriction polarizations multiplies it to \([3]\) in either order by character orthogonality. Thus it is an isogeny, the rank assertion follows from §37, and every index on full points uses only the prime three. The same holds for its version on the quotient curves.

One can ensure that \(J_i(F)\) and \(J_i'(F)\) have no torsion for \(i=1,2\). At \(p\) the cubic inertia acts on the underlying twist by a primitive order-three rotation, since the original model is good and the twist has noncube valuation. On torsion of prime order different from three and the residue characteristic, this has no fixed vector since the norm of \(\zeta_3-1\) is three. There is no rational 3-torsion, since both first directions are nontrivial over \(F\). To exclude the residue characteristic itself use the further good place included in §37.2 where \(h\) is a cube, taking \(p\) larger in residue characteristic than the two fixed orders of the reduced groups there. The same reasoning about the first direction shows \(J(H)[3]=0\), since the ordering quadratic is still nontrivial over the cubic extension \(H/F_1\). Thus there is no torsion correction at three in (57).

### 38.2. Computing the index over \(H\)

Work with the 3-adic completions of the point groups, using \(\mathcal O=\mathbf Z_3[\zeta_3]\). In \(M=J(H)\otimes\mathbf Z_3\) the character sublattices for the order-three group are precisely
\[
        M_i=\iota_i\bigl(J_i(F_1)\otimes\mathbf Z_3\bigr)
\]
by the twisting identifications. The third is zero. The other two are the full intersections of their rational subspaces with \(M\), as they are character kernels. For any point \(P\in M\), the difference of a generator of \(\operatorname{Gal}(H/F_1)\) and the identity applied to \(P\) lies in \(M_1\). On that rational summand the operator is a unit times \(\pi\). Consequently \(\pi P\in M_0+M_1\).

The quotient \(M/(M_0+M_1)\) is therefore the intersection of the first point Kummer images on \(J,J_1\) over \(F_1\). In detail, write \(\pi P=P_0-P_1\) with \(P_i\in M_i\). The two first classes agree after restriction to \(H\), hence over \(F_1\) since the first kernel has no invariants over \(H\). Conversely equal first classes after identification give a difference divisible by \(\pi\) over \(H\), by the ordinary point Kummer map. Changing representatives by multiples of \(\pi\) changes the quotient point only by \(M_0+M_1\). This proves the identification.

The point group of \(J_1\) gives just \(\langle b\rangle\) by §37 and quadratic decomposition. Its intersection with the first point group of \(J\) therefore has dimension \(\epsilon\). Moreover the extra quotient, if present, has positive sign under \(\sigma=\operatorname{Gal}(H/N)\). Indeed \(\sigma\) fixes the chosen cube root and acts semilinearly on the CM coefficients. The common first class is the restriction of a \(\phi\)-point class over \(F\). With the usual \(\pi\)-point identification the representatives \(P_i\bmod\pi M_i\) consequently have negative sign, since \(J_i'\) identifies with the cyclotomic quadratic twist of \(J_i\). Equivalently \(\sigma\pi=-\pi\sigma\) shows the sign reversal on the Kummer boundary. Hence \(P\) modulo the two sublattices has positive sign. Taking the two integral idempotents for the involution gives precisely the two index assertions in (57).

For the trace assertion the two old and new summands trace to \(3J(F)\) and zero, respectively. An extra generator, when present, has trace \(3P_0/\pi=-\pi P_0\) in the 3-adic lattice. This is nonzero modulo three since \(P_0\) was nonzero modulo \(\pi\), so the trace quotient dimension drops by one. Orthogonality of the two old and new height spaces and scaling by three on restriction now give (58).

### 38.3. The orders over the two new fields

The same calculation gives
\[
 \begin{aligned}
   \nu(J/H)&=\nu(J/F_1)+4s-2r+2\epsilon,\\
   \nu(J/N)&=\nu(J/F)+2s-r-1+2\epsilon,\\
   \nu(J'/N)&=\nu(J'/F)+2s-r+1 .                                   \tag{59}
 \end{aligned}
\]
For the first equality use the local cost in §36.1 over \(F_1\). At the unique place over \(q\) the first two local lines are ramified and the third unramified, giving cost two. At each of the two places over \(t\) when used, the original line is unramified and the new ones ramified, again giving cost two. At \(p\) the local first group is zero. All other contributions are zero by the local cube and good unramified conditions. In the notation of (52) the joint trace image is zero because \(J_2\) has rank zero and no rational first kernel. The sum of point images has dimension \(r+1-\epsilon\). Together with (54) this gives
\[
        \nu(J/H)-\nu(J/F_1)
               =4s'+2+4e-2(r+1-\epsilon),
\]
as asserted.

For the second equality use the ordinary isogeny \(\Phi\) over \(F\). Write \(Q\) for minus the sum of the logarithmic local isogeny ratios of \(\Phi\). The global ratio formula, duality on the primary kernels and \(\Phi^\vee\Phi=[3]\) give
\[
       \nu(J/N)-\sum_{i=0}^2\nu(J_i/F)
                              = Q-(r+1)+2\epsilon .
\]
In fact the two indices of \(\Phi,\Phi^\vee\) on the 3-adic point groups have exponents \(\epsilon,r+1-\epsilon\), respectively, and neither kernel has a rational 3-primary point. Here \(Q=2e\). To check it, places where \(h\) is an unramified unit modulo cubes and the original curve is good away from three give good reduction for both sides and ratio one. At the other original finite places with \(h\) a local cube, the cyclotomic field is present locally whenever the presentation as a split character matrix is needed over three. Away from three a cube gives the split cubic algebra after adjoining \(\zeta_3\). If this quadratic is not present locally, the same zero cost follows from the unramified restriction calculation at good places. For the original bad places away from three in §§27–28 the cyclotomic field is present locally except possibly for a ramified ordering with cube \(d\), where all first cohomology groups still vanish by inertia. At \(p\) all the local primary groups are zero by the nontrivial ordering sign. At \(q\) only \(J_2\) has local 3-primary points. Its injection into the target identifies all of them since the extension is totally ramified and \(J_2\) is good there. Thus this cost is zero as well. At \(t\), if used, the cyclotomic field is split so the local cost is two as above. At the places over three and the complex places the character matrix has local determinant of absolute norm that of \(\pi^3\). The resulting exponents cancel by the product formula, since the local algebra and the twists split there. This proves \(Q=2e\). Substituting (54) yields the second equality of (59), and quadratic decomposition gives the third.

Thus the new rank and all four auxiliary primary orders are controlled before measuring the old index. The order of the primary group over \(N\), or the integral position of the new generator there, is still needed. The choice of an auxiliary twist with a known point image leaves this one binary distinction.

## 39. Vanishing of both companion primary groups and unrestricted auxiliary twists

One can instead obtain the rank and index conclusions of §§37–38 with both companion primary groups trivial. This costs up to \(s\) additional split primes chosen once. The advantage of this version is complete freedom to multiply the scalar by any product of further twists locally trivial at the old places and ramified only at primes with zero first cohomology. No comparison of pairings is needed.

Use the notation of §37. Choose a set
\[
                  \mathcal T=\{t_1,\ldots,t_s\}
\]
of good primes split in \(L/F\), of absolute degree one, where \(b\) evaluates to zero, and such that evaluation gives isomorphisms
\[
                  X_0\xrightarrow{\ \sim\ }\mathbf F_3^s,
          \qquad Y\xrightarrow{\ \sim\ }\mathbf F_3^s .             \tag{60}
\]
Indeed the two character signs in §37.1 are different. Thus on \(G_L\) one may prescribe one row of each reading and the zero reading on \(b\) simultaneously by Chebotarev. The auxiliary coordinates may be chosen after fixing the bases of both spaces.

Take \(h=d\) locally modulo cubes at \(q\), valuation one modulo three at every \(t_i\), and trivial at the remaining original bad and protected places. Outside this finite set use only good primes split in \(F_1\) and inert in \(K\). The ray argument of §37.2 without the class-two field supplies such an \(h\) with just one further prime. Then
\[
 \begin{array}{c|cc}
              &\operatorname{Sel}_{\phi_i}
                &\operatorname{Sel}_{\widehat\phi_i}\\ \hline
       i=1&\langle b\rangle&0\\
       i=2&0&0 .
 \end{array}                                                       \tag{61}
\]
For the proof first change the conditions at \(q\) alone as in (55). Every old dual class survives that change. At the \(s\) places the old dual evaluations are all of \(\mathbf F_3^s\). By reciprocity all new first classes have zero vector of ramification readings there, so they must have zero local image at these places by transversality. The same argument using \(X_0\) handles the new dual classes. This proves (61). It applies equally to any such scalar with arbitrarily many of the other allowed prime factors.

With the finiteness input, the first row of (61) is the actual point image on both sides and the ranks are one and zero. For example the parity argument of §37.3 gives the first assertion because the rank is at most one. All the companion 3-primary groups vanish over \(F\) and \(F_1\), since a nonzero primary class would give a nonzero first kernel on one side. Formulas (57)–(59) still hold. In their proof replace \(e\) by \(s\) and \(s'\) by zero. A useful variant prescribes instead \(h=1\) at \(q\). In that case **both** rows of (61) are \((\langle b\rangle,0)\), so both companions have rank one, trivial primary groups and the prescribed genuine line. The index formulas in §38 apply only to the original asymmetric case.

One may take any number \(m\) of additional independent scalars \(a_1,\ldots,a_m\), trivial at the original places and \(\mathcal T\), each with a single fresh prime of the zero-cohomology type and valuation one there modulo three, by taking trivial ray class in the same argument. The extra primes are chosen distinct and outside all earlier support. For the family
\[
             d h^i \prod_{j=1}^m a_j^{u_j},
            \qquad (i,u)\in\mathbf F_3\times\mathbf F_3^m ,
\]
the conclusions above hold simultaneously for **all** \(u\) when \(i=1,2\). The two first groups when \(i=0\) are always the old pair \(X,Y\). Thus on a fixed field every member of two parallel affine hyperplanes has controlled rank and trivial primary groups, with a fixed marked direction wherever the rank is one. The middle hyperplane still includes the desired member. Merely having the two opposite rank-one point classes does not put the old mark in the radical of the old first pairing. At \(\mathcal T\) a point with zero first local image can have a nonzero second one, and the changes there against old tests cannot be omitted.

## 40. A rational family of axes with constant marked residual module

This is a separate construction for the eight-dimensional Prym of [conductor_three, §20](conductor_three.md). It uses the two local monodromy calculations of [e8-monodromy.md](e8-monodromy.md) and the list of good reduction types in [quartic_centralizer, §36](quartic_centralizer.md). The axis varies. There is no scalar twist of the Prym, and the residual field stays fixed.

Start with a general line \(L_0\) in \(\mathbf P^3\), and write
\[
               L_0\cap X=\{P_1,P_2,P_3\},\qquad
               \Pi_i=T_{P_i}X .
\]
Use the line of planes \(H\supset L_0\) as parameter. On a smooth member \(C_H=H\cap X\), take the tangent at \(P_i\) and call its residual point \(Q_i(H)\), with all multiplicities included. Then
\[
            [Q_i]=[\mathcal O_{C_H}(1)]-2[P_i],
       \qquad
            [Q_1+Q_2+Q_3]=[\mathcal O_{C_H}(1)] .                  \tag{62}
\]
The three points therefore give the intersection of \(X\) with a new line \(L_H\) in \(H\). Where two points coincide use the line for the resulting length-three divisor. The construction is defined over the field of \(L_0\).

The following assertions hold for a nonempty open of \(L_0\), for every smooth cubic surface in characteristic zero.

1. The map \(H\mapsto L_H\) to the Grassmannian is a morphism of Plücker degree three, generically one-to-one. On its generic fibre the basepoints of the new pencil are exactly the three old labels with their old Galois action.
2. For every pair consisting of a label \(i\) and a surface line \(\ell\) there is exactly one line contact, at
\[
                     H=\langle L_0,\Pi_i\cap\ell\rangle .
\]
   All 81 occurrences are simple and distinct. Here \(Q_i(H)\) is the basepoint on the indicated line.
3. For every unordered pair \(i,j\) there are exactly three parameters where \(Q_i=Q_j\). They are
\[
          H=\langle L_0,R\rangle,\qquad
                       R\in\Pi_i\cap\Pi_j\cap X .
\]
   These nine parameters are distinct and disjoint from the preceding 81. The equalities are simple in the ordered variables. The ordinary axis tangency divisor has contact order two at each. The third basepoint stays simple.
4. The geometric monodromy on the residual \(M\) is trivial. On \(\ker(\rho\bmod U)\) all 36 self-adjoint first digits occur. This remains true after adjoining any fixed finite constant extension. The marked residual cocycle \(\eta_g=gE_1-E_1\), with \(E_i\) over \(Q_i\), is the very same cocycle over all the smooth specializations with distinct labels.

### 40.1. Genericity of the contacts

Use geometric coefficients for this argument. For general \(L_0\) its pencil consists of smooth and irreducible nodal cubics, with all \(P_i\) smooth points of every member. The three tangent sections \(\Pi_i\cap X\) are irreducible nodal cubics. In fact any two of the \(P_i\) can be taken as independent general points of \(X\), by taking their joining line. General points avoid all lines, and ordinary nodality there follows by separability of the finite Gauss map. No \(\ell\) is contained in any \(\Pi_i\), and no \(\Pi_i\) contains a second \(P_j\).

For each \(i\), \(H\mapsto \Pi_i\cap H\) identifies the parameter line with the pencil of lines through \(P_i\) in \(\Pi_i\). The residual intersection parametrizes the nodal cubic by its normalization, sending the two tangent directions at the node to that node. In particular it is a degree-three map in projective coordinates, birational onto the image. It passes through the point \(\Pi_i\cap\ell\) exactly once, away from the node. The pair coincidence description also follows, since neither node belongs to the other tangent plane and every common point of the two tangent sections gives the unique plane \(H\) through that point and \(L_0\). The line \(\Pi_i\cap\Pi_j\) cannot lie on \(X\).

For details that exclude multiple incidences and degeneracy, first work over the open of smooth planes \(H\). Over these planes the ordered collinear triples form a smooth family with fibres \(C_H\times C_H\), by taking the first two points and the residual third. The same assertion holds at a coincident pair using the tangent, or directly the degree-one Picard scheme. On this family (62) is finite étale, since it is the product of two translates of multiplication by minus two on the genus-one curve. The space of ordered triples is finite over the incidence of \(H\) and the line it contains. Thus the inverse image of any axis locus of codimension at least two has dimension at most three, and cannot dominate the four-dimensional space of starting lines. This also excludes such loci when the extra choice of \(H\) is made on the final side. For line contacts and tangencies we may therefore use the open strata of the ordinary Schubert and tangency divisors, with all the additional genericity conditions of the cited monodromy calculation. In particular two line contacts, two distinct tangencies or a contact of both kinds are excluded. In the ordered family a simple condition \(Q_i=Q_j\) is a smooth divisor. Its projection to the initial lines, where dominant, is generically étale by separability and dimension, and where nondominant its image can be excluded. This proves simplicity in the parameter. The same argument applies to \(Q_i\in\ell\), using the incidence of a varying plane through a point of the fixed line. The unordered tangency parameter has order two, since in local coordinates the discriminant of the colliding pair is the square of their difference.

Here are the checks over singular \(H\). In the ordinary nodal locus the marked points are all in the smooth group. The chord relation, including residual tangents, gives the same formula (62) in its degree-one Picard scheme, which is a torsor for \(\mathbf G_m\). Thus multiplication by minus two still gives a finite étale map on the ordered smooth triples. For a fixed nodal \(H\) their dimension is two, and coincidence or line contact cuts a proper subset since no surface line is contained in the irreducible cubic. The nodal planes have dimension two. Thus no such condition at a singular \(H\) occurs on a generic initial line. Moreover the incidence of a nodal plane and one of its lines dominates the axis Grassmannian generically finitely, since a general pencil has twelve nodal planes. This also excludes all the exceptional axis loci there. Other singular planes already do not occur for a generic \(L_0\).

The common points in the pair coincidence description are transverse. At such a point the two nonnodal branches \(Q_i(H)\) and \(Q_j(H)\) are graphs over the same parameter on \(X\) away from \(L_0\). A simple coincidence is exactly a transverse intersection of those graphs, since the corresponding \(H\) is smooth and gives the transverse base coordinate. This proves the claimed count three by Bézout. In particular every pair of coordinates of the wedge \(Q_i\wedge Q_j\) vanishes at the three incidences, and at each of them the order of the full wedge is one. Dividing out the three common factors gives degree \(3+3-3=3\) with no basepoints. A map of this degree failing to be birational would have a line as image. Every Grassmannian line parametrizes coplanar axes, whereas the three \(Q_i\) sweep plane cubics spanning three distinct planes. This proves the birationality assertion.

### 40.2. The two digits

Identify
\[
   M=\big((H_X-E_1-E_2-E_3)^\perp/
                   \mathbf Z(H_X-E_1-E_2-E_3)\big)/3 .
\]
Both the surface lines and the three \(E_i\) form constant Galois data throughout the good locus. The residual identification by the three-torsion characters of the sections is compatible with restriction to this family. At each of the 81 points the local monodromy on the moving Eisenstein line is a primitive third-root action in direction \(\ell-E_i\). At each of the nine points the ordinary branch parameter has order two, so one sees the square of the corresponding sixth-root action in direction \(E_i-E_j\). It is again a primitive third-root action. Thus one obtains the 84 directions of the cited calculation inside the geometric residual kernel. The span of their symmetric squares and the first commutators give the full self-adjoint first layer and skew-adjoint second layer by that calculation. In particular one can impose retention of any fixed finite levels of the generic image, jointly with fixed constant fields, by Hilbert irreducibility on this parameter line. This assertion about separate finite levels does not prescribe a limiting image simultaneously at all levels.

### 40.3. Local control without a moving residual extension

Work over a fixed number field \(k\). Choose \(L_0\) in the indicated open, with any required residual splitting-field disjointness by Hilbert irreducibility. At a finite list of places with \(X(k_v)\ne\varnothing\) one can require a simple \(k_v\)-rational \(P_i\) near a chosen point by using the incidence of a point and a transverse line and weak approximation. Then the local label \(Q_i(H)\) is rational at every general parameter, and this place has a local coboundary for the mark independently of \(H\).

There is a fixed finite set of excluded primes after spreading the family, its 90 labelled contacts, the residual data, and the allowed reduction strata. At a prime outside it where the residual cubic has **no** fixed label, no reduction of a \(k\)-parameter can be at a contact. A line contact fixes its single index, and a pair contact fixes the remaining index. More explicitly the contacts form a finite étale divisor away from the exclusions, with the indicated labels, so a rational reduction would give that fixed point by Frobenius. At every other allowable reduction the original Prym has good reduction, by the good cases of the cited §36. The marked class is unramified and hence locally Kummer. At primes with a fixed label one uses the corresponding rational section as above, including for a parameter very near a contact. Thus every member on the general open has the local marked condition outside a single fixed finite set. The exceptional finite set created **after** choosing \(L_0\) still requires treatment at places without a rational label. One may control these by a local neighborhood of any already good member when available.

The field of definition of the 81 contacts may be much larger than the original coefficient field, and the nine tangent contacts can introduce more fields. A theorem for prime ideals in full linear forms over a number field does not give simultaneous primality of the resulting binary norms on \(k\)-rational parameters. This is one outstanding arithmetic issue for direct specialization on the fixed line.

## 41. Removing the exceptional local conditions by a flag

The finite issue after §40.3 can be removed unconditionally on every adelically soluble input. There are a single initial \(L_0\), one fixed marked residual representation, and a nonempty product of finitely many local opens in its parameter line such that
\[
          \eta\in\operatorname{Sel}_{U}(A_{L_H}/k)
          \quad\text{for every general }H\text{ in these opens}.     \tag{63}
\]
In particular this allows simultaneously any fixed finite Hilbert condition on the line compatible with full image, and arbitrary additional opens at new primes. At each of the originally prescribed places we can start with the simple local \(P_i\) near a given local point of \(X\).

Consider the five-dimensional variety of flags \((L_0,H_0)\) with \(L_0\subset H_0\). It has a rational map
\[
                   (L_0,H_0)\longmapsto L_{H_0}.
\]
Let \(Z\) be the closed exceptional set of codimension at least two on the target Grassmannian of [quartic_centralizer, §36.2](quartic_centralizer.md). The map is defined and avoids \(Z\) off a closed set of codimension at least two in the flag variety. In fact on the locus of smooth \(H_0\) it is induced by the finite map of ordered triples in §40.1, followed by forgetting the ordering and then the plane. This works also with multiplicity in the triples. More explicitly the symmetric cube of a smooth curve represents its effective degree-three divisors, and the indicated map on it preserves the complete linear system of the hyperplane. The line coordinates of a divisor in this system are regular. The locus of singular planes has only the one divisorial component of ordinary nodal planes. At its generic flag the nodal version in §40.1 is defined, and its target axis is general by the generically finite incidence of nodal planes over a general axis. This proves the assertion about codimension.

Represent the flag by a full rank \(4\times 3\) matrix with the first two columns spanning \(L_0\). The rank-deficient locus in the affine twelve-space has codimension two. The flag map on full rank matrices is smooth with equidimensional fibres, so its union of exceptions with the rank-deficient locus lies in a closed cone of codimension at least two. Spread this data outside a fixed finite set of places, increasing it as needed.

The elementary avoidance in §36.3 of the same note applies here as follows. Choose a full rank matrix \(W\) outside the cone and include any further places where its projective reduction is exceptional. At this enlarged fixed set take initial flags with simple local points on \(L_0\). Choose a matrix \(V\) in the desired opens and outside the cone in characteristic zero, with any desired further open generic conditions. The line \(V+tW\) may be taken to miss the cone geometrically since the directions corresponding to exceptions have dimension at most ten in the projective eleven-space when projected from \([W]\). Any finite Hilbert conditions on \(L_0\) can first be given by good Frobenius controls as in §36.3 of that note, since the remaining generic fibre over \(L_0\) is rational. At those auxiliary controls use nonexceptional reductions, with no need for prescribed local points. Outside finitely many primes the entire projective line still misses the reductions of the cone. At the other primes not already controlled take \(t\) sufficiently close to infinity, giving the reduction \([W]\), and at the controls take \(t\) sufficiently close to zero. Weak approximation and the open conditions in characteristic zero give the required flag. In particular fix all the open requirements on \(L_0\) of §40 and require \(L_{H_0}\) to give a general good pencil in characteristic zero.

The target \(L_{H_0}\) now has a rational label at the original controls. Away from them it either has a local label or has good reduction with unramified mark, by the stated Grassmannian reduction calculation. At the extra finite set from §40.3 take \(H\) close to \(H_0\). Where a local label exists this persists for every general \(H\) since the labelled field is constant. At the other such places the same special axis as \(L_{H_0}\) gives exactly the same good reduction test. The unrestricted places were already handled in §40.3. This proves (63).

There is also a free choice of one simple rank-one inertia over a negative cyclotomic prime when \(k\) does not contain \(\mu_3\). Require the initial three labels to have full symmetric action independent of the fixed surface-line field and the cyclotomic field. Choose a negative cyclotomic element of two-power order on the latter fixed data. It fixes some surface line since 27 is odd. Extend it with identity permutation on the three labels. At a sufficiently good prime given by Chebotarev the corresponding contact parameter of §40 is rational locally. Impose valuation exactly one in a local uniformizer of that parameter. The moving Eisenstein summand now has order-three inertia, with all other summands unramified. This permits the quadratic parity prescription of [e8-initial, §10](e8-initial.md) **after** choosing an individual member, if needed. No parity uniformity in \(H\) is asserted.

## 42. An untwisted two-layer target

Here is an application of the fixed-residual family. It provides a way to spend a bounded field degree in place of a scalar twist **at the first lifting step**.

**Claim for audit.** Use the residual identification, local monodromy and spreading inputs of [conductor_three, §20](conductor_three.md), [e8-monodromy](e8-monodromy.md), [quartic_centralizer, §36](quartic_centralizer.md) and the residue-complex argument of [e8-initial, §§5–6](e8-initial.md). Let \(k\) be a number field not containing \(\mu_3\), in particular \(k=\mathbf Q\). For a smooth \(X/k\) with Brauer–Manin family there is an extension \(F/k\) of degree prime to three and at most 91, and a general pencil over \(F\), for which
\[
        \eta\in\operatorname{im}\big(
          \operatorname{Sel}_{U^2}(A^\chi/F)
                \longrightarrow \operatorname{Sel}_U(A/F)\big).
                                                                    \tag{64}
\]
Here \(A\) is the actual untwisted Prym of the pencil. The superscript \(\chi\) denotes only the cyclotomic sign needed to make \(U\) a morphism between the two ordinary varieties. In (64) use the reduction from the two-digit module to the first kernel as in that note. No cubic scalar twist is taken. This assertion does not use finiteness of Tate–Shafarevich groups. I give the argument in §§42–49 to separate the local test, the prime selections and the geometric constraints on the tests.

The large geometric degree of the contact parameters does not require a conjecture on prime values of binary forms in this argument. We will interpolate one **polynomial** at all 90 contacts. The extension of the coefficient field of the plane parameter is the price of this change. Its class group and units are never supposed to have bounded three-rank.

### 42.1. Coordinates and the generic first digit

Use the family of §40 and a rational parameter \(t\) on the source such that the 90 geometric contact parameters \(\alpha\) and the reference \(t_0\) are finite and distinct. They form a set \(\mathcal A\) stable under \(G_k\). On the geometric residual kernel use its intersection pairing, normalized so the 84 root directions below have norm one modulo three. In the notation of [e8-initial, §1](e8-initial.md), put
\[
 V=\operatorname{Pic}(\bar S)/\big(\mathbf Z(H_X-\sum E_i)
                                     +3\operatorname{Pic}(\bar S)\big),
 \quad M=\ker(\deg:V\longrightarrow\mathbf F_3),\qquad
          \eta_g=gE_1-E_1 .
\]
Here degree means intersection with the pencil fibre. Pairing a vector of \(V\) with a root is well defined. For a contact use the following root \(r_\alpha\) and centre \(E(\alpha)\).
\[
 \begin{array}{c|cc}
                  &r_\alpha&E(\alpha)\\\hline
    (\ell,i)&\ell-E_i&E_i\\
    (i,j;R)&E_i-E_j&E_m\quad(m\notin\{i,j\}) .
 \end{array}
\]
The sign on a root of the second kind may be chosen either way. Put
\[
 P_\alpha(v)=(v,r_\alpha)r_\alpha \quad(v\in M),\qquad
 \widetilde P_\alpha(v)=
        (v-\deg(v)E(\alpha),r_\alpha)r_\alpha \quad(v\in V).
\]
Let \(\rho\) be the residual action. After choosing a lift of the residual basis, the action through \(U^2\) is \((1+U f_g)\rho_g\) with the second digit acted upon also by \(\chi\), as in [e8-initial, §2](e8-initial.md). The cocycle \(f\) takes values in \(\operatorname{End}(M)(\chi)\), and we use compatible choices of bases. Write \(f_0\) for its specialization at \(t_0\).

Use Kummer cocycles \(\kappa_\alpha(t)\) of \((t-\alpha)/(t_0-\alpha)\), with the usual permutation of coordinates. Thus on the stabilizer of \(\alpha\) the coordinate is an ordinary \(\mu_3\)-valued cocycle, using \(\zeta_3\) as generator. Choose the branches giving zero cochains at \(t_0\). Then the generic variation is
\[
          f_t=f_0+\sum_{\alpha\in\mathcal A}
                         e_\alpha\kappa_\alpha(t)P_\alpha,\qquad
                                e_\alpha=\pm1 .                     \tag{65}
\]
Indeed at each geometric contact this is exactly the geometric inertia digit, by §40. At any other geometric parameter the first digit is unramified since the residual action is trivial geometrically, and a possible ordinary cusp degeneration has trivial anti-invariant inertia. Subtracting the indicated sum removes geometric inertia away from infinity. The geometric difference is then zero by the absence of nontrivial tame abelian covers of the affine line over geometric constants. Equivalently use the divisor of the Kummer functions. Thus \(\sum e_\alpha P_\alpha=0\), and the remaining constant cocycle is the one at \(t_0\). All identities may be put on cochains by taking the indicated lifts, since an inflation is determined on a decomposition section at \(t_0\). In particular \(e_\alpha\) are invariant under permutation with root signs ignored.

### 42.2. The required choice of \(L_0,t_0\)

In addition to the open and local conditions of §§40–41 impose the following finite conditions.

* The three original labels have full symmetric action independent of the surface lines and \(\chi\). The nine pair contact parameters form an orbit of degree nine. This latter assertion is justified below.
* For each geometric tritangent plane with its lines \(\ell_1,\ell_2,\ell_3\), there is a separate large good prime at which the original labels and lines split, and the three contacts \(\alpha_i=(\ell_i,i)\) have pairwise differences of valuation one. No other contact belongs to this cluster. There is no other nondegenerate tritangent incidence in the parameter line modulo that prime, meaning no second parameter giving a line in a tritangent plane with three distinct labelled intersections away from its vertices. The \(P_i\) are ordinary points off the lines, their tangent sections are irreducible nodal, and their tangent planes miss all vertices of the tritangent planes. The reference axis \(L_{t_0}\) avoids the model exceptions of §41 and all line and tangency contacts there. Take the affine parameter chart so that the contact parameters and \(t_0\) are all finite modulo each of these primes, and \(t_0\) is off all contacts.
* The reference flag has the global avoidance and the local prescriptions for the finite Brauer tests of §44. In particular \(f_0\) is unramified at the selected tritangent primes. These are extra good places, disjoint from the finite places in the original spreads.

For the degree-nine assertion it is enough to check that
\[
                R\in \Pi_i\cap\Pi_j\cap X
\]
gives a geometrically integral triple cover with \(P_i,P_j\) independently general on \(X\). For fixed general \(R\) the two points vary independently in the polar curve \(B_R=X\cap\{f(R,P,P)=0\}\), with \(f\) the polarized form of the surface. Its quadric is smooth for general \(R\) since \(R\) is off the Hessian. At \(R\) the curve has an ordinary node by restriction of the second fundamental form of \(X\). At another singular point \(P\) the gradients would give \(R-cP\in\ker f(P,-,-)\) for some scalar \(c\). Since \(R,P\) are on \(X\), the line joining them would lie on \(X\), impossible for the chosen \(R\). Thus \(B_R\) is integral. Indeed on a smooth quadric any nontrivial decomposition of a \((3,3)\) divisor into two effective divisors without common components has intersection number at least three. The curve is generically reduced and the node alone cannot account for that intersection. All the polar curves have dimension one, since the quadric is nonzero by smoothness and cannot contain \(X\). Thus no component over a proper closed subset of the \(R\)-space dominates the four-dimensional space of pairs. This proves the assertion. Together with symmetry on the three pairs this supplies the finite Hilbert condition. For the Hessian assertion one may use ordinary nodality at a general point, equivalently nondegeneracy of the second fundamental form, and the radial direction in the polarized matrix.

## 43. Producing isolated tritangent triples

Here are details for the second requirement of §42.2. This step lets the terminal Frobenius tests handle cases where individual line fields already contain the cube roots of unity.

Over geometric constants fix a tritangent plane \(\Pi\) and an ordering \(\ell_i,\ell_j,\ell_m\) of its three lines. Choose a general smooth plane \(H\) cutting these lines in three distinct points \(Q_i,Q_j,Q_m\) away from their vertices. Take \(P_i,P_j\) in the respective inverse images under the tangent map (62) on the smooth plane curve. Take \(P_m\) residual to the pair, so it maps to \(Q_m\). This gives a finite étale choice over an open of the three-dimensional space of planes. Each component of this choice maps dominantly to \(X\) by each \(P_i\). To see this, for an ordinary \(P_i\) off the lines any such \(H\) must contain the one tangent line
\[
                d_{\ell_i}(P_i)=\langle P_i,T_{P_i}X\cap\ell_i\rangle .
\]
This leaves at most one parameter. For a point off \(\ell_i\) with \(T_{P_i}X\) containing that line, \(P_i\) lies on the residual conic of this plane. At a point off \(\ell_i\) the section cannot be singular there unless the conic is singular. This gives only finitely many possibilities, by the five singular conics of the line bundle pencil \(|H_X-\ell_i|\). At a point on \(\ell_i\) the residual point would be \(P_i\) itself, so the line of tangency is an asymptotic direction. There are finitely many such directions except at Eckardt points, where a two-dimensional family of planes is still insufficient. Thus the loci of exceptional \(P_i\) cannot fill a three-dimensional component. The same argument applies to the other positions.

In particular we can use general \(P_i\) in studying the image on the ordered initial triples. The plane of the contact is recovered from the starting line and \(d_{\ell_i}(P_i)\), so the image has dimension three. We show that this divisor is reduced in the pair contact equation and is distinct for all ordered assignments, including when \(\Pi\) is an Eckardt plane.

### 43.1. The divisor on varying \(P_j\)

For fixed general \(P_i\) set \(d=d_{\ell_i}(P_i)\). It has contact multiplicity two at \(P_i\) and meets \(X\) again at \(R_i\in\ell_i\), a general point off the vertices. Indeed the condition \(R_i=R_*\) for any fixed \(R_*\) is a polar-curve condition on \(P_i\). Thus \(d\) misses every other surface line. On varying \(P_j\), equality of the two contact parameters is exactly incidence of \(d\) with \(d_{\ell_j}(P_j)\), wherever \(P_i,P_j\) are ordinary and the planes defining the two parameters exist.

The map \(P\mapsto d_{\ell_j}(P)\) is the tangent to the conic fibre of \(|H_X-\ell_j|\) through \(P\), away from the line and the singular fibres. Its Plücker coordinates are cubic with fixed divisor \(2\ell_j\). To check the multiplicity, no other fixed curve is possible by the preceding description of points whose tangent plane contains \(\ell_j\). On a general smooth conic fibre the moving map is the tangent map to the conic in its plane, of Plücker degree two. The cubic has degree six there and \(\ell_j\) meets the fibre twice, proving the assertion. After removing this fixed divisor, a Schubert hyperplane therefore has class \(3H_X-2\ell_j\).

To determine the components of our incidence use the pencil of planes through \(\ell_j\). The line \(d\) is skew to \(\ell_j\) so each plane cuts it in a unique point. On a smooth conic fibre the condition asks for one of the two tangencies from that point. This degree-two cover over the plane parameter is geometrically integral. Indeed for a conic of matrix \(B\) and external point \(a\), the square class discriminating the two tangent points is \(-\det(B)(a^tBa)\), by restricting the conic to the polar line. At each of the four reducible conics other than the one in \(\Pi\) the determinant has a simple zero while \(a^tBa\) is a unit, since \(d\) meets no other line and \(P_i\) is off the lines. Thus the cover has at least four branch points. In particular its normalization has genus at least one, and cannot be \(\ell_j\) itself. On the generic conic the two tangent points are distinct.

No other fibre supplies a component except in \(\Pi\). At a general point of a line component of a singular conic the tangent is the component itself, and the only such component meeting \(d\) is \(\ell_i\). This component occurs with multiplicity one. Indeed the remaining third line \(\ell_m\) is not a component and intersects \(3H_X-2\ell_j\) in one, while it also intersects \(\ell_i\) in one. The moving integral divisor therefore has class
\[
                           3H_X-2\ell_j-\ell_i .                        \tag{66}
\]
The arguments use the elementary description of the conic pencil through a surface line. Its five singular members correspond to the five tritangent planes on the line. Equivalently in coordinates along the line the residual conic determinant has degree five, rank one is excluded by the absence of doubled lines, and at a singular point of a residual conic the total conic bundle is smooth, so the determinant vanishes simply.

The class (66) determines the ordered pair. In \(2\ell_j+\ell_i\) the unique line of negative intersection is \(\ell_j\), and then \(\ell_i\) is determined. This proves that the different ordered tritangent loci do not coincide on any component dominating the first point. The degree-two calculation also proves that the incidence equation is reduced at the generic point. There the determinant expressing coplanarity of the two tangent lines is a unit times the difference of the contact parameters, since the common line of the plane pencil is \(P_iP_j\). By permutation the same holds for each of the three pairs. The finite étale ordering of the initial line introduces no new multiplicity.

### 43.2. The local prescriptions

Consequently at a general point of the indicated locus there is only the desired tritangent assignment, and its three pair differences cut out the same smooth divisor with multiplicity one. The tangent plane of each initial point misses all vertices by dominance. At the distinguished parameter the three new basepoints are distinct, so no further contact occurs there. The other line contacts, for any one label, are distinct since the residual tangency cannot be a tritangent vertex.

Choose the reference \(H_0\) general through this starting line. It can avoid all the exceptional codimension-two conditions on the reference axis. Indeed on smooth \(H_0\) the additional choice of this plane gives dimension four in the flag space, and the map (62) on flags is finite. Projection from the target flags has fibres of dimension one, so a codimension-two locus in the Grassmannian cannot contain the image. Avoiding line contacts and tangencies is just exclusion of finitely many parameters, since all three original points are general and their tangent sections are distinct irreducible cubics. Use a finite number field defining a good geometric choice of the indicated data. At sufficiently large primes split in this field the reductions have the same properties, by spreading. Move the initial line transversely with first-order change at such a prime in the étale ordering chart. This gives the three valuations exactly one. Choose different primes for the finitely many triples. The conditions are ordinary open congruences, compatible with §41. For the affine chart one can prescribe the point at infinity after making these choices, avoiding the finitely many contact reductions.

### 43.3. Two consequences for the digits

First, for any contact \(\alpha\), remove its own term in (65) and evaluate the other terms at \(\alpha\), on its stabilizer. Write the result as
\[
            F_\alpha=f_0+\sum_{\beta\ne\alpha}
                        e_\beta\kappa_\beta(\alpha)P_\beta,\qquad
            L_\alpha=(r_\alpha,F_\alpha r_\alpha).                \tag{67}
\]
These are cocycles in the indicated endomorphism module and in \(\mathbf F_3(\chi)\), respectively. On a group element with trivial residual and cyclotomic action, \(F_\alpha\) commutes with \(P_\alpha\). In fact, on a decomposition group at the geometric parameter the projector onto the moving Eisenstein line is integral and equivariant. It is the projector onto the nontrivial summand of the split inertia decomposition. Write it modulo \(U^2\) as \(P_\alpha+U P_\alpha'\). Since the term removed in (67) commutes with \(P_\alpha\), equivariance gives
\[
          [F_\alpha(g),P_\alpha]
                    =P_\alpha'-\chi(g)\rho(g)P_\alpha'\rho(g)^{-1}.
                                                                    \tag{68}
\]
Use any decomposition section given by the local parameter. A change of bases or roots used for (65) changes the lifted projector accordingly. In particular, if \(g\) fixes the root and \(\rho(g)w=\chi(g)w\), contraction of (68) gives
\[
            (r_\alpha,F_\alpha(g)w)
                            = (r_\alpha,w)L_\alpha(g).                 \tag{69}
\]

At the prime of §43.2 take a tame inertia element reading one on a cube root of a local uniformizer. For each of the three contacts (67) is the sum of the two *other* root projectors with their coefficients. This uses unramifiedness of \(f_0\) there and the three valuations. Their pairwise inner products are one, their sum is zero in \(M\), and any two roots are independent. By (68) the two coefficients must agree. This holds in each triple and for each choice of index correspondence by the symmetric action on the three labels. The incidence graph of surface lines is connected, as seen for example in the plane blowup model, so all 81 coefficients are equal to a common \(e\).

Second,
\[
                        \sum_\alpha e_\alpha\widetilde P_\alpha=0 .    \tag{70}
\]
For the 81 terms this is immediate by expansion, using \(\sum_\ell\ell=9H_X\), 27 lines and three indices. Each pair has the same sum of its three coefficients by symmetry. As \(\sum e_\alpha P_\alpha=0\) on \(M\), this pair sum must be zero. Indeed the sum of the three distinct pair projectors is nonzero on \(\ell-E_1\), where it gives a unit times \(\sum E_i\). The latter vector is nonzero in \(M\). Since the centre of a pair is its third exceptional vector, the lifted operators of that pair are identical as well. This proves (70).

## 44. The old global primitive and the fixed linear tests

In this section \(k\) does not contain \(\mu_3\). Work first over \(k\) at the chosen reference axis. Put
\[
 C(g,h)=-f_0(g)\rho(g)\eta_h,\qquad
 \mathcal Y=\{y\in H^1(k,M):
 (r_{\ell,i},y(g))=0\text{ whenever }g\ell=\ell,\ gi=i\}.
                                                                    \tag{71}
\]
The displayed evaluations are unchanged by adding a coboundary. We can arrange local lower coordinates \(\xi_v\) with \(d\xi_v=C\), giving local \(U^2\)-Kummer lifts of the mark, and a global primitive \(d\xi_0=C\) such that
\[
                 \sum_v\operatorname{inv}_v
                        ((\xi_v-\xi_0)\cup y)=0
                                      \quad(y\in\mathcal Y).         \tag{72}
\]
As always the scalar product includes the residual intersection form. The sum in (72), defined by the unramified choices away from finitely many places, is independent of the chosen global primitive. It is also zero for any \(y\) in the actual first point image on the dual side. For that assertion this is the ordinary first pairing computed with the global lift, which kills point classes.

### 44.1. Descent of the tests

The 81 roots span \(M\). This follows from the plane blowup model, where line differences span the degree-zero surface lattice, and then one uses \(\ell-E_i\) and the pair differences. Consequently \(\mathcal Y\) is inflated from the fixed residual group of the surface lines, the three labels and \(\chi\), since the evaluations on its kernel all vanish. The generic and specialized groups on this data are the same by the Hilbert condition. The tangency root test follows as well. For \(g\) fixing both \(i,j\) the permutation component is trivial. An element interchanging \(i,j\) with trivial action on the surface lines and the sign commutes with \(g\). Apply the cocycle identity to the two products and pair with \(E_i-E_j\), fixed by \(g\) and negated by the interchange. This gives zero.

For clarity the reduction of (72) to [e8-initial, §§5–6](e8-initial.md) uses the following modification. Work on the finite **ordinary** extension group \(\mathcal P^\circ\) of lifts, with scalar coordinate identically zero, and coordinate \(\xi\) satisfying \(d\xi=C\) for the generic first digit over the Grassmannian. For \(y\) of (71) take the cochain \((\xi\cup y)\), whose differential inflates from the finite group below. At a fixed centre \(E_1+w\) take the local section \(\xi(g)=-f(g)\rho(g)w\). This is the lower coordinate of the coboundary of a lift of \(w\), with sign chosen to give top coordinate \(\eta\).

The only residue comparison needed for descent of these cochains is between such sections over a line or ordinary tangency divisor. In the latter case first take the quadratic extension separating the two colliding branches. On the resulting decomposition group \(y\) is unramified since it factors through the residual action. The difference of the two coordinates is a cocycle whose residue lies in the rank-one inertia direction \(r\), by the geometric calculation of that digit. For a line this is \(\ell-E_i\), fixed by the decomposition group. For a tangency both labels can be taken fixed after the quadratic step. The residue of its cup with \(y\) is therefore zero by (71) and the pair test. Restriction detects the original residue since the quadratic step has degree prime to three. The comparison is unaffected by a change of lifted centre, which adds a coboundary.

Thus the diagonal primitive and codimension-two argument in §§5–6 of that note apply to these ordinary cochains. More explicitly the differential class is unramified by the sections at every ramified divisor, and a primitive exists by rationality of the Grassmannian and cohomological dimension at three of \(k\). The residues on the marked incidence are pulled back from the base by the comparison just proved. The only codimension-two multiplicity obstruction is the triple-contact locus, whose degree-zero target with the inverse cyclotomic twist vanishes since \(\mu_3\) is absent. After correcting on an affine cell, injectivity on the simple Schubert boundary and the projective bundle formula give a class in \(\operatorname{Br}(X)[3]\). This uses precisely the residue-complex and incidence assertions of the cited note. No scalar residue assertion on an enlarged lift group is being used for the cochains in (71).

There are only finitely many tests before specialization. Use their common open models, with the extra codimension-two exceptions included in §41. The reference-axis image can meet the required dense open, since the map on smooth flags is finite surjective and the map of flags to axes is dominant. For the initial places at which Brauer values are prescribed, take \(P_i\) close to the chosen local point of the Brauer–Manin family, and \(H_0\) general. Although \(Q_i(H_0)\) need not be near \(P_i\), in \(\mathrm{CH}_0(X_{k_v})\) one has
\[
                     2[P_i]+[Q_i(H_0)]=H_X^2 .
\]
This is the tangent line intersection. Hence for a three-torsion test the evaluation at the new point is the evaluation at \(P_i\) plus that on the fixed rational cycle \(H_X^2\). The additional evaluations sum to zero by reciprocity. Include in advance all primes of bad spread of the tests, so outside the controls the proper models give zero on integral points. At other bad divisors use the local centre from the spread and at ordinary good places take unramified lifts. This proves that for every \(y\) in (71) and every global primitive \(p\) of the specialized \(C\cup y\), the sum of the local invariants of \(\xi_v\cup y-p\) is zero, by exactly the specialization in §6 of the cited note.

### 44.2. Strict duality

A dual class everywhere locally zero belongs to (71), by Chebotarev on its finite data and pairing against the fixed root. The preceding sum is the value in strict Poitou–Tate duality of such a class against the locally trivial obstruction \(C\) in degree two. Thus \(C\) admits a global primitive \(\xi_0\), as in [e8-initial, §7](e8-initial.md) with module \(M(\chi)\). Now use \(p=\xi_0\cup y\) in the displayed sum of §44.1. This proves (72). Notice that \(\xi_0\) is not required to represent a Selmer lift on the old axis.

Choose a fixed finite set \(S\) including the initial controls and all subsequent exceptional places in (63), the ramification of the reference data and cochains, the infinite places and places over three, and the exclusions for the contacts. In particular the contacts are disjoint finite integral and étale off \(S\), their differences with \(t_0\) are units there, and all the necessary reduction and monodromy calculations spread there. Further enlargements for finite fixed fields are allowed. Write \(Z_v=\xi_v-\xi_0\), a local \(M(\chi)\)-cocycle at \(v\in S\).

## 45. An explicit generic lift and the local contact equation

Define the cocycle \(D_t\) with coefficients in \(\operatorname{Hom}(V,M)(\chi)\) by
\[
                   D_t=\sum_\alpha e_\alpha
                                   \kappa_\alpha(t)\widetilde P_\alpha.
\]
The centre assignment is equivariant and (70) removes the infinity residue. With any fixed \(z\in Z^1(k,M(\chi))\) set
\[
               \xi_t(g)=\xi_0(g)+z(g)+D_t(g)(gE_1).                \tag{73}
\]
The new coordinate has differential \(-f_t(g)\rho(g)\eta_h\). Indeed the differential of the last term is \(-D_t(g)(g\eta_h)\) by the cocycle identity on \(D_t\). Thus (73) is the lower coordinate of a global lift of the original marked cocycle. This argument is over \(k(t)\), before selecting the specialization. At places of \(S\) we will take all specializations locally sufficiently close to \(t_0\), with \(z\) representing \(Z_v\). Then (73) gives a local Selmer lift. For the finite cochains use branches trivial at \(t_0\) in its étale neighborhood. The Kummer subgroups through level two are locally constant there under these identifications. For instance use smoothness to extend representatives of the finite point quotient to nearby local points and finite étaleness for their division covers. The quotient orders are locally constant by the local index for the fixed isogeny \([3]\), or the same argument applied to the dual quotient. Thus the same finite-level Kummer subgroups are obtained.

Fix a contact \(\alpha\), put \(w_\alpha=E(\alpha)-E_1\), and write \(\psi_\alpha\) for the sign on its root on the stabilizer \(G_{k(\alpha)}\). The marked cocycle there is the coboundary \(w_\alpha-\rho(g)w_\alpha\). After subtracting the corresponding two-layer coboundary, the lower discrepancy at \(t\) is
\[
      \xi_0(g)+z(g)+ f_0(g)\rho(g)w_\alpha+
                \sum_{\beta\ne\alpha} e_\beta\kappa_\beta(t)_g
                                      \widetilde P_\beta(E(\alpha)).
\]
The term with \(\beta=\alpha\) vanishes exactly, by the choice of the lifted projector. Consequently the projection on the root is regular in the parameter at \(\alpha\). At \(\alpha\) denote this projection by
\[
                R_\alpha^z=a_\alpha+(r_\alpha,z)
                      \in Z^1(k(\alpha),\mathbf F_3(\chi\psi_\alpha)),
                                                                    \tag{74}
\]
where \(a_\alpha\) denotes the value with \(z=0\). These and (67) are fixed local-system computations. Enlarge \(S\) for any additional ramification of \(a_\alpha,L_\alpha\) and of the fixed fields through which the terms in their definitions factor. The eventual \(z\) may ramify also at our new auxiliary primes.

### 45.1. Good primes close to one contact

Suppose \(p\notin S\), the contact \(\alpha\) is \(k_p\)-rational, and \(t\in k_p\) reduces to it. At other coordinates the Kummer classes of the indicated ratios equal their values at \(\alpha\), since the difference of the units is in the principal-unit group of residue characteristic different from three. Use representatives with these identifications, and write \(n_p,u_p\) for inertia and arithmetic Frobenius readings of \(\kappa_\alpha(t)\). We choose the inertia generator to read one for a uniformizer and use compatible Frobenius lifts in all entries. The second reading is adjustable independently of the first when \(\chi(p)=1\).

For the auxiliary primes in §46 the contact will be a line, \(n_p=1\), and the inertia of \(z\) will be \(c_p r_\alpha\) with \(c_p\ne0\). The root is fixed at a line contact. If \(\chi(p)=1\), the local Selmer equation is
\[
       a_\alpha(g)+(r_\alpha,z(g))
               = c_p\big(e_\alpha L_\alpha(g)+u_p\big),
          \qquad g=\operatorname{Frob}_p .                          \tag{75}
\]
If \(\chi(p)=-1\), there is no further condition. For a terminal prime where \(z\) is unramified, either kind of contact is allowed. For \(n_p=1\) it suffices to impose
\[
                            R_\alpha^z(g)=0
                       \quad\text{when }\chi(g)\psi_\alpha(g)=1 .    \tag{76}
\]
No such imposition is needed for negative product sign.

Here are details. At a valuation-one contact the characteristic-zero order-three inertia on the moving Eisenstein line persists, and inertia on the perpendicular complement is trivial. These statements on local three-adic representations can also be checked using finite levels. After the cubic cover in the parameter, the monodromy of the whole prime-to-residue-characteristic Tate module is trivial generically at the contact by the geometric calculation. The abelian scheme extends across that point by the good reduction criterion. Spread this extension and the descent action, outside a finite set. On the special fibre the order-three action splits integrally into the moving line and the fixed complement, as in the generic geometric calculation. The same decomposition on the local Tate module follows by smooth proper base change. More explicitly the splitting is the projector onto nontrivial inertia, intrinsically defined on the rational three-adic space, and its integrality is preserved under the integral comparison. At valuations divisible by three the inertia is trivial. This justifies using one fixed finite exclusion throughout, even when local specialization fields have high ramification elsewhere.

After subtracting the upper coboundary the local membership question is that for the bottom inclusion of a first class. Its full preimage of the \(U^2\)-Kummer condition is exactly the first Kummer condition on the bottom group by the two Kummer sequences. The perpendicular summand has unramified local condition, met since the only possible residue of the discrepancy is \(c_p r_\alpha\). On the moving line the local point classes come from rational target first torsion, since the rotation fixes just the first kernel on the divisible three-primary module and an open formal subgroup is pro-residue-characteristic. At a line with positive cyclotomic sign the two readings for the parameter \(r_\alpha\) are
\[
                       e_\alpha,\qquad L_\alpha(g)+e_\alpha u_p .
\]
Indeed these are the projections of \(f_t\) applied to the root, using a division of the target torsion. This proves (75). With negative cyclotomic sign and a fixed root the first local cohomology of the lower line has dimension one, generated by this ramified class. In (76) the discrepancy has no ramification at all. It is trivial on that line if the Frobenius reading vanishes or the unramified group is zero. This suffices regardless of the root sign. These arguments use only the first moving digit and the good unramified condition on the other summand.

## 46. The simultaneous linear equations for the auxiliary primes

For a contact orbit call the field \(k(\alpha)\) exceptional in this paragraph if \(\chi\psi_\alpha\) is trivial on its absolute group. Only such orbits will have a ray obstruction to (76). There is no exceptional pair contact. Indeed the sign on a pair root is the sign of the three-label permutation on that stabilizer. The product with \(\chi\) is the restriction of a nontrivial quadratic character by independence in §42.2. The stabilizer has odd index nine.

Let \(\mathcal D\) consist of tuples \(d_\beta\) such that
\[
          d_{g\beta}r_{g\beta}=\chi(g)\rho(g)(d_\beta r_\beta).
\]
Thus there is one degree of freedom for each exceptional orbit and zero elsewhere. On line contacts \(d_{\ell,i}\) is independent of \(i\) by the independent symmetric action. Denote it by \(d_\ell\). Define on the stabilizer of a line contact \(\alpha\) the residual cocycle
\[
          Y^\circ_{d,\alpha}=\sum_{\beta\ne\alpha}
                              \kappa_\beta(\alpha)d_\beta r_\beta .
\]
It has coefficients \(M\), since the two cyclotomic factors cancel. Use the family of linear readings
\[
 \begin{split}
    \mathcal R_{\alpha,g}(y,d)
       &=(r_\alpha,y(g))+
                d_\alpha e_\alpha L_\alpha(g)
                                  -(r_\alpha,Y^\circ_{d,\alpha}(g)),\\
       &\hspace{27mm} \alpha=(\ell,i),\quad g\in G_{k(\alpha)},
              \qquad y\in H^1(G_{k,S},M),\quad d\in\mathcal D.       \tag{77}
 \end{split}
\]
They are ordinary characters on the indicated stabilizer. In particular the \(L_\alpha\) term is used only where \(\chi\) is trivial.

### 46.1. Characterization of the common annihilator

Suppose (77) vanishes for every indicated \(\alpha,g\). Then there exists \(w\in M\) with \(\rho(g)w=\chi(g)w\) and
\[
             d_\alpha=e_\alpha(r_\alpha,w)\ \text{for every contact},
             \qquad                 y+f_0w\in\mathcal Y .           \tag{78}
\]
Here \(f_0w\) is the cocycle \(g\mapsto f_0(g)w\). It is a cocycle for the residual action by the sign on \(w\), and is a torsion-point first Kummer class on the dual side up to a common unit. This last statement follows by taking the rational target parameter \(w\) in the signed kernel and computing its division in two digits, with the sign twist cancelling its action. Conversely any such data give zero in (77) by (69). In particular (72) kills the \(y\)-part of every common annihilator.

For the proof use the prime for one tritangent in §43, and write \(\tau\) for the tame inertia used there. It fixes every line contact and acts trivially on \(M,\chi\). At a line contact outside the selected three, only other contacts with the same reduction can contribute to either of the last two terms of (77). Among *other line contacts*, any having nonzero pairing with this root must be on the same surface line. Indeed a different surface line on the same label would force a vertex of the tritangent planes in the corresponding tangent plane of the initial point. On distinct labels, distinct lines with nonzero pairing must meet. In that case the axis through the two intersection points is in their tritangent plane, and the third point lies on its third line. The points are distinct away from the vertices. Such an incidence was excluded in §43 except for the selected triple. Here the argument also works if the member of the original pencil is singular. The collinearity extends by the tangent sections, the initial points stay off all lines, and the initial line can be required to avoid the finite exceptional types as follows. A member containing a surface line would meet the initial line on that line, impossible for three initial points off all lines. A singular irreducible cubic with three smooth basepoints uses the same chord relation on its smooth group. If two residual tangent points coincide the limiting line is their tangent by this relation.

For the terms with the same surface line the required cancellation follows by taking \(w_\ell=e\,d_\ell H_X\in M\). Indeed the line roots on \(\ell\) all give \(e(r_\beta,w_\ell)=d_\ell\). Pair roots have \((r_\beta,w_\ell)=0\). Other terms either have unit Kummer argument at this prime or are orthogonal to \(r_\alpha\). Consequently
\[
            (r_\alpha,Y^\circ_{d,\alpha}(\tau))
                        =(r_\alpha,F_\alpha(\tau)w_\ell)
                        = d_\ell e L_\alpha(\tau)
\]
by (69), using unramifiedness of \(f_0\). If some pair parameters are not individually rational at this prime, use the canonical unramified Kummer branches on any orbit of arguments which are units. Their projections with zero root pairing make no contribution in either formula. This proves \((r_\alpha,y(\tau))=0\) at all 78 unaffected line positions. They span \(M\), since the three excluded indices use distinct surface lines, and a missing root on any of these lines is recovered by a pair difference from an unaffected line. Hence \(y(\tau)=0\).

At one of the three selected positions the other two have unit valuation in the *difference* with this parameter, meaning valuation exactly one. They each have root pairing one with its root and \(e_\alpha=e\) at all three. No further contact contributes. Equation (77) becomes
\[
                     2d_{\ell_i}-d_{\ell_j}-d_{\ell_m}=0 .
\]
Thus the values of \(d\) on every tritangent plane sum to zero, including on concurrent triples.

For completeness these relations identify exactly the linear functions on the line classes from vectors in \(H_X^\perp\) modulo three on the surface. Write the six exceptional lines of a blowup model as \(b_i\), \(h\) for the plane pullback, \(b_{ij}=h-b_i-b_j\) and \(q_i=2h-\sum_{j\ne i}b_j\). The triples \(b_i,b_{ij},q_j\) give \(d(q_i)=d(b_i)+c\) for a common \(c\) and \(d(b_{ij})=-d(b_i)-d(b_j)-c\). The triples from partitions into pairs give \(\sum_i d(b_i)=0\). Thus prescribe pairing \(e\,d(b_i)\) with each \(b_i\) and \(-ec\) with \(h\). This specifies a unique \(w\) in the surface lattice modulo three by unimodularity, perpendicular to \(H_X\). It has the required pairings on all 27 lines. Its image in \(M\) pairs trivially with every pair root. Uniqueness gives the required sign action. Finally for any line stabilizer the terms with this \(d\) have \(Y^\circ_{d,\alpha}=(F_\alpha-f_0)w\), so (69) gives (78).

### 46.2. Choosing the correction \(z\)

Put
\[
          \mathcal L(y)=
              \sum_{v\in S}\operatorname{inv}_v(Z_v\cup y).
\]
By (72) and (78) the functional \((y,d)\mapsto\mathcal L(y)\) vanishes on the common kernel of (77). Thus it is a linear combination of the readings (77). Take the sign of that combination to cancel the local invariant sum under the convention that a class of inertia \(c r_\alpha\) paired against an unramified class contributes \(c(r_\alpha,y(g))\). If the chosen convention gives the opposite sign, change every coefficient of that combination accordingly. Choose the readings by Chebotarev on the finite data of (77), at distinct new good primes \(p\) in a set \(Q\), selecting a place to specify a Frobenius representative \(g_p\) fixing the indicated \(\alpha_p\). Such a prime has the specified contact in its completion. Call the nonzero coefficients \(c_p\).

Poitou–Tate now gives one class \(z\in H^1(k,M(\chi))\), unramified off \(S\cup Q\), with the prescribed \(Z_v\) at \(S\) and inertia \(c_p r_{\alpha_p}\) at each \(p\in Q\). Indeed at these primes the unramified part is free. The dual tests are exactly \(H^1(G_{k,S},M)\), and the equations for these are the \(d=0\) part of the cancellation. The \(y=0\) part is retained in the form
\[
       \sum_{p\in Q} c_p\bigl(
         d_{\alpha_p}e_{\alpha_p} L_{\alpha_p}(g_p)
                 -(r_{\alpha_p},Y^\circ_{d,\alpha_p}(g_p))\bigr)=0
                          \qquad (d\in\mathcal D).                   \tag{79}
\]
At \(p\in Q\) take \(t_p\) near \(\alpha_p\) with valuation one of the difference. When \(\chi(p)=1\), solve (75) for its unit reading, possible since \(c_p\ne0\). With negative sign any unit works. These choices are made **after** \(z\), so there is no requirement to prescribe its unramified coordinate by a prime equation.

## 47. The ray conditions at the final contacts

Write \(n=91\) and \(\Sigma=S\cup Q\). Choose monic split polynomials \(G_v(X)\) of degree \(n\) with distinct roots in \(k_v\) at every place of \(\Sigma\). At \(S\) take all roots sufficiently close to \(t_0\), and at \(Q\) sufficiently close to the corresponding \(t_p\). Require them to avoid all the contacts. For one representative of each contact orbit the input for a prime selection over \(k(\alpha)\) is
\[
         b_{\alpha,v}=\frac{G_v(\alpha)}{(\alpha-t_0)^n}
             \in \big(k(\alpha)\otimes_k k_v\big)^\times .
\]
An exceptional orbit needs
\[
          \sum_{w\mid\Sigma}\operatorname{inv}_{w}
                \big(\kappa(b_{\alpha,v})\cup R_\alpha^z\big)=0,
                   \qquad w\mid v,\quad w\text{ a place of }k(\alpha).
                                                                    \tag{80}
\]
This uses that \(R_\alpha^z\) is then an ordinary character. All its ramification is inside \(\Sigma\). We verify (80) simultaneously.

At \(S\) the first class is locally zero. At \(p\in Q\), divide out the common factor \(n\) modulo three. The remaining first class at a geometric contact \(\beta\) is the Kummer coordinate of \((t_p-\beta)/(t_0-\beta)\). The contributions of the stabilizer fields are summed over their places. Equivalently, choose \(d\in\mathcal D\) supported on the given exceptional orbit with a nonzero initial coefficient, and contract the Kummer coordinates with the conjugate \(R_\beta^z\) using \(d_\beta\). This is the induced-module description of the sum of corestrictions of a cup product. More explicitly a prime of the contact field over \(p\) corresponds to an orbit of Frobenius on the geometric contacts of that field. If the Kummer arguments are units there, their Frobenius reading over that prime is the sum of their transported readings around the orbit, in the notation of the permutation cocycle in §42.1. The signs on the transported \(R_\beta^z\) are cancelled by \(d_\beta\). This transport is important even at a negative cyclotomic prime of \(k\).

Use the tame convention in which the cup of classes with inertia and Frobenius readings \((b_1,b_2)\) and \((r_1,r_2)\) is \(b_1r_2-b_2r_1\), up to a common unit. At the contact \(\alpha_p\) singled out at \(p\), if it occurs in the chosen orbit, the value is
\[
   d_{\alpha_p}
     \big(a_{\alpha_p}(g_p)+(r_{\alpha_p},z(g_p))-u_pc_p\big)
       =d_{\alpha_p}c_p e_{\alpha_p} L_{\alpha_p}(g_p)
\]
by (75). Here the root is fixed and the cyclotomic sign positive for an exceptional line contact. At every other contact the Kummer argument is a unit and has Frobenius reading given by the coordinate of \(\kappa_\beta(\alpha_p)\). The second entry of the cup has inertia from \(z\) alone. Summing the corresponding contributions gives
\[
                     -c_p (r_{\alpha_p},
                                      Y^\circ_{d,\alpha_p}(g_p)).
\]
This calculation also follows by contracting the unramified induced cocycle on the remaining positions against the single residue \(c_p r_{\alpha_p}\). The \(a_\beta\) are unramified there. Thus the sum in (80), up to the common units, is exactly (79). No mutual symbol of two terminal primes is required.

### 47.1. One prime of valuation one and one of valuation three

For each orbit one can choose \(b_\alpha\in k(\alpha)^\times\) arbitrarily close to the given \(b_{\alpha,v}\) on \(\Sigma\), having off \(\Sigma\) divisor
\[
                            \mathfrak p_\alpha\,\mathfrak r_\alpha^3 .
\]
Both primes can have absolute degree one, with all underlying rational primes distinct and outside any further fixed exclusions. At \(\mathfrak p_\alpha\) require (76).

Indeed use the ray class group with modulus on \(\Sigma\) sufficiently deep for the prescribed local approximation, with the signs at real places, and first pass to its quotient by cubes. Fix the class of the off-\(\Sigma\) divisor of a weak approximation element. At an exceptional orbit (80) forces that class to act trivially on \(R_\alpha^z\), by reciprocity. At any other orbit ask that the Frobenius have negative \(\chi\psi_\alpha\), which is compatible because the quotient used has exponent three. Chebotarev supplies \(\mathfrak p_\alpha\). The remaining discrepancy in the full ray class group is a cube. Take its cube root and choose \(\mathfrak r_\alpha\) in that class by Chebotarev. The resulting equality of ray classes gives \(b_\alpha\) with the approximations and exact indicated divisor. At an exceptional orbit include the conductor of (74) in the modulus, which is possible since its ramification is already in \(\Sigma\). The auxiliary cube prime keeps the quadratic sign at the terminal prime independent of the full ray class.

Use these elements as exact values
\[
                    G(\alpha)=(\alpha-t_0)^n b_\alpha .
\]
They are prescribed equivariantly. Let \(D(X)\) be the monic separable polynomial of degree 90 with roots the contacts. Interpolation gives \(G\in k[X]\) of degree at most 91 with those values, the remaining freedom being addition of \(D(X)\) times an affine-linear polynomial. The coefficients may be taken integral off \(\Sigma\) since the discriminant of \(D\) and all differences \(\alpha-t_0\) are units there. They may also be taken sufficiently close at finite places of \(\Sigma\) to the split local models, by the Chinese remainder theorem on the two free coefficients after interpolation. At the real places no control is needed for (64), since the local three-primary cohomology vanishes. In using the ray signs one may simply keep the chosen signs of \(b_\alpha\) independently there. This avoids an archimedean approximation assertion for \(S\)-integers.

At each prime underneath \(\mathfrak p_\alpha,\mathfrak r_\alpha\) require \(G'(\alpha)\) to be a unit. Indeed \(D'(\alpha)\) is a unit at that degree-one place, so one can make this further congruence on the affine-linear correction. Take \(G\) of exact degree 91 and separable, with all roots giving general members of the family. These conditions are nonempty opens on the two coefficient parameters. The moving linear system has no basepoints since the prescribed values are nonzero and \(D\) is separable, and the two correction sections separate first jets away from the contacts. The integral congruences leave a Zariski dense set.

## 48. The actual field and the scope of the result

One may require all finite reference images in use to persist on the final field. For a simple choice making the degree exactly 91, include one further very good place in \(\Sigma\) before the ray selections. Take the local polynomial \((X-t_0)^{91}+\varpi\) there, with \(\varpi\) a uniformizer. Its evaluation ratios are units arbitrarily close to one modulo the maximal ideal, hence local cubes, so it contributes nothing in (80). Require sufficiently close coefficients for Eisenstein after shifting. This gives total ramification and disjointness from any prescribed finite Galois extension unramified at this further place. This useful device is also given in [exchange_split, §14.6](../alternative-endpoints/exchange_split.md).

More generally one may retain any given finite generic monodromy quotient of the \(t\)-family. After fixing the values at all contacts, the incidence
\[
              G_*(t)+D(t)(a t+b)=0
\]
of a root and the two free coefficient parameters is birational to the \((t,a)\)-plane by solving for \(b\). Here \(G_*\) has degree less than 90 and gives the fixed values. In particular the generic polynomial is irreducible and the desired finite cover of the \(t\)-line has full image over the function field of that incidence. Use Hilbert irreducibility on the coefficient plane for the joint finite Galois closure. Combine with the integral congruences exactly as in §41 by first selecting distinct good Frobenius controls in an integral chart and then using the Chinese remainder theorem. A full specialized Galois group acts transitively on the roots, and the stabilizer of one root in the finite closure has the required image on the cover attached to that root, by the generic identification just made. This proves the assertion about finite images.

Take a root \(t\) of the resulting polynomial and put \(F=k(t)\). At each finite place of \(\Sigma\) except the extra Eisenstein test, the field is split and the local lifts are precisely those ensured by (73) and (75). At the extra test \(t\) reduces to \(t_0\) and the cochains and modules are unramified with good reduction. At a prime outside \(\Sigma\) a reduction of \(t\) to a geometric contact can occur only over one of the indicated primes of its contact field, by evaluation of \(G\). There the contact is rational over the coefficient completion. The derivative condition makes it a simple root of the reduced polynomial, hence every such \(t\) is the same lifted root in that completion. Its contact order is the valuation of \(G(\alpha)\), equal to one or three as appropriate. For order one (76) applies. For order three the Prym and (73) are unramified there. All other primes have good reduction with unramified data, including places near infinity by (70) and the chosen good chart. Thus (73) is an actual two-layer Selmer lift on the ordinary pencil over \(F\), proving (64) under the stated geometric and spreading inputs.

The construction also works with larger fixed degrees \(n\ge91\) prime to three. One may use several distinct terminal primes of valuation one per orbit, as long as each has the required Frobenius action and the aggregate ray class is respected. In particular at any fixed line contact a fresh valuation-one prime with positive cyclotomic sign can be imposed in addition by requiring splitting in all current finite data, including the ray fields, before choosing the remaining terminal primes.

This establishes only the first obstruction beyond the marked Selmer class. It gives no general bound on first classes over \(F\) outside the old field. The passage to an actual Kummer point on this untwisted Prym remains necessary. In particular no comparison of finite group orders in the new BSD manuscripts directly supplies the omitted implication.

## 49. A check on the remaining inflated subgroup

I independently checked the cyclic-cohomology calculation of [conductor_three, §24](conductor_three.md). Use \(P_X=\operatorname{Pic}(\bar X)/3\). For a Sylow three-subgroup \(J\) of the joint line and sign group, the cyclically trivial subspace \(H^1_*(J,P_X)\) has dimension at most one and is spanned by classes of characters times \(H_X\). The cited argument with \(M^{S_3}=H_X^\perp\), the sign twist and corestriction therefore proves the scalar description over \(k\). This is the subgroup relevant to the additional third-pairing requirement (40) of [e8-stop, §17](e8-stop.md). [e8-initial, §§20–21](e8-initial.md) addresses that extra pairing by a different choice of starting family.

For additional detail about the possible nonzero case, use the four Sylow generators \(a,b,c,t\) in the order and orientation of [conductor_three, §24.1](conductor_three.md). Label a group element by the four exponents, e.g. \(1100=ab\). The exceptional nonzero subgroups in the same finite test on \(P_X\) are generated by
\[
\begin{array}{c|c}
 \#J &\text{pairs of generators}\\ \hline
 9& (1100,1010),(1100,2010),(2100,1010),(2100,2010),\\
   & (1110,0001),(1110,2101),(1110,1201)\\
 27&(2100,1001),(2100,2001).
\end{array}
\]
Each of the seven order-nine groups is elementary abelian, acting freely on the 27 lines. For the two order-27 groups the normalizer in the Weyl group acts trivially on the indicated one-dimensional subspace, so the nontrivial cyclotomic sign rules them out. Indeed the normalizer in the full arithmetic image maps onto the prime-to-three sign quotient, by the Sylow conjugacy argument in the sign kernel. The class in \(P_X\chi\) would have to be invariant under that normalizer.

Here is a reproducible finite test supplementing the generator and row operations there. Use the action on columns modulo three. Generate \(W\) by the five adjacent transpositions of the exceptional classes and reflection in \(h-e_1-e_2-e_3\). Close under multiplication, retaining one representative per matrix. The order is 51840. With \(D\) the coboundary matrix on a generating tuple and \(Z\) a nonzero cyclically trivial class modulo its image, use the following additional operations.

    for B in W:
        if any B^{-1} s B is outside J for a generator s:
            continue
        form the column W_B = (B Z[B^{-1} s B])_s
        count B as positive if rank[D | W_B - Z] equals rank D
        otherwise count B as negative

Both order-27 normalizers give 162 positive and zero negative. Each order-nine normalizer gives 162 of each. This is an ancillary finite check. It is not needed for the all-input linear tests (71)–(80) or the scalar description used in the cited §21.

## 50. A pointed family preserving the first two digits and admitting a third lift

Assume a general initial pencil over \(k\) with an ordinary Selmer lift \(X_2\) as in (64). Suppose its next global obstruction in \(H^2(k,M)\) vanishes, without requiring the third lift to be locally Kummer. This hypothesis follows, for instance, from the third-pairing condition on all inflated opposite classes that are locally zero everywhere. Indeed the obstruction is locally zero by the local Kummer property of \(X_2\). Any everywhere locally zero dual class is inflated from the residual group by Chebotarev. The finite duality pairing with the obstruction is the ordinary third-digit comparison against that class, with local terms evaluated via the given local lifts. Nondegeneracy of strict duality gives the claim. Thus the initial result in [e8-initial, §21](e8-initial.md) is particularly useful here.

After an extension of degree prime to three the starting axis can be taken to be \(L_{t_0}\) of §40, with general initial \(L_0\). Indeed take a smooth plane through the starting axis and take an inverse image of its length-three line divisor by (62). The unordered map on the plane linear system has degree 16. For three distinct points the first two inverse images have four choices apiece and the last is determined. For a general starting axis and general plane one can avoid all nongeneric initial lines by finite dominance on flags and projection. There is at least one residue field of degree prime to three in this inverse fibre. The opening condition on the starting axis can be imposed in finite Hilbert choices before making the initial lift. We require no new signed stopping theorem over the enlarged field.

For this part the coefficients of (65) are common for all line contacts by the universal smooth-cubic meridian argument of [e8-initial, §14](e8-initial.md). That argument also makes the pair coefficients common. Thus (70) holds with no arithmetic tritangent primes required. We may take \(\xi_0\) to be the actual lower coordinate of the given lift, and \(z=0\) in (73). Denote the resulting generic lift by \(X_{2,t}\).

**Proposition.** There is a smooth projective geometrically connected curve \(D\to\mathbf P^1_t\), with a \(k\)-point \(P\) over \(t_0\), on which the following assertions hold.

* Both the representation through \(U^2\) and \(X_{2,t}\) become the constant data of the starting member.
* The three-digit representation is unramified at every geometric place of \(D\). There is a global three-digit lift \(X_{3,D}\) on \(D\), also unramified at every geometric place, specializing at \(P\) to any prescribed **global** third lift \(X_3^0\) on the starting member.
* Outside a fixed finite set of arithmetic places the specialization of \(X_{3,D}\) is locally Kummer at every general parameter, including over arbitrary finite extensions of the completions.

In particular no growth in the unramified Selmer group over a specialization field has to be bounded for this particular lift. The last finite set, including the defects of \(X_3^0\), is substantive.

### 50.1. The obstruction as a sum of contact cups

Let \(O_t\) be the class in \(H^2(k(t),M)\) of the obstruction to the next lift and let \(O_0\) be the corresponding class at \(t_0\). Then
\[
 O_t=O_0+\sum_{[\alpha]}
       \operatorname{Cor}_{k(\alpha)(t)/k(t)}
        \big(\kappa_\alpha(t)\cup e_\alpha r_\alpha R_\alpha^0\big).
                                                                    \tag{81}
\]
Use the sign convention in which the obstruction of a bottom inclusion at degree two is the cup of the first digit with the bottom coordinate. The opposite convention changes the signs together.

Indeed at \(\alpha\) subtract the two-digit coboundary of the centre in §45. A coboundary always lifts to a coboundary at the next level. The remaining class is the bottom inclusion of an unramified first class \(Z\). Lifting that bottom inclusion stays inside the last two digits, and the obstruction is the cup with \(f_t\). Its residue is \(e_\alpha r_\alpha R_\alpha^0\) by (65) and (74). This has the coefficient twist required for a residue of \(H^2(-,M)\). The other places of the affine line have no residues, since the representation and the two-layer cocycle are unramified there. The right side has exactly the same residues, and purity and homotopy invariance on the affine line give a constant difference. Specialization at \(t_0\) identifies it, proving (81).

### 50.2. The compact curve and the actual unramified cocycle

Take the normalization given by all the equations
\[
                    z_\alpha^3=(t-\alpha)/(t_0-\alpha)
                                     \quad(\alpha\in\mathcal A),    \tag{82}
\]
with the permutation descent on the coordinates. The independent valuations at the 90 geometric contacts prove geometric connectedness and the degree \(3^{90}\). The point with all coordinates one is the required \(P\). In particular the permutation Kummer cocycle is literally zero after restriction to the pointed cover, using these roots for its cochain. The first assertion follows from (65), (73). Geometric inertia on the full Tate module at a contact was of order three, so after (82) it is trivial. At infinity (82) is ramified of index three as well, even though it was not necessary for the representation.

The vanishing of (81) on the function field of \(D\) alone does not yet produce the assertion about a cocycle on the compact curve. Here are the details. On \(k(t)\) take a normalized set-section lift \(\widetilde X_2\) through three digits, choosing on the bottom two digits an additive section of their reduction to one digit. Such a linear section exists since the bottom two digits have exponent three. Use for the transfer terms of (81) the cups of the permutation Kummer cocycle with the induced cocycles of \(e_\alpha r_\alpha R_\alpha^0\), contracting the permutation coordinates. These cochains vanish identically on the chosen cover. Their second factors are constant in the geometric parameter.

By (81) with \(O_0=0\), one has a cochain \(A\) in \(M\) with
\[
                dA=d\widetilde X_2-
                          \sum \operatorname{tr}(\kappa\cup e r R^0).
                                                                    \tag{83}
\]
Remove the finitely many geometric residues of \(A\) outside the contacts and infinity. Indeed there \(dA\) is unramified, so each such residue is an invariant vector in \(M(\chi)\) over its residue field. Subtract the corestriction of its Kummer multiple by the coordinate difference \(t-\beta\) at each extra finite point \(\beta\). This adds possible ramification only at infinity. A cochain with unramified differential and zero inertia values factors through the residue group, as follows by applying its differential to a product with inertia.

On geometric inertia at a contact the first digit of \(X_{2,t}\) is zero and its second digit is additive. For a generator \(\tau\), the restriction of \(d\widetilde X_2\) to \((\tau^j,\tau)\), \(0\le j<3\), is \(j f_t(\tau)\xi_t(\tau)\) in the last digit. This follows from the additive section just chosen. The other terms on the right of (83) vanish on two geometric inertia inputs. Hence summing in \(j\) gives
\[
                                A(\tau^3)=0 .
\]
At infinity the same conclusion follows since the original lift is unramified there. On the subgroup after the cubic ramification the differential is unramified, so these equalities give unramifiedness on \(D\). Therefore \(\widetilde X_2-A\) on the pointed cover is a cocycle without geometric ramification. Its specialization at \(P\) differs from any chosen \(X_3^0\) by a cocycle in the constant last digit, which can be added globally. This proves the second assertion.

After the covering the abelian scheme extends across the contacts by the good reduction criterion on the characteristic-zero curve. It also extends at every ordinary good or cusp parameter of the family. Spread the proper curve, this extension and the finite cocycle. Outside the resulting finite set every local point over a finite extension extends by properness and has good abelian reduction with unramified cocycle. This gives the third assertion by the good-prime Kummer condition.

The argument removes a possible global lifting issue at degree three even along specializations of large degree. It is still necessary to arrange the local conditions at the fixed exceptional places with compatible global divisor classes on \(D\). The next two sections identify a restriction and a possible local tool for that task.

## 51. An exact local divisor test and a trace restriction

Let \(D/k\) be the smooth curve just constructed, or any smooth projective geometrically integral curve with a point \(P\). At finitely many finite places choose nonempty open subsets \(\mathcal V_v\subset D(k_v)\), and let \(b_v\in\mathcal V_v\). Put
\[
 J=\operatorname{Jac}D,\qquad
 H_v=\langle [Q-b_v]: Q\in\mathcal V_v\rangle
                                      \subset J(k_v).
\]
The following test is necessary and sufficient for some \(n\) prime to three to admit a divisor in \(|nP|\) over \(k\) split with **distinct** support in \(\mathcal V_v\) at every indicated place.
\[
             [P-b_v]\ \text{has prime-to-three order in}\
                                J(k_v)/H_v\quad\text{for every }v .   \tag{84}
\]
The groups \(H_v\) are open of finite index. When (84) holds, one can use any sufficiently large \(n\) divisible by the least common multiple of these orders. One can also avoid a fixed proper closed subset of the curve. A divisor of degree prime to three then has a closed point of degree prime to three.

To prove this, use the Abel map of \(g=\dim J\) points with the basepoint \(b_v\). On a dense open it is a submersion, by choosing the points successively to cut the dimension of the surviving regular differentials by one. Thus on \(\mathcal V_v^g\) the image contains a coset of an open subgroup of \(J(k_v)\). This proves the openness and finite index by compactness. The semigroup of positive sums of \([Q-b_v]\) is all of \(H_v\). Indeed modulo that open subgroup the semigroup is a finite group, and adjoining the full coset already obtained fills every class. The lengths needed can be bounded uniformly by the finiteness of the quotient. Reserve in advance two disjoint \(g\)-tuples in the submersion locus. Apply the bounded representation to the remaining target after removing their contributions and pad with \(b_v\). For all large lengths one therefore has a representation including the two reserved tuples. In the local analytic fibre of the sum map one can perturb all other points to be distinct and off the reserved tuples, using the first tuple to restore the sum. For precision, any equality involving a nonreserved point cuts out a subset with empty interior there, since at least one reserved tuple is disjoint from the two indices and permits independent motion of either while keeping the sum fixed. The reserved points remain mutually distinct on a sufficiently small neighborhood. This proves the distinctness assertion. For \(g=0\) no sum constraint intervenes. Necessity of (84) follows by summing classes, and its sufficiency over \(k\) now follows by weak approximation on the projective linear system and openness of the simple-root conditions.

There is a restriction on using (84) to kill defects in §50. Suppose the mark \(\eta\) is a coboundary over \(k_v\). Subtract a lifted coboundary from \(X_{3,D}\) to make its values lie in the lower two digits. These form the arithmetically constant local system \(W\chi\), where \(W=T/U^2\) in the sign conventions of [e8-stop, §2](e8-stop.md). The resulting class \(C_v\in H^1_{\mathrm{et}}(D_{k_v},W\chi)\) has the trace identity
\[
   \sum_Q n_Q\,\operatorname{Cor}_{k_v(Q)/k_v} C_v(Q)
                    = n C_v(P)
             \quad\text{if }\sum_Q n_Q Q\sim nP .                    \tag{85}
\]
Indeed both sides are the pushforward of the cup with the divisor class in degree two, by the finite-coefficient cycle class and projection formula. Local Kummer membership of the original specialization is equivalent to membership for the lower two digits, by the two Kummer sequences for the nested isogenies. Hence if the local Kummer images from all admissible \(Q\), after corestriction, lie in the local Kummer subgroup of \(W\chi\) at \(P\), a degree prime to three cannot remove a defect there. This also applies when the support is allowed to be nonsplit locally. At a good place away from three the unramified condition is an instance of the inclusion. To make this particular method effective at a split auxiliary prime carrying a defect one needs an actual change of local Kummer subgroup even though the two-digit representation is fixed.

## 52. A local switch with unramified two-digit representation

Work over a nonarchimedean local field \(K\) of residue cardinality \(q\) prime to three, with \(\mu_3\subset K\). Let \(A/K\) have the polarization and endomorphism of §42, and **split semistable reduction** with torus of dimension two. The isogeny of two-power degree in [e8-stop, §2](e8-stop.md) is harmless here. Denote the Eisenstein lattice by \(T\) and put
\[
          T_{\mathrm{tor}}\subset T^0\subset T,\qquad
          \bar T_j=T/U^j T .
\]
The displayed filtration is by the Tate modules of the torus and of the Raynaud extension, respectively. Both inclusions are saturated, \(T/T^0\) is the completion of the period lattice, and \(T_{\mathrm{tor}}\) and \(T/T^0\) have Eisenstein rank one. Frobenius is \(q\) on the former and one on the latter. These assertions follow from split Raynaud uniformization and the polarization, see [Werner, §3](https://ems.press/content/serial-article-files/25827#page=5) and [Stein, §4.4.1](https://wstein.org/thesis/stein-thesis.pdf#page=86). In particular the period lattice is constant, being the character group of the dual torus, which is split by the polarization.

**Proposition.** Whenever \(\bar T_j\) is unramified, its Kummer image consists exactly of the cocycles modulo coboundaries with
\[
            c(\tau)\in \overline{T_{\mathrm{tor}}}_j,\qquad
            c(\mathrm{Fr})\in\overline{T^0}_j .                      \tag{86}
\]
Here \(\tau\) generates the three-primary part of tame inertia and \(\mathrm{Fr}\) lifts arithmetic Frobenius. The conditions are independent of the lift or coboundary. For \(j=1\) write \(z\in M\) for a generator of the reduced toric line. Then \((z,z)=0\) and (86) is simply
\[
                     c(\tau)\in\langle z\rangle,\qquad
                        (z,c(\mathrm{Fr}))=0 .                     \tag{87}
\]

Indeed the \(K\)-points of the Raynaud extension surject onto \(A(K)\), since the first cohomology of its constant period lattice is zero. Lift a representative to the extension and divide there by \(U^j\). The resulting boundary lands in the reduced semiabelian Tate lattice. Its projection to the abelian part with good reduction is unramified, proving necessity. For sufficiency, unramified classes on the whole module have cardinality \(|\bar T_j^{\mathrm{Fr}}|\). Projection of their Frobenius value to the reduced period lattice is surjective and that lattice has order \(3^j\). Each allowed toric inertia value contributes a separate class with Frobenius value zero by the tame relation, since Frobenius acts by \(q\) there. There are exactly \(3^j\) choices. Thus the stated subgroup has order \(|\bar T_j^{\mathrm{Fr}}|\), the order of the local point quotient by \(U^j\) by the local index at residue characteristic prime to three. This proves equality.

For the orthogonality in (87), the rational image of a nonzero monodromy logarithm is the toric subspace and its kernel is the semiabelian one. They are orthogonal by invariance of the polarization, and the same holds on the saturated lattices. Now use \(\beta(\bar v,\bar w)=e(v,U w)\bmod3\), the residual form, and codimension one. In this calculation only orthogonality for the residual form is needed. Its identification up to nonzero scalar with the surface pairing follows from the root projectors of §40.2, since a transformation commuting with all those projectors is scalar by the spanning and connectedness argument of [e8-stop, §1](e8-stop.md).

Thus if a good auxiliary prime is changed to a split semistable one with this toric range, the representation \(\bar T_2\) can be unchanged while the admissible ramification in (87) acquires a whole line. For instance when the first two digits of \(X_3\) are locally zero as a class, the preimage of its Kummer condition on the remaining digit is exactly (87). The same test for the lower **two** digits uses (86) if just the mark is locally zero. This distinction matters if the lower coordinate of the initial two-digit class is nonzero.

## 53. A toric degeneration in 81 spanning isotropic directions

There is a useful third kind of axis besides the two generic ones of [e8-monodromy.md](e8-monodromy.md). The following geometric calculation in characteristic zero works for any smooth cubic surface. Fix a surface line \(\ell\), take \(P\) general on it and \(H=T_P X\). The section is \(\ell+C\) for a smooth conic \(C\), meeting \(\ell\) transversally at \(P,P'\). Take the limiting axis \(L\) a general line in \(H\) through \(P\). Its base divisor is \(2P+P_m\), with \(P_m\) off the surface lines. Order the two colliding labels \(i,j\). On a general transverse radial disc in the ordered cover the Prym has semistable reduction, with torus of dimension two. Its monodromy \(1+N\) satisfies
\[
   N^2=0,\qquad N\in U\operatorname{End}_{\mathcal O} T,\qquad
   (N/U)\bmod U = -e z(z,-),\qquad
   z=\ell+E_i+E_j\ \text{in }M,\qquad e=\pm1.                       \tag{88}
\]
The vector in (88) is shorthand for the class of \(\ell-2E_i+E_j\). Thus the reduced toric line is \(\langle z\rangle\). An arc of common depth three has trivial inertia through \(U^3\) with this same toric line.

### 53.1. Local discriminant and the three contacts

Other singular members of this limiting pencil are nodal with simple discriminant for general choices. Indeed another reducible section would require \(L\) to meet a second surface line. For each such line there is at most one bad choice of \(L\). Cuspidal irreducible sections through \(P\) also give only finitely many planes for general \(P\). On each curve of parabolic points of \(X\) the condition on the tangent plane to contain \(P\) is proper for general \(P\in\ell\). Otherwise that whole curve would have tangent planes containing \(\ell\). Off \(\ell\) the contact points of such planes are singular points of residual conics, a finite set. On \(\ell\) the general tangent plane has two ordinary nodes so a parabolic curve cannot be there either. Finally a higher contact with a smooth discriminant branch requires the singular point to lie on \(L\) by first-order evaluation, and the third base point is simple.

Take a local pencil coordinate \(x\) vanishing at \(H\). At the two nodes the smoothing coordinates of the universal plane section, up to analytic units and allowing the axis to vary, have the forms
\[
                       (x-a)^2-b,\qquad x-c .
\]
At \(P'\) the derivative is nonzero since \(P'\notin L\). At \(P\) it vanishes, and the quadratic term is nonzero since \(L\) is transverse to both tangent directions of the node. Indeed this term is the critical value of the nondegenerate local quadratic plus a varying linear form, nonzero for either nonisotropic direction of variation. Weierstrass preparation gives the displayed forms. The first variation of \(b\) is nonzero by moving the plane away from \(P\). Also \(d(c-a)\) and \(db\) are independent. With the axis moving inside \(H\) keep \(x=0\) at \(H\). Then \(c=0,\ b=a^2\), and the first derivative in \(x\) of the smoothing at \(P\) is a unit times the evaluation at \(P\) of the linear equation of the moving axis in \(H\). It varies simply through zero, so \(a\) does also.

Ordering the pair is exactly the quadratic step \(b=d^2\), since \(b=0\) is the ordinary tangency branch of length two. The three ordered contacts are
\[
                d=0,\qquad c-a=d,\qquad c-a=-d
\]
in the two transverse variables. The last two describe the simultaneous smoothing zeros, hence the plane with both nodes, equivalently the axis meeting \(\ell\) at one of the labelled points. The radial disc \(d=s,\ c-a=\lambda s,\ \lambda\ne\pm1\) separates the three branch values at first order.

### 53.2. Monodromy and the toric line

Over the disc containing the three nearby values the local transvections on elliptic three-torsion agree. The two vanishing circles at the original two nodes are parallel primitive circles on the nearby elliptic curve. The simple zeros of each smoothing give these same transvections. As in the cited two-contact calculation the nonzero-label covering there consists of two fixed sheets and two opposite cyclic triples. Each triple is given up to units by
\[
                   w^3=(x-a-d)(x-a+d)(x-c).
\]
Here each triple has **three** boundary circles. Blow up the cluster in the pencil base over \(s\), use the coordinate \((x-a)/s\) on the new component and \(w/s\) on its lifted triple. There are three simple branch points on this component and no ramification at its attaching node, since the total exponent is three. Its triple cover is an elliptic curve with three distinct attaching points. The two fixed sheets only acquire rational tails with one attachment. The outside cover extends smoothly after separating the cluster, since the boundary monodromy is trivial there and all other branch values extend distinctly. Locally at each attaching node the covering is étale, as is seen by taking the unit cube root after dividing \(w\) by \(x-a\) on the outer chart. Thus this is a semistable model with no further base change.

On the Prym the anti-invariant graph homology has rank at most two. Indeed among the six attachments of the opposite elliptic components an anti-invariant chain is specified by three coefficients, with sum zero at one elliptic vertex. The rational tails add no cycles. Hence \(N^2=0\) and \(\operatorname{rank}_{\mathcal O}N\le1\) by nodal monodromy. This bound does not assume connectedness of the capped outer cover.

On the other hand, on the ordered locus the residual action is trivial and the first digit adds the three meridian operators. The roots are
\[
           r_1=\ell-E_i,\qquad r_2=E_i-E_j,\qquad r_3=E_j-\ell .
\]
They have sum zero and all their mutual and self intersections are one modulo three. The first two are independent. In the basis \(r_1,r_2\) and the corresponding independent covectors the sum of the first digits has matrix
\[
          \begin{pmatrix}e_1+e_3&e_3\\ e_3&e_2+e_3\end{pmatrix},
                                      \qquad e_i=\pm1 .
\]
The nonzero off-diagonal entry gives nonzero monodromy. The rank bound forces all signs equal since the determinant is \(e_1e_2+e_1e_3+e_2e_3\). The matrix then gives (88) for \(z=r_1-r_2\). In particular the torus has dimension exactly two, and saturation of the monodromy image identifies its line modulo \(U\) as claimed. Multiplying the common depth by three multiplies \(N\) by three, proving the inertia assertion since \(U^2=-3\).

These 81 isotropic vectors span \(M\). Differences for fixed pair give the six-dimensional degree-zero hyperplane in the surface lattice modulo three, using differences of lines. Varying the pair gives \(E_i-E_j\), furnishing one additional independent direction after the fibre relation. A single \(z\) pairs to one with \(H_X\), giving the eighth. In particular restricting to tritangent degenerations alone could miss a direction, since their analogous differences of line roots pair to zero with \(H_X\).

This computation gives split local models at primes splitting the geometric limiting data after spreading a fixed algebraic radial arc and its semistable model. It does not show that an arithmetic choice of such a prime can have every desired Frobenius on the original two digits. Also the simultaneous contact is special in the family of §40, so imposing it modulo a prime affects the reduction of the auxiliary curve of §50.

## 54. Preserving the three-digit representation and removing the third defect

The next argument uses [toric-CI.md](toric-CI.md) in its version with norms on a boundary divisor and evaluation on the open variety. The geometric specialization changes the axis over a field of degree prime to three. The final class is the restriction of a fixed **global** cocycle through three digits. At the start one imposes local conditions through only two digits.

**Claim for audit.** Under the pencil inputs in §42 and the initial construction of [e8-initial, §§13–19, 21–23](e8-initial.md), assume the curve lemma stated in §60 below. Given a Brauer–Manin family on any smooth cubic surface over \(\mathbf Q\), one can obtain the following.

1. On a reference axis over a field \(k\) of degree prime to three there is a two-digit marked Selmer cocycle \(X_2=\eta+U\xi\) with pairing zero against all inflated opposite first Selmer classes. Here inflation uses just the surface lines, basepoint labels and cyclotomic sign.
2. Choose an **ordinary global** lift \(X_3\) of \(X_2\) on the reference axis. This choice is made during the construction and need not be locally Kummer.
3. There is an extension \(k'/k\) of degree prime to three and an axis over \(k'\) whose framed \(T/U^3\) identifies with the restriction of the reference \(T/U^3\). The identification preserves the ordered labels and the mark. The restriction of \(X_3\) **is** Selmer on the new axis.

The new field can have arbitrary unramified Selmer growth. This construction proves one lifting step. It does not imply genuineness or bound a later stopping depth.

Use the four-dimensional parameter space before cutting a curve, with the 81 toric directions of §53. The first round of auxiliary primes removes the old pairing using split Frobenius tests on the full level cover. The second solves additional Frobenius equations at the first primes, using places split even in the auxiliary elementary cover.

### 54.1. Universal covers

Over geometric constants order the three basepoints of a Lefschetz axis, writing \(\mathcal B^\circ\) for this connected cover. It is birational to \(X\times X\) by the first two points. Write \(Y^\circ\) for the connected geometric level cover trivializing \(T/U^3\) over \(\mathcal B^\circ\). Its group \(D\) has first quotient the 36 self-adjoint operators and central kernel the 28 skew-adjoint ones by [e8-monodromy.md](e8-monodromy.md). Indeed an isometry \(1+U^2 C'\) has \(C'\) skew-adjoint on reduction and the commutators of first digits already supply that entire space.

Include open neighborhoods of the generic root divisors after ordering, with no other collisions. Also include the ordinary cusp locus with good anti-invariant reduction, using the spreading input in §42. The normalization over this open is smooth after shrinking away from smaller strata. The root ramification index is three, killing the finite inertia even on the full Tate lattice. The family has good abelian reduction generically along these divisors, so extends as an abelian scheme after removing proper closed subsets therein by spreading from the generic local rings. Write \(Y^{\mathrm{good}}\) for this smooth open of the level cover. On \(X\times X\) use the blowup of the diagonal for the missing ordered tangency and ignore the codimension-two configurations where the axis is contained in \(X\).

Take the elementary cover of \(Y^{\mathrm{good}}\) with geometric group
\[
              V_* = H^1_{\mathrm{et}}(Y^{\mathrm{good}}_{\bar k},
                              \mathbf F_3)^\vee .
\]
The open variety is used because the eventual complete intersection has high contact with the boundary. This cover is characteristic. Use equivariant opens for the finite geometric deck group. Thus the tower over the ordered open has group
\[
                  1\longrightarrow V_*
                    \longrightarrow \widetilde G
                    \longrightarrow D\longrightarrow 1 .          \tag{89}
\]
It is a three-group. Use also the Galois tower over the unordered open with further quotient \(S_3\). The images in \(\widetilde G^{\rm ab}\) of the 84 root meridians generate the abelianization. Each has order three in (89) because the elementary cover extends over its normalized root divisor. Other codimension-one meridians are trivial, so a remaining abelian quotient would be unramified on a smooth rational model by purity.

Choose a smooth projective equivariant compactification \(Y\) with normal crossings boundary \(B=Y-Y^{\mathrm{good}}\). In making it include a general open of the radial blowup of §53. Over the exceptional divisor, away from the three radial directions of further collision, the normalization on the level has transverse ramification three by (88) and is smooth. This gives a smooth open of a divisor of \(B\). Resolution can be made away from this prescribed locus. Deleting codimension-two subsets of the good open does not affect \(V_*\).

Fix before the reference-axis construction a finite Galois field \(C\) of constants defining the covers and groups, the surface lines, \(\mu_3\), the geometric components over the toric strata and their tame charts. At a selected reference axis twist the tower by the action on its fibre, giving a rational reference point \(P\) and chosen lift upstairs. Concretely the level variety parametrizes identifications with that fibre respecting the geometric cover action, in the component containing the identity. The descent uses the arithmetic action based at a chosen lift over \(P\). Use equivariant models for this finite descent. On the twisted \(Y^{\mathrm{good}}\) the framed \(T/U^3\) is constant in the geometric parameter with the arithmetic action of the reference member. At arithmetic primes split on the constants, labels and \(T/U^3\), the level model has the original frame and the elementary cover is twisted by the reference Frobenius value in \(V_*\). See §57 for the evaluation convention.

## 55. Reference controls and independence on the elementary cover

Use the untwisted \(X_2\) construction of the cited §§13–19 with §§21–23 included. Write \(z_0\) for the centre there, distinct from the toric direction \(z\). We need the following additions.

* Retain the full \(S_3\) of labels independent of \(C\) and the original action on \(C\) by finite Hilbert and disjointness choices. One may include \(C\) in the joint Hilbert conditions and impose total ramification at a further good place unramified in \(C\) for the initial prime-to-three field change.
* As in §22 there, at the earlier column step insert \(F(z_0)\)-controls with exponent one at split primes. Use **every** surface line as column and three copies of each. They can split also in \(C\) and avoid the spreading exceptions for (89). All sums of the finite tests are unchanged by three copies. These give the independent line and tangency crossings of the cited §16, with simple remaining label \(k_0\) on the line \(\ell\). After ordering, the valuation of the line equation stays nonzero modulo three and the normalized lower coordinate using \(E_{k_0}\) as origin has zero inertia. For the latter use the cancellation of the line residue by \(-a\ell\) there and the unit ratio of the two colliding labels. Conjugation permits all choices of \(k_0\).
* After \(z_0,d\) are fixed insert isolated transverse line contacts at good places split on \(C\), with \(\kappa_\ell=0\) locally and all labels split. Also impose ordinary tangency at a good place split on \(C\), with the two labels ordered after the quadratic step. These realize inertia at all geometric meridians by conjugation. With compatible tame orientations, on the residual kernel one has
\[
       f_\tau=e\,r(r,-),\qquad
       \xi(\tau)=e(r,E_1)r,\qquad e=\pm1\ \text{common}.           \tag{90}
\]
Here \(r\) is the corresponding root up to sign. Use \(\xi=-B_1\) on the ordered group and the meridian calculation of the cited §§14,22. For the tangency one may take a simple valuation downstairs, giving a generator after the quadratic step. For line incidence the other two labels can be split, since in the plane through \(z_0,\ell\) the remaining conic is smooth. Project its rational points from \(z_0\) onto \(\ell\) over the residue field. The exclusions remove only boundedly many points, so at large places this gives the required transverse reductions. Move the axis to valuation one.
* For each element of the group of \(C\) fixing the lines and the sign, impose an isolated line contact of this same kind with that Frobenius in \(C\), for every line, still with \(\kappa_\ell=0\) and split labels. Indeed \(\kappa_\ell\) is nonzero on the kernel of \(C\) over the line field. At a split \(F(z_0)\)-control using column \(\ell\) its residue by (18) there is \(1-\ell^2=2\), since the reduced \(z_0\) misses the tritangent planes. The control avoids ramification in \(C\). Thus a lift of any indicated Frobenius can be changed by that inertia to kill the Kummer reading. Apply Chebotarev with the embedding of the prime fixed as needed. All contacts are added as local conditions before the final interpolating line of the cited §19, so the final field can split at them. The vertical invariants at the line primes vanish because the local \(\kappa_\ell\) is zero. At the tangency and line controls the additional comparisons of the cited §23 vanish by its local computations. Choose primitive frames away from the auxiliary denominator. These are therefore compatible with the third pairing requirement against the original inflated group.

In these uses of the crossing controls the preliminary spread is fixed before the first column choice. In particular the open of simultaneous ordinary tangency and independent line incidence must be used at those primes, as in the cited §16. In the ordered chart the two root divisors meet normally. A character of (89) at such a crossing reads the sum of the meridian values weighted by the two valuations.
 This follows by removing the two residues with the Kummer classes of local parameters, leaving an unramified character. Equivalently spread the finite tame charts after the indicated prime-to-residue-characteristic Kummer steps. The same statement for one divisor identifies the abelianized inertia in (90) with the actual meridian, even though the choice upstairs can conjugate inertia.

Put \(\Gamma_c=G_{k(C,\mathrm{labels})}\), and \(\Gamma_3=\ker(\Gamma_c\to D)\), using the reference level. The image of \(\Gamma_c\) in \(\widetilde G\) is full. Indeed it surjects on the elementary abelianization by the meridian controls, so also on the finite three-group. In particular specialization gives an epimorphism \(v:\Gamma_3\to V_*\).

**Independence.** The joint map
\[
                   \Gamma_c\longrightarrow\widetilde G\times M,
                           \qquad g\longmapsto(\bar g,\xi(g))       \tag{91}
\]
is surjective. Here \(\xi\) is additive on this kernel of the residual and marked data. If its image on the kernel of \(\widetilde G\) is \(W_0\subset M\), then \(\xi\bmod W_0\) descends to a homomorphism on \(\widetilde G\). The same holds in the frame \(E_{k_0}\), since changing frame adds \(f(E_{k_0}-E_1)\) to \(\xi\), with the sign fixed by (90). Its isolated meridian values are therefore \(e(r,E_{k_0})r\bmod W_0\). At the corresponding \(F(z_0)\)-control use the crossing formula. The moving pair is perpendicular to \(E_{k_0}\), while the line reading is a nonzero multiple of \(\ell-E_{k_0}\). The actual inertia of this lower coordinate is zero there. Hence \(\ell-E_{k_0}\in W_0\) for every choice. These span \(M\), proving (91).

## 56. Geometric restriction to a toric divisor

For a line \(\ell\) use the toric stratum of §53 with labels 1 and 2 colliding. Permute labels for the others. Write \(\widetilde H_z\subset\widetilde G\) for a geometric decomposition subgroup of its radial divisor, including radial inertia. Equivalently take the image of the geometric punctured normal bundle of a sufficiently small Zariski open of the divisor, using the tame specialization map. Write \(H_z\subset D\) for its image and
\[
                          V_z=V_*\cap\widetilde H_z .
\]
Conjugating by a lift of \(h\in D\) replaces \(V_z\) by \(hV_z\). The following two properties will be used.

1. Every element of \(H_z\) trivial on the first digit \(f\) is a product of commutators in \(H_z\).
2. For **each** tritangent \(\ell+m+n=H_X\) the abelianized meridian sum
\[
       \sum_{a\in\{\ell,m,n\}}\sum_{i=1}^3[\tau_{a i}]
                  +\sum_{i<j}[\tau_{ij}]                         \tag{92}
\]
is represented by an element of \(V_z\) in \(\widetilde G^{\rm ab}\).

### 56.1. Available meridians

The calculations can be made over \(\mathbf C\). Near the ordered double point use the blowup of the diagonal in \(X\times X\). A point on the diagonal exceptional divisor is a point \(R\) and a direction of a line \(L\) through it in \(T_R X\). The remaining intersection \(P_3\) of this line with \(X\) is regular in this chart away from contained lines, by dividing the cubic by its known double root. Restrict to \(R\in\ell\). Over this toric locus the additional radial blowup of §53 has a line of directions with three marked points, and we retain its punctured normal direction. The three meridians
\[
                 [\tau_{\ell 1}],\quad [\tau_{\ell 2}],\quad
                       [\tau_{12}]                                  \tag{93}
\]
are available in the abelianization, since the three marked radial directions are the projectivized three contact equations, with the additional radial loop giving their sum. In counting further meridians we may therefore ignore any contributions on (93). For a loop about a divisor of the toric stratum, the other meridians occur with the vanishing orders of their equations restricted to that stratum. Indeed one can test against every elementary character upstairs on the ordered open. Subtract its local divisor residues by Kummer equations and use unique factorization in the smooth chart. The remaining unit contributes zero on a small loop. The loop may be taken at a generic orientation and lifted through the punctured normal coordinate, so changes in the three equations of (93) only add the already available readings.

For general \(R\) the tangent plane section is \(\ell+C_R\). Varying \(L\) projects the residual conic from \(R\) and parametrizes \(P_3\in C_R\). Thus we get the individual \([\tau_{b3}]\) for all 16 lines \(b\) skew to \(\ell\), at the unique point of \(C_R\) on \(b\). They are simple since the conic bundle fibre meets \(b\) in degree one. These points are distinct for general \(R\). At the tangent to \(C_R\) through \(R\) we get
\[
                       [\tau_{\ell 3}]+[\tau_{13}]+[\tau_{23}].     \tag{94}
\]
Indeed the remaining point coincides simply with the double one and crosses \(\ell\) transversely.

Fix a tritangent \(\ell+m+n=H_X\). In the ordinary case let \(R\) specialize to \(\ell\cap m\) and take general direction \(L\). The third point is then a general point of \(n\). The first two points encounter \(m\) simply and the third encounters \(n\) simply. The latter follows from smoothness of the conic bundle there and the unramified parameter map from \(\ell\) to the pencil of planes at a fibre with two distinct points on \(\ell\). Add the corresponding loop at \(\ell\cap n\). This gives the sum of the six line meridians of \(m,n\) with all labels.

In the Eckardt case all three lines meet at one point. Use a coordinate \(t\) on \(\ell\) vanishing there and take general direction \(L\) in the tangent plane. The plane is stationary to first order at this ramification point of the conic bundle parameter on \(\ell\). In affine coordinates of the plane centred on this point the cubic section is a product \(\ell m n\) of three distinct linear forms. If \(R=t a\) and \(L\) has direction \(d\) with none of these three linear forms zero, the coefficient of \(s^2\) in the restriction to \(R+sd\) has first-order term
\[
                    t\,\ell(d)\big(m(a)n(d)+n(a)m(d)\big).
\]
It is nonzero to first order for general \(d\), since only the plane change is second order. The third root is simple to first order in \(t\), and the velocity of \(P_3\) is \(a+\lambda d\) for
\[
                    \lambda=-m(a)/m(d)-n(a)/n(d).
\]
This velocity is off all three lines for general direction. Hence \(P_3\) meets each line once, and the two tangencies with the third point also contribute once. The first two points each meet \(m,n\) simply. After subtracting (94) this gives exactly the same six meridians as in the ordinary case.

Adding (93), (94) and the six terms gives (92) inside the image of \(\widetilde H_z\) on abelianization. Its first digit is zero. Indeed the sum of the symmetric squares of the nine line roots is \(-2H_X^2\) modulo three as a symmetric tensor, using \(\sum_a a=\sum_i E_i=H_X\). The sum for the three pair roots is \(-H_X^2\), giving zero in total. One can make this calculation in the larger vector space containing \(M\). The common unit of (90) is the same on lines and pairs.

### 56.2. The central kernel at the stratum

The filtration of the semistable degeneration has primitive toric line, good quotient of Eisenstein rank six and period quotient of rank one. The good quotient splits orthogonally into the anti-invariant elliptic bubble of rank one and the contribution from the outside cover. Indeed these are the Jacobians of the normalized components on the weight-one part of the nodal model. The two opposite elliptic components give a unimodular anti-summand at three since the diagonal difference pairing differs by a factor of two. The correspondence \(U\) preserves this summand, since over the blown-up pencil base it relates labels over the same point. Over the generic point of the bubble base it relates only bubble labels and rational sheets. Equivalently take the closure of the correspondence and compute on the Jacobians of the normalizations. Terms supported at an attaching point in either factor give no map on these Jacobians. The decomposition is preserved by geometric monodromy along the stratum.

A central operator \(1+U^2 C'\) in \(H_z\) has \(C'z=0\). Indeed geometric monodromy on the torus acts through finite integral lattice automorphisms commuting with \(U\). On this rank-one Eisenstein module a finite scalar congruent to one modulo \(U^2\) is one. Thus \(C'\) is skew, kills \(z\) and preserves the bubble line on \(z^\perp/z\). Its possible dimension is at most 16. Skew operators killing \(z\) identify with \(\bigwedge^2 z^\perp\) of dimension 21, and preserving a nondegenerate line in the six-dimensional quotient cuts five more dimensions.

All 16 occur as commutators. Put \(u=E_1-E_2\), \(W=\{z,u\}^\perp\). The 16 roots \(r_b=b-E_3\) for \(b\) skew to \(\ell\) belong to \(W\). For each such \(b\), that root and those with \(c\) skew to both lines span the six-dimensional \(W\). Indeed use a plane model with \(\ell=e_1,\ b=e_2\) exceptional, possible for two disjoint lines. The roots from \(e_2,\ldots,e_6\) and \(h-e_3-e_4\) are independent.
 The first-digit projectors for these skew-to-\(\ell\) lines are available by §56.1. For \(b,c\) skew to one another their inner product is \(-1\), so the commutators give \(r_b\wedge r_c\) up to units. Hence they span \(\bigwedge^2 W\) of dimension 15. Also the two line projectors in (93) have nonorthogonal directions whose wedge is a nonzero multiple of \(z\wedge u\), outside \(\bigwedge^2W\). This proves property 1.

Now lift an element giving (92) and subtract a product of commutators in \(\widetilde H_z\) with the same image in \(H_z\), possible by property 1 since the first digit vanishes. This proves property 2. In particular neither property requires that a character on a geometric decomposition group extend as a character of the whole arithmetic group.

## 57. Arithmetic readings on the radial boundary

Fix a geometric component of the normalized radial divisor over the toric stratum with line \(z\), and its deck translates indexed by \(h\in D\). Write \(\widetilde z\) for a generator modulo \(U^2\) of the toric sublattice on the chosen component, lifting \(z\). It is constant in the level frame. Indeed it is the saturation of the rational monodromy image on the local system, invariant along the stratum, and after framing there is no monodromy through that precision. Changing by a deck element with first digit \(B_h\) changes the generator to \(\widetilde z+U B_h z\), up to the harmless choice of generator and the convention of left or right deck action. All self-adjoint \(B_h\) occur.

Take a good large prime with a chosen Frobenius \(g\in\Gamma_3\), so that the reference action through \(U^3\) is trivial there. Suppose
\[
                           v(g)\in hV_z.                            \tag{95}
\]
There is a rational point \(Q\) over the residue field in the prescribed boundary component, with a nonzero leading normal coefficient, such that its **tangential** evaluation on the open \(Y^{\mathrm{good}}\) agrees with that of \(P\) on all elementary characters. The point can be chosen in any fixed dense open of this component for all sufficiently large such primes. The coefficient is prescribed here as part of choosing \(Q\), and can later be retained up to cubes.

Here are details. Spread the finite tame tower on a smooth open of this divisor. Its pullback to the punctured normal line is a finite étale cover there, with geometric image \(hV_z\) in \(V_*\) for the elementary cover over the level. This follows directly from (89) by taking the decomposition subgroup and then the kernel of its map to \(D\). In local parameters a tame cyclic equation of the form \(w^3=b^j u\), with \(b\) defining the boundary and \(u\) a unit, reads on the normal line as \(t^j\bar u\) for nonzero normal coefficient \(t\). The remaining étale equations simply restrict. This description glues under change of boundary equation and includes radial inertia in the image.

Before the reference twist all components here are defined over \(C\) by choice. After it, Frobenius translates the elementary fibre by \(-v(g)\) in coordinates where a lift of \(P\) is rational. Condition (95) therefore keeps a geometric component of the normal cover defined over the residue field. A rational point on that component exists by Lang–Weil outside a uniform finite exclusion by spreading the fixed finite charts and twists. Its projection is the required pair. Indeed every geometric elementary character factors through this cover and the arithmetic constant characters take the same value at both rational points. This proves the evaluation assertion. If \(v(g)=0\), the assertion holds separately on **every** deck translate.

A general local lift specializing to \(Q\) with positive normal valuation has split semistable reduction of the Prym with toric line as above. To see this, spread the model of §53 on the open where the three directions remain distinct. The three valuation distances in the ordered base are the same, equal to three times the normal valuation upstairs, by the transverse ramification three. The local model after separating the cluster has the three unramified attachments on each elliptic bubble. Higher common depth only subdivides the edges on a regular model. This gives the same toric sublattice and semistable reduction by the nodal calculation. The torus is split since its finite action on the rank-one Eisenstein character lattice is detected modulo \(U^2\), the framed representation is trivial and the residue cardinality is one modulo three. The toric and semiabelian sublattices through \(U^2\) can also be read by smooth proper and semistable comparison on these fixed charts. The toric line through that level is unaffected by the normal unit, as the radial action fixes the toric lattice.

For any reference three-digit lift whose inertia is \(U^2 m z\) at this prime, write its Frobenius value as \(U\widehat\xi+U^2 c\) for a fixed lift of \(\xi(g)\). The mark is literally zero locally. The lower two digits are a cocycle with inertia \(U m z\) and Frobenius \(\widehat\xi+U c\). By (86) local Kummer membership on the toric arc is exactly
\[
             (z,\xi(g))=0,\qquad
             e_3(\widehat\xi+U c,\widetilde z+U B_h z)=0 .          \tag{96}
\]
Here \(e_3\) is the alternating polarization pairing modulo three. These are its tests against \(U\widetilde z\) and the indicated generator of the toric line, using \(T^0=T_{\rm tor}^\perp\) and saturation. Adding \(U^2 w\) to the three-digit Frobenius changes the second equation by a fixed nonzero multiple of \((z,w)\). Changing the Frobenius lift by inertia has no effect since \(z\) is isotropic. If \(v(g)=0\) and \(\xi(g)\ne0\), the second equation can always be met by varying \(h\). Its change is a fixed nonzero multiple of \((\xi(g),B_h z)\) and the possible \(B_h z\) fill \(M\), by symmetry and nondegeneracy. This uses the deck action on the chosen frame of the new parameter.

One small distinction in the curve application is important. Tangential evaluation above uses the normal **coefficient** in a transverse arc of order one. If the curve constructed in §60 has contact order \(d\) divisible by three, its unramified restriction at \(Q\) reads the same coefficient \(t^j\bar u\) because the local power of a parameter of the curve is then a cube. No unramifiedness of the elementary cover on the full boundary has been assumed.

## 58. Detection of every required old third pairing

Let \(S_-\) be the opposite first Selmer space on the reference axis, with coefficients \(M\chi\). For each of the 81 \(z\) fix one component as in §57. Consider the scalar readings on \(y\in S_-\)
\[
       (z,y(g)),\qquad
       g\in\Gamma_3,\quad v(g)\in V_z,\quad (z,\xi(g))=0 .          \tag{97}
\]
**Proposition.** Unless the first mark is already zero, the common kernel of (97) lies in the sum of the originally inflated first Selmer classes and the torsion Kummer classes. Consequently the third pairing of the marked two-digit lift vanishes on this kernel.

### 58.1. A scalar on the elementary kernel

Suppose all (97) vanish. On \(\ker(\Gamma_3\to V_*)\) the values of \(y\) are a linear function \(L\) of \(\xi\). Indeed \(\xi\) is onto there by (91), and its kernel there is killed by \(y\) since the \(z\) span. Every \(z\) is an eigenvector of \(L^\dagger\), since the \(z\)-reading of \(y\) vanishes on \(\xi\in z^\perp\). Thus \(L=c I\) for some scalar \(c\). Index the vectors by the line and missing label. Each rectangle with two lines and two missing labels gives a minimally dependent quadruple. The two differences, a line difference and a base exceptional difference, are independent and perpendicular to \(H_X\), while each vector pairs to one with \(H_X\). The relation with all four coefficients nonzero forces the same eigenvalue on the rectangle. The rectangles connect the whole list.

It follows that the additive homomorphism \(y-c\xi\) on \(\Gamma_c\) descends to \(\widetilde G^{\rm ab}\). On each root meridian, both \(y\) and \(\xi\) read in the root direction. For \(\xi\) this is (90). For \(y\) it is the first Kummer condition, since the complement of the moving summand has unramified Kummer image after ordering.

There are scalars \(c_a\), indexed by the surface lines and invariant under the arithmetic line group, for which the meridian readings of \(y-c\xi\) on \(\widetilde G^{\rm ab}\) are
\[
 \begin{cases}
     e\big(c_a-c(r,E_1)\big)r,&r=a-E_i,\\
                  -ec(r,E_1)r,&r=E_i-E_j .
 \end{cases}                                                       \tag{98}
\]
Indeed use the isolated meridian realizations of §55. The reading of \(y\) on them is independent of the choice once the meridian, orientation and labels are fixed, because \(y-c\xi\) descends and (90) is fixed. Under conjugation by \(g'\) a normalized meridian carries the cyclotomic multiplier, cancelled by the coefficient twist of \(y\). Formula (90) has the same normalized form for the permuted root. Explicitly the unnormalized conjugate \(\xi\)-reading is
\[
               \chi(g')\rho(g')\xi(\tau)
                         - f_{g'\tau(g')^{-1}}\eta_{g'} .
\]
Using \(\eta_{g'}=g'E_1-E_1\) gives (90) after dividing by the multiplier. The independent \(S_3\) thus identifies the three line coefficients and forces the pair coefficient of \(y\) to be zero by the transposition negating its root. This gives (98). No descent of \(\xi\) alone to (89) is asserted.

### 58.2. The sum over a tritangent

For any \(w\in V_z\) take \(g\in\Gamma_3\) with \(v(g)=w,\ \xi(g)=0\), possible by (91). Therefore the \(z\)-reading of the homomorphism \(y-c\xi\) on \(V_z\) vanishes. Apply this to (92). The sum of the three line roots for fixed \(a\) is \(-H_X\). Also
\[
                 \sum_{r\ {\rm in}\ (92)}(r,E_1)r
                                 =2H_X=-H_X .
\]
Indeed the three terms with line label one sum to \(H_X\), and the two terms with a pair containing one give another \(H_X\). Since \(z\cdot H_X=1\), (98) gives the **same** equation for every tritangent,
\[
                            c_\ell+c_m+c_n=c .                       \tag{99}
\]

The solutions are precisely \(c_a=a\cdot D_0\) for \(D_0\in\operatorname{Pic}\bar X/3\) with \(H_X\cdot D_0=c\). Here is a verification. In a plane model write \(e_i\) for the six exceptional lines, \(b_{ij}=h-e_i-e_j\) and \(d_j=2h-\sum_{i\ne j}e_i\). The triples \(e_i,b_{ij},d_j\) give \(c_{d_j}-c_{e_j}=t\) independent of \(j\) and \(c_{b_{ij}}=c-c_{e_i}-c_{e_j}-t\). The triples of three \(b_{ij}\) from partitions into pairs then give \(-\sum c_{e_i}=c\). Take \(D_0\) with \(e_i\cdot D_0=c_{e_i}\) and \(h\cdot D_0=c-t\), which gives all the required values including those at \(d_j\). Uniqueness follows by spanning. Thus \(D_0\) is arithmetically invariant.

If \(c\ne0\), \(D_0/c\) is a fixed degree-one centre in the affine module of §42, so \(\eta\) is zero in cohomology. Otherwise \(D_0\) belongs to \(M^{G_k}\), and the torsion Kummer class given by the boundary of \(D_0\) has exactly the meridian values of \(y\), by (90) and the vanishing on pair roots. Indeed on the residual kernel its reading is \(f(g)D_0\) in these coordinates. Subtract this class. The remainder is zero on \(\Gamma_c\) by generation of the abelianization.

### 58.3. Removing the extra constants

The remaining class is inflated from the composite of \(C\) and the basepoint labels. For any element of this group fixing the lines, sign and labels use the last family of §55 controls. At such a prime the class is unramified and the residual action trivial. Its root projection on the Frobenius value must be zero. Indeed on the moving line the first Kummer condition is a graph over ramification with nonzero inertia, as in §45.1. The perpendicular summand contributes no root reading. Using all line choices and conjugating by the independent \(S_3\) gives zero against every line root, hence zero. Therefore this class is inflated from the original residual group. It is still first Selmer. The third pairing on it vanishes by the reference construction, and the pairing on the subtracted torsion Kummer class vanishes by the Kummer sequences. This proves the proposition.

## 59. Two rounds of auxiliary primes

### 59.1. The first round

Take finitely many readings (97) giving the indicated kernel in \(S_-\). Realize them at distinct large good primes \(\mathcal P\) by Chebotarev on the fixed finite data including the opposite Selmer classes. Use the embeddings giving the indicated Frobenius. One has a three-digit lift \(X_3^0\) of \(X_2\), Kummer off \(\mathcal P\), with inertia \(U^2 m_p z_p\) at \(p\in\mathcal P\), for some \(m_p\in\mathbf F_3\).

Indeed relax the bottom Kummer condition there by allowing inertia in \(\langle z_p\rangle\). The old local condition is unramified and all level actions are trivial. The dual condition on \(S_-\) is exactly zero reading at that prime by local Tate duality. The third pairing vanishes on the resulting subgroup by §58. Thus the finite Selmer exact sequence supplies the lift. Equivalently use strict duality first as in §50 to obtain an ordinary global lift. Choosing local Kummer lifts of \(X_2\) gives local differences in the bottom \(M\), well defined modulo its local Kummer subgroup by the bottom-preimage property. Poitou–Tate supplies a global bottom correction modulo the relaxed subgroups exactly when the differences pair to zero against the indicated dual tests. This pairing is the third comparison just used. Take literal equality on the prescribed reduction by a lifted coboundary.

At each \(p\in\mathcal P\) the first equation of (96) holds and (95) holds with \(h=1\). The second equation can fail. Choose the scalar \(d_p\) such that adding \(U^2 W\) for \(W\in Z^1(k,M)\) unramified there with
\[
                         (z_p,W(\mathrm{Fr}_p))=d_p               \tag{100}
\]
makes it hold. Omit primes with \(m_p=0\), retaining ordinary unramified conditions there.

### 59.2. The second round

We seek \(W\) as in (100), locally first Kummer elsewhere except for new primes \(\mathcal Q\) with inertia allowed along a single \(z_q\) at each. Require at those new primes
\[
      g\in\Gamma_3,\qquad v(g)=0,\qquad
                 \xi(g)\ne0,\qquad (z_q,\xi(g))=0 .                 \tag{101}
\]
These primes may be taken split on (89), with arbitrary \(\xi(g)\) as specified, by (91). There is no imposed Frobenius value of \(W\) at these primes.

Indeed, before introducing \(\mathcal Q\) the dual space for this inhomogeneous system allows arbitrary unramified values and inertia along \(z_p\) at the first primes, by orthogonality to the homogeneous part of (100). Elsewhere it is the ordinary dual Selmer condition. Every dual class in this finite space ramified at any first prime is detected by some reading \((z_q,y(g))\) satisfying (101). Take inertia \(t\) there with \(y(t)\ne0\). That prime was unramified on all data of (89), \(X_2\) and the reference level. Thus \(t\in\Gamma_3\) with \(v(t)=\xi(t)=0\). Choose \(z_q\) pairing nontrivially with \(y(t)\), using spanning. Take \(g_0\) over the identity of (89) with any nonzero \(\xi(g_0)\in z_q^\perp\). Both \(g_0\) and \(g_0t\) satisfy (101) and their readings differ. This proves detection.

Choose finitely many such tests cutting the enlarged dual space down to classes unramified at all first primes. Realize them at new distinct good primes by Chebotarev, including the enlarged dual space in the finite data and avoiding all exceptions for \(X_3^0\). The surviving dual classes pair to zero with the target because its representatives in (100) are unramified. Hence Poitou–Tate gives \(W\). In this second use, adding the allowed inertia lines shrinks the dual condition exactly by the new readings.

Take \(X_3=X_3^0+U^2W\). At each active first prime we may use the selected component by (100). At each active second prime use (101) and the last assertion of (96) to pick a deck translate satisfying the second scalar equation, regardless of the actual Frobenius of \(W\). Every translate satisfies (95) there. If the resulting inertia is zero at a second prime keep the ordinary good reference condition there. Thus all active primes have a rational boundary point and normal coefficient as in §57, and the lift is locally Kummer on the reference variety at every other prime.

## 60. The final field and the role of the boundary

We use the norm version of the curve lemma in [toric-CI, §§4–6](toric-CI.md). In the special case needed here the inputs and conclusion are as follows.

* Use a smooth connected projective parameter space of dimension at least two over \(k\), with point \(P\) and good open complementary to a normal crossings divisor. At finitely many sufficiently large fresh places split on \(\mu_3\), use a smooth rational residue point \(Q\) of the boundary and a nonzero normal coefficient giving the same evaluation as \(P\) on \(H^1\) of the **open** special fibre with coefficients \(\mathbf F_3\).
* A finite Galois field \(L/k\) of bounded degree has ramification index divisible by three at each fresh place. All local branches over which it splits are allowed away from the prescribed finite controls. There one also allows any branch reducing in the good open with unramified data. At any further finite set of nonfresh places a split neighborhood of \(P\) is allowed.
* At each fresh place ordinary good reductions over fields with ramification index divisible by three are allowed. Near \(Q\) one may use lifts off the boundary with sufficiently large positive normal valuation divisible by \([L:k]\) and prescribed leading unit modulo cubes.
* Then one can choose a closed point of the open, in any required dense Zariski open, of degree prime to three with every local branch allowed. The fresh primes need only be sufficiently large in terms of the fixed spread and a bound for \([L:k]\).

Use \(Y,B,Y^{\rm good}\) from §54 with the reference twist. For \(L\) take the finite Galois field killing the reference level action and the literal \(X_3\) cocycle by the corresponding affine representation. Its degree is bounded in advance by the size of the full finite affine group on \(T/U^3\). At each active fresh prime the reference action is trivial and the cocycle has nonzero bottom inertia, giving ramification index three. Thus the prime exclusions of the curve construction can indeed be made before §59. The hypotheses on the prescribed boundary point and its normal direction hold by §57. The local Kummer calculation there works at every positive normal valuation.

At a fresh prime any ordinary good branch with ramification index divisible by three kills the bottom inertia and has unramified finite data, hence is Kummer. At a nonfresh place the reference lift is locally Kummer and stays so near \(P\) by local constancy. Outside a fixed finite set and the fresh primes the affine data are unramified and the good abelian family spreads. In particular a branch reducing there in the good open is Kummer. A branch over which \(L\) splits has the zero cocycle. These are precisely the needed local conditions.

The norm condition matters even though the three-digit representation itself extends on the full parameter space. For instance, a global ample curve in the smooth compactification may intersect a toric exceptional divisor, so new specializations arbitrarily close to it need not have good reduction. In the cited lemma the equation on the boundary is the norm of a section over \(L\), with conjugates having pairwise disjoint simple zero sets there. Thus each geometric boundary intersection on the global curve has definition field containing \(L\). At any further good prime a reduction to such a point forces local splitting by the étale spread of that finite intersection. This is why there is no terminal list of prime-value conditions at the end of this construction.

Choose the closed point from the lemma in the dense open of ordinary Lefschetz axes and write \(k'\) for its residue field. On it use literally the restriction of the chosen \(X_3\). The identified three-digit action and the local checks give the assertion of §54, with the original untwisted Prym. If the mark was zero at the outset, its zero cohomology class of course lifts through all digits.

**Scope.** The claim through three digits does not invoke BSD. Even if one assumes the finiteness assertion of the supplied BSD manuscript (earlier note `7.tex#L155`), a lift through three digits need not be an actual Kummer class. At greater depths the old marked pairing against inflated or otherwise undetected opposite classes must be addressed afresh. Also the field and pencil can change at the specialization step. Even unbounded lift depths in a sequence of different pencils would not by themselves prove that any one marked class is genuine.

## 61. A toric switch in the invariant hyperplane direction

There is an additional stratum useful for auxiliary first classes. Let \(P\) be an ordinary point of \(X\) off the lines and take an asymptotic axis at \(P\), i.e. one of the two tangent directions of the node in the section by \(T_P X\). The base divisor is \(3P\). For general such data the other singular members are nodal with simple discriminant. Indeed another axis tangency to the dual would require a singular point on the axis, and a reducible member would require a surface line meeting the axis. A cuspidal plane section with this axis would have a smooth flex at \(P\). Such planes have at most one parameter and on each irreducible singular plane cubic there are only finitely many smooth flexes, by the Gauss map in characteristic zero. This cannot cover the two-dimensional asymptotic locus.

Here is the transverse calculation. In local analytic affine coordinates write the surface as
\[
        Z=xy+a x^3+\text{other terms of degree at least three},
               \qquad a\ne0 ,
\]
where the other terms of degree three involve \(y\). The axis is \(y=Z=0\). Vary it by \(y=0,\ Z=\beta x+\gamma\) and use planes \(Z=u y+\beta x+\gamma\). On the arc \(\beta=b s^2,\ \gamma=c s^3\), the three basepoints have leading \(x\)-coordinates \(s\) times the three roots of \(a X^3-b X-c\), distinct for general \(b,c\). The local smoothing of the nodal section has the same three leading discriminant values in \(u\). Indeed for \(u=O(s)\) the critical point has \(x=u+O(s^2)\) and \(y=O(s^2)\) by the two derivative equations. The critical value is \(a u^3-\beta u-\gamma+O(s^4)\). Thus the same three nodal transvections occur, with common first-order cluster and with the same two elliptic pieces as in §53.

The ordering chart in the transverse directions is the ordinary ordered-root plane of the centred cubic, since the independent parameters \(\beta,\gamma\) give the two independent coefficients after preparation and translation. The three meridians are the three pair equalities. Their roots with compatible signs are \(E_1-E_2,E_2-E_3,E_3-E_1\), summing to zero. Applying the rank argument of §53 gives the toric line
\[
                  z=(E_1-E_2)-(E_2-E_3)=H_X\pmod3 .
\]
It is invariant, isotropic, and pairs to one with every \(z_p\) of §53. Below put \(H=H_X\). Include this boundary in §54 and enlarge the initial finite constants \(C\) accordingly. We shall use this extra component only at primes split on all of (89), so the analogue of (95) is automatic.

## 62. Simultaneous control of the inflated length-two radicals

There is a strengthening of §§54–60. Keep \(k\) without \(\mu_3\), as in [e8-initial, §§13–19](e8-initial.md). In the **same** specialization giving \(X_3\) Selmer, one can ensure that every class inflated from the original residual group and lifting to two Selmer digits on the new member is a multiple of \(\eta\) for the positive sign and zero for the negative sign. Here an inflated class means one represented on the line, label and sign splitting group. The assertion concerns that group, not every class in the new first Selmer spaces.

Use multiplicative sign notation \(s=1,\chi\), and \(S_s\) for the first Selmer space of \(M_s=M\otimes s\). For each sign let \(Y_s\) consist of inflated old first Selmer classes. Let \(Y_s^{(2)}\subset Y_s\) be the subspace admitting a two-digit Selmer lift on the old member. It contains \(\eta\) when \(s=1\). Choose linear representatives and two-digit Selmer lifts \(Y_2(y)\) of a basis of \(Y_s^{(2)}\). Choose \(X_2\) itself for \(\eta\).
 Work with representatives whose tops factor literally through the original residual group. Over \(\Gamma_c\) write \(\xi_y\) for the bottom reading of \(Y_2(y)\).

### 62.1. Choosing the detecting residues

Use probes \(z,g\) as in (97). On \(Y_s^{(2)}\) consider
\[
                            y\longmapsto (z,\xi_y(g)).             \tag{102}
\]
On the same probes consider the rows \((z,t(g))\) of all \(t\in S_{s\chi}\). Allow finitely many additional global \(M_{s\chi}\)-valued cocycles \(t\) with disjoint nonempty inertia supports at good places split on (89) in the sense of unramifiedness and trivial residual action, with nonzero inertia there. For the argument it suffices that (89), all old lifts used and all old classes be unramified at these places. The extra cocycles will be chosen successively below. Use the same finite places as exclusions when realizing further probes.

The linear combinations of (102) which kill all the indicated \(t\)-rows span the dual of \(Y_s^{(2)}\) modulo \(\eta\) in positive sign, and the full dual in negative sign. Indeed if \(y\) is in the annihilator, linear algebra on the finite-dimensional row space gives an indicated combination \(t\) such that
\[
                   (z,\xi_y(g)-t(g))=0\quad\text{on every probe}.
\]
The argument of §58.1 gives
\[
             \xi_y-t=c\xi+\phi,\qquad
                \phi\in\operatorname{Hom}(\widetilde G^{\rm ab},M)
                          \quad\text{on }\Gamma_c .                \tag{103}
\]
Inertia at the disjoint extra places forces each coefficient of the additional \(t\)'s to vanish. Also \(c=0\) for the negative sign. Indeed on the kernel of (89) the two additive readings have conjugation actions \(s\chi\rho\) and \(\chi\rho\) respectively, and \(\xi\) is full there.

In positive sign subtract \(cX_2\) from the lift and \(c\eta\) from the first class. Make the new inflated representative \(y'\) zero on the independent \(S_3\) by a coboundary. In fact \(H^1(S_3,M)=0\). The affine vector module of §42 is a sum of trivial modules and the permutation triple, by eliminating \(H\) in a basis of the surface lattice. It has a trivial degree-one summand for this subgroup and first cohomology zero by Shapiro. Its degree-zero invariants are exactly \(P_0=H^\perp\subset\operatorname{Pic}(\bar X)/3\). Thus \(y'\) takes values in \(P_0\). The lifted coboundary adds to (103) a map \(f w\) on the geometric group for some \(w\), harmless on \(V_*\). Now the lower reading of the modified lift, after subtracting \(t\), descends as a homomorphism on (89) with zero \(z\)-reading on \(V_z\) for every \(z\). For the last assertion use (91) and the original zero probe readings.

Its meridian values are \(e a_\ell r_{\ell i}\) on lines and zero on pairs. Indeed they are root multiples by the old Kummer condition and \(S_3\) gives the same coefficient for every label and zero at a pair as in (98), since \(y'\) is zero on \(S_3\). For \(h\) in the line and sign group,
\[
                      a_{h\ell}=s(h)a_\ell-(h\ell,y'(h)) .         \tag{104}
\]
This is the conjugation formula of §58 with top \(y'\) and sign \(s\). Applying (92) gives \(a_\ell+a_m+a_n=0\) at every tritangent. By §58.2 there is \(D_0\in P_0\) with \(a_\ell=(\ell,D_0)\). Equation (104) gives \(y'(h)=s(h)hD_0-D_0\) by spanning. This proves the annihilator calculation.

### 62.2. Witnesses with prescribed inertia

For each sign take a basis of the dual just obtained, using finite sums
\[
                \sum_{p} m_{jp}(z_p,\xi_y(g_p))                   \tag{105}
\]
annihilating all the indicated \(t\)-rows. Realize their terms at distinct large good primes by Chebotarev on the finite joint data. Keep the nonempty supports disjoint for all these basis vectors. Do this first in positive sign. For each row \(j\) there is a global first cocycle \(t_j^0\) of sign \(s\), locally Kummer except at its support, with inertia \(m_{jp}z_p\) there. Indeed this is precisely the Poitou–Tate residue condition against \(S_{s\chi}\). Now do negative sign, including all the newly constructed positive cocycles as the additional tests in §62.1 and avoiding their ramification.

One then has for each \(j\) and every witness \(t_i^0\) of the opposite sign
\[
                \sum_{p\ {\rm in}\ j} m_{jp}
                                    (z_p,t_i^0(g_p))=0.            \tag{106}
\]
For negative \(j\) this is prescribed. For positive \(j\) it follows by global reciprocity on the two first cocycles. Off their supports both are Kummer. At either support the other cocycle is unramified and the local pairing is the displayed scalar up to the sign from interchanging the slots. Use the chosen \(\mu_3\)-orientation of the tame generator and corresponding local invariant in (105) throughout. Equation (106) holds also with the opposite witness replaced by any old first Selmer class of that sign, by construction.

For the other inflated classes, those outside \(Y_s^{(2)}\), an ordinary global two-digit lift need not exist. The kernel of the ordinary obstruction is a vector subspace. Choose ordinary lifts on a basis of this subspace extending the choices already made on \(Y_s^{(2)}\). Make these choices before selecting the primes. The comparisons with local Kummer lifts pair the quotient by \(Y_s^{(2)}\) injectively with the dual of \(S_s\), by the finite Selmer exact sequence.
 Include a basis of all old \(S_s\) among the list \(t_i^0\) with empty witness supports. Ordinary obstructions outside this subspace survive any prime-to-three scalar extension by restriction and corestriction, because the two-digit representation stays fixed.

### 62.3. The marked choices

Perform §59 with other primes for its two rounds. In §59.2 include also every prime of (105) as a further scalar equation (100) for the marked lift. At these extra primes the marked lift has zero inertia and the desired toric component can be taken with \(h=1\) by (97). The same proof of §59.2 works because the old affine data and (89) were unramified at all these places. In the first round the marked cocycle before the scalar corrections is required to be Kummer at the witness primes, hence unramified there. At the second-round primes avoid the ramification of the \(t_i^0\). Denote by \(R\) the union of the witness primes and all active marked primes. At each there is a chosen direction \(z_p\) with \((H,z_p)=1\), a boundary component and an allowed arc for the fixed global \(X_3\). In particular the ordinary Kummer tests for the marked lift have all been dealt with. We must still make the first cocycles \(t_i^0\) Kummer for these chosen arcs.

### 62.4. Correcting all first Frobenius readings

Use corrections
\[
               t_i=t_i^0+H a_i,\qquad
                   a_i\in H^1(k,\mathbf F_3(s_i)),                 \tag{107}
\]
where \(s_i\) is the sign of the cocycle. At \(p\in R\) prescribe \(a_i\) unramified with Frobenius
\[
                        -(z_p,t_i^0(g_p)).
\]
This is independent of the Frobenius lift since the possible inertia is along the isotropic \(z_p\). Then (87) holds for \(t_i\). Prescribe zero at the old places including all fixed controls and the ramification of the ordinary lifts chosen in §62.2. Elsewhere allow only unramified classes except at further primes \(Q\), to be taken completely split on the following data.

* Include \(C\), the labels, (89), \(X_2\), the full affine data of \(X_3\), and the inflated first classes and all their relevant ordinary two-digit lifts.
* For the first cocycles \(t_j^0\) include only the scalar readings \((H,t_j^0)\) of sign \(s_j\), besides any fixed old data already unramified at \(R\).

This prescription is soluble simultaneously. For one \(i\), the possible scalar dual tests live in \(H^1(k,\mathbf F_3(\chi s_i))\) and can ramify only at the prescribed places. This is finite. Free local values at sufficiently many new primes split in the listed data cut it down to tests factoring through those data, by Chebotarev. Such a test has at \(R\) only the mixed residues of a linear combination of the characters \((H,t_j^0)\) with \(s_j=\chi s_i\).

Here is the last assertion in detail. Restrict to \(\Gamma_c\), where the tests are additive. The other listed data except the affine last coordinates are unramified at \(R\). On \(\Gamma_c\) the affine cocycle \(X_3\) is a bottom two-digit cocycle with extension term \(f(g)\xi(h)\). A commutator of an element with \(f=I\) and an element over the identity of (89) with arbitrary \(\xi\) has arbitrary last coordinate in \(X_3\). It fixes the other listed data. Indeed all selected lifts of inflated first classes are additive in their bottom coordinate on this subgroup, as are the scalar readings. The first element exists by full first image and the second by (91). Thus a homomorphism to a scalar group on \(\Gamma_c\) cannot read any such last coordinate. In particular we add no further separate splitting requirement on \(Q\) beyond the finite list just displayed and the choice outside all bad places.

After removing this last coordinate, inertia at \(R\) lies solely in the additive factor of the \((H,t_j^0)\). On the linear span of these inertia images an additive test is linear. Conjugation by a negative-sign element multiplies the \(j\)-th coordinate by \(s_j\) and the test by \(\chi s_i\) evaluated there.
 The two sign projections give exactly the assertion. Each such character has residue \(m_{jp}\) on the witness support since \((H,z_p)=1\). Therefore the pairing with the required prescriptions for \(a_i\) vanishes by (106), and the prescriptions at old places give zero. This proves solubility by Poitou–Tate. Use the union of the further primes chosen for the several scalar problems.

At these new primes, all \(t_i^0\) are unramified and their \(H\)-projections vanish. Switch to the invariant toric direction \(H\) of §61. Every correction in (107) now meets (87) since \((H,H)=0\). The marked lift is locally zero. Use §57 with the identity elementary reading and this additional toric component, choosing the point and normal direction exactly as there. At primes where no scalar is ramified one may keep good reduction instead.

### 62.5. Verification after the closed-point construction

In §60 take \(L\) also killing the finite ordinary lifts, the \(t_i\) and all \(a_i\). Its degree is bounded in advance because the list of tests and the dimensions of the old first spaces are fixed before the probe choices, and the targets are finite groups of fixed size. At the active primes of \(R\) and the new scalar primes some cocycle has nonzero bottom or first inertia, giving ramification index divisible by three. Thus the norm construction applies at all these primes. At each use just one rational boundary point, with coefficient one in the local divisor, and the remaining packets of ramification indices divisible by three. At all ordinary packets the specialized first tests are unramified. At the additional places introduced by the curve construction use split neighborhoods of \(P\). The checks above make every \(t_i\) first Selmer after specialization.

Any originally inflated class which becomes first Selmer on the new field was first Selmer on the old field. At old controls this follows by split approximation, at the probes by residual splitting, and elsewhere by good reduction of the reference and unramifiedness. One can retain the original residual group by taking a totally ramified extra place in the divisor construction, as explained below. The same argument works directly for restrictions of originally inflated classes.

Let \(n\equiv1\bmod3\) be the large degree in the final divisor argument. At an extra good place away from all data and their ramification impose total ramification with all roots near \(P\). Indeed perturb the section of \(\mathcal O(nP)\) cutting out \(nP\) by a uniformizer times one nonvanishing at \(P\) on reduction. At high degree this is possible by Riemann–Roch, and the local Weierstrass polynomial is Eisenstein. Then the divisor gives **one** closed point of degree \(n\) disjoint from any prescribed finite Galois data unramified at the extra place. In particular the residual group is retained.

Compare each chosen ordinary lift with a local Kummer lift and pair the bottom discrepancy with the corresponding new first tests. At the old places the contribution of an old test is the old one multiplied by \(n\), since all \(a_i\) are locally zero there. At the places of \(R\) the inflated top is zero and the lift has unramified bottom reading. At ordinary packets both entries are unramified, giving zero. At the single toric point of degree one use zero as the comparison lift of the top. The contribution is the unramified bottom reading against the residue of the first test, precisely (105) up to the common sign. For old tests this is zero. At the new invariant-direction primes every chosen ordinary lift is locally zero. At the new boundary reductions all these data are zero by the enlarged \(L\). At all remaining places use the unramified calculation, or the unchanged old local Kummer conditions at split neighborhoods of \(P\).

Consequently comparing with the old tests first forces the inflated candidate with ordinary lift to belong to \(Y_s^{(2)}\). For such candidates the old local defects vanish, and (105) against the new witnesses then leaves only the span of \(\eta\) in positive sign, and zero in negative sign. This proves the strengthening. All tests are applied to the actual two-digit classes after restriction, using the identical framed module. The argument makes no assertion about higher lifts of the other, newly appearing first classes.

## 63. Any prescribed finite number of Selmer digits

The higher-level geometric calculation used here is supplied independently by [toric-CI, §7](toric-CI.md) and [xu_reciprocity, §48](xu_reciprocity.md). We keep the auxiliary invariant toric switch of §61. After the third digit this also solves the marked scalar condition directly, without the second round of §59.

**Claim for audit.** Fix any finite \(N\ge3\) in advance. Subject to the cited initial, geometric and curve inputs, one can achieve the untwisted marked Selmer lift to length \(N\) over a field of degree prime to three. At each step from \(n-1\) to \(n\), \(4\le n\le N\), one preserves the framed representation through \(U^n\) by restriction and preserves the same \(X_2\). The penultimate lift \(X_{n-1}\) may have to change by a first Selmer class in its last digit. This gives no uniform bound on fields, conductors or the final Tate–Shafarevich groups.

### 63.1. The finite tower of controls

For each \(3\le n\le N\) take the analogues \(D_n,\widetilde G_n,V_n,V_{z,n}\) of (89) and §56 with level \(T/U^n\). Choose one field \(C\) and one common preliminary spread for this finite list, including the invariant direction of §61. The ordered geometric groups are three-groups with the same order-three meridians over the good root divisors. The radial ramification now has index equal to the order of \(1+N_z\) modulo \(U^n\) for the nilpotent \(N_z\) of (88), with the same smooth Kummer chart. Precisely, this index is \(3^{\lceil(n-1)/2\rceil}\) because \(N_z\) has valuation one and square zero. The semistable filtration of the chosen component through \(U^n\) is constant in its frame. As before the good open admits an abelian scheme and the elementary cover is taken over that open.

In each curve choice keep the isolated controls and crossing controls of §55 split with all branches sufficiently close to the reference, including the extra controls with prescribed Frobenius on \(C\). This retains through the finite list their arithmetic meridian readings and the original \(\xi\) by restriction. Indeed the earlier levels are framed and the reference point is in the interior, so finite étale data restrict locally constantly. For a higher level not yet framed, the meridian inertia assertions require only that the local configuration and its exact orders persist. The elementary readings in the abelianization of the ordered geometric group remain the same oriented meridians. The last degree choice of §62.5 retains the original action on \(C\) and the independent \(S_3\). Use a degree prime to three and also disjointness by total ramification at a good prime. Therefore the proof of (91), for **each** level in this list, applies anew to every later member. This conclusion does not require that the previous framing identify the new arithmetic image outside its specified precision.

For \(\widetilde G_n\), the tritangent meridian sum (92) is still represented by an element of \(V_{z,n}\). The geometric calculation of §56.1 is unchanged. To obtain the second assertion of §56 use the higher result that the kernel of the first digit in \(H_{z,n}\) is generated by commutators. In brief the toric filtration has primitive line \(z\), elliptic line \(u\) in the middle quotient and remaining nondegenerate rank-five factor. The even congruence grades have upper bound the 16 skew directions of §56.2. The odd grades from three on have the 14 trace-free self-adjoint directions on the rank-five factor and the seven terms \(z\odot z^\perp\). Finiteness of the rank-one geometric actions and Eisenstein determinant on the remaining factor gives those bounds. The commutator calculation in [toric-CI, §§7.1–7.2](toric-CI.md) realizes each grade successively, starting with the grade-two calculation of §56.2. Thus one can remove the entire higher geometric image of (92) by commutators inside the decomposition group.

### 63.2. The next pairing and the local tests

Suppose \(X_{n-1}\) is Selmer and the inflated radical property of §62 holds. The next obstruction pairs against \(S_s\) with \(s=\chi^n\). Adding a bottom first Selmer class of sign \(s\) to \(X_{n-1}\) changes this pairing by the first alternating form against that class, by naturality on the last two digits. Its first radical consists of classes lifting through two Selmer digits. In even \(n\) the pairing against \(\eta\) itself is zero. Indeed after adjoining \(\mu_3\) the image of \(\eta\) in abelian cohomology is \(U^{n-2}\) times the image of \(X_{n-1}\), and \(U^{n-2}=(-3)^{(n-2)/2}\) is an integer. The higher comparison is their Cassels–Tate pairing up to the fixed sign, hence zero by alternation on the three-primary group. Quadratic restriction detects the original value. Thus we can kill the current pairing on all inflated opposite classes by a bottom first adjustment. This leaves \(X_2\) unchanged since \(n\ge4\). Torsion Kummer test classes already have zero pairing.

Write \(\Gamma_n\) for the kernel on \(C\), labels and level \(n\), and \(K_n\subset\Gamma_n\) for the further kernel of \(v:\Gamma_n\to V_n\). Use tests
\[
       g\in\Gamma_n,\qquad v(g)\in V_{z,n},\qquad
              X_{n-1}(g)\in\overline{T^0}_{n-1,z}.                  \tag{108}
\]
Use the chosen component for each original toric direction. The last test means the indicated reduction of the semiabelian submodule in that frame. At any such place the top mark is zero.

The map \(X_{n-1}\) on \(K_n\) fills \(U T/U^{n-1}T\). It fills the leading reduction by (91) at this level.
 Choose \(\gamma\in\Gamma_c\) with \(f(\gamma)=I\). Conjugation of \(x\in K_n\) by \(\gamma\) multiplies that additive reading by \(\rho_{n-1}(\gamma)\) because \(x\) acts trivially through the indicated level. Taking the commutator thus raises the first nonzero digit by one with unchanged leading vector. Iteration gives fullness by successive cancellation. In particular (108) permits \(\xi(g)\) arbitrary in \(z^\perp\) over \(v=0\), and permits \(X_{n-1}(g)=0\) over any specified value in \(V_{z,n}\).

If \(y\in S_s\) is undetected by the readings \((z,y(g))\) on (108), it vanishes on \(K_n\cap\ker X_{n-1}\) by spanning. The induced additive map on \(U T/U^{n-1}T\) kills \(U^2 T/U^{n-1}T\) by conjugation with the same \(\gamma\), since \(y\) is unchanged by that conjugation. Hence \(y=L\xi\) there, \(L=c I\) by the rectangle argument, with \(c=0\) unless \(s=\chi\). Now §58 applies on \(\Gamma_c\) using the higher (89) and (92). For clarity the line coefficient of \(y-c\xi\), after restoring the \(\xi\)-term as in (98), transforms under the arithmetic line group by \(s\chi\). It is constant under permutations of the three basepoint labels. Thus (99) still holds. If \(s=\chi\) the conclusion is the one in §58. Otherwise \(c=0\) and \(D_0\) is a sign-invariant degree-zero vector giving the torsion class in \(S_s\). The remaining inflated classes reduce to the original residual group by the same isolated controls. We have proved that every undetected class has zero current pairing.

### 63.3. Correcting the last scalar and retaining the first forms

Use the first round of §59 with (108), taking the bottom sign \(s\chi=\chi^{n-1}\). This gives a global \(X_n^0\) Kummer except for the active probes \(p\), with inertia in \(U^{n-1}\langle z_p\rangle\) there. By (86), all that is now needed at each such prime is a single scalar condition on the projection of the last Frobenius value to the period quotient. Indeed the lower conditions hold by (108), the toric lattice is saturated, and the bottom map to the reduced period quotient has kernel \(z_p^\perp\). Thus adding \(U^{n-1}H a\) for a scalar cocycle of sign \(s\chi\) unramified at all these probes changes that condition by an invertible multiple of \(a(\mathrm{Fr}_p)\). Prescribe this value to make the lift Kummer there.

At the same time take the original first Selmer bases in both signs as witnesses for the inflated comparisons of §62.5. Correct their scalar Frobenius readings at the probes by (107). We need no witnesses ramified there because the inflated radical property already holds. Solve all these scalar problems by the split-prime argument of §62.4 with the representation and affine data of \(X_n^0\) now in the splitting list. The opposite scalar tests factoring through that list are all unramified at the active probes. To see this, the only listed data ramified there are the last coordinates of \(X_n^0\). On \(K_n\) its additive image fills \(U T/U^nT\) by precisely the commutator argument above. In particular one can take \(x\in K_n\) with reading in \(U^{n-2}T/U^n T\) of arbitrary leading vector. The commutator \([\gamma,x]\) gives the pure last coordinate of that vector. It fixes the other data listed in §62.4, since the first cocycles and two-digit lifts of inflations are additive on \(\Gamma_c\), and \(x\) fixes (89). Thus these last-coordinate translations cannot be read by a scalar dual character on \(\Gamma_c\), as required.

At the new scalar primes use the invariant direction \(H\). The marked cocycle before correction is zero there and the correction lies entirely in the bottom toric line. All the ordinary first witnesses satisfy the same check as in §62.4. Take \(L\) killing these finite data, the ordinary lifts being compared and all scalar corrections. Its degree is bounded before the prime choices at this one step, since the old spaces and the finite level are fixed. At an active probe the inertia in the marked lift remains nonzero. At an active scalar prime some scalar has nonzero inertia. Thus the norm construction works as in §60. The ordinary residual packets kill all introduced inertia since it is confined to exponent-three layers. On the new member we have the marked Selmer lift through \(U^n\), and the earlier cochains through \(U^{n-1}\) are exactly the restrictions of the chosen ones.

Finally the ordinary two-digit comparisons against all old first witnesses are unchanged up to the degree factor by §62.5. At the probes the witnesses are unramified, at the invariant-direction primes the compared ordinary lifts are zero, and at the other places the same old terms or unramified checks apply. Thus no new inflated radical appears. This completes the induction. The construction has no need to guess the new class group or the unramified first classes in advance.

A second approach to this lifting conclusion is in [toric-CI, §§8–10](toric-CI.md). In §§61–63 here the isotropic **invariant** direction \(H\) is used to solve all scalar equations by elementary first-cohomology tests. No symbolic control of the Frobenius of a cocycle at its own new ramified prime is needed. Neither method alone converts a sequence of increasing depths on varying fields and pencils into a genuine mark.

## 64. A candidate stopping argument on the binary orders

This and the following sections are a separate argument **for audit**. They use the untwisted two-digit construction in [e8-initial §§13–19](e8-initial.md), the isolated inertia geometry and [e8-parity §9](e8-parity.md), the regular scalar sources and paired-prime lemma of [e8-stop §§2–6](e8-stop.md), and the binary order and final norm criterion in [conductor_three §27.1](conductor_three.md). They use finiteness of the three-primary Tate–Shafarevich groups of the varieties in question, as asserted by the supplied BSD manuscript (earlier note `7.tex`). They do not use the depth construction in §§54–63 or a uniform bound on any Tate–Shafarevich group.

Work over a fixed signed field \(k\), \(K=k(\zeta_3)\ne k\), retaining the independent \(S_3\) of basepoint labels. We will work on **one** ordinary pencil. For linear algebra we ordinarily use both signs together over \(K\). In the prime selection we use the signed descent to \(k\). Write \(O=\mathbf Z_3[\zeta_3]\), \(\lambda=U\), \(\sigma=-(1+U)/2\), and \(\chi\) for the cyclotomic sign. Thus \(\lambda^2=-3\), \(\sigma=1+\lambda\bmod\lambda^2\). All first and second digits use the conventions of e8-stop. Write \(M=A[\lambda]\), \(\beta\) for its nonsingular symmetric form, scaled to the residual intersection form, \(H=H_X\), and
\[
                  T=M^{G_K},\qquad b=\dim_{\mathbf F_3} T.
\]
Here \(T\) denotes a residual space, not a Tate lattice.

Assume initially the untwisted first mark \(\eta\) is nonzero and in the radical of the first pairing, and the old \(O\)-rank over \(K\) is odd. The argument seeks an actual first mark on the **original** variety. It proceeds by constructing successive scalar characters \(a_1,a_2,\ldots\) in \(H^1(k,\mathbf F_3(\chi))\), with distinct batches of ramification at good primes split in the residual field off three. Each is locally zero at all other supports and all original bad and designated places. All actual characters below are signed and the displayed splitting includes both orientations over \(K\). The following two sorts of orders will be kept.

* The full binary order on all \(d\) characters already chosen, with no scalar fixed.
* For each \(i\le d\), its positive chart, obtained by fixing the \(i\)-th scalar to be present, leaving the other \(d-1\) variables in the order.

The objective on each positive chart is an **actual point** whose projection at the zero setting of the remaining variables gives \(\eta\). The chart will have \(O\)-rank exactly its number of constituents. No point assertion is imposed on the full order. Two operations are needed. First a chart with the required primary radical bound remains good when one adds a binary variable. Second the scalar change creating the **new** positive chart can use the ordinary first-form stopping calculation on the original \(A\), extended linearly to the old binary order.

The essential extra preparation is a collection of original simple meridians with a linear constraint on their inertia readings. Retain a relaxed first Selmer group at these same places on every order. This makes the prescribed invertible matrices \(f(\mathrm{Fr})\) available even when the new first Selmer spaces have grown.

**Correction to the scope of this proposal.** There is a transverse correction in the attempted bound for adjoining a binary variable. A balanced insertion that changes the first Selmer group on all the old charts does not prove the bound. It can give extra first radicals, as explained in §67. The next sections establish the local formulas and the unbalanced transverse operation relevant to a different route to the desired bound.

## 65. The binary orders, local tests and pairings

Let \(D\) be the list of variables still free, \(d=|D|\). Use
\[
 R_D=O[t_i:i\in D]/(t_i^2-\lambda t_i),\qquad
 R=\overline R_D=R_D/\lambda,\quad s_D=\prod_{i\in D}t_i .
\]
Its involution negates all \(t_i\) and \(\lambda\). Write \(\ell_D\) for the coefficient of \(s_D\). On the original signed Tate lattice \(\mathcal T=T_3(A)\otimes\chi\), with the chosen prior scalar if any, tensor by \(R_D\), with action multiplying by \(\prod_i(1+u t_i)^{a_i(g)}\) after the semilinear action, \(u=(\sigma-1)/\lambda\). In particular on the two evaluations of \(t_i\) the factors for this variable are \(1,\sigma^{a_i(g)}\). Over \(K\) the \(t_i\) are endomorphisms. This is the actual lattice of an abelian variety \(B\), by [conductor_three §29.1](conductor_three.md). Equivalently use the sublattice of the product of constituent Tate lattices, containing a sufficiently large power of three times that product, and quotient the product by the corresponding finite subgroup after dividing lattices by that power. All evaluation, inclusion and multiplication maps used on these lattices are actual homomorphisms up to primes different from three. They are rational combinations of the projections and scalar endomorphisms and are integral on the indicated lattices. To check the latter assertion suffices for their realization, clear a power of three and factor the resulting homomorphism through multiplication by that power, since it kills the full kernel by the lattice condition.

Use the first space \(S(B)\) over \(K\), with module \(N=M\otimes R\). Over \(K\) the \(M\) in this notation need not include the scalar fixed before tensoring, since such a scalar has trivial first action. At every step the residual splitting group over \(K\) contains independent translations by the scalar characters, acting by the \(1+t_i\). Their common invariants are \(M\otimes s_D\). The full invariant subspace is \(T\otimes s_D\). If the old first matrix is invertible at a place where all these characters split and \(M\) is trivial, there is no nonzero invariant lift of these vectors to two layers. Thus the rational three-primary torsion then consists exactly of these invariants and its first Kummer space \(T(B)\) has dimension \(b\).

We need perfect duality over \(K\), without a positivity condition. Use the original polarization and the form
\[
                (x,y)\longmapsto\ell_D(x\bar y)
                    \quad\text{on }R_D .                            \tag{109}
\]
It is nonsingular integrally, by tensoring the single-variable matrices. It is Hermitian or skew Hermitian according to the parity of \(d\). It is invariant under all the translations. Explicitly, after inverting three it is diagonal on the constituents with coefficients \(\pm\lambda^{-d}\), by the alternating difference formula. Thus it gives a rational homomorphism \(B\to B^\vee\) over \(K\) using the original polarizations, integral and invertible at three by the lattice pairing. Here one uses the \(O\)-adjoint rule on the original polarization. In coordinates the Tate pairing is the sum of the original pairings of the coordinate vectors with the matrix entries of (109) acting in the corresponding slot. This identifies the first local conditions with their own orthogonal complements by Kummer duality. The residual pairing \(\beta_D\) uses \(\beta\) and reduction of (109) up to a fixed nonzero normalization. The first Cassels–Tate form \(C_B\) on \(S(B)\) is the pairing on the first kernels in the three-primary groups using this isomorphism at three. It is symmetric or alternating up to the corresponding transpose sign, and has the rule
\[
                 C_B(r x,y)= C_B(x,\bar r y)\quad(r\in R).
\]
Its radical is the image of the two-layer Selmer group, by the adjoint-isogeny argument of e8-stop §2. It contains \(T(B)\) and all genuine first classes. Under the finite-group assumption a radical modulo \(T(B)\) of dimension equal to \(\operatorname{rank}_O B(K)\) consists entirely of point classes.

The map from the zero vertex to \(B\) given by multiplication by \(\prod_i(\lambda-t_i)\), and projection to the zero vertex, are adjoints up to sign for (109). Indeed multiplying by \(\lambda-t_i\) kills \(t_i\), and applying the top coefficient in this variable gives minus evaluation at zero. By Cassels–Tate naturality, for \(x,y\in S(B)\), with \(\pi_0\) projection onto this vertex,
\[
            C_B(s_D x,y)=\pm C_{\mathrm{vertex}}(\pi_0 x,\pi_0 y). \tag{110}
\]
The identity also holds one variable at a time, using the two orders on either side. The scalar signs in (109)–(110) are immaterial for the dimension arguments.

### 65.1. One variable at its own ramification

Take \(i\in D\), \(D'=D-\{i\}\), \(R'=\overline R_{D'}\), \(t=t_i\), \(N'=M\otimes R'\), and write \(B'\) for the zero setting of this one variable. Let \(Q_i\) be the places of \(K\) supporting \(a_i\). At these primes all other scalar characters are locally zero, the residual action on \(M\) is trivial and
\[
          F=\mathrm{Fr},\quad a_i(F)=0,\quad
          \rho_{\mathcal T}(F)=1+\lambda B_q\bmod\lambda^2,
                               \qquad B_q\text{ invertible}.        \tag{111}
\]
Normalize the tame generator by \(a_i(\tau)=1\). The action on the new first module \(N'[t]/t^2\) has \(F=1,\ \tau=1+t\). Its first Kummer condition is precisely unramified. In fact the primary torsion fixed by Frobenius alone is the first kernel by invertibility in (111), since \(F\) has scalar exponent zero and acts as before on both old copies in the monomial basis. Imposing inertia leaves \(t N'\). All local first Kummer classes come from primary torsion. The divisions of those vectors have Frobenius value \(tB_q m\) and inertia value in \(tN'\), the latter being a local coboundary. This fills the unramified space. In particular all local first classes on \(N'\) map into this condition by multiplication by \(t\). Projection from the first Kummer space under evaluation at zero is zero, even literally on the two tame readings. At other places the old Kummer conditions split in monomial coordinates when the new scalar is locally trivial. At a further place of good unramified data they are unramified conditions.

Write \(U(B')\) for the old first group with no restrictions at \(Q_i\). For \(x,y\in U(B')\) use \(r_q(x)=x(\tau)\), \(v_q(x)=x(F)\). Then, up to a common unit and with the local invariant weights \(c_q\) from the chosen tame generators,
\[
 C_B(t x,t y)=
   \pm\sum_{q\in Q_i} c_q\big(
       \beta_{D'}(B_q r_q(x),r_q(y))-
                      \beta_{D'}(r_q(x),v_q(y))\big).               \tag{112}
\]
Indeed lift \(t x\) as a cochain through two layers by multiplying a lift of \(x\) by \(t-\lambda\). This uses the old action since \(t(t-\lambda)=0\). Its differential in the bottom layer pairs identically to zero with \(t y\), since \(t^2=0\) in the residual order. Take zero primitive. Off \(Q_i\) lift locally by the old Kummer choice times \(t-\lambda\), giving zero in the pairing. At \(q\) split \(x\) into its unramified part and \(a_i\,r_q(x)\). The unramified part lifts by the same procedure. For the second use the local coboundary of \(u^{-1}\widetilde r_q(x)\) in the two-layer module. Its inertia value reduces to \(t r_q(x)\). The discrepancy of this local lift minus the cochain lift, in the bottom digit modulo \(t\), has Frobenius value \(B_q r_q(x)\) and inertia value \(r_q(x)\). The latter comes from the constant coefficient \(-\lambda r_q(x)\) of the cochain lift on inertia. Pairing with \(t y\) gives (112). In particular a test with \(v_q(y)=0\) for all \(q\in Q_i\) has only the first term. By global reciprocity the second sum can also be calculated with the Frobenius readings of \(x\) and inertia readings of \(y\). This step uses Kummer orthogonality away from \(Q_i\).

## 66. The unbalanced transverse operation on binary orders

Here is the analogue of [e8-affine §16](e8-affine.md). In particular it gives the **entire** transverse residue space on \(R'\) in (112) apart from the old torsion conditions on the augmentations. It is a one-scalar operation with explicit hypotheses. Neither a minimal first radical nor its preservation on all the previous charts follows just from this operation.

### 66.1. Hypotheses and conclusion

Use the field \(L/K\) of the \(d\) scalar characters, \(H_1=\operatorname{Gal}(L/K)=\mathbf F_3^d\), independent of the residual field \(L_0\) over \(K\), with inversion descent. In this section \(H_1\) is a finite group, unrelated to the homology notation in §54. Each batch \(Q_i\) is nonempty. As above all old scalar support lies over primes of \(k\) split in \(L_0\supset K\), good for the original \(A\) away from three. Each has decomposition in \(H_1\) equal to the \(i\)-th inertia group, and we have (111). Assume these primes also split in \(\mu_9\).

Suppose \(z+\lambda\Xi\) is a two-layer Selmer lift on the order, \(\operatorname{aug}(z)=\eta\), with \(z\) locally **zero in cohomology** on the whole old support \(Q\), and \(\eta|_{G_L}\ne0\) in cohomology. Use the field \(E\) killing \(L,L_0,z\), meaning the Galois extension given by these finite data. Assume \(f=(\rho_{\mathcal T}-1)/\lambda\bmod\lambda\) on \(G_E\) contains invertible matrices generating the full matrix algebra. Impose the same after adjoining \(\mu_9\) if required at the next support. At old support \(E/L\) splits locally, since after restriction to \(G_L\) the local residual system is trivial there. In particular the local extensions over \(K\) at old support are totally ramified cubic. The first matrices \(B_q\) are unchanged on choosing other Frobenius lifts over this cubic, since the original \(A\) is good there.

One can make a further scalar change, supported at new primes split in \(E\) and locally trivial at the old controls and \(Q\), retaining \(z\) and a two-layer lift of it on the new scalar. On this changed order, for **every** \(i\), every array
\[
        m_q\in M\otimes R'\quad(q\in Q_i),\qquad
        \sum_{q\in Q_i} c_q\,\beta(B_q v,\operatorname{aug}m_q)=0
                                       \quad(v\in T)                \tag{113}
\]
is realized by some \(y\in U(B')\) with
\[
                     v_q(y)=0,\qquad r_q(y)=m_q .
\]
The same construction over the augmentation vertex gives all transverse \(M\)-valued arrays on **all** batches subject to the single analogous set of \(b\) equations summed over \(Q\). In particular for any relaxed class there the Frobenius readings on \(Q\) have the form \((B_q v)_q\) for one common \(v\in T\), by reciprocity.

The necessity of (113) follows by pairing against the old first torsion Kummers for \(s_{D'}v\). They are unramified with Frobenius \(s_{D'}B_qv\), and the top-coefficient pairing with \(s_{D'}\) reads precisely the augmentation up to a common unit. These are exactly \(b\) independent conditions, since even one \(B_q\) is invertible.

### 66.2. The indicator algebra

Use [e8-affine §§16.1–2](e8-affine.md) with the same scalar source, references and translated copies indexed by \(h\in H_1\). These are constructions on the finite field \(E\) and the scalar characters there. In particular the protected old column at \(q\) over \(E\) is pure ramified, dual to the chosen Frobenius, and all its translates are orthogonal. At an old support prime conjugating the Frobenius by inertia changes it by a power divisible by nine of the downstairs tame generator, a cube of an upstairs one. This is the use of \(\mu_9\). The auxiliary columns are chosen zero at \(Q\). The paired-prime construction has supported indicators \(I_o\) for the old columns, auxiliary indicators \(I_a\), isotropic dual indicators \(I'\) and balanced internal space \(V\). The coordinates of \(I'\) are the type totals.

For clarity, the operator argument on the binary coefficient ring is as follows. Write
\[
               [h]=\prod_i(1+t_i)^{h_i}\in R .
\]
These units span \(R\), since \([e_i]-1=t_i\). They are the images of the ordinary group basis, but the top element \(s_D\) is **not** the image of the ordinary group norm when \(d>0\). Use \(s_D\) throughout the socle calculation. Every nonzero ideal contains \(s_D\), as seen by multiplying by the complementary monomial to any inclusion-minimal support term. The top-coefficient perfect pairing makes \(R\) injective over itself. Indeed \(R\) identifies as an \(R\)-module with its linear dual, so extending \(R\)-linear maps into \(R\) reduces to extension of scalar functionals.

On the two signs of \(N\) put
\[
            (u_1,u_2)=(x_++x_-,\,\overline{x_+-x_-}),\qquad
            J(u_1,u_2)=(\bar u_2,\bar u_1).
\]
The bar acts on the ring coefficients. A positive group element has actions \(\rho(g)[a_g]\), \(\rho(g)[-a_g]\); an element of negative sign with zero \(H_1\) coordinate swaps the slots and acts on both by its residual matrix \(c\). One does not need \(c^2=1\) on all of \(M\). It suffices that \(c^2\) fixes \(T\), automatic since the square is positive. First-matrix letters act identically on both slots. Use as scalar pairing the **difference** between the two slot pairings \(\beta_D\). It can be alternating for odd \(d\). The operator adjoint remains \(g^\dagger=\chi(g)g^{-1}\), and the matrix letters remain self-adjoint. This follows from translation invariance of (109), orthogonality of \(c\), and the slot exchange. The generated algebra consists of all \(R\)-linear maps commuting with \(J\), since it includes all \(\operatorname{diag}(P,\bar P)\) by matrix generation and the spanning unit translations, together with a slot exchange.

On the indicators set \(e(v)=(v,-c v)\) repeated identically, \(F\) the diagonal of reference first matrices. The raw difference rows on the indicator columns and the affine argument \(w\in R\) act by
\[
       (x,w)\longmapsto
        \widehat\rho(g)x_i-\chi(g)x_j+
                   w\chi(g)(z_g,-\bar z_g)
       \qquad(i,j,g\text{ arbitrary}).                              \tag{114}
\]
Use \(w\mapsto-\bar w\) for the involution. The common kernel consists exactly of \((s_D e(v),0)\), \(v\in T\). The identity makes the indicator inputs equal. The positive equations in the first slot would make \(w z\) a coboundary. If \(w\ne0\) then \(s_D z=s_D\eta\) would be one. On \(G_L\) this contradicts the nonzero class of \(\eta\) by taking the top coefficient, since the translations are trivial there. With \(w=0\), the translation invariants are \(s_D M\) in each slot, the positive invariants there are \(s_D T\), and the negative equation gives the indicated graph.

Consequently any \(R\)-linear \(J\)-equivariant operator \(A_0\) with \(A_0 s_D e(v)=F s_D e(v)\) may be used for the indicator response, along with arbitrary negative affine translation on \(I\). Indeed factor \(F-A_0\) and the requested affine column together through (114), extend by injectivity and average by the involution. Use the word realization of §16.2 there. In bilinear scalar coordinates take internal blocks with opposite hyperbolic halves, upper triangular cross block having invertible matrix letters on the diagonal and raw group letters on its superdiagonal. Its inverse gives products of inverse matrix letters interleaved with group letters. Such words suffice by finite multiplicative order. Join the first endpoint to (114) and the second to the desired output, including the reverse adjoints. The hyperbolic inverse eliminates these slots to give
\[
                         A_0,\quad A_0^\dagger
\]
on \(I,I'\), with no off-diagonal blocks. This calculation uses only the operator adjoint rule, also for odd \(d\). Only (114) acts from the scalar column or the affine translations, so the new scalar has zero designated Frobenius readings and the marked second-layer equations can be solved with balanced centres by prescribing the effective affine column to match \(\Xi\). The type counts divisible by three and the paired-prime antidiagonal completion are as in the cited argument. The scalar is locally zero at all protected places.

### 66.3. Supplying every transverse array

Take \(A_0=F\) on \(I_a\), and \(A_0=F\pi_T\) on \(I_o\) where \(\pi_T\) projects onto the free \(R\)-span of the repeated \(e(v)\), \(v\in T\). This span is stable under \(J\) since \(c^2\) fixes \(T\). Take a projection on constant coefficients and average. The kernel on dual indicators consists of sums \(m_{j,1},m_{j,2}\) supported at old slots, satisfying precisely
\[
        \sum_{j\in I_o}
        \big(\beta(B_j v,m_{j,1})+\beta(B_j c v,m_{j,2})\big)=0
                              \quad\text{in }R,\quad v\in T .       \tag{115}
\]
Here extend \(\beta\) linearly to ring coefficients. The two plus signs result from the difference pairing and the negative slot of \(e(v)\). Testing against all ring multiples and using the perfect top pairing gives the full ring equation. In particular, on **constant-coefficient** inputs this is at most \(b\) scalar equations.

Use zero \(I\)-input, such an \(I'\)-input and the prescribed internal completion. Project the regular sources against these inputs. As in §16.3 there, this gives a cocycle with coefficients \(N\), Kummer at all new primes by the homogeneous equations and zero locally at all protected places outside \(Q\). At an old support prime of batch \(i\), the local class has Frobenius zero. Its inertia in the first orientation modulo \(t_iR\) is, up to a fixed unit of normalization,
\[
                    \sum_{h\in H_1} [h]\,m_{q,h,1}
                                         \pmod{t_iR}.             \tag{116}
\]
The other orientation uses the inverse translates and the corresponding transported frame. To verify this directly, the scalar source at this old place upstairs is pure ramified on \(\tau^3\) and zero on the chosen Frobenius. In local corestriction use \(1,\tau,\tau^2\) as representatives. On \(\tau\) just the wraparound term survives, contributing the one coefficient modulo \(\tau-1=t_i\). The conjugate Frobenius readings remain zero by the ninth-root condition. Transporting the upstairs place through a translation multiplies the coefficient by \([h]\) up to the choice of inverse indexing. This is also the projection of the full ordinary regular formula. In the two orientations the signed linear combination permits independent coefficient inputs.

Use only the indicator types of the single batch \(i\) and constant-coefficient inputs. Before (115), (116) projects surjectively to all the desired arrays on \(R'\), since the \([h]\) span \(R'\) modulo \(t_i\). Imposing (115) costs at most \(b\) dimensions, so by necessity proved after (113) this gives exactly (113). Project the cocycle by setting \(t_i=0\). This is a genuine homomorphism of the orders and sends first Kummer classes to first Kummer classes. The other old batches have zero localization, so the image is the required \(y\) on \(B'\). In particular \(t_i y\) belongs to \(S(B)\). Augmenting instead and allowing all old slots proves the simultaneous assertion on the vertex by precisely the same argument. This proves §66.1.

### 66.4. Sign and dual conventions

One should distinguish the ring-valued adjoint dual from the scalar linear dual in odd numbers of variables. Write \(\beta\) bilinearly on ring vectors and use
\[
 Q_R(x,y)=\beta(x_1,\bar y_1)-\beta(x_2,\bar y_2).
\]
This is a perfect Hermitian pairing with \(Q_R(Jx,Jy)=-\overline{Q_R(x,y)}\) for **every** \(d\). The adjoint dual has the opposite semilinear sign, with involution \(f\mapsto-\overline{f\circ J}\) on linear rows. In particular adjoints and orthogonals of direct summands can be calculated before projecting from the full ternary ring. Scalar extraction by \(\ell_D\) changes the sign multiplier to \((-1)^{d+1}\). Consequently the scalar pairing pairs **same** signs if \(d\) is odd, opposite signs if \(d\) is even. Its transpose sign is \((-1)^d\). These changes do not change the adjoint rule or the kernel of a map. In the torsion coordinate \(J e(v)=e(-cv)\), while \(J(s_D e(v))=(-1)^d s_D e(-cv)\).

To check the second slot concretely, take the second local Frobenius and tame generators to be \(c F c^{-1}\) and \(c\tau^{-1}c^{-1}\) respectively, writing \(c\) also for a lift of negative sign with zero old scalar coordinates. Thus \(a_i(\tau)=1\) in both places. The actual second Frobenius reading of the sum of the signed cocycles is \(c u_2\) in the notation of §66.2. For inertia it is \(-c u_2\) modulo \(t_i\). Indeed the coefficient bar has already been included in the definition of \(u_2\), and the second tame loop has the inverse orientation. Frobenius has trivial residual action and the inertia coboundary vanishes modulo \(t_i\). The first matrix on the second side is \(-c B c^{-1}\). Pairing its value on a torsion parameter \(v\) against \(-c m_2\) gives \(+\beta(Bcv,m_2)\), using \(c^{-1}v=cv\). This explains both signs in (115). With other choices of local roots one transports the local invariant weights as well.

### 66.5. Carrying out the transverse corrections with a binary mark only

In the setting of [e8-affine §§17–19](e8-affine.md), including its two orthogonality and primitive-sum assumptions, one can handle the loss of the \(t_i e_i\) row readings in the binary analogue of §19.1 there. Use the **full ternary presentation** of §17.2 for the transverse problem before reduction to \(R\). This is possible for the same characters and the same first virtual probe conditions, lifting the free test summands equivariantly. In fact the first summands are chosen by splitting residual spaces and can already be chosen on the full ring. There is no need for a ternary mark in this step.

Normalize the full \(\Delta\) as in (18.3) there, and use a lift of the binary cycle for the column of the mark. The congruence (18.4) and the pure cyclic vanishing (18.5) use just the initial hypotheses and the indicated columns of \(\Delta\). They require no ternary lift of the marked cycle. Apply the relation-row factorization of §19.2 there to the blocks indexed by the other inflations and the \(T\)-slots. The identities involving \(\Delta\) use only the \(T\)-columns and their adjoints. Project to \(R\). The row and column of the mark now vanish. Of the relation generators \(t_i e_j-t_j e_i\) and \(t_i^2 e_i\) only the former survive, and the linear tests of §19.1 there supply them under the same full-probe hypotheses. More precisely one can regard the required row module as the submodule generated by these projected rows. Binary rows at split tests are reductions of the ternary evaluations, hence belong to this submodule after deleting the mark and including the ordinary \(\mathfrak m\)-rows on the other inflations. The projected relation generators have independent linear terms. Thus the indicated linear tests suffice by Nakayama. This avoids asserting that the entire binary relation module is generated by those rows. Since \(t_i^2=0\), \(t_i e_i\) would formally be a relation in that larger module but its cyclic inertia cube cannot detect such a coefficient. The adjoints here use \(Q_R\), as in §66.4.

## 67. Why adding a balanced batch on an existing chart needs an extra argument

This explains the correction in §64. Put \(A,B\) for the two vertices obtained by freezing a single variable \(t=t_i\), and \(U\) for their common relaxed space at \(Q_i\). Write \(S_A,S_B\subset U\) for the two first spaces. One cannot discard the second term in (112) for general members of \(U\). In fact the radical of (112) on \(U\) is exactly
\[
                              S_A+S_B.
\]
To see this use \(r(U)^\perp=v(S_A)\) by Poitou–Tate for relaxation. A member \(y\) of the radical satisfies \(v(y)-B r(y)=v(x)\) for some \(x\in S_A\), meaning \(y-x\in S_B\) by the new local graph. This gives both inclusions. In the actual lower space take the quotient by \(a_i H^0(K,N')\). The extra radical classes need to pair against the upper space. Fresh insertions producing additional first vectors for just one of the mates force an excess if the common true generators are retained. The complete dimension argument is in [e8-stop §26](e8-stop.md).

This obstruction concerns the operation of **extending** a previously stopped chart. It does not directly obstruct a new scalar change applied simultaneously to all vertices of a binary order, as in §66. In that case both mates in every edge are computed after this common scalar change. No independence of two changes with intersecting scalar supports follows from the argument.

## 68. Removing the pointwise orthogonality of torsion to residual inflations

The following variant of [e8-affine §18](e8-affine.md) allows \(\beta(v,\phi)\ne0\) on the positive Galois group, for \(v\in T\), \(\phi\in\Phi\). Its cost is a support condition on the original scalar batches. It applies to the nine-prime construction [conductor_three §30](conductor_three.md). I first give the criterion with its precise extra hypotheses.

Continue to assume \(\beta(T,T)=0\), and allow a fixed common system of first inflation representatives. Let \(S\) include the original local controls and all primes of their ramification, including that of the first system itself. Include the places over three and the infinite places. Enlarge it by finitely many good primes so that \({\rm Cl}(\mathcal O_{K,S})=0\) and every everywhere unramified \(\mathbf F_3\)-character trivial at \(S\) is zero. This is possible by ideal generation and finiteness of the class group. The first inflations are locally zero on every \(Q_i\). Suppose that the old scalar characters \(a_i\) over \(K\) are locally zero on \(S\) and all other \(Q_j\), and unramified away from \(Q_i\). Keep (111) and the splitting of \(\mu_9\) at these supports.

For each \(v,\phi\) the function
\[
                     b(g)=\beta(v,\phi(g))\qquad(g\in G_K)
\]
is an additive character. It is independent of the representative of \(\phi\). Fix a basis for the span of these characters, identifying \(\mu_3\) with the trivial module over \(K\). Require the following conditions.

1. Keep the primitive sums of §18.1 there for \(\Phi\times\Phi\).
2. For each \(j,b\) choose a continuous cochain \(h_{j,b}\), unramified outside \(S\cup Q_j\), with \(d h_{j,b}=a_j\cup b\). For \(i>j\) require
\[
            L_{ij,b}=\sum_{q\in Q_i}{\rm inv}_q
                                  (a_i\cup h_{j,b})=0.                \tag{117}
\]
3. For each \(i\) require an ordinary character
\[
            A_i:G_K\longrightarrow\mathbf Z/9,\qquad A_i\bmod3=a_i,
                                                                         \tag{118}
\]
unramified outside \(Q_i\) and zero on \(S\).

The cochains in condition 2 exist. At every place at least one factor of the defining cup vanishes, or both factors are unramified away from three. Thus the global cup is zero by Brauer reciprocity with injective localization. To arrange the ramification condition, a primitive initially given on \(G_K\) is an additive character on inertia outside the listed places, with finite ramified support. Correct it by a Kummer character having the same valuations modulo three there, using the trivial class group of the ring of \(S\)-integers. The new primitive factors through the desired unramified quotient by the differential formula. The same argument gives primitives of \(a_i\cup a_j\), with allowed ramification \(S\cup Q_i\cup Q_j\). It applies to the inflation primitives in condition 1 as well, using Kummer orthogonality for the initial local classes.

### 68.1. The two vanishing assertions in the presentation

In (117) the same vanishing holds for **every** pair \(i,j\). Choose \(h_{i,j}\) with \(d h_{i,j}=a_i\cup a_j\) and with
\[
              h_{i,j}+h_{j,i}=-a_i a_j
\]
pointwise, taking \(-a_i^2/2\) on the diagonal. The two-cochain
\[
                   a_i\cup h_{j,b}+h_{i,j}\cup b
\]
is closed. Its local invariant sum away from \(S\) is \(L_{ij,b}\), since \(b\) is locally zero at all the scalar supports, and \(a_i\) is zero at the other supports. At \(S\) the first term vanishes. The second terms there cancel after exchanging \(i,j\). Brauer reciprocity gives \(L_{ij,b}+L_{ji,b}=0\), proving the assertion, including the diagonal.

Use the basis and normalized \(\Delta\) of (18.3) there. For (18.4), consider the linear coefficient of \(t_i\) against the residual classes. The inflation pairings vanish by condition 1, and pairings between \(a_jT\) classes by \(\beta(T,T)=0\). For the mixed pairing of \(a_j v\) with \(\phi\), use the primitive \(-a_i\cup h_{j,b}\) for the differential cup, up to an overall sign convention. Local corrections at the scalar supports pair to zero since \(\phi\) vanishes there. At \(S\) the scalar lifts are zero, and at unramified good places the locally chosen lifts are unramified. At the virtual tests and at the new split changes all residual classes used here vanish. Thus the only remaining sum is (117) up to sign, and it vanishes. Duality gives the reversed mixed pairing. This proves (18.4).

For (18.5), fix the single remaining variable \(t_i\) and put \(\sigma_i=1+t_i+t_i^2/2\). In the ternary residual quotient use the actual cocycle
\[
            g\longmapsto
           \sigma_i^{1/2}\!\left(\sum_{0\le n<A_i(g)}\sigma_i^n\right)v
                              \quad(v\in T).                         \tag{119}
\]
Here \(\sigma_i^{1/2}=\sigma_i^2\). The nine-term sum is zero since the characteristic is three and \(\sigma_i^3=1\), so (119) is well-defined and the crossed homomorphism identity follows by addition. Modulo \(t_i^2\) it is exactly \((a_i+t_i a_i^2/2)v\). This is the first lift of \(e_i(v)\) forced by \(\Delta\) in §18.3 there. At \(S\) the cocycle is zero, and away from the scalar supports and the virtual changes its good local values are unramified. At a scalar support use the transverse local lift with the given inertia and Frobenius zero. At \(Q_i\) its existence uses \(9\mid Nq-1\), and elsewhere the coefficient action on this cyclic quotient is trivial. The discrepancy is in \(t_i^2 T\). Thus it pairs to zero against every \(a_j T\) by isotropy, and against each inflation by residual splitting. At the new split changes and virtual tests the cocycle reduces to zero modulo \(t_i^2\), and the correction pairs trivially since every residual class being tested vanishes there. No global primitive is needed because (119) is closed. This proves (18.5) and hence permits the factorization of §§19 and 66.5 under the present hypotheses.

### 68.2. Realizing (117)–(118)

Suppose each \(Q_i\) consists of groups of nine identical oriented Frobenius references. This means that when constructing \(Q_i\), the prescribed finite extension recording those Frobenius elements over \(k\) can be enlarged to contain the following finite data over \(K\), including their conjugates over \(k\).

* Include the cochains in condition 1 and all \(h_{j,b}\) with \(j<i\).
* Include \(\mu_9\) and all classes of \(H^1(G_{K,S},\mu_9)\). The latter group is finite by Kummer theory and finiteness of the class group and finite generation of the group of \(S\)-units.

Take the same oriented residue on each group of nine and split \(\mu_9\). Conditions 1 and 2 follow immediately by summation. For (118) prescribe equal lifts in \(\mathbf Z/9\) of these residues on the nine primes, with the same compatible local orientations. Ask for zero at \(S\), unramified outside \(S\cup Q_i\) and arbitrary unramified changes at \(Q_i\). The local ramified characters exist since \(9\mid Nq-1\). The only Poitou–Tate obstruction is tested by \(H^1(G_{K,S},\mu_9)\), by unramified duality at \(Q_i\). Each test cancels over the nine by equality of its unramified readings. When \(K/k\) is quadratic, the cancellation takes place separately on each oriented half. This gives the global \(\mathbf Z/9\)-character. Its reduction equals \(a_i\), since the difference is everywhere unramified and zero at \(S\). No sign or mutual splitting at \(Q_j\) is required of the ninth-order lifts.

This applies when a batch is obtained by [conductor_three §30](conductor_three.md), with the base Frobenius chosen to split \(\mu_9\). The ingredients just listed are finite auxiliary readings in (111) there. Choose a single lift of the prescribed element on these data, and run that construction with the enlarged quotient. It gives exactly nine copies at the end. One needs the original existence of the Frobenius with the prescribed reading (111) there simultaneously with the \(\mu_9\) condition. No requirement is placed on its actual readings on the other added data. This argument does not assert that a preassigned scalar satisfies (118).

### 68.3. Removing isotropy from the same two coefficients

There is a direct strengthening in the nine-reference construction. Make the following additional choices during §68.2.

* For each \(i\), construct \(A_i\) zero also at \(Q_j\) for \(j<i\). For its Poitou–Tate test enlarge \(S\) by these earlier places before recording the finite ninth-order data for the batch. Average the resulting character into the signed part of \({\rm Gal}(K/k)\), using that two is invertible modulo nine and \(a_i\) is signed. Record this \(A_i\) in the auxiliary data of every subsequent batch. Thus
\[
        \sum_{q\in Q_j}{\rm inv}_q\big((A_i/3)\cup a_j\big)=0
                                                   \quad(i\ne j),     \tag{120}
\]
where \(A_i/3\) is only used locally on the indicated support, on which \(a_i=0\). For \(j>i\) this follows by nine equal Frobenius readings in each orientation.
* Choose the Frobenius lifts at \(Q_i\) with \(A_i(F_q)=0\), before using the transverse local conditions. This is possible by multiplying by a power of \(\tau_q^3\), since \(A_i(\tau_q)\) is a unit and \(a_i(F_q)=0\). The signed choice allows the conjugate convention of §66.4. Original unramified readings and the order-three quotient at these places are unchanged. The old mark, zero in local cohomology on \(Q_i\), remains zero on these Frobenius elements.
* For every earlier distinct pair \(i,j\) record \(h_{i,j}\) as in §68.1, including its conjugates, before choosing any later batch. This is possible since no future \(Q_l\) is involved in its definition.

For (18.4) the remaining linear term is tested on \(a_j v,a_l w\) in direction \(t_i\). If \(i=j\) there is already the global cocycle \((a_i+t_i a_i^2/2)v\) modulo \(t_i^2\), with admissible local conditions. If \(i\ne j\), take the global cocycle
\[
                         (a_j-t_i h_{i,j})v
\]
modulo \(t_i^2\). At the old scalar supports the ordinary local lift \(a_jv\) is permitted, since \(a_i\) and \(a_j\) have disjoint supports and vanish on one another's supports. At \(S\), and at the new and virtual changes, the residual testing class vanishes. At the other good places unramified lifting suffices. Thus the only remaining sum, up to sign and the factor \(\beta(v,w)\), is
\[
                    R(i,j,l)=\sum_{q\in Q_l}
                                {\rm inv}_q(h_{i,j}\cup a_l).
\]
Here \(h_{i,j}\) is additive at each scalar support for \(i\ne j\). No unramifiedness of this cochain at \(Q_i,Q_j\) is needed.

For distinct \(i,j,l\), the cochain
\[
                    h_{i,j}\cup a_l+a_i\cup h_{j,l}
\]
is closed. At \(S\) both terms vanish, and outside the three supports the other local invariants vanish. Reciprocity and skew-commutativity give \(R(i,j,l)=R(j,l,i)\). Rotate so the last index is the latest. Then ninefold repetition gives zero by the extra Frobenius data. If \(l=j\) the same closed cochain gives zero directly, since the second term vanishes at all scalar supports by \(h_{j,j}=-a_j^2/2\). If \(l=i\), at \(Q_i\) we have \(h_{j,i}=-h_{i,j}\), and reciprocity gives \(2R(i,j,i)=0\). This proves all the linear vanishings.

For (18.5) use (119). The Frobenius choice makes this cocycle transverse already at \(Q_i\). At any \(Q_j\), \(j\ne i\), it is \(t_i^2(A_i/3)v\), since \(1+\sigma_i+\sigma_i^2=t_i^2\). The discrepancy from the zero local lift therefore pairs to zero in the sum against \(a_jw\) by (120). All the other pairings vanish as before. This proves both assertions of §68.1 without either pointwise orthogonality assumption, for the stated nine-reference choices.

The conclusions here concern the presentation coefficients (18.4)–(18.5). The proof does not remove separate assumptions at other steps, such as full probes, the disjoint-translation conditions or the availability of the scalar transfer used for the initial batches.

### 68.4. Keeping the conditions after raw switches

The nine-reference convention can be imposed on [e8-affine §§16–21](e8-affine.md) and [conductor_three §34](conductor_three.md) in the following sense. Assume all fresh primes are residual split and split in \(\mu_9\), and that each fresh scalar vanishes at \(S\) and all earlier supports with all earlier scalars locally zero on the new support. Count each separate scalar change as a **new batch** in chronological order, even if it is going to be added to a previously used coordinate.

The finite extra Frobenius data of §§68.2–3 can be prescribed on each physical type of the split-prime construction without enlarging the group ring used in the switch. For each reference take its own values on these extra data or any lift extending already specified readings. This is a Chebotarev condition, and does not require splitting the character \(A_i\) at the new primes. The cochains and characters being recorded factor through finite Galois extensions unramified away from \(S\) and earlier supports. Hence in the off-diagonal prescriptions of [e8-stop §3](e8-stop.md) the correction by the earlier **fresh** tame inertia elements of this operation fixes all the extra data. This applies to the old-support types as well, where the Frobenius used for the reference may itself have been chosen using (118). The recording is on elements, including the chosen lifts, so the values are defined even for a ramified reference. The private changes in the references in that §3 are by inertia at good primes outside the ramification of these additional data. If an auxiliary reference is represented on an enlarged protected space and changed there, fix the final values on the additional data **after** this choice. No specified values across distinct types are required.

At the size choice of [e8-stop §5.1](e8-stop.md) take the number of pairs of each type a sufficiently large multiple of nine. The orthogonal complement then contains all the prescribed finite slots just as there. If a further diagonal completion is needed take the number of identical copies of each pair role sufficiently large and congruent to **one modulo nine**. This retains the original isometry modulo three and preserves the multiplicity modulo nine of each type. The actual physical count per type is twice its number of pairs, hence divisible by nine. The equal oriented scalar residues and equal auxiliary readings therefore give §§68.2–3 on these batches.

Finally aggregate batches into the current coordinates by addition. The supports of distinct batches are disjoint. Take the sums of the \(A_i\), the corresponding sums of the \(h_{i,b}\), and bilinear sums of the \(h_{i,j}\) for distinct coordinates. At any contributing support the other summands of \(A_i\) need only vanish modulo three, so one chooses \(F_q\) again to give zero for the **sum** in \(\mathbf Z/9\) by multiplying by \(\tau_q^3\). This leaves the other lifts unchanged there since they are unramified. It also leaves (117), (120) and the \(R\)-sums unchanged, since local cups depend only on the classes. These sums vanish by additivity on disjoint batches and the preceding argument with the chronological order, irrespective of the order of the aggregated coordinates. Thus the whole calculation (18.4)–(18.5) is available on the resulting projected charts. This addresses the auxiliary conditions only. Each switch still needs its own hypotheses on the mark, the first matrices and the common residual action.

## 69. A nested cyclic order with one primitive orientation

Here is a different induction from the one in §64. It keeps all the genuine earlier points automatically when the newest scalar changes. The induction requirements include a local and global compatibility of the **full first class** on the glued order.

Use the original signed system \(T\), its uniformizer \(\lambda\) and cubic unit \(\sigma\) as in §65. For each desired finite length consider signed cyclic characters to \(\mathbf Z/3^j\), compatible by projection. Require splitting at the fixed old controls and, outside them, ramification at good residual-split primes away from three with decomposition equal to inertia. Denote the character by \(\Theta_j\). Let \(x\) be its formal group generator, so the positive action uses multiplication by \(x^{\Theta_j}\), with inversion \(x\mapsto x^{-1}\) along the sign. Put
\[
  P_j(x)=\prod_{s=0}^{j-1}(x^{3^s}-\sigma),\quad
  e=3^j,\quad d=d_j=(e-1)/2,\quad
  B_j=O[x]/P_j,\qquad C_{j+1}=O[u]/(u^e-\sigma).
\]
Use \(B_j,C_{j+1}\) for the coefficient orders and occasionally their varieties by the lattice construction of §65. Thus the letter \(B\) here has a different meaning from a local first matrix. These coefficient systems are killed by no power of three. They are quotients of honest cyclic permutation lattices tensored with \(T\). All maps used below are integral at three, with the same realization as in §65. The orientation of \(\sigma\) is chosen only once.

Since \(P_j\) divides \(x^e-1\), we have the integral identity
\[
            B_{j+1}=B_j\times_{B_j/\lambda} C_{j+1}.             \tag{121}
\]
Indeed the intersection of the two kernel ideals in \(O[x]\) is their product by monicity and relative primality over the fraction field, and the quotient by their sum is \(B_j/(1-\sigma)\). Write \(t=(x-x^{-1})/2\), and likewise \(\pi=(u-u^{-1})/2\). Then \(\pi\) is a uniformizer of the latter DVR by Eisenstein at \(u-1\), and \(\lambda\) has valuation \(e\). The two residual quotients used in (121) both identify with \(\mathbf F_3[t]/t^d\), via \(u\mapsto x\), with their actions through \(\Theta_j\). The remaining quotient \(B_{j+1}/\lambda\) is \(\mathbf F_3[t]/t^{e+d}\). In particular changing just the top character by \(e\theta\), \(\theta\) signed cubic, leaves all the old twists through \(B_j\) unchanged.

### 69.1. The extra precision needed

Let \(P\) be an actual three-adic point of the old variety and \(X\) its integral Kummer cocycle with values in \(T\otimes B_j\). Suppose
\[
 Z\in Z^1(k,M\otimes B_{j+1}/\lambda),\qquad Z\bmod t^d=X\bmod\lambda
\]
literally. We use the signed convention here, or simply work over \(K\) for Kummer cocycles. The pair \((X,Z)\) determines a cocycle
\[
                      X'\in Z^1(k,T\otimes C_{j+1}/\pi^{e+d}).       \tag{122}
\]

In fact the map \(B_{j+1}\to B_j\times_{B_j/\lambda} (B_{j+1}/\lambda)\) given by the two projections is onto, by lifting the second component and correcting the first by a multiple of \(\lambda\). Its kernel is \(\lambda P_j(x) B_{j+1}\), since \(B_j\) is \(O\)-free. In \(C_{j+1}\) this kernel projects to \((\pi^{e+d})\), since each \(u^{3^s}-\sigma\) has valuation \(3^s\) for \(s<j\). This gives (122). Explicitly lift \(Z\) coefficientwise to a polynomial \(L(Z)\) and take
\[
             X'=L(Z)(u)+\lambda V(u),\quad
                  V(x)=(X-L(Z)(x))/\lambda \bmod \lambda
                                     \quad\text{on }B_j.
\]
For \(j\ge2\) the augmentation \(V(1)\) depends only on \(X(1)\bmod\lambda^2\) and the chosen constant lift of the mark, since \(P_j(1)\) is divisible by \(\lambda^2\). With compatible old \(X\) this second digit is fixed from the second stage on.

If (122) is the \(\pi^{e+d}\)-Kummer class of a genuine new primitive point, there is a genuine point on \(B_{j+1}\) giving \(Z\) and projecting to \(P\). Indeed choose an integral Kummer representative of the primitive point reducing literally to (122) by lifting a coboundary. The pair of integral cocycles agrees on \(B_j/\lambda\), hence is an integral cocycle on (121). It reduces to \(Z\), because choosing any lift of \((X,Z)\) and correcting the primitive component by \(\lambda P_j(u)\) does not affect its reduction.

The integral class on (121) maps to zero in the Tate module of the Weil–Châtelet group. Indeed it is Kummer after the isogeny to the product, and this Tate module has no torsion. Thus it is Kummer by the inverse limit Kummer sequence. Its old projection is \(P\) by the Kummer injection. Working over \(K\), one can finally take the sign projector if the prescribed classes have the corresponding symmetry.

This explains why matching just the first class through \(\pi^e\) is insufficient in this induction. The additional \(d\) digits guarantee agreement on the **glued** first class, including the part in \(t^e(\mathbf F_3[t]/t^{e+d})\) invisible on both component first projections. One also needs local control. For example if \(X\) and \(Z\) are both locally coboundaries, (122) can still involve incompatible local primitives.

### 69.2. The endpoint

An actual point on \(B_j\) giving a first class \(Z\) reducing to \(\eta\) at \(t=0\) yields an old Selmer lift through \(\lambda^j\) under the following sufficient local assumptions. Apply evaluation \(x=1\) into \(O/P_j(1)=O/\lambda^j\) to its integral Kummer class. At the split old controls evaluation is induced by an integral row after identifying the scalar factors with copies of the original system, so it is locally Kummer. At the other good unramified places the class is unramified. At every ramified good place suppose \(Z\) locally zero and the old first matrix \(B_q\) invertible, with Frobenius taken trivial on the scalar character. Then the local primary points are killed by \(\lambda\) since \(F-1\) is \(\lambda\) times an invertible matrix. Hence the given point is zero in the local completion, and the evaluated class is zero as well.

## 70. Residual cyclic transfer in the label module

For the next few sections work exclusively in characteristic three with the **label module**. The issue of compatibility of this construction with a primitive stopping switch on the larger module is separate.

Write \(P=\mathbf F_3^3\) with its permutation action by the three labels, \(p\) the first basis vector, \(D=\ker(\mathrm{sum}:P\to\mathbf F_3)\), \(H=(1,1,1)\), and \(\eta=d_{\rm coh}p\) with values in \(D\). Thus \(D\) denotes \(D_0\) of [conductor_three §28](conductor_three.md), of dimension two. Its dual is \(D^*=P/\langle H\rangle\). Write \(\omega:D\to D^*\) for the map from the symmetric dot product. It has rank one. We use the relations
\[
  H^0(S_3,D^*)=H^1(S_3,D^*)=0,\qquad
                {\rm Hom}_{S_3}(D,D^*)=\mathbf F_3\omega .         \tag{123}
\]
The cohomology follows from the permutation module and \(H^1(S_3,\mathbf F_3)=H^2(S_3,\mathbf F_3)=0\), by restricting to the normal cubic subgroup and applying inversion. For the Hom statement the invariant line in \(D\) must be killed and the quotient is the nontrivial sign line of the labels. This has a unique copy in \(D^*\).

Suppose the label \(S_3\) is independent of the other residual action and of the cyclotomic sign \(\chi\). Take a signed cyclic character \(\Theta\) of order \(e=3^j\), disjoint from the residual data over \(K\) and split at the old controls. Suppose given a signed lift \(\widehat\Theta\) of order \(3e\) split at these same places and unramified away from the old support. The initial case \(e=1\) allows the zero base lift before varying it.

Use \(R_m=\mathbf F_3[t]/t^m\), \(t=(x-x^{-1})/2\) for the indicated cyclic generator, \(m\le3e\). The action uses multiplication by \(x^{\widehat\Theta}\) and inversion on negative elements. Then \(t\) is anti-invariant under the involution on the coefficient ring, and \(t^e=(x^e-x^{-e})/2\). Put \(N=D\otimes R_e\) and identify its ordinary dual \(N^*\) with \(D^*\otimes R_e\) via \([t^{e-1}](u\bar v)\), inversion denoted by the bar. The \(\chi\) twist is written separately. Assume a first class
\[
                     z\in Z^1(k,N),\qquad z\bmod t=\eta .
\]
At the controls prescribe the transported distinguished representative using an invariant scalar section through \(R_{3e}\) of augmentation one, times \(\eta\), up to a coboundary. Here this includes the transport by a group element for a local trivialization of the character. At the old scalar support assume \(z\) is a coboundary, and require the same of the lift. Away from this fixed set require unramified classes, allowing new scalar supports where we again require local coboundaries. Include all old primes of ramification, all primes over three and the infinite places in the fixed set.

Let \(\Gamma_0\) denote the subgroup fixing the residual data, sign and \(\Theta\). We use
\[
                             z(\Gamma_0)=tN.                       \tag{124}
\]
For nontrivial \(\Theta\) this follows from one good residual-split prime with full inertia and the independent labels. Indeed on a generator of its inertia one can first subtract a coboundary so that the reading vanishes. Conjugating this generator by lifts of the labels with zero scalar component, then cancelling the generator, gives readings \((1-x^b)z(g)\) with \(b\) a unit and \(z(g)\bmod t=\eta(g)\).

For this last argument one may need a coboundary with nonzero augmentation. Then the values at zero are \(\eta(g)+(g-1)v\) for one common \(v\in D\). Their span under the labels is \(D\), because \(p+v\) has augmentation one, and the image of \((g-1)(p+v)\) in the quotient \(D/\langle H\rangle\) for a label three-cycle \(g\) is nonzero. The image in (124) is stable under translations by conjugation. Nakayama proves equality. When \(e=1\) (124) is empty of content.

### 70.1. The first extension through \(R_{2e}\)

We can vary \(\widehat\Theta\) by \(e\theta\) with a fresh signed cubic character \(\theta\) to lift \(z\) through \(D\otimes R_{2e}\) with the stated local conditions. Here the new support is split on the residual, current scalar and \(z\) data. At each new place it is totally ramified of degree three over the base local field. We use the split-prime input of [conductor_three §28.1](conductor_three.md) and explain the obstruction calculation.

For a cochain lift \(\widetilde z\) with the initial action, write \(d_{\rm coh}\widetilde z=t^e C\), \(C\in Z^2(k,N\chi)\). For the changed action a lift \(\widetilde z+t^e w\) must satisfy
\[
       d_{\rm coh}w=-C-\theta\cup z .
\]
Equivalently use the affine module
\[
         A=\chi(\mathbf F_3\oplus N),\qquad
         g(a,m)=\chi_g(a,\rho(g)m+a z_g)
\]
and solve for \(b=(\theta,\theta z-w)\) with \(d_A b=(0,C)\). The product \(\theta z\) here is pointwise. This follows by expanding the differential, using \(x^{e\theta}=1+t^e\theta\bmod t^{2e}\).

Take \(\widetilde z\) by a fixed coefficient section, mapping zero to zero. At the fixed places use the initial local lift with \(\theta=0\) in a trivialization. Such lifts exist by hypothesis. A preliminary global \(b_0\) exists by the strict obstruction test. Indeed any everywhere locally trivial test in \(H^1(k,\operatorname{Hom}(A,\mu_3))\) projects to such a class for \(N^*\), hence an inflation from the residual and scalar quotient by Chebotarev. This last \(H^1\) vanishes by (123) and the independent labels. Since the global and local inputs have scalar coordinate zero, the strict obstruction is zero.

At fresh places prescribe total inertia \(b(\tau)=(1,m)\) for any \(m\in N\), total Frobenius zero modulo this vector. These prescriptions give local coboundaries for the lifted \(z\). Indeed \(\widehat\Theta\) and \(z\) split there, so in the changed action the local cocycle has the form \(-t^e\theta m\), a coboundary. Allow the full finite quotient with \(\widehat\Theta\) as well as the residual and \(z\) fields for these splittings. In the test (102) of that §28.1 the Frobenius target for the difference is \(-b_0(g)\). Here one may use **every** element \(g\) of the splitting subgroup for this step. No matrix restriction is imposed in this assertion.

The invariant alternating forms on \(A\) with target \(\mu_3\) vanish. By (124) the restriction to the lower module vanishes on \(tN\) times \(N\), by applying a translation to a pair \((1,0),(0,m)\). On \(D\) no such alternating form is invariant under the labels, since its determinant is the label sign. The remaining cross functional vanishes by (123). Thus any vanishing combination of the fresh tests gives a dual cocycle \(y\) zero on the splitting subgroup, by varying \(m\).

Project \(y\) to \(s\) in \(H^1(k,N^*)\). Over the residual and \(\widehat\Theta\) kernel this is a linear function of \(z\). The image of \(z\) on that kernel is still \(tN\), by the same commutator argument proving (124). By conjugation the linear map is equivariant, so is induced by \(\omega\) times an \(R_e\)-linear map \((t)\to R_e\), by (123). Such a map is multiplication by a scalar of \(R_e\), since the image of \(t\) is killed by \(t^{e-1}\). Averaging under inversion gives an even multiplier \(d(t)\). Consequently
\[
                          s=d(t)\omega z
                       \quad\text{in cohomology},                   \tag{125}
\]
since the difference inflates from the residual and \(\widehat\Theta\) quotient, with zero first cohomology by (123).

The remaining test of the old local inputs against \(y\) is the obstruction to the indicated extension of \(z\) with fixed initial action against (125). Its vanishing follows from the self-pairing calculation below. The split-prime construction therefore supplies the first extension. The initial use of the linear annihilator and the final use of the paired-prime correction both permit zero Frobenius references on the fixed data, in place of the extra matrix restrictions in that construction. Equality of the prescribed local affine classes suffices, since a local affine coboundary changes the scalar by a local trivialization and changes the new residual lift by the corresponding transport and a coboundary.

### 70.2. A cochain identity

Here is the self-pairing calculation with the local terms included. Suppose \(W\) has a skew pairing into \(\mu_3\), including the possibility of a degenerate pairing, and \(I\subset W\) is totally isotropic. Let \(a\) be a global one-cochain with \(c=d_{\rm coh}a\) in \(I\), and take local lifts \(a+b_v\) closed, \(b_v\) in \(I\). Write cups with the pairing understood. Put
\[
   J(g,h)=\langle c(g,h),a(gh)\rangle,\qquad
                      H_a=(J+a\cup a)/2 .
\]
The differential of \(J\) is \(c\cup a+a\cup c\), by \(d_{\rm coh}c=0\), skew symmetry and isotropy of \(I\). Hence \(d_{\rm coh}H_a=c\cup a\). Locally
\[
           H_a+b_v\cup a\ \sim\ \tfrac12(a+b_v)\cup(a+b_v)         \tag{126}
\]
modulo coboundaries. Indeed the difference is minus one half the differential of \(g\mapsto\langle b_v(g),a(g)\rangle\). This proves the formula directly, with \(d_{\rm coh}b_v=-c\).

For (125) take \(W=D\otimes R_{2e}\), \(I=t^e W\), and pairing
\[
                    [t^{2e-1}]\,d(t)\,\beta_P(v,\bar w),
\]
where \(\beta_P\) is the permutation dot product, extended bilinearly. This is skew, with sign multiplier \(\chi\). Lift \(d(t)\) evenly. Then \(c\cup a\) in (126) is precisely the cup with the test (125) up to a common unit. The local right side of (126) vanishes in cohomology. At the controls the two coefficient factors give an even product times an even scalar, at the old supports the prescribed local lift is a coboundary, and elsewhere use unramified data. Thus the required obstruction pairing is zero.

## 71. The last residual obstruction and its canonical test

Retain a lift \(Z\) through \(D\otimes R_{2e}\), with cyclic character \(\Theta'\) of order \(3e\). Use \(S\) for the fixed controls and the old scalar supports. Use \(Q\) for the new supports at which the inertia has order three and the earlier character \(\Theta\) splits. Require at each ramified scalar place that the local cyclic character lifts to a character of three times its local order. For example take the residue cardinality congruent to one modulo that larger order. This condition can be arranged by recording roots of unity at the split primes of §70.1, and anticipating any desired fixed finite number of further levels on the earlier supports. In adding cyclotomic data to the splitting subgroup there, (123) still applies by independence of the labels. The commutator argument in (124) takes place in the further cyclotomic kernel, since the latter is abelian over \(k\).

Choose local extensions through \(D\otimes R_{3e}\) of the indicated shape. At \(S\) fix these, at \(Q\) require local coboundaries, and elsewhere take unramified lifts. The lift at \(Q\) may change by any inertia-only cocycle in the last layer \(N\). Indeed the full local inertia acts by \(x^{e b}\) with \(b\) a unit. Its difference from the identity generates \((t^e)\). Correcting a local primitive by \(t^e\) times an arbitrary vector gives exactly the entire last-layer inertia and zero Frobenius. The dual tests \(V\) for the last obstruction are therefore
\[
               v\in H^1(k,N^*\chi)
\]
unrestricted at \(S\), transverse at \(Q\) (Frobenius zero in this convention), unramified elsewhere. Write \(L_Z(v)\) for the obstruction pairing. Vanishing on all \(V\) gives the desired last lift by Poitou–Tate.

There is always a distinguished dual test, namely
\[
         v_Z=\left((Z-d_{\Theta'}p)/t\ \bmod t^e\right)
                        \bmod\langle H\rangle \quad\text{in }V.      \tag{127}
\]
The numerator is in \(P\otimes R_{2e}\) and vanishes modulo \(t\). Division by \(t\) introduces the sign. The quotient is a cocycle through \(R_{2e-1}\), by the same divisibility, so (127) is defined even at \(e=1\). Its local Frobenius at \(Q\) is zero, and at other good places it is unramified. One has
\[
                  L_Z\big(d(t)v_Z\big)=0
                     \qquad(d(t)\ \text{even}).                    \tag{128}
\]

To verify this choose a global cochain lifting \(Z\) to \(R_{3e}\). Its differential is \(t^{2e}\) times the last obstruction cocycle \(C\) with values in \(N\). Form the global cochain \(a\) of (127) before the two final reductions, now through \(P\chi\otimes R_{3e-1}\). Its differential is \(t^{2e-1}C\). The comparison with the divided local lifts has the same shift of powers. Use (126) with
\[
     W=P\chi\otimes R_{3e-1},\quad I=t^{2e-1} W,\quad
      \langle v,w\rangle=[t^{3e-2}]d(t)\,\beta_P(v,\bar w).
\]
The pairing is skew with sign multiplier \(\chi\), and its contraction against \(C\) uses exactly \(d(t)v_Z\) since \(C\) is \(D\)-valued.

At a split control the local divided lift is a coboundary in the permutation coefficients. In fact the lift through \(R_{3e}\) is \(d_{\Theta'}(c_v p+b_v)\), with \(c_v\) the invariant coefficient section of augmentation one and \(b_v\) in the label difference module. The reduction of the primitive \(c_v p+b_v-p\) is locally invariant, hence lifts to an invariant primitive via \(c_v\). Subtract that invariant before dividing by \(t\). At scalar ramification the divided local lift factors through the cyclic decomposition group, since the labels split and the undivided lift is a coboundary. The local right side of (126) vanishes here by the stipulated further cyclic lift. Indeed every two-class on a cyclic group with values in \(\mathbf F_3\) inflates to zero on the threefold cyclic extension of the group, as follows from its description by the power of a lift of a generator in a central extension. At all other places use unramified lifts. This proves (128).

In particular the obstruction vanishes on all \(d_-(t)\omega z\) for odd \(d_-\). In \(P/\langle H\rangle\) the class \(\omega z\) is exactly \(t v_Z\), by (127) with the coboundary of \(p\) removed. The product \(t d_-(t)\) is even.

## 72. Changing the last obstruction by a split affine operation

Use the setup of §§70–71. Keep \(z\) fixed. Let \(G\) be a finite quotient carrying all the data used, including \(\Theta'\), the coefficients, \(Z\) and the old test cocycles. Add further split primes using paired regular sources as in [e8-stop §3](e8-stop.md). At the old places the total regular source **with the type coordinates retained** is locally a coboundary, by type multiplicities. All fresh references split \(G\). Use orientations given by the common primitive root and include \(\mu_9\) so that the local condition of §71 holds. Use types \(i\) with an assigned vector \(m_i\in N\), and \(w_i=(1,m_i)\in A\).

Write \(C_{qr,g}\) for the raw matrix from the regular sources, with \(q,r\) physical indices. As usual \(C_{rq,g^{-1}}=\chi(g) C_{qr,g}\). Impose
\[
       \sum_{r,g} C_{qr,g}\,g w_{i(r)}=0
                                    \quad\text{for every }q.        \tag{129}
\]
Let \(K_{ij,g}\) denote its sums between types \(i,j\). The first lift \(Z\) can be transported to a new one \(Z'\) through \(R_{2e}\) with changed character \(\Theta'+e\theta\), where \(\theta\) is the scalar projection of these sources. The first norm \(z\) is unchanged. Every old dual test remains a test after this change, since it is locally zero at the new places. Up to a fixed nonzero orientation factor, the change of the last obstruction on an old test is
\[
               \mathcal T_v(K)=
    \sum_{i,j,g}K_{ij,g}\chi(g)
                 \langle v_g,\rho(g)m_j+z_g-m_i\rangle .            \tag{130}
\]
Here \(\rho\) is the action on \(N\), without the extra sign of the affine module.

### 72.1. Cochain comparison

Write \(r=t^e\) in this calculation only. Then \(r^3=0\). Lift the affine module to \(\widetilde A=\chi(\mathbf F_3\oplus D\otimes R_{2e})\) with affine term \(Z\) and the current coefficient action. Write \(B\) for the regular source in \(\Lambda=\oplus_i\mathbf F_3[G]\), summing within types. Its projection by \(e_{i,g}\mapsto g\widetilde w_i\) gives \((\theta,m')\) in \(\widetilde A\) for arbitrary lifts of \(w_i\). Write \(b=(\theta,m)\) for the projection to \(A\). Use
\[
       \delta((a,b_1),(c,b_2))=a b_2-c b_1
                    \quad\text{from }A\otimes A\text{ to }N.
\]
This is equivariant because the additional affine terms cancel. For a cochain lift \(\widetilde Z\) through the full \(R_{3e}\), set
\[
           \widetilde Z'_g=x^{e\theta_g}\widetilde Z_g
                            -r(1+r\theta_g/2)m'_g.                 \tag{131}
\]
If \(d\widetilde Z=r^2 C_Z\), then for the changed differential
\[
                d'\widetilde Z'=r^2\big(C_Z-\tfrac12
                                             \delta(b\cup b)\big). \tag{132}
\]
Indeed \(x^{e\theta}=1+r\theta+r^2\theta^2/2\), and
\(m'_{gh}=m'_g+\chi_g g m'_h+\chi_g\theta_h Z_g\), writing \(g m'_h\) for the unsigned coefficient action. In (132) the extra coefficient at \(g,h\) is
\[
         \tfrac12\big(\chi_g\theta_h m_g
                    -\theta_g\chi_g g m_h-\theta_g\chi_g\theta_h z_g\big).
\]

Thus \(Z'=\widetilde Z'\bmod r^2\) is closed. At a new prime the old local readings vanish through \(R_{2e}\). The projection \(b\) reads precisely \(w_i\) on inertia and zero on the selected Frobenius by (129). Therefore \(Z'\) is locally the coboundary of \(-m_i\), using any lift to the \(R_{2e}\) coefficients. There is no claim that \(\widetilde Z'\) has zero Frobenius there.

At an old place put \(B=d y\), projecting \(y\) to \((c,n')\) on \(\widetilde A\) and \((c,n)\) on \(A\). Then (131) agrees with
\[
   x^{-ec}\widetilde Z + d'\big(-r(1-rc/2)n'\big)
                           -\tfrac12 r^2\delta((c,n),b).            \tag{133}
\]
This follows by substituting \(\theta_g=\chi_g c-c\) and \(m'_g=\chi_g g n'-n'+\chi_g c Z_g\). In particular, modulo \(r^2\) it is the transported old lift up to a coboundary. Transport the chosen full local lift by the first two terms of (133). Its last discrepancy, local lift minus global cochain, differs from the old discrepancy by \(+\delta((c,n),b)/2\).

For completeness, on the old controls this statement gives the transported local representatives of §70. On passing to the next step one keeps the signed local trivialization so obtained. At a scalar support split in the sign, a coboundary of the signed character is literally zero.

For \(v\) in the old dual space use the row
\[
 h(e_{i,g},e_{j,l})=-\langle v_g,\delta(gw_i,lw_j)\rangle
                     \quad\text{on }\Lambda\otimes\Lambda .
\]
Its differential is the contraction of \(v\) against the projection by \(\delta\), by the cocycle law of \(v\). The change in the global primitive of the contracted differential in (132) may therefore be taken as \(-\tfrac12(B\cup B)\cup h\). At an old place this cancels the extra local discrepancy of (133), by taking the differential of \((y\cup B)\cup h\). At a fresh place the local test \(v\) vanishes literally. The only contribution is the primitive, evaluated by the two local readings of \(B\). They are \(e_{i,1}\) on inertia and \(\sum_{r,g} C_{qr,g}e_{i(r),g}\) on Frobenius. The rows of \(h\) with first coordinate \(e_{i,1}\) vanish. The reversed slot evaluates against
\[
                      \delta(gw_j,w_i)
                      =\chi(g)(m_i-\rho(g)m_j-z_g).
\]
All other places are unramified. This proves (130).

### 72.2. The annihilator of the linear change

Use enough types to include all \(m_i\in N\). Allow every raw \(K\) satisfying \(K=K^\#\) and \(K_A w=0\), where the latter is (129) on type sums. Then the only old test classes annihilating all (130) are represented by
\[
                              d_-(t)\omega z
                                      \qquad(d_-\ \text{odd}).    \tag{134}
\]
Consequently \(K\) can be chosen to cancel the entire old obstruction by §71. Realizability with the required control of the **new** tests is addressed in §73.

Here is the linear proof. Write \(a_g m=\rho(g)m+z_g\). The functional in (130) is fixed by the dual \(\#\)-transpose, by the cocycle law. If it vanishes on the kernel of \(K\mapsto K_A w\) within the \(\#\)-symmetric subspace, it is the symmetrization of a linear combination of these rows. Absorbing the factor two and dividing by \(\chi_g\) gives
\[
   \langle v_g,a_g m_j-m_i\rangle=
      \alpha_i+\ell_i(a_g m_j)+
                    \chi_g\big(\alpha_j+\ell_j(a_{g^{-1}}m_i)\big)
\]
with linear rows \(\ell_i\) on \(N\). Taking \(g=1\) shows that
\[
         \alpha_i=-\ell_i(m_i),\qquad
                \ell_i=\ell_0+\Omega(m_i,-)
\]
for an alternating bilinear form \(\Omega\). Indeed take first equal indices, then an index with zero input, then all pairs. The residual condition
\((\ell_i-\ell_0)(m_j)=-(\ell_j-\ell_0)(m_i)\) gives the indicated bilinear form, including agreement on repeated types.

Taking \(m_j=0\) while varying \(m_i\) gives
\[
                   v_g=\ell_0-{}^g\ell_0+\Omega(z_g,-).
\]
The remaining identities say exactly
\(\Omega(\rho(g)x,\rho(g)y)=\chi_g\Omega(x,y)\).
By (123), the independent scalar translations and the description of \(N^*\), the map \(\Omega\) is \(\omega\) times a scalar in \(R_e\). Alternation forces the scalar odd. Conversely those choices satisfy the equations. This proves (134).

## 73. Eliminating the additional dual tests in §72

This section completes the residual \(R_e\)-to-\(R_{3e}\) step under the hypotheses of §70, using the split-prime and paired-prime inputs there. It does not yet impose the arithmetic first-pairing requirements on the primitive factor of §69. In the present argument fresh primes may be required to split extra abelian fields over \(k\), including the cyclotomic fields needed at later stages. We do **not** require a prescribed nonzero first matrix at those primes in this section.

### 73.1. Auxiliary transverse classes

After the first extension of §70.1 we can add two types of extra scalar supports by (131), with all \(m_i=0\), while retaining the local hypotheses through \(R_{2e}\). Use two sets of fresh split primes with reference the identity and protected scalar columns zero, each having paired multiplicity divisible by three. Use zero raw matrix on all pair-constant coordinates, which is available by [e8-stop §3](e8-stop.md). The auxiliaries here concern just the first extension, with no last-layer condition. The local inertia and Frobenius at both sets have readings
\[
          \Theta'(\tau)=e,\quad Z(\tau)=0,\qquad
             \Theta'(F)=0,\quad Z(F)=0
\]
in the new notation, by (131) and the type choices. Include these places in \(Q\).

For the first set and any \(m\in N\), project the regular sources for just that set to \(N\) by \(e_g\mapsto g m\) and sum. This gives a global cocycle \(x_m\) in \(N\), locally zero at \(S\), transverse at all \(Q\), unramified elsewhere, with inertia \(m\) at every member of the first set and zero at the second. Here and below use the chosen frames. This construction does not require a sign projection on the vector \(m\). The regular source already gives cocycles on the base field.

Take one such independent pair of sets per final type, using the same zero matrix across them all. The number of final types can be fixed before this operation, for instance one for each element of \(N\). Write \(x_{i,m}\) for the auxiliary classes. We now choose the group \(G\) of §72. Include the full old tests \(V\) after these additions, and also all cocycles in
\[
                     H^1_{S\cup Q}(k,R_e\chi),
\]
where the subscript allows ramification only on the listed set, and \(R_e\chi\) has the indicated scalar translation action. This is the quotient of \(N^*\chi\) by its label sign line by evaluation on \(H\). These finite cohomology spaces can be recorded by any system of representative cocycles.

There are Frobenius references \(\delta_i\) split on \(G\) such that
\[
  x_{j,m}(\delta_i)=0\quad(j\ne i),\qquad
           \{x_{i,m}(\delta_i):m\in N\}=H\otimes R_e.             \tag{135}
\]
Here is the construction. Let \(h_i\) be the product of the chosen inertia from the first set and the inverse of one from the second of the \(i\)-th auxiliary pair. This element fixes all the data before adding \(V\) and the quotient tests, since the auxiliary inertia readings there coincide. For a label transposition \(r_0\) and a three-cycle \(s_0\) use lifts with positive sign and zero scalar coordinate modulo \(e\). Form the product of conjugates and inverses of \(h_i\) given additively by
\[
                             (1+r_0)(1-s_0).
\]
On every tested cocycle these evaluations obey the indicated linear rule, because \(h_i\) acts trivially on its target. The operator kills \(D^*\) and the trivial label module, whereas on \(D\) its image is exactly \(\langle H\rangle\). This proves (135), including splitting on \(V\) and the quotient tests. Abelian auxiliary data are unchanged.

### 73.2. A legal matrix on the type slots

Let \(E_i\) denote the physical type indicators in the space constant on physical pairs, with \(E'_i\) their isotropic duals supported in the same types. The coefficients of the \(E'_i\) are the type totals. Use bilinear coordinates for the raw matrix, multiplying the operator on the left by the physical scalar Gram matrix. On the indicators and their duals prescribe
\[
               \begin{pmatrix}K&B^\#\\ B&0\end{pmatrix},          \tag{136}
\]
where \(K\) is as in §72.2, and on their nondegenerate complement use the identity operator, with zero cross blocks. Both \(B\) and \(K\) must kill \(w\) on \(A\). Then the full matrix satisfies (129), with the actual type sums equal to \(K\). On pair antidiagonals require just that the raw matrix be invertible on \(N^*\chi\). This is the paired-prime completion of [e8-stop §3](e8-stop.md), with target Frobenius graph zero, using sufficiently large subtypes as in §68.4. The reference prescription there includes (135), and a basis of all old cocycles in \(N^*\chi\) unramified off the **enlarged** protected set. For the latter include equal readings within each type, without requiring zero on that whole enlarged space. This is done by extending each final reference on the finite data after choosing the protected columns. The ones required zero are the original \(V\) and quotient tests in \(G\).

To specify \(B\), put first the type with \(m_1=0\). There is an elementary triangular matrix \(L\) over \(\mathbf F_3[G]\) sending \(w\) to the input with \(w_1=(1,0)\) in this type and zero elsewhere. Indeed \(w_1\) generates \(A\), since differences give \(tN\) by (124), the \(\eta(g)\) span \(D\) modulo \(t\), and the scalar augmentation is nonzero.

Choose a positive lift \(r\) of the label transposition fixing \(p\) with \(\Theta(r)=0\), and a positive lift \(a\) of a generator of the cyclic subgroup with labels trivial. Require \(z(r)=z(a)=0\), possible by (124) since their augmentations vanish. Write \(e_\pm=(1\pm r)/2\), \(\mathbf t=(a-a^{-1})/2\) in the group ring, taking \(a\) with \(\Theta(a)=1\), or \(a=1\) for \(e=1\). The two elements
\[
                           \mathbf t e_+ + e_-,\qquad
                  (\mathbf t e_+ + e_-)^\#
\]
act on the tested modules by the indicated label projectors and \(t\), respectively \(-t\), since \(r,a\) have positive sign. No orders of their lifts within \(G\) are needed. Put
\[
            B=B_0 L,\qquad
          B_0=\operatorname{diag}(\mathbf t e_+ + e_-,1,\ldots,1).
\]
Then \(B_A w=0\) because the first entry of \(B_0\) kills \(w_1\).

Use the subscript \(\delta\) for the submodule of \(N^*\chi\) given by the label sign line tensored with \(R_e\chi\), and use \({\rm pr}\) for the quotient by this submodule. On the former \(B_0\) and \(B_0^\#\) act as the identity, so \(B\) and \(B^\#\) are invertible there. On the quotient \(B\) has kernel of dimension one since \(B_0\) has a single \(t\) and otherwise identity entries.

We may require in addition \(K_\delta=0\). To do so replace \(K\) by
\[
                        K-D_1^\# K D_1,\qquad D_1=L^{-1}B .
\]
This preserves all the required row conditions, since \(D_1 w=0\). On \(\delta\) both \(D_1\) and \(D_1^\#\) are the identity. The change has zero (130) on every old test. Indeed any term \(D_1^\# J D_1\) has zero contraction there. Expand each group entry as \(g=h^{-1}lk\), with \(h,k\) from the two \(D_1\) factors. Transport the vector \(\delta(g w_j,w_i)\) of §72.1 by \(h\). It becomes \(\delta(lk w_j,h w_i)\), while the contracted cocycle becomes
\[
                             -v_h+v_l+{}^l v_k .
\]
The coefficient from the \(\#\)-transpose cancels the coefficient sign of this transport. Each summand vanishes upon summation since at least one \(D_1\) factor acts on \(w\) with no further dependence on its group letter. This proves the assertion.

### 73.3. The new dual space

We show that every new last-layer dual test is in the sum of \(V\) and the span of the new class \(v_{Z'}\) in (127). Work in cohomology. Subtract the regular sources for its fresh inertia readings, obtaining an old cocycle \(y\) unramified outside the enlarged protected set. Write \(i,j\) for the indicator and dual-indicator inputs of these residues. There are no other inputs, because the old Frobenius readings are type-constant and the other parts of the raw matrix are invertible. The fresh Frobenius equations in bilinear coordinates are
\[
                       K i+B^\#j=0,\qquad
                              B i=-L_{\rm old}(y),                 \tag{137}
\]
where \(L_{\rm old}\) lists the type readings of \(y\). Indeed the right side before passing to bilinear coordinates belongs to the indicator space and hence goes in the second row of (136).

Pair the original new dual test against each \(x_{i,m}\) by global reciprocity. Outside the fresh places the terms vanish by the stipulated local conditions. Thus (135) forces
\[
                       {\rm pr}(j)=0 .
\]
In detail the type sums of the inertias in each position annihilate \(H\otimes R_e\), precisely the label sign submodule. This uses the type totals in the actual physical scalar pairing. Consequently \({\rm pr}(y)\) is unramified outside \(S\cup Q\), since the regular-source corrections at any additional protected places have zero projected type totals, and all the residues elsewhere have been removed. The references kill the entire quotient space recorded in §73.1. Thus
\[
                     B_{\rm pr}{\rm pr}(i)=0.
\]
This kernel has dimension one. The new canonical test \(v_{Z'}\) realizes a nonzero vector there. At every fresh prime its inertia is the reduction modulo \(\langle H\rangle\) of
\[
                    - t^{e-1}(m_{i(q)}+p)
\]
by (127) and (131), with \(p\) interpreted as the constant coefficient. Its type-total input vanishes, and its projection to the quotient on the indicator side is nonzero by the augmentation of \(p\) in the label module. Subtract an appropriate multiple. Now \(i,j\) are both in \(\delta\). In (137) the first equation forces \(j=0\) since \(K_\delta=0\) and \(B^\#_\delta\) is invertible. With zero totals the entire removed correction at the protected places is zero in cohomology. Thus \(y\) now lies in \(V\), and \(L_{\rm old}(y)=0\) by the references. The second equation gives \(i=0\) by invertibility on \(\delta\). This proves the claim.

Choose \(K\) by §72.2 before the final adjustment of §73.2. The last obstruction vanishes on \(V\) by (130), and on \(v_{Z'}\) by (128), so vanishes identically. This supplies the residual \(Z_{3e}\) with the given projection to \(z\), fixed split local conditions and local zero in cohomology at every scalar support.

### 73.4. Scope and bookkeeping

The chronological lifts of the cyclic scalar can be arranged for any originally specified finite number of steps. For the split paired operations make the type counts multiples of \(3^b\), rather than nine, in §68.4. Prescribe equality of Frobenius within a type on the finite tests for lifting the cubic characters to signed cyclic characters of order \(3^b\), as in §68.2 with the larger coefficient groups. A correction made at height \(j\) then contributes \(3^j\) times such a lift to the target character. One may ask for splitting in preceding cyclic lifts, since dummy inertia differences with coincident readings on these abelian data are available as in (135). A larger target \(b\) by one also guarantees the local cohomological requirement of (128). In the initial application in §70.1 where support counts are fixed only modulo three, one can instead ask for splitting in the Kummer fields of the \(S\)-units to the target power. With \(S\) killing the class group this makes every lifting test at a newly chosen prime zero. The precise compatibility with fixed first matrix prescriptions is not being asserted here.

What is obtained in §§70–73 concerns a residual class in the label module on cyclic towers. The proof used the freedom to change the highest scalar by new batches. These changes also alter the arithmetic of the newest primitive twist. Establishing simultaneous genuineness through (122), including all the local compatibilities there and preservation under the residual switches, remains a separate problem.

## 74. A cubic variation of the last obstruction

Here is a second solution of the last obstruction problem, with scope for larger modules than the label pair. The essential freedom comes from three **different** collections of new split primes. It allows new test classes in the last dual space without controlling their individual number. This replaces the use of auxiliary readings (135).

### 74.1. Statement and hypotheses

Continue the residual lifting problem of §§70–72, with \(D\) in the definition of \(N\) replaced by a finite residual module \(W_0\) and
\[
                    N=W_0\otimes R_e,\qquad
                    A=\chi(\mathbf F_3\oplus N)
\]
with affine term \(z\) as there. Assume a lift \(Z\) through \(R_{2e}\) with prescribed local lifts through \(R_{3e}\), and define \(C_Z\) and \(L_Z\) as in §72. Allow specified spaces of changes to the last local lift at the fixed places. In particular one may allow ordinary first Kummer changes on any copies of \(M\) there when the cyclic scalar splits, and require local coboundaries on the new scalar supports. Use the dual local conditions on the old test space \(V\). At all new primes to be chosen in this section the residual, current cyclic and prior cochain data split. The allowed last change is arbitrary pure inertia as in §71, with dual condition of zero Frobenius. We impose no nonzero first matrix at these new primes in this section. Require the affine \(w_i=(1,m_i)\) to range through all \(m_i\in N\).

The formula (130) is unchanged. Its annihilator on \(V\) consists of the classes represented by \(\Omega(z,-)\), with \(\Omega:N\otimes N\to\mu_3\) equivariant alternating. This is the calculation of §72.2 through the step before applying (123). Assume that \(L_Z\) vanishes on this annihilator. A further hypothesis concerning symmetric forms will be stated below.

**Further plan, separate from §75.** Use at least four independent collections of the sources of §72, with cross readings zero and protected columns zero. In each collection \(j\) use all physical-coordinate regular sources \(B_j\) and let \(F_j\) be the equivariant surjection to \(A\). The new dual tests are old classes plus \(U_j B_j\) where each \(U_j\) is a module map into \(N^*\chi\) and has residues satisfying the transverse equations on its collection. Commutators of earlier fresh inertias adjust the symbols from three distinct collections, leaving pair readings unchanged. The expected linear annihilator on the new tests is
\[
       \sum_{\rm cyc}
              \langle\delta(F_i a,F_j b),U_k c\rangle=0
\]
for arbitrary \(a,b,c\) and distinct \(i,j,k\). This forces \(U_k=D'F_k\) with a single \(D'(a,m)=a v+T m\), \(T\) symmetric. Indeed use first \(F_k c=0\), then put the scalar unit in one or two slots and arbitrary lower vectors in the others. Affine equivariance forces \(T\) to kill all translations in \(z\) on the residual kernel. The remaining tests are closely related to (127) and the divided scalar cocycle \((x^{\Theta'}-1)/t\) times invariant vectors. I am recording this as a proposed variation here. It requires verification of the distinct-collection prescription in the presence of the one- and two-collection terms, and of automatic vanishing on the surviving symmetric forms in each application. The one-step result below does not use this variation.

## 75. One simultaneous transfer through a prescribed first switch

This section is independent of §§69–74. It concerns a **single** cubic extension, potentially over a new base field at each application. The aim is to corestrict one prescribed two-layer class and any finite list of prescribed first classes, with the same scalar and the same matrix of first-layer responses as a chosen switch. It uses the permutation idea of [conductor_three §§30–32](conductor_three.md). There is no need to repeat the operation nine times. Instead of lifting individual affine cocycles after constructing the physical primes, start with permutation modules for their Frobenius subgroups.

### 75.1. Input

Write \(k\) for the base, \(\chi\) for the cyclotomic sign, \(K=k(\mu_3)\). The following uses signed systems over \(k\). One can collect both signs to obtain transfers over \(K\). Take
\[
            V=E_2\ \oplus\ \bigoplus_{l} M_l,\qquad
            X=(X_2,Y_1,\ldots,Y_m)\in Z^1(k,V).
\]
Here \(E_2\) is a two-layer kernel, killed by three, with quotient \(M\) and bottom \(M\chi\), and the \(M_l\) are first kernels with their indicated signs. Use Kummer conditions and their induced versions. Assume \(X\) is Selmer. Write \(V_0\) for the quotient using just \(M\) on the first summand, \(X_0\) its first reduction. Write
\[
 A=\chi(\mathbf F_3\oplus V),\qquad
         g(a,m)=\chi_g(a,g m+a X_g),
\]
and \(A_0\) for the analogous affine module on \(V_0\). Use \(G\) for the initial finite quotient through which the sign, the residual modules and \(X_0\) factor. It can include any other fixed first data for the switch.

Take an initial finite set \(S\) of protected places including all the bad places, places over three, infinite places and ramification of the indicated data. Enlarge the quotient to a finite \(\widetilde G\) carrying \(V,X\) and representatives of
\[
                       H^1(G_{k,S},V^\vee),\qquad
                    V^\vee=\operatorname{Hom}(V,\mu_3).
\]
This group is finite. The further protected places used for the prime construction are still **good unramified places** for the last obstruction problem.

For each reference type \(i\) take \(\delta_i\in\widetilde G\) mapping to the identity in \(G\), with
\[
       \rho_{E_2}(\delta_i)=1+\lambda f_i,\quad f_i\text{ invertible},
           \qquad X_2(\delta_i)=\lambda f_i m_i .                 \tag{138}
\]
The notation refers to the usual two-layer coordinates. Thus \(m_i\) is determined and \(Y_l(\delta_i)=0\). Any prescribed reference on the original data can first be lifted to the extra finite tests. Put \(U_i=\langle\delta_i\rangle\), contained in the sign kernel.

Allow subtypes \(b\) within \(i\). Give a vector \(w_b=(1,-\widetilde m_i,n_{b,1},\ldots,n_{b,m})\) in \(A\), with any lift of \(m_i\), any \(n_{b,l}\in M_l\), and let \(w_{b,0}\) be its reduction. By (138), \(U_i\) fixes \(w_b\). Use the same vector throughout a subtype. Use physical primes in identical pairs within subtypes, with the multiplicities and the diagonal-completion convention of [e8-stop §§3,5.1](e8-stop.md). In particular use a multiple of three physical primes per subtype and the same paired role on both members of a pair.

Let \(C_G=(C_{qr})\) be a raw \(\mathbf F_3[G]\)-matrix prescribed on pair-constant coordinates, self-adjoint for \(g^\#=\chi_g g^{-1}\) and the physical dot product. Use the following conditions, expressed on the physical coordinates of this part of the operator. No choice of its pair-antidiagonal completion affects them.
\[
     \sum_r (C_{qr})_{A_0} w_{b(r),0}=0,\qquad
        \sum_{q\in b,\ r\in b'}C_{qr}=0
                                      \quad\text{for all }b,b'.    \tag{139}
\]
The second condition is an equality in the raw group ring, before evaluating on any module. Within each reference type the protected local columns and old Frobenius readings will still agree across its subtypes. Thus a balanced input only needs zero totals by **reference** type to have zero protected localization.

**Conclusion.** One can implement this matrix in the split-prime construction, with an invertible unwanted antidiagonal response on all specified first modules as in that construction. The resulting signed cubic scalar \(\theta\) is locally trivial at the old controls. It has the additional property
\[
       \mathcal X\in \operatorname{Sel}(V\otimes\mathbf F_3[C_3]),
                 \qquad \operatorname{aug}\mathcal X=X,             \tag{140}
\]
where the extra action is the signed permutation by \(\theta\). Thus over the corresponding extension there is a two-layer lift corestricting to \(X_2\), and each \(Y_l\) has a simultaneous first corestriction lift. The condition on the effect of the raw matrix on \(A_0\) is essential in this proof. An effective Schur-complement equation by itself would not imply (139).

### 75.2. Permutation sources with exact reciprocity

Use \(\Lambda_i=\mathbf F_3[\widetilde G/U_i]\) with its ordinary permutation action, \(e_i\) the identity coset. A source for a physical \(q\) of type \(i\) is \(B_q\in Z^1(k,\Lambda_i)\) with inertia \(e_i\) at \(q\), chosen Frobenius over \(\delta_i\), unramified off \(q\) and the enlarged protected set. Its protected localizations are in cohomology. For each \(q\) of type \(i\), \(r\) of type \(j\), the raw reading is
\[
       \widetilde C_{qr}=[B_r(F_q)]\in(\Lambda_j)_{U_i}
                  =\mathbf F_3[U_i\backslash\widetilde G/U_j].
\]
At a ramified prime the chosen Frobenius lift is used. The involution sends \([g]\) to \(\chi_g[g^{-1}]\) in the opposite double-coset space. Projection to \(\mathbf F_3[G]\) commutes with the involution. Projection of the source to \(\mathbf F_3[G]\) is an ordinary regular source.

Here is an explicit way to make the raw reciprocity rule exact **upstairs**. We recall first the common-localization construction of [conductor_three §30.1](conductor_three.md). With any fixed enlarged protected set containing the ramification, prescribe one lift of each reference on all dual cohomology classes unramified away from that set. A unit residue \(e_i\) with arbitrary unramified changes at \(q\) has local dual functional given by this fixed Frobenius reading against \(e_i\). The classes unramified outside the protected set and zero there have to be cyclically trivial outside it for this argument. One ensures this by first including finitely many detecting primes for the everywhere unramified classes, separately on each dual coefficient system.

Adding more protected good places later does not change this condition, since a strict class there is still everywhere unramified. The fixed dual functional now factors through localization at the protected set. Cancel it with one common tuple of local classes there by local duality. Poitou–Tate gives a source at each candidate with this tuple, for the indicated reference type.

Before preparing the final candidates, introduce private primes and auxiliary sources as follows. For each source type \(j\), for each possible evaluating type \(i\), and for each basis double coset in \((\Lambda_j)_{U_i}\), reserve a different private good prime split in \(\widetilde G\). Construct a global auxiliary cocycle in \(\Lambda_j\) with inertia \(e_j\) there and unramified away from that prime and the preliminary protected set. This uses the same previous paragraph with a split reference. Add all these private places to the protected set. On the kernel of the old quotient the auxiliary readings are independent and full, by the private inertias and their conjugates. Thus for each evaluating type \(i\) prescribe a Frobenius lift on the auxiliary cocycles so that it reads the stated basis coordinate on each of the corresponding auxiliaries and zero on all the others. These prescriptions only need the classes in the coinvariants and can be made already on vectors. Extend to any further finite data unramified at the future fresh primes, including the common-localization tests and all old unrestricted first cocycles for the switch. All these choices are made **per reference type**.

Use the common localizations to obtain sources for these reference prescriptions. Initially reciprocity has the form
\[
                 \widetilde C_{qr}
                        -\widetilde C_{rq}^{\#}=d_{ij},           \tag{141}
\]
with \(d_{ij}\) fixed by the protected tuples. Indeed for every \(\widetilde G\)-map \(\Lambda_i\otimes\Lambda_j\to\mu_3\) the global cup yields exactly the two readings and the protected constant. This includes the diagonal, where the two pure tame parts have zero cup. The maps give every functional on the double cosets by simultaneous translation with multiplier \(\chi\), since all the stabilizers have positive sign.

Add a common linear combination of the auxiliary cocycles of source type \(j\) to every source of that type. This adjusts the readings in every evaluating type by arbitrary constants in the corresponding double-coset spaces. Take the adjustment \(-d_{ij}/2\). Since \(d_{ji}^\#=-d_{ij}\), (141) now has zero right side, including the diagonal. The protected tuples remain common within the reference type. All the adjusted sources are still unramified at one another's fresh places.

When choosing a later candidate prime, its readings on all previous sources in their respective coinvariants can be prescribed independently, by multiplying the reference by conjugates of the earlier fresh inertias. These modifications fix all the protected data and auxiliary readings. Multiplying the Frobenius lift at a prime by a power of its own inertia shifts only the identity double coset of its self entry. This proves the same raw prescription rules as in the split-prime lemma but in the larger double-coset spaces.

### 75.3. Lifting the requested array

For every pair of reference types choose a linear section of the projection from the double-coset space to \(\mathbf F_3[G]\), with the sections commuting with \(\#\) and preserving the identity coset. Average for the involution on a diagonal block. Lift the prescribed pair-constant array by these sections entrywise. This is a lift of the raw **array** only. Multiplicativity of a section is unnecessary. Because the section depends only on the reference types, the lifted raw sums between every two subtypes remain zero.

For clarity, the unknown self colours cause no extra obstruction. Use sufficient copies of each diagonal subtype as in [e8-stop §§3,5.1](e8-stop.md), replicating each pair role a large number congruent to one modulo three. The self colours now include the entire diagonal double-coset class modulo the identity coefficient. These are still a finite palette. By prescribed off-diagonal readings and the finite labelled-graph choice in the cited proof, after restricting to a common self colour per subtype any required finite off-diagonal pattern is available.

In the pair basis the mean of the two diagonal entries on the constant and opposite parts is the required physical self entry. Choose the opposite part per diagonal subtype as \(I\otimes D+Z_0\otimes[1]\), where \(D\) is the needed self-adjoint double-coset representative modulo the identity, and \(Z_0\) is a symmetric scalar matrix of irreducible characteristic polynomial of degree larger than every tested first module dimension. As in the cited proof this gives disjoint spectra after projection and hence invertibility of the opposite responses, with diagonal identity shifts supplied by changing the local Frobenius lifts. The opposite parts have zero type sums. This realizes (139), retaining
\[
                    \sum_{q\in b,\ r\in b'}\widetilde C_{qr}=0
                                \quad\text{upstairs}.              \tag{142}
\]
There is no size condition involving the dimension of \(V\) beyond the physical completions just described.

### 75.4. The affine lift

Keep a permutation summand for each subtype and let \(B\) be the sum of the sources within each subtype in
\[
                    \Lambda=\bigoplus_b\Lambda_{i(b)}.
\]
At the protected set \(B\) is locally a coboundary by the subtype multiplicities. The equivariant map \(P:\Lambda\to A\) given by \(e_{i(b)}\mapsto w_b\) on subtype \(b\) is well-defined since \(U_{i(b)}\) fixes \(w_b\). Write \(b_A=P B=(\theta,m)\). Then \(\theta\) is the usual signed scalar of the regular sources after projection. It is locally zero on the protected set, and at every fresh prime its inertia is one and Frobenius zero by (139).

At a prime of subtype \(b\) over reference \(i\), the reduction of \(b_A\) has Frobenius zero by (139). Thus \(b_A\) itself has Frobenius in the bottom of \(E_2\). By (138) this is a coboundary of a vector of scalar component zero. Consequently on the full local group
\[
                       b_A=\theta w_b+d_A y,\qquad a(y)=0,        \tag{143}
\]
where \(a\) denotes the scalar coordinate.

With \(t=(\tau-\tau^{-1})/2\) on the new cyclic group ring we have \(t^3=0\), \(\tau^l=1+lt+l^2t^2/2\). Use the initial cochain
\[
    \mathcal X_0(g)=\tau^{\theta_g} X_g
                             -t(1+t\theta_g/2)m_g .
\]
The expansion in (132), now with \(e=1\), gives
\[
       d'\mathcal X_0=-\tfrac12 t^2\,\delta(b_A\cup b_A),
         \qquad \delta((a,m),(a',m'))=a m'-a' m .                 \tag{144}
\]
On the protected set use the transported diagonal lift of \(X\) and its coboundary as in (133). At a fresh prime write \(w_b=(1,-u_b)\). The equality \(X=d u_b\) holds on the local group by (138) and unramifiedness. Thus (143) implies that \(\mathcal X_0\) modulo \(t^2\) is a local coboundary, explicitly that of \(u_b-t\,y_V\), where \(y_V\) is the vector component of \(y\). Lift this local coboundary through \(t^3\).

Every further last-layer local change by \(H^1(k_q,V)\) is allowed at the fresh primes. Indeed the inclusion by \(t^2=1+\tau+\tau^2\) is local restriction under Shapiro. Over the totally ramified cubic extension each local first cohomology class of the unramified module \(V\) becomes unramified, since its tame inertia has exponent at most three and the wild inertia has residue characteristic different from three. Thus restriction is Kummer there. At all other good places not in the protected set use unramified lifts. At protected places that were added after \(S\), allow unramified last changes, since these places have the original good condition and the scalar splits.

### 75.5. Killing the last obstruction

The only dual tests in this problem belong to \(H^1(G_{k,S},V^\vee)\) and are **locally zero** at every fresh prime. We can use a stronger condition at \(S\) on the primal side by fixing the stated local lifts there. The obstruction assertion follows from the Poitou–Tate sequence, first testing the locally soluble differential and then the allowed local discrepancies, or equivalently by the relative two-cocycle and its duality pairing as in [conductor_three §30.2](conductor_three.md). In particular each test \(v\) factors through \(\widetilde G\), and its restriction to every \(U_i\) is a coboundary. Choose \(c_i\in V^\vee\) with \(v=d c_i\) on \(U_i\). Use this same \(c_i\) at each corresponding physical prime.

Set \(\Delta=\delta\circ(P\otimes P)\). Then the contracted cocycle
\[
        \Delta^*v\in Z^1\big(\widetilde G,
                     \operatorname{Hom}(\Lambda\otimes\Lambda,\mu_3)\big)
\]
is a coboundary. In fact every orbit stabilizer in the permutation tensor is contained in a conjugate of \(U_i\) for some \(i\), and \(v\) restricts trivially in cohomology to each such group. Apply Shapiro on each orbit. Write \(d h=\Delta^*v\). The global primitive in the obstruction formula for (144) can therefore be taken as
\[
                            -\tfrac12(B\cup B)\cup h .
\]
At a protected place \(B=d y_0\) the local lift contributes \(+\delta(P y_0,b_A)/2\) in the last discrepancy as in (133). This cancels the primitive by the differential of \((y_0\cup B)\cup h\). At unramified places with unramified lifts the contribution is zero.

At a fresh prime in reference type \(i\), let \(D_q\) be the chosen local last discrepancy. It satisfies \(d D_q=\Delta(B\cup B)/2\). Hence
\[
           -\tfrac12(B\cup B)\cup h +D_q\cup v
              \ \sim\ -\tfrac12(B\cup B)\cup (h-\Delta^* c_i)      \tag{145}
\]
in the local invariant calculation, by \(v=d c_i\). The coefficient in parentheses is invariant under \(U_i\). The local cup with this invariant bilinear form is linear in the Frobenius readings in the coinvariant spaces when inertia is fixed. Indeed split the local cocycle into the pure ramification character on its fixed inertia vector and an unramified cocycle. The pure terms pair to zero, the former by alternation of the scalar cup and the latter by unramified cohomological dimension one. The mixed terms give the two bilinear evaluations in opposite orders, with a common orientation factor. Here the inertia vector is the distinguished coset in the summand for the given subtype \(b\), and the Frobenius readings are the sums of the \(\widetilde C_{qr}\) within each input subtype. Thus (145) sums to zero over all fresh primes by (142). This proves (140).

The same proof works for several \(E_2\) summands if the chosen Frobenius has the indicated invertibility on all of them and their affine centres obey (139). In particular the result is a transfer statement with a prescribed first response. It does not assert that a desired first or higher pairing can independently be imposed under those raw conditions.

## 76. Prescribing the third digit against new first classes

The following is an extension of §75. It moves the obstruction of a two-layer class against a new first class while keeping the transfer through two layers. It works for **both orientations simultaneously**, subject to an independence condition on the new classes. Here and below orientation means the scalar twist by \(c\theta\), \(c=1,-1\), and signs of residual modules are kept separate from orientation.

### 76.1. Conditions and statement

Allow several two-layer summands in §75, with first classes \(x_a\) and lifts \(X_a\). For the row assertion take the \(x_a\) to be linearly independent in \(H^1(k,M)\), of a common sign absorbed in \(M\). Write \(F\) for the residual splitting field corresponding to \(G\), containing \(\mu_3\). Prepare the first construction of §75, called the main collection, allowing also the extra reference types used below when choosing the fixed data of §75.2. Take \(F\) large enough to carry all prescribed old complement representatives, with the following assumptions.

1. There is at least one available reference type \(i\) satisfying (138) on all two-layer summands and split on \(F\). We may reuse a main type. Its \(f_i\) is invertible.
2. For each orientation the first groups of the main switch, modulo torsion, are represented by old complements split on \(F\) and balanced first classes \(z\) supported by the main sources. Here “supported” means the class is a sum of projections of those first regular sources, with inputs summing to zero within each reference type. For the assertion about the full first spaces one may more generally use sums of these two kinds of representatives.
3. Make a list of the new classes \(z_d\) against which rows are desired, using the dual sign appropriate to the bottom layer of the third-digit problem. The list can involve both orientations. Suppose the simultaneous arrays of residues satisfy
\[
 \operatorname{span}_{\mathbf F_3}
        \{(r_{q,d})_d:q\text{ in the main collection}\}
                 =\bigoplus_d M^\vee,\qquad
                 M^\vee=\operatorname{Hom}(M,\mu_3).             \tag{146}
\]
Here the dual space denotes the underlying vectors after choosing the places over the split primes. It suffices that visible scalar coordinates isolate a basis for each member of the list and give zero for the others. A version without (146) is given below.

Then add finitely many collections as in §75 with raw cross readings zero, preserving the first spaces and first pairings, with the same complement cocycles and the same new classes. The simultaneous transfer (140) still holds. For each \(a\) and orientation \(c\) take the marked two-layer lift \(X_{a,c}\) obtained by the twisted corestriction of (140). One can prescribe **arbitrarily and simultaneously** the entries
\[
                       \langle X_{a,c(d)},z_d\rangle_{c(d)} .   \tag{147}
\]
Here the pairing is the obstruction to one more digit, or equivalently the Cassels–Tate pairing on the corresponding images, with any of the consistent nonzero normalizations. No corresponding arbitrary prescription on the unchanged old tests is asserted.

### 76.2. Adding collections with no new first solutions

Keep the main collection fixed. For each additional collection use just the reference type \(i\), with one subtype. Take multiplicity divisible by three, with pair-constant raw matrix zero and antidiagonal completion invertible in the first equations. For both orientations test both diagonal matrices \(f_i,-f_i\) in the completion. Between distinct collections and with the main collection take raw cross readings zero even in the double-coset spaces of §75. These prescriptions satisfy (139) and (142), including on any subfamily of the additional collections. For each collection \(j\) write \(B_j\) for its single aggregate regular source after projection to the residual quotient \(G\).

The only possible additional first residues are the type-constant solution of the invertible response to old unrestricted cocycles. They are balanced since the type multiplicity is divisible by three, hence give zero old localizations. More explicitly, for a first solution on the enlarged family remove its new residues using the corresponding projected sources. Their equations are independent of the main residues since all cross readings are zero. They are type-constant on the additional collection because all old unrestricted representatives and their Frobenius readings were included in the fixed data. Therefore removing them gives a first class for the main switch. A main representative as in 2 has zero reading at every new reference, hence remains literally a representative for the enlarged family. The torsion cocycles continue by adding the scalar times their parameter. This proves the assertion on the spaces, including injectivity using that a coboundary has zero readings at the fresh split primes.

For the main collection let \(B_0\) record all first regular sources in the quotient of the direct sum of physical copies of \(\mathbf F_3[G]\) by the constant arrays within each reference type. Its coefficient module \(\Lambda_0\) is again a sum of regular modules, and a balanced projection \(z_d=U_d B_0\) factors through this quotient. The first affine projection also factors since the subtype multiplicities are multiples of three. For \(j>0\) write \(\Lambda_j=\mathbf F_3[G]\). All \(B_j\), including \(B_0\), are locally coboundaries on the enlarged protected set. At the support of a distinct collection each \(B_j\) is **literally zero**, since the residual action is trivial and both its inertia and Frobenius readings are zero. These statements use only the projected cross readings. The larger-quotient construction in §75 ensures the simultaneous transfers.

For \(j>0\) let \(P_{j,a}:\Lambda_j\to A_{0,a}\) be the first affine projection for mark \(a\), with
\[
 P_{j,a}(e_g)=\chi_g(1,\rho(g)p_a+x_a(g)),\qquad
                          p_a=-m_{i,a}.
\]
Use the analogous map on \(\Lambda_0\). On the sum of the selected collections write \(b=(\theta,m)\) for the full affine cocycle of §75 on one two-layer summand, \(b^0=(\theta,m^0)\) for its reduction, and \(b_j^0=P_{j,a}B_j\) for the reduced parts.

### 76.3. The quadratic contribution for the two-layer lift

Suppress \(a\). The map \(\tau\mapsto\sigma^c\) on the permutation coordinate with coefficients in the old two-layer module realizes twisted corestriction. This follows by summing the coset coordinates with the indicated deck powers, or directly from Shapiro. Since \(\sigma\equiv1+\lambda\bmod\lambda^2\), this projection kills \(t^2\) at this precision. The resulting cochain of §75 is
\[
                X_c(g)=\sigma^{c\theta_g}X_g-c\lambda m_g^0 .
\]
Write \(\widehat X\) for any fixed global cochain lifting \(X\) through three digits, with differential \(\lambda^2 O\). A lift of \(X_c\) through three digits is
\[
    L_c(g)=\sigma^{c\theta_g}\widehat X_g
               -c\lambda(1+c\lambda\theta_g/2)m_g .
\]
The second term uses the **full** two-layer component. It is defined since multiplying by \(\lambda\) lands in the subgroup killed by three. Expansion with \(\sigma^l=1+l\lambda+l^2\lambda^2/2\bmod\lambda^3\) gives
\[
             d_c L_c/\lambda^2
                  =O-\tfrac12 c^2\delta(b^0\cup b^0),\qquad
           \delta((a,v),(a',v'))=a v'-a'v .                     \tag{148}
\]
This is the same calculation as (144) since the old differential is unchanged in the bottom layer. In particular no lift of the scalar through a further cyclic extension is used.

We explain the local comparison needed in the mixed term between two additional collections \(j,k\). At the protected places \(b=d_A(\ell,n)\). Transport an old Kummer lift by \(\sigma^{-c\ell}\) and add the twisted coboundary of \(-c\lambda n\). The change of global-minus-local discrepancy in the last digit equals
\[
       -\tfrac12 c^2\delta((\ell,n^0),b^0)
             \pmod{\text{coboundaries}} .
\]
Indeed substitution of \(m_g=\chi_g(\rho_{E_2}(g)n+\ell X_g)-n\) gives this expression plus \(c^2 d(\ell n^0)/2\). The differential of the discrepancy is precisely the change in (148).

At the main fresh primes \(b_j^0=b_k^0=0\) literally. The full affine parts from \(j,k\) can contribute additively in the bottom digit, but give **no mixed term**. At every other fresh prime the main test \(z_d\) is literally zero. At all other places use unramified lifts. Consequently the obstruction pairing against \(z_d\) is a sum of a fixed term, terms depending on one additional collection, and mixed terms in pairs of additional collections, with no higher terms. Equivalently this follows by polarization of (148) and of the local discrepancies using the cochain formula of [e8-stop §13](e8-stop.md). Choices of global primitives can be made separately on each difference. Their ambiguity is a global two-cocycle with zero sum of invariants.

The first pairings of the continuing complement representatives have only a fixed term and terms from one additional collection. Indeed at the first obstruction the change in the differential is linear in the scalar, and at the protected places so is the change of transported local lift through the second digit. At a main prime the added scalars are literally zero. At an additional prime the representatives are literally zero, allowing the zero local lifts there. One may also take the difference of the first obstruction formulas directly. This argument concerns pairs of continuing representatives, including main classes against one another.

### 76.4. Rotation and prescription of the mixed coefficient

For two distinct collections \(l,m\) choose a global one-cochain
\[
              d H_{lm}=B_l\cup B_m\quad
                           \text{in }\Lambda_l\otimes\Lambda_m.    \tag{149}
\]
It can be chosen unramified away from the protected set and the two supports. Indeed the tensor is a sum of regular modules by the diagonal action. Over the residual field the obstruction is a sum of Brauer classes by Shapiro and the presence of \(\mu_3\). Each is locally zero by the cross readings, the protected coboundaries and the unramified conditions elsewhere. Hence all vanish. For the ramification assertion, first include in the protected set enough primes to kill the class group of the residual field modulo three, as in the usual regular-source construction. At any remaining extraneous primes a primitive has invariant inertial readings, since its differential is unramified there. Remove them by adding global one-cocycles in the regular summands, using Shapiro and the Kummer valuation prescription over that field. The prescribed valuations modulo three are possible by the indicated class group condition.

Put \(D=\delta(P_{j,a}\otimes P_{k,a})\) and \(\Gamma_{jk}(g)=D(B_j(g),B_k(g))\). The mixed term in (148) has a global one-cochain primitive
\[
                         -c^2D H_{jk}-c^2\Gamma_{jk}/2 .           \tag{150}
\]
Indeed the differential of the pointwise product \(\Gamma_{jk}\) is minus the sum of the two ordered cup products with the tensor factors applied in the same order. Use (150) cupped with \(z_d\) as global primitive in the obstruction pairing. On the protected set the difference from the local mixed discrepancy is a cocycle. It pairs trivially with \(z_d\) there because \(z_d\) is locally a coboundary. At the main primes \(\Gamma_{jk}=0\) and the local mixed discrepancy is zero. Since the test is zero on the additional supports, the mixed entry is therefore, up to a common nonzero normalization, the sum over the main primes of
\[
        \operatorname{inv}_q\langle D H_{jk}\cup U_d B_0\rangle .
                                                                    \tag{151}
\]
The orientation factor \(c^2\) is one.

For any equivariant trilinear form \(\Pi\) on \(\Lambda_0\otimes\Lambda_j\otimes\Lambda_k\) to \(\mu_3\), the cochain
\[
                    \Pi(H_{0j}\cup B_k+B_0\cup H_{jk})
\]
is globally closed. Its local class vanishes on the protected set. In fact if \(B_l=d u_l\), replace \(H_{0j}\) and \(H_{jk}\) there by \(u_0\cup B_j\) and \(u_j\cup B_k\), respectively. The changes cup a cocycle with a coboundary. The remaining expression is the differential of \(\Pi(u_0\cup u_j\cup B_k)\). On the \(j\)-support both \(B_0\) and \(B_k\) vanish. Thus (151), by global reciprocity and the swap sign of first-degree cups, is equivalently the sum over the \(k\)-support of
\[
                 \operatorname{inv}_q\Pi_{a,d}(H_{0j}\cup B_k),
       \qquad
 \Pi_{a,d}(v_0,v_j,v_k)=
   \langle\delta(P_{j,a}v_j,P_{k,a}v_k),U_d v_0\rangle .          \tag{152}
\]

Choose the additional collections successively. When selecting a prime in \(k\) one can prescribe independently, for every earlier \(j>0\), the values of \(H_{0j}\) on its Frobenius. This is compatible with the zero double-coset cross readings and all earlier prescription rules. To see it, take a commutator of a conjugate of a main inertia with a conjugate of an inertia from \(j\). Both elements lie in the kernel of the old enlarged quotient, including the fixed data for the common localizations, since those data were unramified at these two primes. All individual source readings upstairs are additive on this kernel. Thus the commutator alters none of their values. On (149) it adds, up to sign, the tensor of the two conjugated residue vectors, and gives zero on \(H_{0j'}\) with \(j'\ne j\). This follows directly from (149) on a group acting trivially on the coefficient modules. Main conjugated residues span \(\Lambda_0\) and the \(j\)-residues span \(\Lambda_j\). Thus the changes give every tensor independently. All the cochains used here factor through finite quotients by continuity on the compact Galois group, and the cochains \(H_{0j}\) are chosen **before** requesting these Frobenius readings.

When implementing a collection with several candidates and unknown self colours, request the same chosen \(H_{0j}\)-readings for all candidates of a given physical role. Distinguish the roles in the finite graph selection if needed. In particular the two members of a pair can have the same reading, giving factor two in (152). If the role is copied, use counts congruent to one modulo three as in §75.3. Changes of the Frobenius lift at its own prime do not affect these unramified readings. It follows that the attainable vectors of mixed contributions on all \((a,d)\) are exactly the span of
\[
                    (\Pi_{a,d}(v_0,v_j,e_1))_{a,d}.             \tag{153}
\]
Equivariance and the regular basis on the last factor mean that restricting to \(e_1\) does not lose any linear functional on the displayed forms.

By (146) choose \(v_0\) to isolate one \(d\) and an arbitrary test vector there. Choose \(v_j=e_g\) and \(v_k=e_1\). Up to the nonzero sign, the corresponding vectors of the \(\delta\) evaluations are
\[
                       (\rho(g)p_a+x_a(g)-p_a)_a .
\]
A scalar relation annihilating all these evaluations against all test vectors would say that the same combination of the \(x_a\) was a coboundary, contradicting independence. This proves full span in (153). Without (146), (153) is the precise mixed freedom supplied by this construction.

### 76.5. Cancelling all the one-collection terms

Make two finite pools of additional collections, in order. Prescribe zero mixed entries within a pool. Between pools prescribe independently the desired vectors in (153) as edge labels. The preceding paragraph gives these labels exactly. A vertex colour records the changes of all first pairings and all the singleton terms of (147) produced by that collection alone. There are only finitely many colours, independently of the pool sizes. The colours need not be known at prescription time.

For sufficiently large pools the edge labels can be chosen so that every two subsets of size at least the pool size divided by the number of colours contain the required labelled \(3\)-by-\(3\) subarray. For completeness choose independent uniform labels in the finite span (153). For any two such subsets of pools of size \(N\), there are \(\gg N^6\) placements of the prescribed subarray. A placement shares an edge with at most \(O(N^4)\) others, giving \(\gg N^2\) edge-disjoint placements. The failure probability is at most \(\exp(-cN^2)\) for a positive constant depending on the number of labels and colours, while the number of subset pairs is at most \(4^N\). The choices are finite and may be found by enumeration.

Take the largest colour class in each pool and choose these three vertices from each. The singleton contributions vanish since the coefficient field has characteristic three. Use an array with all cross entries zero except one carrying the desired total change. This proves (147) and preserves the entire first pairing. When (146) is dropped the same proof permits any change in (153).

The argument uses many candidates only in the proof of existence. The final switch uses the main collection and six additional collections. It controls one further obstruction against new first classes. No claim that the next pairing between two *two-layer* lifts can be prescribed independently follows from this argument.

## 77. Restrictions from adjunction on old rows

Write \(X'\) for the transferred two-layer class upstairs, and \(X_c\) for its three twisted corestrictions at \(c=0,1,-1\). Work over the field containing \(\mu_3\), or on compatible signed parts with the same normalizations. For any common first class \(y\) on the old variety and the \(c\)-twist one has
\[
         \langle X_c,y\rangle_c
                =\langle X',\operatorname{res} y\rangle
                =\langle X_0,y\rangle_0.                         \tag{154}
\]
Indeed after passage to the root field all twists identify, with their polarizations, and the identifications on first kernels are literally the same. Use restriction-corestriction adjunction for Cassels–Tate. In particular a nonzero pairing on the old second lift cannot be changed to zero against a common first class while retaining this transfer.

If \(Y'\) is a second such two-layer transfer with projections \(Y_c\), there is the additional relation
\[
                         \sum_{c=0,1,-1}\langle X_c,Y_c\rangle_c=0.
                                                                    \tag{155}
\]
In the root field the three restrictions of the three twisted corestrictions of \(Y'\) sum to \(3Y'\). This follows from \(1+\sigma+\sigma^2=0\) on the order lattice for each nonidentity coset. The sum is zero through two layers. Apply the same adjunction. A nonzero old two-layer against two-layer pairing therefore cannot be killed on both scalar orientations in this way.

For the proposed descent by height this is a substantive distinction. If \(x\) has maximal old depth \(m\) and \(y\) is a partner in the \(m\)-th Selmer image pairing nontrivially against a depth-\(m\) lift, then every such lift pairs nontrivially, by the definition of the induced pairing on the \(m\)-th image. If the restriction of \(y\) becomes genuine upstairs, a first class corestricting to \(x\) cannot itself have depth \(m\). Otherwise its depth-\(m\) lift would corestrict to a prohibited lift. In particular at \(m=2\) this strategy would force the new marked class to lack a two-layer lift. At \(m=3\), (155) must be accounted for before identifying a pair of prescribed two-layer classes with actual point classes.

## 78. Realizing the residual adjustment at the previous last coefficient

Use the setting of [e8-initial §§41 and 43](e8-initial.md). Here \(w\) denotes a first class changing a last residual coefficient in (84) there. A nonzero first matrix is useful because these auxiliary classes are required to have zero Frobenius and should not themselves be new primitive first Kummers. This section concerns an insertion **at a stage where the indicated references are available**. It does not deduce availability of those references with extra splitting conditions.

Let \(F/k\) be the finite Galois field used for regular sources, \(G\) its group, containing all residual data and any currently required affine coordinates. Use the protected set \(S\) of the split-source construction, with the earlier scalar places included. Take references
\[
           \delta_i=\delta_*[\tau,g_i]
\]
split on \(F\), with \(f(\delta_i)=f_*\) invertible. Include repetitions of the reference \(\delta_*\) itself. On the ordinary signed first module \(M\) assume \(\tau\) acts trivially and \(g_i\) has positive sign. The formula
\[
     x(\delta_i)=x(\delta_*)+(1-\rho(g_i))x(\tau)                \tag{156}
\]
holds for every first cocycle \(x\), also on the dual signed module, by the cocycle law. These hypotheses require splitting of the commutator on \(F\), **not** that both letters split there. For simplicity assume the affine inertia inputs for the additional scalar are type constant and satisfy the local primitive condition at these references, e.g. all affine centres zero. For (85) there, use finitely many vector inputs \(m_i\in M\) with
\[
              \sum_i m_i=0,\qquad
              \sum_i(1-\rho(g_i)^{-1})m_i=0 .                    \tag{157}
\]
The \(m_i\) will be **type totals**. We may add two copies of the same reference with opposite inputs, hence suppose they span \(M\). For several simultaneous \(w\)'s use \(M^{\oplus b}\) with its diagonal action and spanning inputs in that direct sum. The same proof applies.

Use the type-localization construction of [e8-stop §3](e8-stop.md), with many physical pairs per type and type size divisible by three. In any use of the private inertias to separate the reference columns, keep the original prescribed values on the initial data. Relation (156) on ordinary unrestricted classes over the **enlarged** set requires care. One may omit independent private modifications by using common reference modifications for all types, with the raw offset convention proved below. In that construction each \(\delta_i\) still has the form displayed above on the enlarged unrestricted data. 

### 78.1. Common columns without the independent private modifications

Here is one direct variant. Use the field \(F\) and enlarge \(S\) to kill its class group modulo three. Over \(F\) let \(L\) be the space of characters unramified away from \(S\), embedded as a Lagrangian in the local sum \(U\), as in [e8-stop §3](e8-stop.md). For each \(i\) choose a protected column \(h_i\) representing the evaluation at \(\delta_i\) on \(L\). Do not require these columns and their translates to be orthogonal. The raw readings of regular sources then satisfy
\[
                 C_{qr}-C_{rq}^\#=d_{i(q),i(r)},                \tag{158}
\]
with the offset fixed by the columns, by reciprocity as in (141). This holds on the diagonal as well. All off-diagonal entries in one direction are free, by the earlier inertias, with only (158) imposed. Consequently write the operator as
\[
                     C=C_{\rm sym}+E,\qquad
              E_{qr}=d_{i(q),i(r)}/2 .
\]
Here \(E\) sends type totals to type indicators and \(C_{\rm sym}\) is self-adjoint in the signed raw sense. The offset has no effect on the diagonal completion: subtract the fixed diagonal offset before recording the self colour and add it back after imposing the symmetric part. It has no effect on the pair-antidiagonal action either.

For each type use isotropic indicators \(I_i\) and their isotropic duals \(I'_i\) supported in the type, in the pair-constant space with its actual dot product. Set
\[
                  m^{\rm phys}=\sum_i I'_i m_i .
\]
Then its totals are \(m_i\). On the pair-constant part take \(C_{\rm sym}\) to be only a map \(I'\to I\), with self-adjoint raw matrix \(D\). In particular \(C\) kills all type-constant arrays on every module, and all raw sums between types vanish. Its square on that part is zero. The responses \(f_*-C_M\) and those for the other indicated signs are invertible there by block triangularity, and the response to any type-constant input is type-constant, with zero type totals. Complete the pair-antidiagonal invertibly as usual. Thus this insertion adds no primitive first classes for the graph \(F=f_* r\) and does not affect any literal first representatives vanishing on the references. For first representatives which do not vanish, use the type-constant continuation from this response, with no assertion here about all their higher pairings.

### 78.2. The old correction and the equation on the dual indicators

First sum the protected projections of the ordinary regular-source columns with the specified inputs, denoting the resulting tuple by \(u\). It is determined by the columns and the type totals, independently of the off-diagonal readings. For any dual first cocycle \(x\) unramified outside \(S\) its global pairing on these localizations is, up to the common orientation sign, the negative of
\[
                          \sum_i\langle x(\delta_i),m_i\rangle .
\]
Indeed pair the individual regular-source classes with \(x\). The sum is zero by (156)–(157). Hence there is a global first class \(w_0\) unramified outside \(S\) with protected localizations \(-u\), by the Poitou–Tate sequence with unramified conditions elsewhere. Choose \(w_0\) before prescribing the off-diagonal entries. Put
\[
                         W_i=w_0(\delta_i).
\]
It satisfies (156). Let \(E^0\) denote the \(I'\to I\) matrix of the offset. To make
\[
                         w=w_0+\sum_q B_q(m_q^{\rm phys})
\]
have Frobenius zero at all the added primes, it suffices to solve
\[
                         D_M m=-W-E^0_M m.                       \tag{159}
\]
The inertia, local conditions at \(S\) and triviality elsewhere except for unramified classes are then precisely the required ones.

Here is the verification of (159), including the offset. For a spanning tuple \(m\) the annihilator of the map from self-adjoint raw \(D\) to \(D_Mm\) consists of tuples \(\ell_i=\Omega(m_i,-)\), where \(\Omega\) is an equivariant alternating form on \(M\) to the cyclotomic line. Indeed the condition on two entries related by the signed transpose is
\[
          \ell_i(\rho(g)m_j)+\chi_g\ell_j(\rho(g^{-1})m_i)=0 .
\]
At \(g=1\) this gives exactly a well-defined alternating form by the spanning hypothesis. The remaining relations are precisely equivariance. Formula (156) and (157) yield \(\sum_i\Omega(m_i,W_i)=0\).

For the offset, take *any* preliminary implementation of the raw prescription with \(C_{\rm sym}\) zero on the constant part, before using (159). It produces \(w\) with the required localizations, possibly with nonzero Frobenius at the added primes. By reciprocity for \(\Omega(w\cup w)\), using that the protected localizations are zero in cohomology,
\[
                         2\sum_i\Omega(m_i,W_i+E^0_Mm_i)=0 .
\]
The factor two comes from the mixed local determinant with the alternating coefficient form. All good places away from the additions are unramified. The expression is independent of the preliminary candidates. This proves solvability of (159). This preliminary implementation may be understood simply as an existence argument for the displayed identity, then perform the actual prime choice once with (159).

It follows that the adjustment (85) there is given by \(\sum_i\beta(m_i,h_s(\delta_i))\), provided \(h_s\) was included in the reference readings. In particular the order-three coefficient counts needed for other operations do not kill this adjustment. One uses the **dual indicators** for the inputs of \(w\), while scalar and affine inputs use the indicators themselves. In applying the construction before the final residual switch include \(w\) in the later splitting conditions where permissible, ensuring that it remains transverse at later supports. This is a local and linear realization lemma, not a simultaneous prescription of all the intervening arithmetic stops.

## 79. Top projection constraints on the primitive mismatch

Write \(e=3^j\), \(h=(3e-1)/2\), \(B=B_{j+1}\). Suppose an actual Kummer \(X\) on \(T\otimes B\) and a supplied \(Z\) through \(M R_{3e}\) satisfy \(X\bmod\lambda=Z_h\) literally. At old split controls require the coefficients of \(Z\) locally first Kummer. At scalar supports \(q\) take residual-split data with decomposition equal to inertia and scalar-trivial Frobenius. Write \(s_q=x^{\ell_q c_q}\) for the inertia action on the scalar coefficients, with \(c_q\) a unit. Suppose \(Z=(x^\Theta-1)b_q\) locally and a primitive \(a_q\) of \(Z_h\) satisfies
\[
                      F_q a_q=X(\mathrm{Fr}_q)/\lambda\bmod\lambda
\]
for \(F_q=f(\mathrm{Fr}_q)\) the untwisted first matrix. This includes the projected case in [e8-parity §35](e8-parity.md). At deep supports take \(F_q=0\) and \(X(\mathrm{Fr}_q)=0\bmod\lambda^2\). Put
\[
           r_q=[t^h]((s_q-1)(a_q-b_q))\in M .                    \tag{160}
\]
It is the projection \(F_q r_q\) which is prescribed. For \(\ell_q\le h\), a correction \(Z\mapsto Z+t^h v\) matching the true projected primitive must have \(F_q v_0(I_q)=F_q r_q\) for \(v_0=v\bmod t\), with zero Frobenius.

### 79.1. Automatic torsion condition

For an invariant torsion vector \(T_0\) in the compatible sign,
\[
                            \sum_q\beta(T_0,F_q r_q)=0             \tag{161}
\]
in common local orientations. In fact \(B/\lambda^2\) has characteristic three and \(t^{3e}=0\) since \(t^h\in\lambda B\) and \(3e=2h+1\). Thus the canonical coefficient map from \(R_{3e}\) exists. In two-layer coordinates, with untwisted action \((1+\lambda f_g)\rho_g\), write \(X=Z+\lambda A\bmod\lambda^2\). This defines \(A\) uniquely in \(M\chi R_h\) and \(dA=-f\cup Z_h\). Consequently
\[
                    C=[t^h](d\widetilde A+f\cup Z_{h+1})         \tag{162}
\]
is a global two-cocycle in the indicated sign, for a one-degree lift of \(A\). At the split controls it is locally a coboundary because the extra coefficient of \(Z\) has a local two-layer Kummer lift. Elsewhere off the supports the local class is unramified.

Locally at the supports subtract from \(A\) the bottom coefficient of the two-layer coboundary on \(b_q\), namely \(g\mapsto f_g x^{\Theta_g} b_q\) in the chosen coordinates. This satisfies the same cochain equation through the extra degree. The difference is a cocycle in \(M\chi R_h\) whose Frobenius is \(F_q(a_q-b_q)\). The local class of (162) is its obstruction to one more residual degree. In the tame relation \(\mathrm{Fr}\,I\,\mathrm{Fr}^{-1}=I^{Nq}\) the sum \(1+s_q+\cdots+s_q^{Nq-1}\) is \(1\) through this extra degree if \(\ell_q(3^{v_3(Nq-1)}-1)>h\), by the geometric series in characteristic three. This holds with the further cyclic lift stipulated in §71. Frobenius acts trivially on the coefficients. Hence the local obstruction is, up to the common sign, the coefficient of \(t^h\) of \((s_q-1)F_q(a_q-b_q)\), i.e. \(F_q r_q\). Cup (162) with \(T_0\) and apply reciprocity. This proves (161).

### 79.2. Other first constraints

For any such correction with coefficients first Kummer at the split controls and unramified off these and the scalar supports, global reciprocity gives
\[
                     \sum_q\beta(v_0(I_q),y(\mathrm{Fr}_q))=0     \tag{163}
\]
for every first dual cocycle \(y\) satisfying the orthogonal conditions at controls and unramified elsewhere off the scalar supports. In particular, for a first Selmer class of the stopped primitive system the earlier supports with \(\ell_q<e\) have zero first Frobenius graph, as do the deeply split supports. At newly ramified ordinary supports with \(\ell_q=e\) the graph is \(F_q\) up to the inertia normalization. Thus (163) can impose constraints on the prescribed \(F_q r_q\) from new first classes too. Formula (161) does not give those constraints. For the torsion test \(fT_0\), include every scalar support, even an earlier one, since this cocycle is from the untwisted system.

A correction supported only on additional deep split primes, first Kummer at controls and zero at previous ordinary primes, is itself a first primitive Selmer class at its leading coefficient. Nonzero fresh residues of this kind are incompatible with an invertible fresh response if the old representatives survive literally. One needs either a prescribed kernel, or a correction compensating nonzero ordinary data.

## 80. Removing every proper residual image by one pure first switch

Consider first Selmer conditions at added split primes requiring **zero Frobenius and arbitrary inertia**. We call these pure first conditions. We count only solutions whose residue differences generate a proper submodule. No nonzero first matrix letters are needed at the additions.

### 80.1. Inputs

Work over \(k\) on either signed first module \(M_s\), with the opposite module its Tate dual by \(\beta\). Fix old first conditions unramified outside \(S\). At each nonzero proper \(G_k\)-submodule \(U\subset M_s\) use their **inverse images** in local \(H^1(U)\), unramified at the same good places because inertia acts trivially there. Write \(S_U\) for this Selmer group and \(S_{U^*}\) for that on the Tate dual with orthogonal conditions. Put \(D_U=\dim S_{U^*}-\dim S_U\).

Use a finite Galois quotient \(G\) containing the residual action and sign for the regular sources, and references in the common kernel \(\Delta\) of \(G\) and any extra finite splitting data. Assume
\[
 \begin{split}
 \dim\{y\in S_{U^*}:y|_\Delta=0\}&\le b,\\
 \dim\{x\in H^1_S(k,M_s/U):x|_\Delta=0\}&\le b .                 \tag{164}
 \end{split}
\]
Here \(H^1_S\) means unramified outside \(S\). Choose finite references jointly detecting all these spaces on \(\Delta\) and likewise the old first groups themselves.

Use \(n\) slots of physical pairs in \(b_0\) collections, with multiplicities divisible by three within each reference type in each collection. All references should occur outside a chosen anchor in each collection. Require on the pair-constant slots
\[
                         C\mathbf 1_j=0
                            \quad(1\le j\le b_0)                 \tag{165}
\]
as raw group-ring equations for the collection indicators. The fixed reciprocity offset of §78.1 satisfies these by multiplicity.

### 80.2. Counting

Write \(d=\dim U\). Choose the self-adjoint part of \(C\) uniformly subject to (165). For a fixed array \(m\in U^n\) having zero anchors and generating \(U\) as a \(G\)-module,
\[
              \Pr(C_{M_s}m=\text{prescribed output})
                    \le 3^{-(n-b_0)d+d(d-1)/2}.                 \tag{166}
\]
Indeed in bilinear coordinates the matrix is arbitrary self-adjoint on the quotient by the indicators. Use as basis the nonanchor slots. An annihilating tuple of rows \(\ell_i\) on \(U\) satisfies
\(\ell_i(gm_j)=-\chi_g\ell_j(g^{-1}m_i)\). Hence
\[
          \Omega(gm_i,g'm_j)=\chi_g\ell_i(g^{-1}g'm_j)
\]
defines an alternating form on \(U\). Antisymmetry on the generators respects linear dependence in either variable by linearity in the other. The form determines the rows, proving the bound. The fixed offset does not affect the probability.

Subtract the anchor values using the first classes \(B_j(v)=\sum_{q\in j}B_q(v)\) for arbitrary \(v\in M_s\). They are locally zero on the protected set by multiplicities and have fresh Frobenius zero by (165). Their residues are constant on the indicated collection and zero elsewhere. Thus we need only exclude first solutions with zero anchors generating some proper nonzero \(U\).

Project such a candidate to \(M_s/U\). It is unramified at the additions, with zero Frobenius there, so it has at most \(3^b\) possible projected classes by (164). Differences between two candidates with a common projection lift to \(U\), with the pulled-back local conditions away from the additions. Global reciprocity with \(S_{U^*}\) therefore gives linear equations on the differences of the fresh residue arrays, of rank at least \(\dim S_{U^*}-b\) by the detecting references. The two members of a pair give a common factor two. Thus there are at most
\[
                     3^{(n-b_0)d-\dim S_{U^*}+b}                 \tag{167}
\]
candidate arrays per projection.

For precision, remove the individual regular sources with these residues. The old unrestricted correction is unramified outside the enlarged protected set and has the stated projection, since all removed terms are \(U\)-valued. Its allowed protected localizations depend only on the fixed columns and the residues. These are preliminary candidates independent of the unknown readings. To justify (167) for them, complete any two corrections by sources on **any** preliminary candidate primes with those columns. Their projected classes remain the stated ones, and the reciprocity with the old dual classes needs no fresh Frobenius condition on the completed classes. For a single projection and array, differences of the old corrections are already in the image of \(S_U\). Thus there are at most \(3^{\dim S_U}\) prescribed Frobenius output arrays to test. These use known old unrestricted readings, included in the finite reference data before selecting primes. Auxiliary protected primes keep their original good conditions on the completed classes.

Combining (166)–(167), the probability of any such first solution is at most
\[
                     3^{-D_U+2b+d(d-1)/2}.                       \tag{168}
\]
In dimension eight there are at most \(3^{64}\) subspaces by spanning matrices. Hence \(D_U>2b+94\) for every proper nonzero \(U\) in both signs suffices to make the sum less than one.

After choosing the array, copy each pair role a sufficiently large number of times congruent to one modulo three. Preserve the matrix on the constant-on-copies part, use identity on the sum-zero complement, and complete the antidiagonals invertibly by the usual self-colour argument. The fixed offset vanishes on these complements. With the same readings within a role, every first solution uses exactly the repeated residues. All multiplicities used in (167) keep the same values modulo three. Thus the count applies to the physical implementation. The choices are finite and may be found by enumeration.

### 80.3. Consequence

Modulo the old first classes vanishing on \(\Delta\) and the explicit constant-array classes \(B_j(M_s)\), every nonzero new first class has residue differences generating **all of** \(M_s\). Indeed if the normalized residues vanish it is an old class vanishing at the detecting references. In particular for an invariant hyperplane vector \(H\) in the untwisted module, the evaluations
\[
                 x\longmapsto\beta(H,x(I_q)-x(I_{q'}))
                         \quad(q,q'\text{ in one collection})     \tag{169}
\]
span the dual of this quotient, in each sign. Otherwise all the differences lie in the invariant proper hyperplane \(H^\perp\). The rank-one operator \(H\otimes H^\flat\) is available in the residual group algebra. The sum of the three label-cycle powers acts this way up to a unit, by the permutation-plus-trivial description.

For the source of the deficit and bounds (164), see [e8-initial §§44–45](e8-initial.md). At a split isolated contact of root \(r\) the local contribution to \(\dim S_U-\dim S_{U^*}\) is
\[
              \dim(U\cap\langle r\rangle)+\dim(U\cap r^\perp)-\dim U.
\]
This equals \(-1\) when \(U\) is not stable under that root projector. Such a root exists for every proper nonzero \(U\) by the full first-matrix span. The count uses the large deficits as inputs. It says nothing yet about higher lifts or changes to the first pairing.

## 81. A pairing operation with pure first conditions

At a primitive stage \(e\ge3\) use \(a=\Theta\bmod3\), and assume split controls. The two-layer coefficient module for a sign is \(M_s\otimes R_2\) with the action \((1+t a_g)\rho_s(g)\), with the bottom sign as in [e8-stop §28](e8-stop.md). We keep \(a\) fixed and add only primes whose local first and two-layer conditions are pure inertia in the chosen frames. The latter property holds at new highest-inertia, deeply split primes. Indeed inertia acts by \(u^{e c}\) with scalar-trivial Frobenius sufficiently close to the identity, so points killed by \(\pi^e\) give representatives for division through \(\pi^2\) with zero Frobenius and arbitrary two inertia digits. The two-layer global module itself is unchanged. At old places assume the old first and two-layer conditions are unchanged. This section works at these two layers. Carrying the designated higher lift is a separate requirement.

Use regular sources over a group \(G\) recording \(a\) as well as the residual action. Assume fresh references split \(G\). For a raw matrix write
\[
       C_s=\big(\sum_g C_{qr,g}\rho_s(g)\big)_{qr},\qquad
       D_s=\big(\sum_g C_{qr,g}a_g\rho_s(g)\big)_{qr}.             \tag{170}
\]
All matrices use the actual physical dot product including repetitions. Suppose the old cocycle \(x\) continues to \(x'=x+\sum B_q(m_{q,x})\) with inputs balanced by reference. In particular its fresh Frobenius is zero. The inputs may also represent a new first class by taking \(x=0\). Use the same conventions for \(y\) in the same sign.

### 81.1. Comparison formula

Up to the common nonzero normalization, the change of first pairings is
\[
                    C^{\rm new}(x',y')-C^{\rm old}(x,y)
                              =\pm\beta(D_s m_x,m_y).            \tag{171}
\]
Here \(\beta\) on arrays sums the local entries. To see this lift the added source terms globally by the regular maps \(e_g\mapsto g(m_q+0t)\). Their old localizations are coboundaries even through two layers by balance. At fresh places their upper and lower inertia readings are \(m_q,0\), and the lower Frobenius readings are \(D_s m\).

Use the first obstruction cochain formula in [e8-stop §2](e8-stop.md). Choose an old cochain lift of \(x\) unramified at the fresh primes, with zero lower digit there. Add the global lift of the added term for \(x'\). The differential is unchanged. The required change in the global primitive is the two-layer cup of the old cochain lift of \(x\) with the global source lift for \(y'-y\), with its compatible sign. One can use the alternating coefficient pairing obtained from \([t]\beta(v,\bar w)\), for which the lower against upper coefficient is the ordinary first pairing up to a unit. At a protected place the added local coboundaries give no net change, by choosing the new local lifts by adding the same local coboundaries and using the cup differential. At the fresh places the primitive change has zero invariant because the old cochain lift has zero inertia, and both its Frobenius and the added inertia are in the top coordinates. In fact here \(a=0\) and the old lift can be taken locally closed. The discrepancy from a pure inertia local lift of \(x'\) is the lower unramified reading \(D_s m_x\), giving (171). The other places have zero contribution by unramifiedness.

For a self-adjoint raw increment the opposite entry of the derivative in (170) is minus its ordinary \(\beta\)-transpose **in the same sign**. Indeed \(a(g^{-1})=-\chi_g a(g)\), cancelling the extra sign in the raw transpose. A fixed reciprocity offset of §78.1 acts trivially on balanced inputs.

Choose a positive \(\tau\) fixing the residual module with \(a(\tau)=1\), e.g. an initial totally ramified inertia. Then the group ring entry \((\tau-1)b\) makes no change at first order and adds precisely \(\rho_s(b)\) to the derivative, for any group-ring element \(b\). These increments may be prescribed in any off-diagonal bilinear positions with the signed raw transpose. One may also use the skew prescription on a diagonal by averaging. The first operator and all its solution arrays remain fixed.

### 81.2. Pairing two whole constant copies

Use two collections of §80, preserving (165) in the **residual** group ring, and include \(a\) in the finite splitting data. The two classes \(B_j(v)\) have lifts by the same regular prescription because each collection is balanced. In the larger raw group ring choose the reference array first with (165), then insert in a single bilinear position between collections the entry \(\tau-1\) and its signed transpose. Utilize roles of nonzero multiplicity modulo three even though the whole type counts are divisible by three. The two constant copies pair perfectly with one another by (171), and have zero same-copy form. Thus their direct sum is nondegenerate simultaneously in both signs. For any old class continuing literally with zero fresh readings, their pairing with that class is zero.

For the affine constraint of §72 use common \(w=(1,0)\), \(z(\tau)=0\). The added entries kill \(w\) in both directions and have zero contribution to (130) since \(z(\tau)=z(\tau^{-1})=0\). The scalar Frobenius stays zero since \(\chi(\tau)=1\). These are the first equations and old last tests only. The full raw row sums in the larger ring are no longer zero after this change.

### 81.3. Prescribing an alternating form on a visible quotient

Suppose there is a quotient \(V_s\) of the current first group in each sign whose dual is spanned by
\[
                          x\mapsto\beta(H,x(\delta))              \tag{172}
\]
for available positive residual split references \(\delta\), whose **vector** evaluations vanish on the kernel of the quotient. Combine finite lists for both signs. A case of interest is §80.3 with \(\delta=I_q I_{q'}^{-1}\) within one collection. Its extra splitting conditions hold for earlier data unramified there and for scalar and affine data with identical readings at the two inertias.

Add two new collections. In each take an identity reference, called the anchor, and the other references, all with counts divisible by three. Require identity readings on all old unrestricted classes at the anchor, with zero protected column. On type indicators take the scalar operator
\[
                      (Cv)_1=0,\qquad (Cv)_i=v_i-v_1
                                            \quad(i>1),           \tag{173}
\]
where \(1\) denotes this anchor. On their isotropic duals use the transpose, with an extra map from anchor dual to anchor indicator by identity. Use identity on the nondegenerate complement. This is self-adjoint for the physical form. Any fixed offset of §78.1 kills the indicators and has zero anchor rows and columns.

Remove the regular sources for a first solution. The old unrestricted cocycle \(x\) supplies a type-constant right side, with zero anchor. The dual-indicator equation forces the dual input to be supported on the anchor. The anchor equation then forces it zero. The nondegenerate complementary input is zero too. Thus every solution has zero totals by type, so \(x\) satisfies the old local conditions. All old classes survive with the particular balanced inputs \(m_1=0\), \(m_i=-x(\delta_i)\), and the extra kernel consists of one constant copy of \(M_s\) per collection. As usual take the pair-antidiagonal response invertible. This verifies the exact spaces.

First pair the two constant copies perfectly as in §81.2, using positions on the two anchor types so there is no interaction with the chosen particular inputs. On these particular inputs the scalar array (173) has zero derivative. For each desired elementary wedge of (172), use as bilinear positions the differences of a chosen physical pair coordinate of the corresponding type and an anchor coordinate, on both sides. These vanish on the constant kernel and take the prescribed values on the particular inputs. Insert the corresponding raw entry \((\tau-1)b\) and its signed transpose, adjusting the nonzero multiplicity factor.

One may take \(\rho_s(b)=H\otimes H^\flat\) and \(\rho_{-s}(b)=0\). Indeed the sum of label-cycle powers from §80.3 gives the first operator in both signs, choosing positive lifts. Composing with the appropriate half-sum or half-difference with a negative element separates the signs since the hyperplane vector has untwisted action trivial. This uses the independent signed setup. Thus (171) gives any alternating form pulled back from \(V_s\), independently in the signs. These increments even kill the raw constant column on each collection. The construction is also valid using a single collection of active probes and a second consisting only of its anchor.

In this argument the known protected columns, including any fixed offset, do not depend on the chosen matrix. All choices can be made before the paired-prime selection, using copies of multiplicity one modulo three for individual roles, total count divisible by three for each type. This is a first and second-layer operation, not yet a proof of all arithmetic conditions on the primitive point.

## 82. Inserting tests for a fixed subspace in the pure first problem

Use the hypotheses of §§80–81 and the following references. Write \(G_0\) for the residual group with the sign and \(G\) for the larger quotient of the regular-source construction containing \(a\). All references split \(G\). Let \(\tau\) be a positive inertia at a totally ramified old scalar place, with \(a(\tau)=1\), residual split. Normalize \(z(\tau)=0\) when imposing the affine conditions in §72.

* Use probe references \(\delta_i=[\tau,g_i]\), \(g_i\) positive with labels trivial. Thus in the signed first modules \(x(\delta_i)=(1-\rho(g_i))x(\tau)\). It suffices that this holds for every ordinary first cocycle, and that on the residual regular characters these elements have the indicated readings.
* Use radial auxiliary references \(d_r\) which are products of powers of inertia at old isolated contacts of root \(r\), up to products of commutators over the residual kernel. Use a frame identifying the roots. These places are residual split with \(a=0\). The first Kummer condition there is inertia in \(\langle r\rangle\) and Frobenius in \(r^\perp\). Then \(x(d_r)\in\langle r\rangle\) whenever the contact inertias of \(x\) are radial. This holds even without the condition on the unramified parts. Multiple auxiliary references at any one root are allowed.

The radial references will be used in the next section. In this section allow a correction to \([\tau,g_i]\) by products of commutators over the residual kernel. When evaluating two-layer readings on an old class \(s\), require that the corrections have zero lower reading there. For instance this holds for commutators of two residual-kernel elements with \(a=0\) on both letters, and also for \([\tau,u]\) with \(a(u)=s(u)=0\) if \(s(\tau)=0\).

### 82.1. Realizing the probes

Use the indicated probe types and one identity type. Use physical pair slots with type counts divisible by three, indicators \(I_i\) and isotropic duals \(I'_i\) within types. On pair-constant slots at the **residual** regular level \(G_0\), prescribe
\[
             C=\begin{pmatrix}0&0\\ D&0\end{pmatrix}
                   \text{ on }I\oplus I',\qquad
             D=D^{\mathsf t},\quad\ker D=\langle\mathbf1\rangle.  \tag{174}
\]
Here \(D\) is scalar and exists by taking a nonsingular symmetric form on the quotient by the constants. On the nondegenerate complement take the identity. Use pure invertible pair-antidiagonal completion. The operator is self-adjoint for the physical form. Its raw collection row sum is zero.

The residual regular columns can be chosen **pure unramified at the old place of \(\tau\)** and zero at all other protected places. In fact these columns represent the functional given by the inertia readings at \(\tau\) in (156) on regular old cocycles and their translates. Thus a residue input \(m\) in type \(i\) contributes there the unramified value \((1-\rho(g_i)^{-1})m\) up to the common orientation sign. This follows by pairing with the arbitrary local inertia value on the dual module, or first on the regular module followed by projection. The identity column is zero. All these columns and translates are orthogonal, so there is no residual reciprocity offset.

One can implement this residual prescription while using the larger regular group \(G\) elsewhere. Take protected columns for the larger regular sources as in §78.1. Projection of an individual source to the residual regular module is a source of the same inertia with a possibly different protected column. Add a fixed old correction per reference type to match the specified residual column. Such a correction exists by comparing any one pair of preliminary sources of that type at the same prime, and may be fixed before the actual selections since the columns were already fixed. The two columns have the same dual functional. Keep the readings of the corrections in the old unrestricted data. This changes the projected array only by a type-total to type-indicator operator. Thus after the upper fixed offset and this correction the required residual self-adjoint part to lift is still self-adjoint, by reciprocity, and has zero raw collection row and column sums. Lift this part by a linear group-ring section respecting the signed transpose and identity. The upper offset kills the collection column too. No multiplicativity of the section is needed. The sum of the old corrections over a collection is zero by multiplicities. The diagonal completion of §78.1 and the copy convention of §80 work for this choice.

For a new first solution remove the specified residual sources of its residues. The remainder gives type-constant fresh readings. Hence the dual-indicator equation in (174) forces the indicator input constant across all types. The nondegenerate complementary and opposite-pair inputs vanish. Every fresh residue array is therefore a constant plus \(\sum I'_i m_i\), where \(m_i\) are the type totals. The constant copy of \(M_s\) occurs by (165).

Every tuple with
\[
                        \sum_i(1-\rho(g_i)^{-1})m_i=0              \tag{175}
\]
gives a new first class \(w\) with inputs \(\sum I'_i m_i\), old unrestricted part zero and old localizations zero in cohomology. We need not eliminate other permitted totals here. Modulo the constant copy all fresh inertia differences detect the entire vector of totals, of dimension at most eight times the number of types in each sign. Solutions with zero fresh residues are old first classes vanishing on the probe references. Every old first class with \(x(\tau)=0\) survives literally by (156).

One may add a second identity collection as in §81.3 with only its anchor. Couple the constant copies by the derivative between roles as in §81.2, using
\[
                              (\tau-\tau^{-1})/2                  \tag{176}
\]
instead of \(\tau-1\). This has the same first and derivative effects and its signed transpose is its negative, so the total raw sum over the union of the two collections is still zero. By (171) the two constant copies pair perfectly and are orthogonal to literally continuing old classes with zero probe readings.

### 82.2. Detecting radical classes

Let \(J_s\) be a prescribed space of old first classes continuing literally, with \(s(\tau)=0\) for the representative of each tested class, here denoted \(s\) instead of the sign index. Assume the reference list is such that vanishing of all
\[
                          \sum_i\beta(m_i,s(g_i))
                         \quad\text{subject to (175)}             \tag{177}
\]
on a class forces it into the permitted radical. For residual inflations with independent labels and all \(g_i\) lifting the positive label-trivial subgroup this is exactly the restriction test in [e8-initial §43.4](e8-initial.md). Namely, vanishing means \(s(g_i)=(1-\rho(g_i))v\) for a common \(v\), by factoring through the left side of (175). The more general hypothesis (177) allows additional invisible classes without assuming they are inflated.

No class outside this permitted subspace is in the radical after the insertion. Indeed a radical class has a global two-layer lift since it has a Selmer one. The obstruction to a global lift is the fixed \(a\cup s\) up to sign. On its kernel choose **before** the new primes a linear system of global lifts \(s+t h_s\), not necessarily Selmer, enlarging the protected set for their ramification. Request their finite readings in the reference prescriptions. There is no dependence on a future lift here.

The first obstruction pairing against \(w\) is computed by this global lift. At old places \(w\) is locally zero and elsewhere away from the additions the terms are unramified. At the new primes \(s\) vanishes literally and the discrepancy of the global lift from zero has unramified reading \(h_s(\delta_i)\). Thus the pairing is a common unit times \(\sum_i\beta(m_i,h_s(\delta_i))\). The two-layer cocycle law on \([\tau,g_i]\) gives
\[
                h_s(\delta_i)=(1-\rho(g_i))h_s(\tau)+s(g_i)
\]
with the last sign depending on the derivative convention, since \(a(\tau)=1\), \(s(\tau)=0\). The allowed corrections to the reference preserve the formula. The first summand disappears by (175). This proves the claim. In particular no strict degree-two obstruction was silently assumed zero for the whole space of old classes.

One may repeat the probe packet a bounded number of times, using each packet's (175) separately. Take zero cross readings between the packets in the residual regular coordinates. The pure unramified protected columns of each are still mutually orthogonal. In the larger coordinates the discrepancy between the two sets of columns acts only from type totals to indicators, and in particular kills all the type constants. Retain the bound of eight times the total number of probe types with repetitions on the new nonconstant modes.

## 83. Assembly of the pure first pairing operations

This section is a **conditional first-pairing criterion**. It specifies extra requirements on the arithmetic and lifted scalar data. In particular it does not yet produce a point on the old order.

### 83.1. Inputs for the operations

Use §§80–82. For the random operation take two collections with the derivative (176) pairing their constant copies perfectly. In the old first groups require the references to split on designated spaces \(\Psi_s\) of first classes from the isolated-contact construction. Require the same for the later unbalanced probes. Let \(J_s\) denote all other invisible old classes modulo the prescribed radical (first torsion and the mark), in the following precise sense.

* The old space vanishing on \(\Delta\), after quotient by the prescribed radical, is \(J_s\oplus\Psi_s\). Require representatives with zero inertia at \(\tau\) for these classes, after torsion subtraction when needed.
* Use finitely many probes in §82 detecting \(J_s\) by (177). Require enough such probes to detect every tested old class with a global two-layer lift. Use the construction in that section, including the paired constant copies. Write \(c_*\) for a bound on the number of nonconstant residue coordinates in a given sign introduced by the unbalanced operations, **including all repetitions**, counting vector coordinates over \(\mathbf F_3\). Increase it by one to allow the parity adjustment below.

* Require \(\dim\Psi_s>\dim J_s+c_*+1\). For each root \(r\) in a spanning root list one can use finitely many radial auxiliary references \(d_{r,\nu}\) in the last balanced operation. Require their readings to vanish on \(J_s\) and the prescribed radical, and their scalar components along \(r\) to span \(\Psi_+^\vee\oplus\Psi_-^\vee\) jointly on these auxiliary classes, for each root separately. These references need not vanish on the other old classes. They remain pure inertia combinations at the designated contacts up to commutators over the residual kernel, so give zero on the constant copies added in §§80–82.
* Require the original scalar supports and all later switches to admit the indicated finite splittings. In particular the inertia differences within one collection used in (169) and their analogues in §82 must be available as references for the final operation. On newly introduced scalar supports one can prescribe equal scalar readings, and when the affine centres are zero the transported lift through the first two residual blocks has identical inertia too. Check any further conditions separately.
* Assume the first torsion and mark remain in the radical throughout, the two-layer local conditions are preserved as in §81, and the sum of the two first dimensions modulo torsion is odd. All changes here use only the primitive first data. A subsequent use for genuineness through a given finite precision requires a compatible Selmer lift at least one digit farther.

The constants in the second and third items must have a noncircular choice. For example if every \(J_s\) has a bound independent of the number of auxiliary classes, one needs at most \(\dim J_s\) independent linear functionals in (177). Each of them can be found on a bounded list of probes. To see this, take a finite spanning set of the tuples \((1-\rho(g),s_1(g),\dots,s_b(g))\) for a fixed basis of tested classes. Its size need not exceed \(64+8b\). Factorization through (175) on this set implies factorization on all available elements.

### 83.2. The remaining spaces

After §§80 and 82, if the two dimensions modulo the prescribed radical are both odd, increase each by one modulo two. Use an auxiliary §81.3 operation with two identity collections. On one orthogonal unit slot in the nondegenerate complement of the indicator pairs use \(1-(1-r_0)/2\) instead of identity, for \(r_0\) a positive lift of a label transposition with \(a(r_0)=0\). Average the lift with its signed transpose. This has one-dimensional kernel in either sign, the label difference line. The slot is balanced, and the two new constant copies are paired as before. This adds a single nonconstant direction per sign without changing any old pairings. It is detected by inertia differences. The total parity hypothesis is needed here.

Work in one sign modulo the prescribed radical. Every introduced pair of constant copies is nondegenerate. These pairs are mutually orthogonal and orthogonal to \(J=J_s\) and \(\Psi=\Psi_s\), since they vanish on earlier distinguished inertias and contacts, continue literally and satisfy (171). Subtract their orthogonal summands and let \(E\) be the remaining alternating space. By §82, \(J\cap\operatorname{rad}E=0\).

We will add forms vanishing on \(J\) and the constant copies. It suffices to make the form nondegenerate on
\[
                          E'=J^\perp/(J\cap J^\perp).
\]
Indeed any remaining radical vector belongs to \(J^\perp\), hence on success to \(J\), whose radical intersection has not changed. The dimension of \(E'\) is even because the pairing on \(E\) separates \(J\) and the restriction to \(J\) has even rank.

On \(E'\) let \(L\) be the common kernel of all the degree readings (169) from the random stage. These are defined on this quotient because they vanish on the constant copies and \(J\). Let \(P\subset L\) be the further kernel of all the vector inertia differences in the bounded unbalanced and parity operations. Then
\[
         P=((J+\Psi)\cap J^\perp)/(J\cap J^\perp),\qquad
             \dim P\ge\dim\Psi-\dim J,\qquad \dim L/P\le c_* .
\]

To see the identity, subtract the constant classes on the bounded operations. The remaining zero-residue class is from the preceding random stage. Vanishing of all its degree readings puts it in the sum of the old invisible space and the random constant copies by §80.3. The latter pairs have already been removed orthogonally. The reverse inclusion follows by the prescribed splittings. The dimension inequalities follow immediately. In particular the projection of \(P\) into \(\Psi\) by discarding the \(J\) component is injective.

### 83.3. Completing the form

Use the balanced continuation (173) with a list containing the degree references, the bounded vector differences, and the radial references. All the following increments are obtained by (171) with bilinear positions given by differences from the anchors. They vanish on \(J\) and the previously removed constants. The two new constant copies are paired with each other using the anchors and do not interact with the particular continuations.

* On \(P\) the radial readings in any fixed root direction span its dual, by the stated hypothesis on \(\Psi\) and the injection. Since \(\beta(r,r)\ne0\), their pairwise contractions give arbitrary alternating forms on \(P\).
* Pair a bounded vector difference \(\delta\) with a radial reference of root \(r\). On \(L\) against \(P\) this gives
\[
                   (x,y)\longmapsto
                  \beta(x(\delta),r)\,\alpha_{r,\nu}(y),
                   \qquad y(d_{r,\nu})=\alpha_{r,\nu}(y)r.
\]
Here \(y(\delta)=0\) on \(P\). For each \(r\) the second factor spans \(P^\vee\), and the first factors together span \((L/P)^\vee\) since the roots span \(M\). Thus every such cross entry can be set without changing the form on \(P\).

* For each fixed root the simultaneous spanning assumption on the auxiliary readings allows isolating either sign on \(P\) in these two assertions. In the other sign the unwanted cross terms vanish on \(P\) against \(L\) since the bounded vector difference is also zero on \(P\). The form on the quotient by \(L\) is arbitrary in each sign independently by (169) and §81.3.
* One can pair a degree reading against any desired functional of \(P\), using an auxiliary reference with \(\beta(H,r)\ne0\). Use \(H\otimes H^\flat\) in the bilinear entry. This operation vanishes on \(L\times L\).

Put \(c=\dim L/P\). If \(\dim L\) is even, prescribe an alternating form on \(P\) of nullity \(c\) and pair its radical perfectly with a complement in \(L\). The resulting form on \(L\) is nondegenerate regardless of the internal form of the complement. In odd dimension use nullity \(c+1\) and pair onto the dual of the complement. The radical on \(L\) is then exactly one line in \(P\). The stipulated dimensions suffice.

In the odd case \(E'/L\) is nonzero. Use a degree reading pairing to make the line pair nontrivially with one further vector, giving a nondegenerate extension of \(L\) by one dimension. In either case use the arbitrary form on the quotient by \(L\) to make the remaining even-dimensional orthogonal complement nondegenerate. Its image in \(E'/L\) is injective, so such a correction can be chosen without changing the form already established or its orthogonality. This proves the criterion.

The operation on the alternating form need occur only once. The scalar reference lists and corresponding old first data are known at this point, and the choices of the derivative increments are made before the final physical candidates. One uses the known existing first form and (171). The same construction survives three copies if only one copy makes the required increments and each has two paired constant summands, with zero cross matrices on type constants. For an application requiring **identical** copies, their simultaneous pairing increments must be counted separately. Three identical increments are zero in the coefficient field, so ordinary duplication by a multiple of three is not by itself sufficient.

## 84. Keeping the full residual class in one pure first operation

The following argument does not repeat a prescribed first-pairing change three times. It uses one fixed main operation and six auxiliary operations. The auxiliary operations add only explicit paired constant copies to the first spaces. Their three-variable symbols address a separate Poitou–Tate problem. One can discard the paired copies for §83 provided the subsequent references vanish on them.

### 84.1. Assumptions and statement

Use the signed cyclic setting of §§69–72, now with \(M\) in place of the label module, and \(e\ge3\) for §§80–83. Write
\[
 N=M R_e,\qquad V=\{v\in N:v\bmod t\in D\},\qquad
 V^\vee=\operatorname{Hom}(V,\mu_3),
\]
where \(D\) is the two-dimensional label-difference submodule. Assume an **existing** global \(Z\) through \(M R_{3e}\) with the required local conditions. Its first block \(z\) has constant coefficient \(\eta_g=gp-p\) for the first permutation basis vector \(p\). Assume \(z(H_0)=tN\) on the kernel \(H_0\) of the residual, sign and scalar actions. The letter \(H_0\) is unrelated to the hyperplane class. This hypothesis follows from the affine-span condition on the original total inertias in [e8-initial §43.1](e8-initial.md), by conjugation by an initial total inertia. Use the affine module
\[
 A=\chi(\mathbf F_3\oplus V),\qquad
             g(a,m)=\chi_g(a,\rho_g m+a z_g),\qquad w=(1,0).
\]
Here \(\rho\) includes the cyclic action on the coefficients. The translates of \(w\) span \(A\) by the hypothesis and the independent label action. Use \(\widetilde A\) through \(R_{2e}\) with affine term \(Z\bmod t^{2e}\), and the same convention for its vector module and \(\widetilde w\).

Fix the true old set \(S\), including the bad places, places at three and original and earlier scalar supports. Take the proposed references split on the residual, sign, scalar, full \(Z\) and any required further deep data. Record these actions and cocycles in \(G\), the finite Galois group for the regular sources. Also include representatives of all classes in
\[
 \{v\in H^1_S(k,V^\vee):v(\delta)=0
                         \text{ for every proposed reference }\delta\}.
                                                               \tag{178}
\]
This is done **after** the reference list is determined and before making regular sources. The references still split \(G\). The definition uses unramifiedness off the true \(S\), independent of later auxiliary enlargements of the protected set for constructing sources. Record the additional old readings required in §§80–83 as finite prescriptions for the references, without requiring all those readings to vanish.

Assume a fixed main operation with the regular sources of §§78, 80–83. Their sum \(\mathcal B_0\) in one \(\mathbf F_3[G]\) is locally a coboundary at all protected places and unramified outside them and the new primes. Suppose, in the **upper** raw matrix, that
\[
               C_{\widetilde A}\widetilde w=0,\qquad
               \sum_{q,r}C_{qr}=0\text{ in }\mathbf F_3[G].        \tag{179}
\]
The input in the first equation is the constant array, and both equations use all physical positions. Assume split signed scalar lifts of the desired finite orders at \(S\), in particular through order nine, for each new batch as in §§68.4, 73.4. As before they need not have zero higher Frobenius for a previously chosen local uniformizer. Require split primes in \(\mu_9\).

The raw choices in §§80–83 have (179) if the derivative pairing of the constant copies uses (176) and \(Z(\tau)=0\) through two blocks. One can normalize this last condition by the local primitive at a full original inertia. Before the derivative insertions the constant column is killed in the group ring. Insertions on differences kill it as well, and (176) kills \(\widetilde w\) in both directions while the two ordered raw sums cancel. These conditions apply to the aggregate when the upper reciprocity offset between several reference types is nonzero. The count in §80 uses only the residual action so the additional splitting in (178) on the already fixed list does not cost extra detection.

Under these hypotheses and the split regular-source input in §84.3, the change of character of §72 by the main and six auxiliary batches together admits a full \(Z'\) through \(M R_{3e}\). Its first block is unchanged. Its first two blocks are given exactly by (131), and the full old local conditions are transported by (133). All new scalar places have local coboundaries. This assertion presupposes an initial full class and does not yet construct that class from two blocks.

### 84.2. The last correction

Use indices \(0\) for the main operation and \(i>0\) for auxiliary operations called helpers. Use zero cross readings in the regular sources between operations. For the main use \(\Lambda_0=\mathbf F_3[G]\), \(B_0=\mathcal B_0\). For a helper use a direct sum \(\Lambda_i\) of regular copies with sources \(B_i\), one copy per pair role after summing over identical copies and the two members of the pair. Its individual physical sources are locally coboundaries on the protected set. Let \(P_i:\Lambda_i\to A\) send every \(e_g\) to \(g w\). Write \(b_i=P_i B_i\), \(b=\sum_i b_i=(\theta,m)\), with analogous notation in \(\widetilde A\). At any new prime \(b\) has zero Frobenius and inertia \(w\), also at the upper level.

Use \(r=t^e\) in (131). By (132) it suffices to add \(r^2 R\) to the transported cochain, with
\[
 dR=\delta(b\cup b)/2,\qquad
 R|_v=\delta(c_v,b)/2 \pmod{\text{coboundaries}}\quad(v\in S),
                      \qquad b|_v=d c_v.                           \tag{180}
\]
Here \(R\) takes values in \(V\). At new primes require zero Frobenius, allowing arbitrary inertia in \(V\). Away from these and \(S\) require unramifiedness. The new differential equals the old differential on the last block. At new supports the uncorrected (131) has zero Frobenius by the splitting of \(Z\) and (179), and zero inertia since \(\widetilde w=(1,0)\). Arbitrary last-block inertia is allowed by §71. At an auxiliary protected good place the stipulated unramified condition suffices, and the local primitive in (180) can be used in the calculations since it is unramified there.

The obstruction to (180) is a functional \(\mathcal O_b\) on the space of \(v\in H^1(k,V^\vee)\) unrestricted at \(S\), with zero Frobenius and arbitrary inertia at the new primes, unramified elsewhere. We use the Poitou–Tate cochain formula as in §72.1. Explicitly cup the right side of (180) with \(v\), use a global two-cochain primitive, and sum its local invariant differences from the prescribed local primitives cupped with \(v\), up to a common overall sign. At a new prime one uses zero for the prescribed local primitive. The formula is quadratic in \(b\), choosing local primitives of \(b\) additively at \(S\). The choice of a primitive there is part of the local transport. Any two give the same obstruction since the extra term cups a local invariant with a coboundary.

Call a test strict if it has zero inertia at every addition. It belongs to (178), with the prescribed reference readings on this space. The functional \(\mathcal O_b\) vanishes on all strict tests for every chosen subfamily of helpers. Indeed use §72.1 with \(V\) instead of \(N\), one common \(m_i=0\), summing *all* regular sources into one copy. The regular two-tensor primitive there uses only the affine action and the recorded test. The fresh total (130) vanishes by (179) and zero cross readings. The old terms cancel by (133), precisely the local correction in (180).

### 84.3. Auxiliary operations

For each helper take two collections, each with a single identity type. Use the anchoring prescription of §81.3 with no nonanchor types. Thus before coupling the two copies the constant indicators are in the kernel, their isotropic duals map onto the indicators by identity, and the nondegenerate complements use identity. Pair the two constant copies via (176) between fixed roles. Use the protected columns zero for each individual source and raw zero across operations. Request identity Frobenius on \(G\), all the main regular sources, the spaces \(H^1_{S\cup Q_0}(k,V^\vee)\) and \(H^1_{S\cup Q_0}(k,M_s)\) in both signs on chosen representatives, and all fixed required extra data. Here \(Q_0\) is the main support. Cross readings are zero as prescribed by reciprocity since the helper columns are zero.

Use the split-source construction of [e8-stop §3](e8-stop.md) with the paired completion simultaneously invertible on \(M_s\) and \(V^\vee\). In the diagonal-colour construction use scalar irreducible degree greater than all these dimensions and the copy convention of §80. Pair roles may be distinguished for the extra Frobenius prescriptions in §85, using the same prescription on the two members and all copies of a role. The type totals remain divisible by the required powers of three. These are the only raw choices for the helpers, apart from the distinct-operation symbol prescriptions below. In particular the action on the pair-constant, copy-constant part of the dual is fixed independent of the self colours.

The first groups are those after the main operation plus two copies of \(M_s\) per helper, paired perfectly by §81.2 and orthogonal to everything else. Indeed the old representatives are zero on all the helper primes. Removing all helper residues from a first class by the individual regular sources gives an old class, and the homogeneous helper equations have exactly the two constant copies as solutions by construction. The same proof gives the following decomposition of the dual tests, without needing invertibility of the entire helper matrix on \(V^\vee\).
\[
  \mathscr V=\mathscr V_0\oplus\bigoplus_{i>0}\mathscr V_i,\qquad
  v_i=U_i B_i,\quad U_i:\Lambda_i\longrightarrow V^\vee
                                   \text{ equivariant}.            \tag{181}
\]
Here \(\mathscr V_0\) is the actual main test space before the helpers, and each \(\mathscr V_i\) is the kernel of its own homogeneous helper Frobenius equations on the role inputs. In fact the correction after removing all helper residues belongs to \(H^1_{S\cup Q_0}\), so has zero readings at every helper by the reference choice. The copy and antidiagonal complements therefore have zero inputs. The map \(U_i\) is unique on the role module because the inertias give every role basis vector. All helper spaces are identified with one fixed finite space. This proves (181).

### 84.4. Canonical functionals

Let \(\Phi:A\to V^\vee\) be equivariant and of the shape
\[
                 \Phi(a,m)=a v_*+T m,\qquad T=T^{\mathsf t}.       \tag{182}
\]
Then \(\Phi(b)\) is a test and
\[
                          \mathcal O_b(\Phi(b))=0.                  \tag{183}
\]
Indeed equivariance gives \(T\) invariant as a bilinear form for the ordinary \(V\) action, and \(\rho_g^*v_*-v_*=Tz_g\) with contragredient action. Using \(H_0\) shows \(T(tN)=0\). By symmetry \(T\) descends to the label plane \(D\). Its invariant symmetric forms are multiples of the restriction of the permutation dot product. For example the label three-cycle acts unipotently with a single block of size two, so its fixed line lies in the radical of every invariant symmetric form, and the indicated nonzero example attains the bound. The dot product form extends to the invariant symmetric form \(B\) on \(A\) by the map \((a,m)\mapsto ap+m_0\) into the signed permutation module. Here \(m_0\) is the constant coefficient. Subtracting the induced map \(u\mapsto B(u,-)|_V\) with the required scalar reduces (182) to \(T=0\).

It suffices to prove the assertion after restriction to the kernel of \(\chi\), since its degree is prime to three and the total invariant rescales by that degree. For the case induced by \(B\), a global primitive of twice the contracted right side of (180) is
\[
                 \theta\cup B(b,b)+B((\theta b)\cup b).
\]
Pointwise products are used inside parentheses, and \(B\) is applied to the indicated tensor values. This follows on differentiating, using \(dB(b,b)=-2B(b\cup b)\) and \(d(\theta b)=-\theta\cup b-b\cup\theta\).

At \(S\) the scalar \(\theta\) is literally zero after this restriction. The primitive vanishes and the prescribed local correction is a cocycle paired with a coboundary. At the fresh primes the primitive is \(B(w,w)(\theta\cup\theta^2+\theta^2\cup\theta)\), inflated from a class on a cyclic group of order three. It vanishes locally by the order-nine lift as in §71. Elsewhere everything is unramified.

For the remaining case \(T=0\) put \(\ell=v_*\), \(u=\ell(z)\) and \(\gamma=\ell(m)\). These are scalar cochains and \(d\gamma=-u\cup\theta\). Use now a formal variable \(r\), with cyclic generator \(X\) such that \(r=(X-X^{-1})/2\), computed through \(r^4\) with \(X\equiv1\bmod r\). The module through \(r^3\) has action \(X^\theta\). The cochain
\[
 U_g=X^{\theta_g}u_g-r(1+r\theta_g/2)\gamma_g
\]
satisfies \(d'U=-r^2\ell\delta(b\cup b)/2\) by (132). For a global order-nine lift \(\widehat\theta\) split at \(S\),
\[
                         L=(X^{\widehat\theta}-1)/r\bmod r^3
\]
is a cocycle in that module with augmentation \(\theta\). Pair \(U\cup L\) using \([r^2]v\bar w\), where the bar inverts \(X\). Up to sign this gives the desired primitive for \(\Phi(b)=\theta\ell\). At \(S\) one has \(L=0\) and the test vanishes. At fresh primes \(u=\gamma=0\), and the local correction is zero. Elsewhere again everything is unramified. This proves (183).

## 85. Mixed three-operation symbols and selection for §84

Keep the main operation fixed. A helper contributes a vertex to a finite ordered set of possible helpers. We choose a set of six vertices from a sufficiently large such set. The helpers used in the final character and correction are precisely these six. In particular any discarded candidate has no local role in the final obstruction.

### 85.1. Reciprocity with an arbitrary main test

Use the coefficient notation of §84. On the main test space let \(\mathscr V_{00}\) be the strict subspace, with zero main residues. Given two distinct helpers \(j,k\), the mixed contribution of \(b_j,b_k\) on a test \(v_0\in\mathscr V_0\) is represented on the \(k\)-support by
\[
  \sum_{q\in k}\operatorname{inv}_q
       \Pi_{jk}(H_{0j}(v_0)\cup B_k),\qquad
  \Pi_{jk}(u,a,c)=\langle\delta(P_j a,P_k c),u\rangle ,
                                                                  \tag{184}
\]
where \(dH_{0j}(v_0)=v_0\cup B_j\). A common nonzero orientation factor is suppressed. The same rule applies to three distinct helpers \(i,j,k\) for a test \(U_i B_i\), with \(H_{ij}\) satisfying \(dH_{ij}=B_i\cup B_j\) and \(U_i\) applied to the first factor.

Here are details, including the case where \(v_0\) has nonzero old localizations. The tensor targets of the required \(H\)'s are sums of regular modules since at least one factor is regular. The cup products vanish in local cohomology by the cross and protected prescriptions. As in §76.4, Shapiro and Brauer injectivity give global primitives, chosen linearly in the main test.

One may enlarge the auxiliary protected set before constructing sources to kill the localized class group modulo three of the field of \(G\). Thus the primitives may be chosen unramified outside that enlarged set and the two supports concerned, by removal of the superfluous valuations as in §76.4.

Write \(D_{jk}=\delta(P_j\otimes P_k)\), and put \(\Gamma_{jk}(g)=D_{jk}(B_j(g),B_k(g))\). A primitive of the mixed term in (180) is
\[
                         D_{jk} H_{jk}+\Gamma_{jk}/2 .
\]
At a protected place write \(B_j=d c_j,\ B_k=d c_k\). Modulo a coboundary the difference of this primitive and the mixed local term in (180) is \(D_{jk}(H_{jk}-c_j\cup B_k)\). Indeed the pointwise product term and the two cross local terms give this equality upon subtracting \(dD_{jk}(c_j,c_k)/2\). At the added primes the local term vanishes. These statements at auxiliary protected good places use unramified representatives for the local terms.

Now apply reciprocity to the closed two-cochain
\[
                 \Pi_{jk}\big(H_{0j}(v_0)\cup B_k+
                                      v_0\cup H_{jk}\big).
\]
At a protected place \(H_{0j}(v_0)\) can here be replaced by \(-v_0\cup c_j\), since the difference is a cocycle paired against a coboundary. Thus the local contribution there is opposite to the preceding mixed obstruction, by swapping the degree-one factors. At the main primes the same argument uses \(B_j=B_k=0\). At the \(j\)-primes both \(v_0\) and \(B_k\) vanish. At the \(k\)-primes \(v_0\) vanishes, so only (184) remains. At all other places the ingredients are unramified. This proves (184).

For three helper indices \(i<j<k\), rotate the analogous formulas so that all mixed contributions involving all three indices are read on the last support with the *same* \(H_{ij}\cup B_k\). The three tests contract this symbol by the three summands of
\[
 \begin{split}
 \Pi_{ijk}(a,b,c)={}&
   \langle\delta(P_i a,P_j b),U_k c\rangle+
   \langle\delta(P_j b,P_k c),U_i a\rangle\\
   &+\langle\delta(P_k c,P_i a),U_j b\rangle .
 \end{split}                                                     \tag{185}
\]
In fact cyclic rotation has positive sign by (184) and the swap of two first-degree cup factors. This also follows directly from reciprocity for \(H_{ij}\cup B_k+B_i\cup H_{jk}\). The contraction (185) describes the simultaneous linear functional on the direct sum of the three helper test spaces.

### 85.2. Prescribing the symbols before learning other entries

The possible mixed changes on \(\mathscr V_0\) for each pair of helpers are **all** of
\[
                      (\mathscr V_0/\mathscr V_{00})^* .          \tag{186}
\]
They may be prescribed as absolute contributions. Independently, for each triple of helpers one can prescribe any tensor symbol in (185) after contraction, i.e. any linear combination of the displayed evaluations as a functional on the three helper spaces. Here each occurrence of \(a,b,c\) denotes a vector in the relevant \(\Lambda_i\), not a scalar or a restriction to the identity basis.

To prove this, choose the candidate operations successively and fix all primitives involving only earlier operations before choosing primes in the next one. In a new candidate for \(k\), a commutator of a conjugate of a main inertia with a conjugate of a \(j\)-inertia changes the reading on \(H_{0j}(v_0)\) by
\[
                   \pm v_0(g I_q g^{-1})\otimes h e_l ,
\]
where \(q\) is a main prime, \(e_l\) an identity basis vector of any role in \(j\), and \(g,h\) arbitrary lifts. This follows by restricting the cup differential to the kernel of the coefficient actions. The two inertias have zero opposite readings. Such changes have zero effect on all first cochains which are cocycles on that kernel, including each individual regular source and all the unrestricted main tests. They fix the original auxiliary data unramified at these primes. They change no other required mixed symbol. Likewise using the inertias of two earlier helpers \(i,j\) gives the arbitrary tensor of their translated role basis vectors on \(H_{ij}\), with no other such changes.

For a candidate role in the latest helper the last factor is its identity basis vector. This suffices by simultaneous equivariance. Use the same readings on every candidate for that role. The two members of a pair contribute a factor two, and the copies contribute a factor one in the coefficient field. Thus the prescriptions commute with selection by self colours and with off-diagonal assignments within the new operation, since the primitives of earlier operations are unramified at its primes.

For (184) the contractions against a given main inertia span every linear functional on its \(V^\vee\)-reading, since \(P_j,P_k\) are onto and \(\delta(A,A)=V\). Equivalently one can use just \(\delta(P_j a,w)\). The kernel of all main inertia readings is exactly the strict space. This proves the asserted variation (186). The base contribution itself belongs to (186), since the strict vanishing of §84.2 holds for each subfamily and one can subtract its singleton and empty-subfamily values. For (185) the value itself is always in the tensor span by (184). Therefore absolute prescriptions are possible in both cases.

### 85.3. Exact annihilator of the helper triple changes

For any fixed list of at least three helpers, the annihilator in their direct sum of test spaces of all (185) consists precisely of the common systems
\[
                     U_i=\Phi P_i\quad\text{for all }i,
                       \qquad\Phi\text{ as in (182)}.              \tag{187}
\]
Indeed if \(P_k c=0\) then (185) forces \(U_k c=0\) since the other two inputs give all of \(V\) under \(\delta\). Thus \(U_k=\Phi_k P_k\), and \(\Phi_k\) is equivariant by surjectivity of \(P_k\). Take two scalar units \(w\) and one vector \((0,m)\) as the three projected arguments. This equates the values \(\Phi_i(w)\) and \(\Phi_j(w)\) on every \(m\). Next take one scalar unit and two arbitrary vectors. This says the vector blocks of any two \(\Phi_i,\Phi_j\) are transpose to one another. There are at least three indices, so all blocks coincide and are symmetric. Conversely such a common map annihilates (185) by expansion and belongs to every kernel by the affine Frobenius condition. This proves (187).

For every common map in (187), \(\Phi b_0\) is a main test by (179). On any family for which the main functional has been made zero, (183) therefore shows that the residual helper equations annihilate (187). This is the required compatibility. In particular, after fixing all terms with at most two helper indices and achieving the main equations, a suitable tensor contribution from the triples can cancel the remaining functional on all helper tests.

### 85.4. Finite selection without advance knowledge of lower terms

There is an order issue in the preceding statement. The one-helper terms and some two-helper terms need not be known at the time we prescribe the mixed entries. The following finite selection resolves it. All finite colour sets below depend on the fixed main operation and the prescribed helper roles. They do not grow with the number \(n\) of candidate helpers.

The main functional is the empty-family value, a sum of singleton terms, and the sum of mixed entries in (186). Each singleton depends on that helper alone, since the main test is fixed, and the local terms at unused candidate places are unramified. Similarly, on a helper test the terms of the functional other than (185) involve at most two helper indices, including that of the test. These are read by a vertex colour and an ordered pair colour, with the main operation understood to be fixed throughout. To see the dependence explicitly, polarize (180) as a sum of terms supported on one or two operations and pair with the single test from (181). Such a term can be computed on the subfamily consisting of the operations involved and the operation of the test. Adding any other operation gives zero correction for that term at its support by unramifiedness. Thus the colours need record only finite lists of values on fixed bases.

Prescribe in advance a pattern of pair entries in (186) on six ordered vertices. Set all entries zero except one cancelling the main empty-family value. Choose all \(\binom n2\) labels independently and uniformly in (186). There is an assignment for which every subset of size at least \(n/c\), with \(c\) the number of singleton colours, has at least \(c_1 n^6\) increasing six-tuples realizing this pattern, for a constant \(c_1>0\). Indeed each count has mean at least \(2c_1 n^6\) for suitable \(c_1\), and changing one label affects at most \(O(n^4)\) summands. The bounded-difference inequality gives failure probability \(\exp(-c_2 n^2)\) for each subset, allowing the union bound over \(2^n\) subsets. Equivalently, expose labels in order. Each conditional-mean martingale difference is centered and bounded by \(C n^4\), so its conditional exponential moment at \(s\) is at most \(\exp(s^2 C^2 n^8/2)\) by the elementary two-endpoint convexity bound. Multiply the bounds and optimize at \(s\) of order \(n^{-4}\).

Fix such pair labels. For **any** assignment of the still unknown vertex and pair colours, choose a largest singleton colour subset. Among its pattern-realizing six-tuples some common table of all the vertex and pair observations occurs on at least \(c_3n^6\) tuples. Specify a deterministic tie rule for these choices. Their main functionals vanish because the six singleton terms cancel and the mixed contributions are as prescribed. Among these tuples one can pack \(\gg n^3\) with no shared triple, by greedy deletion of \(O(n^3)\) tuples at a time.

Choose independently uniform labels for every triple in its finite tensor image. For any fixed table and any prescribed triple pattern on six vertices, the probability of no realization on the packed tuples is at most \(\exp(-c_4 n^3)\), with \(c_4>0\) independent of \(n\). There are only \(\exp(O(n^2))\) possible vertex and pair colour assignments and a bounded number of patterns. Thus the labels can be fixed, before choosing any candidates, so every such colour assignment has the desired property for **all** triple patterns on its selected table. This does not require independence between the eventual observed colours and the prescribed labels. The finite assignments can also be found by enumeration.

Realize the fixed labels by §85.2 and observe the colours. In the selected common table the terms with one or two helper indices annihilate (187), because the main equations vanish and the actual triple terms on any tuple already annihilate that subspace. By §85.3 there is a triple pattern cancelling this table on all helper tests. Use the guaranteed tuple realizing that pattern. The full functional vanishes by (181), so Poitou–Tate gives (180). This proves the retention assertion of §84 under the indicated assumptions.

## 86. Obtaining the initial last block for the full residual module

This section resolves the additional last-block question in §74. Here the scalar \(\Theta\) has order \(3e\). We vary it by \(e\theta\) with new split supports. This is the step **before** first-pairing minimization, so the new first spaces at the end of this section are not prescribed.

### 86.1. Inputs and conclusion

Let \(e=3^j\ge3\), \(N=M R_e\), and use the signed framework of [e8-initial §§41–48](e8-initial.md). Assume the following data.

1. There is an initial \(Z\) through \(M R_{2e}\) with \(z=Z\bmod t^e\) and \(z\bmod t=\eta\), where \(\eta_g=gp-p\) as in §84, nontrivial in \(H^1(k,M)\). The independent label action and the regular residual pairing \(\beta\) are as there. Use the translation hypothesis \(z(H_0)=tN\).
2. At split controls \(S\) require coefficientwise local first Kummer classes in the scalar trivialization, including freedom to add these at every new degree of the last block. The dual conditions after \(\beta\) are the opposite-sign first Kummer conditions. For every root in the isolated contact list there is a control with residual and sign split, \(z_1(I_r)\) a nonzero multiple of \(r\), and first Kummer inertia constrained to that line. Use \(\beta(r,r)\ne0\) and that an operator preserving all these lines is scalar, as in [e8-initial §41.3](e8-initial.md).

3. At every existing scalar support the original action is residual split, with decomposition equal to scalar inertia in the cyclic field. There the class is locally a coboundary and prescribed primitive comparisons can be maintained on extending through the last block. One may fix those local lifts or use the usual pure inertia freedom of §71 wherever it preserves the earlier comparisons. Elsewhere take unramified conditions. Use a signed cyclic lift of \(\Theta\) through order \(9e\) split at \(S\) and unramified off the existing supports, or the divided variant below.
4. New supports as in §84 can be introduced with **identity** references on all the fixed data, protected columns zero and prescribed finite cyclic liftability. These include the deeper data needed for prior primitive comparisons, for which no nonzero first Frobenius matrix is required.

Then after such a change the given \(z\) has an extension through \(M R_{3e}\) with these local conditions, and a coboundary at every new support. The extension through \(2e\) may change, by the affine transport (131). At earlier supports the change through \(2e\) is by local coboundaries and scalar trivialization as in (133). At these residual-split scalar places the auxiliary sources with zero protected columns vanish literally through \(2e\) if the regular coefficient action splits there. In general retain the local coboundaries in (133). The old data up to the first \(e\) digits do not change. This is a residual assertion. It has no claim of genuineness on the new primitive factor by itself.

The same proof applies to \(e=1\) provided the isolated inertia readings required of \(z_1\) are instead available for \([t]Z\). In this case \(tN=0\).

### 86.2. The two kinds of equations on the type sums

Take \(A=\chi(\mathbf F_3\oplus N)\) with affine term \(z\), and \(\widetilde A=\chi(\mathbf F_3\oplus M R_{2e})\) with affine term \(Z\). Let \(m_i\) range over all of \(N\), with representatives \(\widetilde m_i\) of degree less than \(e\) in \(t\), and use \(w_i=(1,m_i)\), \(\widetilde w_i=(1,\widetilde m_i)\). For \(G\) take a finite Galois quotient recording the signed coefficient and scalar actions, \(Z\) and the old last-obstruction test space \(\mathscr V\) on \(N^\vee\) with its indicated local conditions. Use a section lifting \(Z\) through \(R_{3e}\) with zero value above zero to form a cochain \(\widetilde Z\) factoring through \(G\). Write \(d\widetilde Z=t^{2e}C_Z\), and \(L_Z\) for the relative Poitou–Tate functional with the original local choices. The change on the old tests has the common orientation factor of (130). Denote the displayed right side of (130), without that factor, by \(R_y(K)\) for \(y\in\mathscr V\). The type sums \(K\) are to satisfy
\[
                         K=K^\#,\qquad K_A w=0 .                  \tag{188}
\]

There are additional equations from the local Frobenius of the transferred cochain. Let \(\Phi:A\to N^\vee\) be equivariant with \(\Phi(a,m)=a\ell+T m\), \(T\) symmetric. By the translation hypothesis \(T(tN)=0\), so symmetry gives a form on \(M\). Equivariance imposes \(\rho_g^*\ell-\ell=T\eta_g\) in \(N^*\).

Taking \(g\) an old full inertia shows that \(\ell\) uses only the constant coefficient, since \(x-1\) generates \((t)\). The restriction of the operator of \(T\) under \(\beta\) to the label plane \(D\) is a scalar times inclusion. Indeed on the independent \(S_3\) of labels, \(M\) is the permutation module \(P\) plus trivial summands. There are no maps \(D\to\mathbf F_3\), and \(\operatorname{Hom}_{S_3}(D,P)\) is one-dimensional by restriction to a letter stabilizer. The nontriviality of the class of \(\eta\) therefore forces \(T(D)=0\). Thus \(\ell\) is an invariant ordinary functional on \(M\), also vanishing on \(D\).

Use \(\widetilde\rho\) for the unsigned coefficient action through \(2e\), and impose in addition to the old test equations
\[
 S_\Phi(K)=\sum_{i,j,g}K_{ij,g}\chi_g
 \left\langle\ell+T m_{i,0},\,
          [t^e]\big(\widetilde\rho_g\widetilde m_j+Z_g\big)
 \right\rangle=0 .                                               \tag{189}
\]
Here \(m_{i,0}=m_i\bmod t\). In fact on transferring (131) by the source array, at a fresh prime the degree-\(e\) component of \(m'(F_q)\) may be nonzero since (188) has only the lower affine module. When the physical version of \(C_Aw=0\) holds, \(m'(F_q)\) is divisible by \(t^e\) and \(\theta(F_q)=0\). The full local correction for Frobenius is then \(m'(F_q)/t^e\) in the last block. Its evaluation on a test with respective inertias \(\Phi(w_i)\) sums to (189). Such a test has zero Frobenius, so the particular local inertia correction is immaterial.

### 86.3. Simultaneous solution of the linear equations

We claim that (188) permits the values of \(R_y\) cancelling \(L_Z(y)\) for all the old tests and at the same time (189). It suffices to prove
\[
   R_y+S_\Phi=0\text{ on (188)}
                      \quad\Longrightarrow\quad L_Z(y)=0,         \tag{190}
\]
since the unknown common orientation factor can be absorbed by scaling the prescribed old values. We give three steps.

**The symmetric matrix vanishes.** Apply the row-functional argument of §72.2 to the putative relation in (190). The extra coefficients of \(S_\Phi\) at \(g=1\) vanish by our degree choice for \(\widetilde m_j\). Thus the same equations with \(\alpha_i,\ell_i\) hold at the identity. For any \(h\) in the kernel of the residual action, sign, scalar and \(z\), the action on \(A\) agrees with that of the identity. Taking the symmetric raw coefficients with letters \(h,h^{-1}\) and subtracting the identity coefficients gives directly
\[
                 y_h(m_j-m_i)
       +\tfrac12\langle T(m_{i,0}-m_{j,0}),[t^e]Z_h\rangle=0 .    \tag{191}
\]
Indeed \(\widetilde\rho_h=1\), and \(Z_{h^{-1}}=-Z_h\). This subtraction can equivalently be made in (188) on two opposite off-diagonal entries using \(h-1\) and \(h^{-1}-1\).

Identify the dual \(N^\vee=N\chi\) using
\[
                   \beta_e(v,m)=[t^{e-1}]\beta(v,\bar m).
\]
Take an initial total inertia \(\tau\) of scalar value one and trivial residual and sign action. Starting with \(I_r\) at an isolated contact, repeat \(h\mapsto[\tau,h]\) exactly \(e-1\) times. On \(Z\) and \(y\) this successively multiplies the readings by \(x-1\), since the second letter acts trivially on the coefficients. Thus the resulting \(h\) has \(z_h=0\) and
\[
                [t^e]Z_h=[t]Z(I_r),\qquad
                         y_h=t^{e-1}y_0(I_r).
\]
At \(e=1\) use \(I_r\) itself. Relation (191) says that \(T\), under \(\beta\), sends the nonzero radial \([t]Z(I_r)\) to \(2y_0(I_r)\), radial by the first Kummer condition. The root hypothesis forces \(T\) scalar. Since it kills \(D\), it is zero.

**The invariant term is an old test of zero obstruction.** For this calculation put
\[
 l_g(m)=[t^e]\ell(\widetilde\rho_g\widetilde m),\quad
 u_g=[t^e]\ell(Z_g),\quad
 y^\ell_g(n)=l_g(\rho_g^{-1}n).
\]
The degree-less-than-\(e\) representatives give
\[
 l_{gh}(m)=l_g(\rho_hm)+\chi_g l_h(m),\qquad
 u_{gh}=u_g+\chi_g u_h+l_g(z_h).
\]
In particular \(y^\ell\) is a dual cocycle. Averaging a summand in (189) with its reverse gives
\[
 \tfrac12\{l_g(m_j)+u_g+\chi_g(l_{g^{-1}}(m_i)+u_{g^{-1}})\}
               =\tfrac12 y^\ell_g(\rho_gm_j+z_g-m_i).
\]
Thus \(S_{\ell}=R_{y^\ell}/2\). In the \(\beta_e\) coordinates
\[
                         y^\ell_g=\ell^\sharp
                                      \frac{x^{\Theta_g}-1}{t},
                                                                  \tag{192}
\]
where \(\ell^\sharp\) is the vector representing \(\ell\) under \(\beta\). Indeed \(y^\ell_g(n)=-\chi_g l_{g^{-1}}(n)=-[t^e]\ell(x^{-\Theta_g}\widetilde n)\). Subtracting the identity from the power of \(x\) does not change this coefficient. Conjugating \(t\mapsto-t\) gives (192). All divisions use the power series before truncating.

The formula extends through \(R_{3e}\) using the signed higher lift of \(\Theta\). It is a dual test since its localization is zero in cohomology at split controls, has zero scalar-trivial Frobenius through the required \(e\) digits at scalar supports, and is unramified elsewhere. Indeed any discrepancy of the chosen exponents by a multiple of \(3e\) changes the divided expression only in degrees at least \(3e-1\). Now pair \(\widetilde Z\) with this closed lift by \([t^{3e-1}]\beta(v,\bar w)\). Its differential gives the contracted obstruction, and the relative local terms are zero by split scalar at the controls, local coboundaries of the full extension at scalar supports and unramified cups elsewhere. Thus \(L_Z(y^\ell)=0\).

In fact global liftability to \(9e\) is unnecessary in this argument if the local lifts of §71 are available. The formula (192) extends canonically through \(R_{3e-1}\), and \(\ell(\widetilde Z)\) lies in \(tR_{3e}\) since \(\ell(\eta)=0\). The same top-coefficient pairing is defined on these two spaces. At the controls and scalar supports use local exponents lifted one order farther, choosing split lifts when the scalar splits. The ambiguity in the last partner coefficient pairs to zero even on cochains. This gives the same local vanishing.

**The alternating remainder.** Absorb \(y^\ell/2\) into \(y\). The remaining relation \(R_y=0\) gives \(y=\Omega(z,-)\) modulo a coboundary by §72.2, with \(\Omega\) alternating with multiplier \(\chi\). Its operator under \(\beta_e\) commutes with \(x\) by the full scalar inertia. Thus
\[
                 y=B(t)z,\qquad B(t)=\sum_{i=0}^{e-1}B_i t^i,
               \qquad B_i^\dagger=(-1)^{i+1}B_i
\]
in the \(\beta_e\) coordinates. Here \(\dagger\) is adjoint under \(\beta\). To obtain the displayed commutation use that multiplication by \(t\) is a polynomial in \(x\), and the commutant of \(t\) on these copies of \(R_e\) is the matrix ring over \(R_e\).

At isolated inertia \(z_0(I_r)=0\), all higher coefficients are radial and \(z_1(I_r)\) is nonzero when \(e>1\). In degree \(i+1\) one sees successively that \(B_i\) preserves every root line, for \(0\le i<e-1\), since previous coefficients are scalar. These matrices are therefore scalar, necessarily zero for even \(i\). The remaining \(B_{e-1}\) is skew. Its restriction to \(D\) is scalar times inclusion by the same independent-label argument as in §86.2. A skew operator acting by a scalar on a nonisotropic label root has that scalar zero. Thus \(B_{e-1}\eta=0\), and the whole test is \(d_-(t)z\) for a scalar odd polynomial.

Apply (126) on \(M R_{3e}\) with \(I=t^{2e}M R_{3e}\) and pairing
\[
                     [t^{3e-1}]d_-(t)\beta(v,\bar w).
\]
It is skew with multiplier \(\chi\) and contracts \(C_Z\) with this test up to a unit. At the controls the complementary coefficient pairs have opposite signs and are both local first Kummers, so their cups vanish. At scalar supports use the full local coboundaries and elsewhere the unramified choices. This proves (190) and gives the desired \(K\).

### 86.4. Physical realization and the canonical sum

Take three kinds of operations, one of type sums \(K\) chosen above and two of zero type sums. In **each** kind take the full list of \(m_i\) with physical type multiplicities divisible by the required powers of three. Use the bilinear matrix (136) on pair-constant positions with \(B=0\), the designated type sums in the upper left, and identity on the nondegenerate complement. This gives the desired sums exactly and kills \(w\) on the lower affine module on every row by (188). Take copy and antidiagonal completions invertible on \(N^\vee\) just as in §84.3. All individual protected columns are zero. Require raw cross readings zero for distinct operations and identity references on the old unrestricted \(N^\vee\) classes for the enlarged protected set, besides the prescribed fixed data. Cross readings need only be prescribed on the original regular modules. All these are the split choices of §84.

For each operation \(i\), use \(\Lambda_i\) and \(B_i\) as for a helper, with one summand per role. Use
\[
 P_i(e_{l,g})=g w_{j(l)},\qquad
                    \widetilde P_i(e_{l,g})=g\widetilde w_{j(l)}
\]
where \(j(l)\) is the type of the role \(l\). In particular \(P_i\) is onto. Define \(b\) by the sum of the \(P_i B_i\) in the chosen family, and define \((\theta,m')\) by the upper projections. Apply (131) to \(\widetilde Z\). The local last-block lifts at all new primes exist since the first two blocks there are coboundaries by §72.1. At earlier places transport the original choices by (133).

The last dual space decomposes into \(\mathscr V\) and the three homogeneous role kernels \(U_i B_i\), as in (181), now with \(N^\vee\) in place of \(V^\vee\). For every choice of one operation of each kind the old test equations have been solved by (130) and the sums \(K,0,0\). The simultaneous new functionals annihilate every common canonical system \(U_i=\Phi P_i\) as in (182). Here are the extra details compared with (183).

* The original \(C_Z\) part of (132) contributes zero to these regular-source tests, before the fresh corrections in (189). More generally if \(v=U B\) is any such projection, pull \(C_Z\) back by the dual of \(U\) to the Tate dual of the regular module. It has a one-cochain primitive \(h\) **on \(G\)**, since the dual is a sum of induced modules from the trivial subgroup. Take \(h\cup B\) for the global primitive. At each protected place subtract from \(h\) the dual image of a local primitive of \(C_Z\). This difference is closed and pairs with the local coboundary \(B\), so contributes zero. At new primes \(h\) has zero reading because the primes split \(G\). The unramified terms elsewhere vanish. This comparison uses the original local lifts transported in (133), whose old discrepancies in the last block are unchanged.
* For the quadratic part use §84.4. The form of \(T\) on \(M\) kills \(D\), so \(B((a,m),(c,n))=\langle Tm_0,n_0\rangle\) is now the invariant symmetric extension on \(A\). At each new support \(b=\theta w_i\), still giving a primitive inflated from the cyclic group. For \(\ell\) use the same formal-variable calculation with \(\ell(z)=0\). In this case \(\gamma=\ell(m)\) need not vanish at a fresh prime, but equals \(\theta\ell(m_{i,0})\) there.
 Since \(U\) in that calculation is divisible by the formal variable when \(u=0\), only the first two coefficients of \(L\) are needed. They are determined by the cubic \(\theta\) alone. Thus this primitive also factors through the local cyclic group of order three at every new support, and the further local lift kills its degree-two class. In particular no requirement that \(\gamma\) vanish at these primes has been used.
* The remaining local terms at new places are precisely the common-unit multiples of (189), zero by the choice of \(K\). Indeed \(\Phi b\) is pure inertia there and \(\ell,T\) use only the constant vector coefficient. This establishes the canonical vanishing.

### 86.5. Three kinds of candidates

Prescribe three finite sets of \(n\) candidate operations in order, one set for each kind. Retain one candidate of each kind. On the three homogeneous test spaces the contributions involving all three selected indices are exactly (185). The original \(C_Z\) part and fresh local corrections have at most one index for these tests, and the mixed symbol calculation is unchanged. In more detail the only quadratic term in (132) is the same \(\delta\)-term. At a distinguished fresh prime the cross operation readings vanish even on the regular modules. The principal \(\widetilde A\) projection therefore has the same local readings there regardless of any other selected operations. At protected places all \(B_i\) are local coboundaries. This gives the rotation formula of §85.1 for the terms with three distinct indices.

Independently for each triple choose an arbitrary label in the linear image of (185) by §85.2. The commutators involve two earlier helper-type inertias for this purpose, since even the operation with nonzero type sums uses the full regular-role description. The rigid role kernels, the zero cross prescription and the older finite data are preserved. The image has exactly the annihilator (187) by §85.3, now applied to three operations with all \(m_i\). In particular the remaining terms are always in this image after removal of the prescribed triple value.

Use the three-set selection argument of [conductor_three §43.8](conductor_three.md). The remaining terms are determined by finitely many vertex and pair colours, including the values on fixed bases of the three role kernels. By independent uniform choice of the \(n^3\) labels, for any colouring whose residual entries all belong to the image, the probability no triangle cancels those entries is at most \((1-1/h)^{n^3}\), where \(h\) is the cardinality of the image. This dominates the union over \(\exp(O(n^2))\) colourings. Fix a successful table first, then realize the candidates. The actual colouring satisfies the hypothesis by §86.4. Thus on one triangle every new test obstruction vanishes. Together with the old equations this gives the claimed extension by Poitou–Tate.

The selection uses no independent control of two self readings within a physical pair. The candidates of one role have common extra Frobenius data in the symbol prescription. This is why the invertibility on the opposite and copy-complement slots of the **dual** is useful. The existence of the starting \(Z\) through \(2e\), its original first Kummer controls, and all later integral identifications still have to be supplied separately.

## 87. Joint random operation with a nonzero old scalar Frobenius

This is the variant proposed in connection with [e8-initial §50](e8-initial.md). It strengthens §80 to joint tuples in both signs using the argument of [xu_reciprocity §61](xu_reciprocity.md), with a different matrix constraint. The old scalar \(a\) is already present, and a new cubic change \(\theta\) gives \(a'=a+\theta\).

### 87.1. Reference and coefficient data

At the fresh supports use pure first conditions of zero Frobenius in the \(a'\)-trivial frame. Let \(\tau\) be residual split with \(a(\tau)=1\). At these supports require old references
\[
                   \tau\delta_i,\qquad\delta_i\in\Delta,
                                                                  \tag{193}
\]
including a distinguished anchor with \(\delta_i=1\). Here \(\Delta\) fixes the residual field including the sign, the old scalar, and the specified deeper data. Use the **residual** regular group \(G\) split by \(\tau\) and \(\Delta\). Do not put \(a\) in this group. Record (193) on all further stated finite data. At old scalar supports keep the prior first conditions by requiring \(\theta\) split. At the old controls use the former first conditions, and at all other places outside the fresh support the unramified conditions. At the ordinary applications of this calculation \(\tau\) is an old full good inertia with \(z_1(\tau)=0\). For retaining \(Z_2=\eta+t z_1\) below, require \(Z_2\) zero on \(\tau\) and all \(\delta_i\). All fresh primes are good and split on the old residual action. Additional requirements on \(f\), in particular vanishing in the simultaneous pure and cubic-twist application, are separate prescribed readings.

Use the finite list of direct sums \(B=M_+^{h_+}\oplus M_-^{h_-}\) with \(0\le h_\pm\le8\) and \(h_++h_->0\). For each \(G\)-submodule \(U\subset B\), let \(S_U\) have the pulled-back old local conditions and \(S_{U^\vee}\) their duals. Retain the original local conditions at any auxiliary good places. Take bounds
\[
 \begin{split}
 \dim\{x\in H^1_{S}(k,B/U):x|_\Delta=0\}&\le b,\\
 \dim\{y\in S_{U^\vee}:y|_\Delta=0\}&\le b,\\
 D_U=\dim S_{U^\vee}-\dim S_U&>2b+25000
             \quad\text{if \(U\) is not diagonal}.                \tag{194}
 \end{split}
\]
Here \(S\) includes the true old controls and old scalar supports, and a diagonal submodule means \(M\) tensored with a sign-graded multiplicity subspace in the sense of the cited §61.1. Choose the elements \(\delta_i\) to detect all the indicated classes modulo invisibility on \(\Delta\), including the zero-submodule cases. Enlarge the reference data for the final \(\tau\delta_i\) also to record the old unrestricted classes on \(B\) relative to the enlarged protected set, once that set is fixed.

For clarity, in the deep setting of [e8-initial §§45.3,49,50.2](e8-initial.md), the bound \(b\) in (194) can be taken to be \(128(70+16b_\Psi)\) for a bank of \(b_\Psi\) auxiliary classes per sign, under the stated hypotheses there. The argument bounding the elementary additive quotient and the residual inflation term is by target dimension, so applies to every such subquotient and its dual. Removing the old actual \(X_j\) and including the two-layer \(\xi^0\) instead uses the independent readings of §50.2, before constructing \(X_1\).

The last inequality in (194) follows with this predetermined bound from the contact-surplus construction in [e8-initial §45](e8-initial.md) by the proof of [xu_reciprocity §61.1](xu_reciprocity.md). Indeed the contribution at an isolated root is strictly negative unless \(U\) is stable under \(P_r\otimes1\). All these stabilities imply stability under the full matrix algebra on \(M\), hence a multiplicity subspace. A negative-sign element forces that subspace to be sign-graded. At an old residual-split scalar place a pure first condition contributes zero for any \(U\), and a single graph from residue to Frobenius contributes at most zero. The bounds at the remaining places scale with dimension as before. Any additional deep fields beyond those specified in the cited bounds require their own verification of the first two inequalities.

### 87.2. Random equations and the anchor

Use \(n\) pair roles with each reference type represented a multiple of three times, allowing the higher cyclic liftability counts of §68.4. Prescribe the pair-constant raw matrix
\[
                       C=-1+D,\qquad D\mathbf 1=0,                 \tag{195}
\]
where \(1\) denotes the identity operator. Choose the self-adjoint variable part of \(D\) uniformly subject to the displayed equation. The optional fixed offset of §78.1 kills the constants as well. Use the paired and copied completions as in §80, with complement equations invertible in both first signs. In particular any solution is constant on the members of each pair and on identical role copies. The scalar projection of (195) has row sum \(-1\), so the effective new scalar \(a'\) vanishes on the chosen Frobenius. This uses \(a(\tau\delta_i)=1\). The protected total of the scalar correction is zero by multiplicities.

For a simultaneous tuple of first solutions in \(B\), write \(m_i\) for their common residue vector on the \(i\)-th role, and \(x\) for the old unrestricted class after removing the individual regular sources with these inputs. The fresh equations are
\[
          m_i-v-(Dm)_i=x(\delta_i),\qquad v=x(\tau),               \tag{196}
\]
using the trivial residual action of both letters in (193). Put
\[
 U=\operatorname{span}\{\,\rho_B(g)(m_i-m_j):\ g\in G,\ i,j\,\}.
\]
The array \(Dm\) belongs to \(U^n\) since \(D\) kills all constant inputs in the group ring. By the anchor equation \(m_i\equiv v\bmod U\) at the anchor, hence at every role. Project \(x\) to \(B/U\), obtaining \(\bar x\). It is unramified off \(S\). Indeed at any additional protected place the projected removed terms have constant input \(\bar v\) throughout and give zero localization by multiplicities. Thus (196) and the detecting references give at most \(3^b\) possibilities for \(\bar x\), and that class determines \(\bar v\). No invariance of \(\bar v\) under the residual group is required.

### 87.3. Excluding all nondiagonal images

Fix a nondiagonal \(U\), of dimension \(d\), and a projected class \(\bar x\). Consider the preliminary candidates \((m,x)\) with \(m_i\equiv\bar x(\tau)\bmod U\), the given projection, and the required localizations away from the new places. This list is independent of \(D\) by the fixed protected columns and residue removal. For each candidate complete it by its indicated source terms on any common preliminary realization of the primes for these columns. The difference of two such completions lifts to a global class on \(U\) since the projected old classes and the projected residue inputs agree. Away from the additions it has the pulled-back local conditions on \(U\).

Consequently by reciprocity the possible \(m\) are in an affine subspace of \(U^n\) up to the fixed translate, cut out on differences by the readings \(y(\tau)+y(\delta_i)\) of \(y\in S_{U^\vee}\). Their rank is at least \(\dim S_{U^\vee}-b\) by subtracting the anchor reading, then using detection. The factor two from physical pairs is harmless. For a fixed \(m\), differences of eligible \(x\) are images of \(S_U\), with the unramified condition also at the fresh primes by split residual action. Thus the total number of candidates, including the cost of \(\bar x\), is at most
\[
                              3^{nd-D_U+2b}.
\]
This counts the possible outputs \(x(\tau)+x(\delta_i)\) as well. We have not required liftability of arbitrary dual classes to \(B^\vee\), or injectivity of \(H^1(k,U)\to H^1(k,B)\).

For any fixed \(m\) generating this \(U\) by differences, subtract a constant array to give zero at the anchor. This leaves \(Dm\) unchanged. The probability of any prescribed output of \(D\) is at most \(3^{-(n-1)d+d(d-1)/2}\) by (166), applied to the \(G\)-module \(U\) and one indicator. Its proof uses only the signed group-ring symmetry and the spanning property, and does not require a perfect pairing on \(U\). Therefore the expected number of surviving candidates for this submodule is bounded by
\[
                            3^{-D_U+2b+d(d+1)/2}.
\]
The \(81\) choices of multiplicities have at most \(3^{128^2}\) subspaces each, and \(d(d+1)/2\le8256\). The choice (194) gives total expectation below one. Thus a single raw matrix works for all the indicated tuples. The fixed offsets, antidiagonal completion and copying steps do not enter the estimate, as in §80.2.

### 87.4. Exact kernel and all visible readings

Let \(I_s\) be the old first space in sign \(s\) invisible on \(\Delta\). The subspace of the new first group killed by every fresh inertia difference is precisely the image of
\[
              x\in I_s\longmapsto
                        x+\sum_{q} B_q\big(x(\tau)\big),           \tag{197}
\]
with the sum over physical sources. Indeed if residues are constant, the anchor gives their value \(x(\tau)\). The removed terms have zero protected localization, hence \(x\) is an old first class and (196) says it is invisible. Conversely the displayed map works by (195)–(196). It is injective since a coboundary has zero fresh residues. In particular this version has **no separate constant summand**. When \(x(\tau)\) is a torsion parameter, the added term is exactly \(\theta x(\tau)\). The older torsion \(a v\) then becomes \(a'v\). The scalar-only and auxiliary readings described in [e8-initial §§49–50.2](e8-initial.md) are preserved at all prior inertias since the aggregate in (197) has zero protected localization.

Let \(W_s\) be the quotient by (197), and choose representatives of bases. On **products of conjugates of fresh inertia differences** their joint readings attain
\[
                     \bigoplus_s \operatorname{Hom}(W_s,M_s).
                                                                  \tag{198}
\]
Indeed for any tuple of up to eight classes per sign independently linearly independent in the two quotients, the corresponding \(U\) is diagonal. If it were proper, some nonzero combination in one sign would have all differences zero, contradicting (197). Thus all readings on every such tuple are obtained by these products, since on the residual kernel the readings are additive and conjugation is the \(G\)-action. A proper joint image on the full basis would have a nonzero annihilating functional, which after separate basis changes in each sign would use at most eight classes in either sign, a contradiction. This is the bounded-multiplicity argument of [xu_reciprocity §61.5](xu_reciprocity.md).

Finally the marked second class is transported explicitly. The affine module with term \(\eta\) factors through \(G\). Project the sum of fresh regular sources to \((\theta,m)\) in that affine module with input \(w=(1,0)\). The fresh Frobenius is \((-1,0)\) and the inertia \((1,0)\). Thus
\[
                      Z'_2=(1+t\theta)Z_2-t m
\]
is the marked cocycle in the new action by (131) modulo \(t^2\), zero at every fresh prime. As in (133) the old local conditions persist. In particular \(z'_1\) vanishes at the new inertias, and its prior residual-split inertia readings are unchanged. The differences in (198) fix \(Z'_2\): the two inertias have identical scalar and marked readings, so their difference is in the kernel of both, normal over the residual kernel with the indicated affine action. If a higher scalar lift was imposed, normalize the individual inertias to have equal high scalar readings by powers congruent to one modulo three. All first readings are unchanged. These products fix all the specified earlier data unramified at these fresh primes. Higher marked digits are not asserted to be equal by this argument.
