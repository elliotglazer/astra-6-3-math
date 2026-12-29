> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 4433–4640*

## 59. Independent audit of family_geometric §§61.1, 70–71 and 73.1–2

This concerns the actual type-identity torsor \(\mathcal T\) in the proposed sufficiency proof there. I use \(\Lambda=\operatorname{Pic}\bar X\), \(N=\Lambda^\vee\), and \(\mathbb T\) with character lattice \(\Lambda\) in this audit. These letters have local meanings in this section. I found a repair needed in the reference to §43.2 below. My check concerns the starting conditions and their normalizations. It does not certify the later geometric construction or the signed scalar argument.

### 59.1. Necessity and the finite test

The norm of the torsor over line sections is a torsor on the Grassmannian minus the finite set of contained lines. This follows by taking determinant norms of the geometric frame bundles along the finite flat family of intersections. Equivalently take the pushed-out Weil restriction by the torus norm, which gives the same construction in split coordinates. At a geometric point of multiplicity \(m\) the scalar acts to power \(m\) on the determinant, so this also gives the correct evaluation on special cycles. The Picard group of this open Grassmannian is generated geometrically by the Plücker class, with constant geometric units. After removing the type by the corresponding invariant cocharacter and the Plücker frame the remainder descends from a constant torsor. Its value, hence the original evaluation, is independent of the rational line.

If there is a rational point, the injectivity of \(H^2(k,\mathbb T)\to H^2(X,\mathbb T)\) gives the type-identity torsor by the usual type sequence. At a point off the lines the tangent cubic is irreducible. Its normalization is rational by projection from the singular point. The degree-two inverse image of that point evaluates as twice the evaluation of any chosen rational point of the normalization. This follows by the same type argument on the projective line. Thus for \(Q\) the third point of a general tangent through \(P\), the line evaluation is \(2\mathcal T(P)+\mathcal T(Q)=3\mathcal T(Q)\). Normalize at \(Q\). At an Eckardt point the triple intersection suffices. At a point on one line the line is rational. At an intersection of two lines with nonconcurrent third line that third line is rational. In either case moving along the rational line and taking the residual smooth conic in an ordinary tangent plane supplies a rational point off the lines, as needed. This proves necessity, including the simultaneous local lift after normalization.

For the finite calculation of §70, at an unramified \(v\notin S\) let \(D=D_w\) and \(E=M^D\). The prime of \(E\) below \(w\) has degree one over \(F_v\), and \(w\) is the only prime over it in \(M/E\), unramified there. An S-generator of that prime is \(D\)-fixed and has the unit valuation basis vector at \(w\) outside S. The translates split the entire orbit module. Tensoring the resulting split valuation sequence by the cocharacter lattice proves (156) equivariantly, including at the torsion of the units. In particular the two-cocycle test can be made in the unit summand and a coboundary there is an actual descent datum. No assertion that the whole splitting torus cohomology is finite is needed.

The geometric Picard lattice is already represented by divisors over the line field, so the descent comparison there is between isomorphic type-identity split torsors. All its automorphisms over \(X_M\) are scalars in \(\mathbb T(M)\), using properness. The constant-twist description follows also from the type sequence and Hilbert 90. The Shapiro projection to the summand at \(v\) is restriction to the decomposition group followed by valuation. A surviving twist must be trivial locally off S because every local point there lifts to the reference torsor by the good integral model. Thus each of these projection classes vanishes. Conversely a unit-valued cocycle gives unramified integral descent away from S, hence the same local lifting by Lang and smoothness. This proves that the finite first-cohomology list in §70 is exhaustive. Enlarging S for a trace calculation does not require repeating the search for candidates. The norm of the frames of a degree-three étale intersection gives the correct trace character-by-character over \(M\) and is therefore compatible with all Galois permutations. Its coboundary test works in the enlarged unit summand by the same splitting. Finite group cohomology on the finitely generated unit module in degrees one and two, effective divisor tests and the field decision procedures suffice. I find no missing bound in this stage.

### 59.2. Repair for simultaneous local labels

The simultaneous approximation with entries integral outside S in §43.2 requires an extra argument. In general the S-integers are discrete in the product of the fields at **all** places of S, including the archimedean places. The following version is over the initial field \(\mathbf Q\), sufficient for §72.

First arrange the old local opens by choosing two points general in the local open lifting to the torsor. The secant operation is defined on a dense open of the pair of geometric points. Over an infinite local field a nonempty local smooth open is Zariski dense, so one can get a transverse pair in the indicated local opens. The third label lifts by the trace calculation. The two additional symmetric-group tests can be imposed at sufficiently large good primes split in the given line field, using the ordered distinct-pair cover as in §52.1. These primes do not require three local labels. Choose the local axes in the graph chart, an open condition compatible with these choices.

Reserve one further large good rational prime \(q\) for the denominators. Use a coordinate change from \(\mathrm{SL}_4(\mathbf Z)\) so the line \(y=0\) is transverse with three rational labels and avoids every geometric Eckardt point in reduction at \(q\). Such a line exists over the residue field by the same smooth ordered-pair count. The coordinate change exists by elementary matrices lifting from the finite field. Choose the old local choices in this graph chart, after this change of coordinates. Write an axis as \(x=A y\). Prescribe the residues of the two scaled rows of \(A\) at \(q\) as
\[
                q^n A_1\equiv(1,0),\qquad q^m A_2\equiv(0,1)
                                      \pmod q,\qquad n,m>0.
\]
Thus \(A^{-1}\) is integral and zero in reduction there, regardless of the relative sizes of \(m,n\). At \(q\) this gives exactly the desired reduction \(y=0\).

The entries can now be chosen integral outside the old finite controls and \(q\). For the first row clear the fixed local denominators of the old finite approximation conditions by a fixed integer \(d\) prime to \(q\). With denominator \(d q^n\) the numerator runs through ordinary residue classes of a fixed modulus, including the indicated unit-vector condition at \(q\). The real mesh tends to zero. Choose the first row satisfying the old conditions and avoiding its equality at the finitely many geometric Eckardt points with \(y\ne0\). Only finitely many uncontrolled primes can now have an Eckardt reduction satisfying that equality, by the nonzero algebraic values of this first row expression and the fixed good spread. At those primes with \(y=0\) a graph with integral entries misses the point automatically. At the remaining primes impose the second-row avoidance by the residue field bound of §43.2. Apply the numerator argument to this second row with an independently large \(m\). Generality of the axis can be included by shrinking the original local opens. This proves all the required avoidance and approximation simultaneously.

### 59.3. The actual global lift and the adjustment of §71

One may prove the global label lifting **before** changing to the signed field. Let \(L/F\) be the single-root field and \(M/F\) the splitting field of the torus. The ordered cubic has group \(S_3\) disjoint from \(M\) by the two auxiliary tests. Hence the splitting group on the lattice is unchanged over \(L\). The locally trivial group \(\Sha^2(F,\Lambda)\) inflates from the finite group because it vanishes over \(M\). Indeed with trivial action on the lattice \(H^2\) there identifies with characters in \(\Lambda\otimes\mathbf Q/\mathbf Z\), detected by Chebotarev. Inflation is injective also locally by vanishing of \(H^1\) on a trivial free lattice. The cyclic tests on the finite group are imposed over both fields by Chebotarev. Every other decomposition group downstairs occurs upstairs because the ramified places of \(M/F\) were split completely in the label algebra. Conversely all upstairs decomposition tests are subgroups of downstairs tests up to conjugacy. Thus restriction on the two locally trivial second groups is an isomorphism. Poitou–Tate duality for a torus and its character lattice makes corestriction on the corresponding locally trivial first groups of the torus injective. The evaluation on the single global label has zero corestriction and zero local evaluations by construction and good reduction, hence vanishes. The resulting arithmetic lift persists after the signed adjustment and all subsequent base changes. The cubic itself remains irreducible over any quadratic change.

With a zero-evaluation starting point all ordinary tangent and secant formulas give zero evaluation by the line calculation. Over a projective vector parameter open with complement of codimension at least two, removing the type by the frame bundle of the hyperplane leaves a constant torsor by the same units argument. Its value is zero at an ordinary rational parameter. The cocharacter is common to the conjugate general charts by constancy of the degrees on the geometric parameter open, chosen before the arithmetic axis. This uses the actual integral torsor, without reducing its type modulo three.

For §71 the correcting cocharacter of the chart at \(w\) is invariant under the decomposition group, since the lift is arithmetic and the integral model descends after unramified splitting. A scalar correction at \(w\) can be effected globally by the norm from the decomposition field of that cocharacter evaluated on the specified ideal quotient. The sole nonzero valuation above \(w\) comes from a completion of degree one, so the entire vector, without a degree factor, is obtained. The balancing prime of the decomposition field can be taken of residual degree one over the lower field in the same ideal class. Indeed the degree-greater-than-one primes have density zero by the norm bound, whereas each ideal class has positive density. Avoiding the finitely many previously specified primes and all ramified ones is allowed. The resulting compensating place admits a local label and retains one under base change. Thus all places with no local label have a simultaneous integral normalization using **one** lift and its conjugates. On a chart where the ordinary formula is defined, codimension-one extension follows from absence of horizontal poles and the normalized valuation of the integral special fibre. Regularity gives extension over the remaining codimension-two set on this chart. The argument does not change any target after its interpolation. This checks the arithmetic compatibility in §§61.4, 71, 73.2 assuming the stated geometric smooth-open assertions for the vector recipe.


## 60. The trace condition follows from the usual Brauer–Manin input

This removes a possible difference between the actual finite test of family_geometric §70 and ordinary Brauer–Manin orthogonality. It does not require vanishing of a Tate–Shafarevich group of tori. Use the notation of §59.

**Claim.** On any smooth cubic surface in characteristic zero carrying a type-identity torsor \(\mathcal T\), the class
\[
                   \alpha=\mathcal T_*(H^2)\in H^1(k,\mathbb T)
\]
satisfies \(2\alpha=0\). If \(\mathcal T\) is everywhere locally soluble over a number field, its constant twist by \(-\alpha\) is still everywhere locally soluble and has zero evaluation on \(H^2\).

### 60.1. A retraction that kills the chosen generic evaluation

The torsor determines a multiplicative system of line bundles \(\mathcal L_\lambda\) of type \(\lambda\) for \(\lambda\in\Lambda\) on \(\bar X\), including its Galois transport, multiplication isomorphisms and trivial degree-zero bundle at \(\lambda=0\). For each geometric prime divisor \(D\) choose a rational section \(s_D\) of \(\mathcal L_{[D]}\) with divisor \(D\). This can be done **equivariantly**. On a representative of each orbit the sections with this divisor differ just by nonzero geometric constants, and the stabilizer acts on that one-dimensional space with its zero included. Hilbert 90 gives a nonzero invariant section, which we transport around the orbit. Extend multiplicatively, using inverses, to all geometric divisors. The coherent multiplication of the line bundles ensures that the product is independent of ordering or grouping. In particular \(s_D\) is an ordinary function for every principal \(D\), and
\[
    r:\bar k(X)^\times\longrightarrow\bar k^\times,\qquad
                       r(f)=f/s_{\operatorname{div} f}
                                                                    \tag{193}
\]
is a Galois-equivariant multiplicative retraction of the constants. Properness and normality ensure this quotient is constant.

Let \(\eta_X\) denote the generic point, viewed as a point over \(k(X)\). Since the torus splits over \(\bar k(X)\), Hilbert 90 and inflation–restriction identify \(H^1(k(X),\mathbb T)\) with \(H^1(G_k,\mathbb T(\bar k(X)))\). Applying (193) character-by-character therefore gives a retraction
\[
        r_*:H^1(k(X),\mathbb T)\longrightarrow H^1(k,\mathbb T)
                   \quad\text{with}\quad r_*\mathcal T(\eta_X)=0.   \tag{194}
\]
For the last equality choose any additive lifting \(D:\Lambda\to\operatorname{Div}(\bar X)\) by choosing representatives for an integral basis. At the generic point the frames \(s_{D(\lambda)}\) are multiplicatively compatible and give a geometric trivialization. Its transport ratios in character \(\lambda\) are
\(s_{gD(g^{-1}\lambda)-D(\lambda)}\) or their inverses according to the frame convention. The divisor in this expression is principal. Applying \(r\) gives one in every coordinate. The use of the original torsor to define the retraction is important here.

### 60.2. Killing the trace and retaining local points

At \(\eta_X\) choose an asymptotic direction in the tangent plane after a field extension of degree at most two. The generic point lies off the lines and the chosen line has intersection \(3\eta_X\). The line-cycle calculation of §59.1, now over this extension, followed by trace, gives
\[
    2\,\operatorname{res}_{k(X)/k}\alpha=6\,\mathcal T(\eta_X).
\]
If the direction was already rational multiply the equality by two. Applying (194) proves \(2\alpha=0\).

A constant twist by \(-\alpha\) has new trace \(\alpha-3\alpha=0\). At every completion where the old torsor has a point, take a general point \(P_v\) of the nonempty local open lifting to it. An ordinary tangent through \(P_v\) has third rational point \(Q_v\) and the line-cycle identity gives
\[
             \mathcal T(Q_v)=\alpha_v-2\mathcal T(P_v)=\alpha_v .
\]
Thus \(Q_v\) lifts to the new torsor. This proves the claim.

In particular the ordinary Brauer–Manin input gives exactly the torsor sought in family_geometric §61.1, using the universal torsor descent theorem of §5.1. Conversely an everywhere locally soluble type-identity torsor gives an orthogonal family by the same descent theorem, since the geometric Brauer group vanishes. The finite test of family_geometric §70 is necessary for a point independently of any sufficiency assertion. Its equivalence with the Brauer–Manin input here does not assert the later steps of the proposed sufficiency proof. A further consequence of the claim, by comparing all constant twists of any one type-identity torsor, is \(6H^1(k,\mathbb T)=0\) in this situation.


## 61. Why a vanishing assertion for the torus would be stronger and false in general

There are families of smooth cubic surfaces over \(\mathbf Q\) for which the Néron–Severi torus has
\[
                          \Sha^1(\mathbf Q,\mathbb T)[3]\ne0 .
\]
This calculation concerns the group itself. It places no additional condition on the descent proof of §60 and makes no assertion about which surfaces with this group are everywhere locally soluble.

### 61.1. A cyclically trivial Bockstein

Use the grids of §14, now with indices \(0,1,2\) modulo three. In the rotation group of the three index sets take
\[
             x=(0,1,1),\qquad y=(1,0,1),\qquad
                    P=\langle x,y\rangle\simeq C_3^2.
\]
Let \(h\) be the plane class in the marking of §14, \(E,F'\) the sums of the first and last three exceptional classes. Then \(H=3h-E-F'\). The element \(x\) permutes each exceptional triple cyclically and fixes \(h\). One reads off
\[
        yh=4h-E-2F',\quad yE=6h-2E-3F',\quad yF'=3h-2F' .
\]
Define \(f\in Z^1(P,\Lambda/3)\) by \(f(x)=0,\ f(y)=h\bmod3\). Commutation and the order relations hold since \(xh=h\) and \(N_y h=3H\). For every generator \(g=x^a y\) of a cyclic subgroup other than \(\langle x\rangle\), \(N_g h=3H\) and \(N_g l=H\) for some line \(l\). Indeed at least two index rotations are nonzero, so the corresponding grid has a transversal orbit. Consequently \(h-3l\) gives an integral cocycle lifting \(f\) on that subgroup. The connecting class of \(f\) for multiplication by three on \(\Lambda\) is therefore cyclically trivial.

It is nonzero. If \(f\) lifted in cohomology, adjust an integral coboundary to lift the literal cocycle. Its value at \(x\) can then be made zero by subtracting three times an integral coboundary, since the lattice for \(\langle x\rangle\) is permutation. The value at \(y\) must now be fixed by \(x\), of the form \(a h+b E+c F'\). Its degree is zero by the norm relation, hence \(a+b+c=0\). This is impossible modulo three. This proves nonvanishing.

### 61.2. Realization with all decomposition subgroups cyclic

Take two independent cyclic cubic fields \(K,L\) over \(\mathbf Q\) such that every decomposition group in \(KL\) is cyclic. They can be chosen from the cubic subfields of two prime cyclotomic fields. First take \(p\equiv1\bmod 3\), and let \(K\subset\mathbf Q(\zeta_p)\) be the cubic subfield. Choose a distinct prime \(q\) splitting completely in \(K(\mu_3,\sqrt[3]p)\), by Chebotarev. Then \(L\subset\mathbf Q(\zeta_q)\) the cubic subfield splits at \(p\), while \(K\) splits at \(q\). Everywhere else the compositum is unramified at the finite places.

Fix a cyclic degree-three quotient of \(\mathbf P^1\) over \(\mathbf Q\), for example by the action of the order-three matrix with rows \((0,-1),(1,-1)\). There are infinitely many unramified fibres with single-point field \(K\) and likewise for \(L\). Indeed twist \(\mathbf P^1\) by the specified cubic Galois action using the order-three matrix. This twist is split by Hilbert 90 for the linear representation. Outside the fixed and exceptional points its rational points give exactly the indicated orbits. Thus take three distinct fibres with fields \(K,L,K\), with binary equations \(f,g,h_0\). They lie in one pencil. Scale in an affine chart and reindex so that
\[
 f(U,V)=\prod_i(U+\alpha_i V),\quad
 g(U,V)=\prod_j(U+\beta_j V),\quad
              h_0=B f-A g,\qquad AB\ne0 .
\]
Use a chart in which the six displayed roots and the three roots of \(h_0\) are finite. The six \(\alpha_i,\beta_j\) are pairwise distinct. The following equations descend by the Galois permutations of the coordinates, or equivalently by taking one vector in each of \(K,L\) and using the corresponding traces and norms:
\[
 \sum_i X_i+\sum_j Y_j=0,\qquad
 \sum_i\alpha_i X_i+\sum_j\beta_jY_j=0,\qquad
                  A\prod_i X_i+B\prod_jY_j=0 .                      \tag{195}
\]
The linear equations cut out a projective three-space over \(\mathbf Q\). To check smoothness, a singular point with all coordinates nonzero would give gradient coefficients \(U+\alpha_i V,\ U+\beta_j V\) for the cubic. Setting \(P_0=A\prod X_i=-B\prod Y_j\), these equal \(P_0/X_i,-P_0/Y_j\), respectively. Hence \(f=A P_0^2,\ g=B P_0^2\) and both derivatives of \(B f-A g\) vanish by the linear equations, contrary to separability. If a coordinate vanishes, both blocks have a zero. The gradient of the cubic is then supported on at most two coordinates. A nonzero linear combination of the two rows has at most one zero. A zero gradient would leave at most one nonzero entry in each block, again impossible.

There are the nine lines \(X_i=Y_j=0\). For each root \((U:V)\) of \(h_0\) and each bijection \(\pi\) of the two triples take also the line
\[
          (U+\alpha_i V)X_i+(U+\beta_{\pi(i)}V)Y_{\pi(i)}=0
                               \qquad(0\le i<3).
\]
One sum is a combination of the two rows and the cubic vanishes identically. The other linear relation is nontrivial because \(\alpha_i\ne\beta_{\pi(i)}\). These give the other eighteen lines. To check the marking, give the coordinate line \(X_i=Y_j=0\) indices \(I=i+j,\ J=i-j\). Give a translation bijection \(\pi(i)=i-J\) indices \(J,K_0\) in the second grid, and \(\pi(i)=I-i\) indices \(K_0,I\) in the third grid. Here \(K_0\) is the negative of the cyclic index of the root of \(h_0\), ordered using the same action as on the \(\alpha_i\).

A coordinate line meets a bijection line exactly when \(j=\pi(i)\). At the same root any opposite-slope pair has a common matched index, and the resulting three lines with that coordinate line lie in the plane cut out by the corresponding single matching equation. The opposite-slope lines are distinct since the two remaining coordinate ratios differ by the nontrivial interchange. In a single bijection grid, different roots and different bijections give intersecting lines. Indeed solving the two matchings gives a cyclic recurrence on the three \(X_i\) with product of ratios one by the common value of \(f/g\). The two row equations follow by summing the matchings at the two distinct roots. This gives the four same-grid neighbours, in addition to three coordinate neighbours and three opposite-slope neighbours. These counts exhaust the ten neighbours of each line, giving exactly the grid marking of §14. Alternatively distinctness at a fixed root follows directly by counting the independent recurrence equations, and distinctness at different roots for the same matching follows since none of the three ratios can agree.

If the two independent root shifts are \(u,v\) on the \(\alpha,\beta\) indices, their action on the three grid indices is
\[
                     (u+v,\ u-v,\ -u).
\]
The last entry equals the sum of the first two. Thus the line group is precisely \(P\) in §61.1. Its splitting field is \(KL\), so every decomposition test on the Bockstein is cyclic. Inflation as in §59.3 gives a nonzero element of \(\Sha^2(\mathbf Q,\Lambda)[3]\). Torus duality gives the claimed nonvanishing of the three-primary first group. This supplies the distinction between the vanishing of that whole group and the automatic trace normalization of one actual universal torsor.


## 62. Verification of §60 without a separate universal-descent input

Here is a direct proof for smooth cubic surfaces over a number field. It also checks the direction and the local hypothesis of the universal torsor result used in §§5.1 and 60. The cohomological inputs in this argument are the usual Hochschild–Serre sequence, purity for the Brauer group of a smooth variety, local and global class field theory and Poitou–Tate duality for tori and their character lattices. In particular no conjecture about torsor rational points is used.

### 62.1. From the Brauer–Manin input to a torsor of the correct type

Let \(\mathcal L\) be the permutation lattice freely generated by the 27 lines, \(\Lambda=\operatorname{Pic}\bar X\), \(R=\ker(\mathcal L\to\Lambda)\), and let \(D_R\) be the torus with character lattice \(R\). The map \(\mathcal L\to\Lambda\) is onto by the six-skew-line description. Put \(U=X\setminus\bigcup l\). The divisor sequence of geometric units is
\[
     1\to\bar k^\times\to\bar k[U]^\times
                                  \xrightarrow{\operatorname{div}}R\to0 .
\]
The torsor \(Y\) of multiplicative splittings of this sequence is a \(D_R\)-torsor over \(k\). More explicitly the geometric splittings are a principal homogeneous space under \(\operatorname{Hom}(R,\bar k^\times)\), and choosing one and recording its Galois differences gives ordinary finite Galois descent. A point \(p\in U\) gives the splitting with each function normalized to value one at \(p\). This is an equivariant morphism \(U\to Y\). In particular \(X(k_v)\ne\varnothing\) implies \(Y(k_v)\ne\varnothing\) since \(U(k_v)\) is dense in the smooth local points. Write \(t=[Y]\in\Sha^1(k,D_R)\).

To show \(t=0\), use the perfect pairing with \(\Sha^2(k,R)\). We give the cocycle check in additive notation for multiplicative coefficients. Choose \(y_0\in Y(\bar k)\), put \(t_g=g y_0-y_0\), and write \(F_r(y)=r(y-y_0)\) for the corresponding unit function on \(Y\). Then
\[
                      gF_r=F_{gr}-\langle t_g,gr\rangle .
\]
For \(w\in Z^2(k,R)\) representing any class of \(\Sha^2(k,R)\), choose a constant two-cochain \(b\) with \(db=\langle t\cup w\rangle\), possible by \(H^3(k,\bar k^\times)=0\). Then
\[
                        B=F_w+b
\]
is a two-cocycle with values in the geometric units on \(Y\). It gives an algebraic Brauer class on \(Y\) by the low-degree Hochschild–Serre map. At a local point \(p_v\in Y(k_v)\) its value is the class of \(b-a_v\cup w\), where \(a_v=y_0-p_v\) satisfies \(d a_v=t\) locally. Hence the sum of the local invariants is the Poitou–Tate pairing of \(t,w\), up to the uniform convention of sign. This is the local-trivialization formula for that pairing. All terms are unramified outside a finite set upon choosing integral local points there. Changing \(p_v\) makes no difference since \(w_v=0\) in cohomology.

The pullback of \(B\) to \(U\) extends over \(X\). Indeed the function \(F_r\) pulls back to the inverse of the chosen splitting function at \(y_0\), of divisor \(-r\). For a line \(l\) over its stabilizer field, the residue is given, up to sign, by taking the coefficient of \(l\) in \(w\), restricted to that stabilizer, in
\[
                H^2(k(l),\mathbf Z)=H^1(k(l),\mathbf Q/\mathbf Z).
\]
Here \(k(l)\) denotes the number field of definition of the line. Its character is then restricted to the function field of the line. This residue rule follows by taking the valuation of the unit cocycle on the constant-field unramified extension of the henselian field at that divisor. The coefficient class is everywhere locally zero since \(w\) is, so is zero by Chebotarev. Equivalently the image of \(w\) in \(H^2(k,\mathcal L)\) vanishes by Shapiro and the same character test. There are no other missing divisors. Purity proves the assertion.

Given a Brauer–Manin family on \(X\), evaluate this extended class. One can use nearby local points in \(U\) by local constancy, and the value there is independent of the nearby choice by the local triviality just proved. The invariant sum is zero and hence so is the pairing with every \(w\). Thus \(t=0\).

Fix a rational splitting \(r\mapsto f_r\). To construct the torsor on \(X\), take the product of the geometric line frames \(\mathcal O(l)^\times\), descending by permutation to the torus with character lattice \(\mathcal L\). Its pushout to \(D_R\) is trivialized on each character \(r=\sum r_l l\) by
\[
                        \prod s_l^{\,r_l}/f_r,
\]
where \(s_l\) are the canonical divisor sections. The ratios are regular nowhere zero because their divisors cancel. They are multiplicative and Galois-compatible. The inverse image of this trivialization is a torsor for the kernel \(\mathbb T\), whose type is the identity by surjectivity from \(\mathcal L\). Use the compatible frame convention or invert the torus action to fix the sign.

### 62.2. A single twist working at all places

For this reference torsor \(\mathcal U\) and the original orthogonal family \(P_v\), the evaluations \(u_v=\mathcal U(P_v)\in H^1(k_v,\mathbb T)\) vanish at almost all places by good spread, properness, Lang and smoothness. For each \(a\in H^1(k,\Lambda)\) the class
\[
                  \mathcal U\cup a\in\operatorname{Br}_1(X)
\]
is obtained by the natural character pairing. Its local values are \(u_v\cup a_v\). Brauer–Manin orthogonality and the exact Poitou–Tate segment
\[
 H^1(k,\mathbb T)\longrightarrow\bigoplus_v H^1(k_v,\mathbb T)
        \longrightarrow\operatorname{Hom}(H^1(k,\Lambda),\mathbf Q/\mathbf Z)
\]
therefore give a single global class with the evaluations \(u_v\). Twist by its negative. Every \(P_v\) lifts to the resulting actual torsor. Conversely given any such torsor with local lifts, the character cups account for every algebraic Brauer class modulo constants. Indeed the Hochschild–Serre edge of this cup is \(\pm a\), by multiplicativity and the geometric type being the identity, and the kernel of the edge on \(\operatorname{Br}_1\) is the constant image. Geometric rationality gives \(\operatorname{Br}(\bar X)=0\). The lifted points are therefore orthogonal to the whole Brauer group. Local solubility at each place provides an adelic lift in this argument, since at almost all places one can take integral lifts by good spread.

This proves both directions of the assertion used in §60. It agrees with the Colliot-Thélène–Sansuc descent theorem quoted in §5.1. In particular this proof only uses the perfect torus pairings and localization sequence just specified, rather than any statement about an arbitrary nonproper torsor having rational points from its local points.

### 62.3. The splitting at the generic point, checked with just the 27 divisors

For the retraction in (193) one may avoid making simultaneous choices for every prime divisor. For the **given twist** \(\mathcal T\) of type the identity choose equivariant rational sections \(s_l\) with divisor \(l\) in its coherent bundles by stabilizer Hilbert 90. Their products on \(R\) give a splitting of the geometric units sequence for \(U\). On \(\bar k[U]^\times\) formula (193) using these products kills every transport ratio for the line-supported representatives of a basis of \(\Lambda\). For the full field extend the system to the other prime divisors as in §60.1. The extension is always possible, because the space of sections with prescribed divisor and zero included is one-dimensional and has the genuine semilinear stabilizer action of the given torsor. The map is continuous on discrete Galois modules. A geometric bundle system without the arithmetic torsor would not by itself guarantee the required coherent transport. The retraction acts on ordinary continuous Galois cochains with values in \(\operatorname{Hom}(\Lambda,\bar k(X)^\times)\). Inflation–restriction is an isomorphism in degree one here precisely because \(\mathbb T\) is split over the constant extension \(\bar k(X)\) and Hilbert 90 applies. There is no assertion of a field homomorphism or a rational section of \(X\).

There is also an arithmetic version of the secant law in family_geometric (137) after the trace adjustment. On the ordinary pair open the discrepancy of \(\operatorname{sec}^*\mathcal T\) from the sum of the two \(S\)-pushouts of \(\mathcal T\) has type zero by the geometric formula there. It is therefore a constant torsor by codimension two of the complement and the constant geometric units. At the generic pair its value is zero. In fact \(S\) induces minus the identity on \(H^1\) of the torus since \(S+1\) factors through a split one-dimensional torus, and the sum of the three evaluations is the trace. Restriction of a constant class to \(k(X\times X)\) is injective by applying (194) twice, first over \(k\) and then over \(k(X)\). Thus this discrepancy vanishes. A compatible secant lift exists over the ground field before spreading or making any arithmetic choices of starting points.


### 62.4. Nonvanishing on soluble surfaces over number fields

For the group issue of §61 one can also ensure a rational point over a number field, retaining the exact same line group and the cyclic tests. Take a cubic label field from a transverse axis on one of the surfaces in §61.2 with full \(S_3\) Galois closure disjoint from the line field. Such axes exist by the ordered distinct-pair incidence and Hilbert irreducibility as in §59.2. Over this new field the surface has the axis point. The line group is unchanged, and all decomposition subgroups are still cyclic. Inflation of the same Bockstein therefore gives the nonvanishing even with a rational point on the surface over that field. This observation changes field by degree three and is used solely to clarify the group assertion. No return to a rational point over the original field via this extension is assumed.

### 62.5. Homogeneous starting lifts in the arithmetic family

In the notation of family-proof §§2–3, let \(V\) be the initially varying vector parameters. On the codimension-two complement in \(X\times V\) the lifted recipe has pullback torus torsor. It extends to the product and is induced from a torsor on X, because after a finite splitting of \(\mathbb T\) the frame bundles extend and pull back from X by regularity and affine homotopy invariance of the Picard group. Isomorphisms of these torsors on the stated open extend by codimension two, so the construction descends. The torsor on X is a constant twist of the pushout of \(\mathcal T\) by the starting-point operator \(\gamma\) of family_geometric §68.1. In fact the constant twist is zero after the normalization in §60. Evaluate the two torsors at the generic point of X and ordinary rational vector parameters over \(k(X)\). Tangent operations change a class by multiplication by \(-2\) and a secant of independent outputs of the same recipe adds their negatives, by the trace identity. These are exactly the actions of (149) there and \(2S\) on torus cohomology since the hyperplane contribution factors through a split torus. Thus the discrepancy is zero generically, and (194) gives zero over the ground field. This checks directly the arithmetic normalization of the starting torsor. It does not require fixing a single global section of that torsor over X.


---

*Original lines 4726–4758*

## 65. Idèle proof of the precise torus dualities used in §62

For reference, the two assertions of §62 and the normalization of the pairing there can be read directly from the standard local and global Tate–Nakayama theorem. This also explains the constant two-cochain in that proof. The relevant classical source for the class-formation version is J. Tate, *The cohomology groups of tori in finite Galois extensions of number fields*. I use the standard theorem with fundamental class of invariant \(1/|G|\) and compatibility with local invariants. I do not rely here on a theorem number in that source.

Let \(S\) be any torus split by a finite Galois field \(M/k\) with group \(G\), cocharacter lattice N and character lattice \(N^\vee\). Denote the idèles by \(I_M\) and their classes by \(C_M\). Use the exact sequence of G-modules
\[
       0\longrightarrow S(M)\longrightarrow
               N\otimes I_M\longrightarrow N\otimes C_M
                    \longrightarrow0 .
\]
In Tate degrees \(i=0,1\) the middle term has cohomology the direct sum of
\(\widehat H^i(D_w,N\otimes M_w^\times)\) at the places of k. Indeed use the restricted product expression, Shapiro and the cohomological triviality of the integral unit part outside the finitely many exceptional places. For the latter, at an unramified place the group is cyclic, and first cohomology of the integral torus points vanishes by unramified descent and Lang with smooth lifting. The norm on integral points is onto as well. The residue norm is onto by Lang applied to the connected kernel of the norm from the Weil restriction of the residue torus, which is geometrically the product map. This norm morphism is smooth on the integral unramified models, so the prescribed integral target lifts with that norm. The same applies to subgroups. Finite group cochains commute with the products and filtered unions here.

For the last term the pairing by cup and invariant
\[
       \widehat H^i(G,N\otimes C_M)\ \times\
             \widehat H^{2-i}(G,N^\vee)\longrightarrow
                                      \mathbf Q/\mathbf Z
\]
is perfect. This is Tate–Nakayama, which identifies the first term with \(\widehat H^{i-2}(G,N)\) by the fundamental class, followed by ordinary finite-group Tate duality for a lattice and its integral dual. There is the same perfect local pairing. The map from idèles to their classes pairs with restriction, by compatibility of the global invariant with the sum of local invariants. Consequently the relevant segment is
\[
 \bigoplus_v H^2(D_w,N^\vee)^D\longrightarrow
 H^2(G,N^\vee)^D\longrightarrow H^1(k,S)
 \longrightarrow\bigoplus_v H^1(k_v,S)\longrightarrow H^1(k,N^\vee)^D ,
\]
where \(A^D=\operatorname{Hom}(A,\mathbf Q/\mathbf Z)\) on finite abelian groups. The degree-one identifications use Hilbert 90 and the vanishing in degree one for a trivial free lattice. The kernel of restriction on \(H^2(G,N^\vee)\) to the local groups is exactly \(\Sha^2(k,N^\vee)\), by the character and inflation argument in §59.3. This proves both the localization assertion and the perfect pairing with \(\Sha^1(k,S)\). It is enough to take the kernel of the product of all restrictions on that finite cohomology group. One need not regard the family of restrictions itself as finitely supported.

To compare with §62, let \(t,w\) be the cocycles there, taking \(S=D_R,\ N^\vee=R\). Enlarge the finite Galois splitting field if necessary so that the two cocycles and the chosen cochain b all factor through it and have values there. This is possible by continuity, using the vanishing of \(H^3(k,\bar k^\times)\) at the absolute level. No vanishing of \(H^3(G,M^\times)\) for an arbitrarily prescribed splitting field is needed. Choose an idèle cochain a of degree zero with \(d a=t\), possible by local triviality and the direct sum calculation. The image of a in \(N\otimes C_M\) represents a lift of the locally trivial first class in the displayed sequence. Pairing it with w uses the ordinary idèle two-cocycle
\[
                            a\cup w-b .
\]
Indeed its differential is zero and it maps to the required class on \(C_M\). Its invariant is the sum of the local invariants by the same compatibility, exactly the negative of the evaluation formula in §62.1. Changing the local trivializations has zero effect since w is locally trivial. This verifies the asserted sign tolerance and gives the duality argument entirely in terms of the standard torus class formation and the Brauer residue calculation.
