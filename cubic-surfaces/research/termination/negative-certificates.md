> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# A finite list of degree-three obstructions for smooth cubic surfaces

**Scope.** Let \(X/\mathbf Q\) be any smooth cubic surface. The result below reduces the unanswered negative branch to proving nonvanishing of finitely many explicit inflations of a fixed finite-group class. It also rules out several ways of testing that nonvanishing by specialization. It does **not** give an algorithm for testing nonvanishing or prove completeness of Brauer–Manin.

## The criterion

Write \(k=\mathbf Q\), \(F=k(X)\), \(P=\operatorname{Pic}(\bar X)\), and \(S=\operatorname{Hom}(P,\mathbf G_m)\). Identify \(P^\vee\) with \(P\) by the unimodular intersection form \(q\). A universal torsor has class \(\tau\in H^1(X,S)\) of type the identity. For each such torsor \(T\) put
\[
 s=4\tau_\eta\in H^1(F,S),\qquad
 u\in H^1(F,S[3])\quad\text{lifting }s.
\]
Here \(\eta\) is the generic point. The lift exists by the exponent calculation below. Let \(\beta\) be the connecting map for \(0\to S[3]\to S[9]\overset{3}{\longrightarrow} S[3]\to0\). Set
\[
 a_T=q_*(u\smile\beta u)\in H^3(F,\mu_3^{\otimes2}).
\]
This is independent of the lift and belongs to the unramified subgroup. Then
\[
 X(k)\ne\varnothing\quad\Longleftrightarrow\quad
 a_T=0\text{ for some universal }T\text{ with }T(\mathbf A_k)\ne\varnothing .
\]
More precisely, \(a_T=0\) for any \(T\) possessing a \(k\)-point, and the vanishing of any \(a_T\), even without the adelic condition, implies \(X(k)\ne\varnothing\). No conclusion that this particular \(T\) has a point is required.

The list of locally soluble universal torsors can be obtained effectively once one universal torsor has been found. If no universal torsor exists, the ordinary negative search by Brauer–Manin terminates. Hence the only extra test needed here is nonvanishing in the absolute Galois cohomology of \(F\) for every member of an explicit finite list. These tests have no remaining search over candidate number fields of points.

## Proof

**The exponent.** For every extension \(E/k\), one has \(6H^1(E,S)=0\). Write \(H=-K_X\) and let \(\ell\) run over the 27 lines. On \(P\) one has the equivariant identity
\[
 \sum_\ell q(D,\ell)\ell=5q(D,H)H-6D .
\]
For a direct verification use the blowup basis \(h,e_1,\ldots,e_6\) and the lines \(e_i,h-e_i-e_j,2h-\sum_{j\ne i}e_j\). The two sides send \(h\) to \(39h-15\sum e_j\), and \(e_i\) to \(5H-6e_i\). The sum on the left factors through the permutation lattice on the lines and the rank-one term on the right through the trivial lattice. Tensor with \(\mathbf G_m\) and use Hilbert 90 for the corresponding quasi-trivial tori. In particular \(s=4\tau_\eta\) is the 3-primary component of \(\tau_\eta\).

**A degree-seven lift.** Use the étale motivic complex \(\mathbf Z(2)\), localizing cohomology groups at 3. For a smooth variety \(Y\), write \(E^4(Y)=H^4_{\acute et}(Y,\mathbf Z(2))_{(3)}\). The facts about weights 1 and 2 used here are in [Cao, §2.A, Theorem 2.1 and (2.2)–(2.5), and Proposition 2.7](https://arxiv.org/pdf/1609.05117#page=4). In particular
\[
 0\longrightarrow CH^2(Y)_{(3)}
 \longrightarrow E^4(Y)
 \longrightarrow H^3_{\rm nr}(Y,\mathbf Q_3/\mathbf Z_3(2))
 \longrightarrow0 .
\]
The last map is restriction to the generic point under the field identification. With \(\mathbf Z(1)=\mathbf G_m[-1]\), the torsor is a degree-two class with coefficients \(P^\vee\otimes\mathbf Z(1)\). Form
\[
 C_\tau=q_*(\tau\smile\tau)\in E^4(X).
\]
Over \(\bar k\), the type identity and the intersection pairing give \(\deg C_\tau=\operatorname{rank}P=7\). Indeed, in a basis the coefficients of the contracted product are the inverse intersection matrix, and the degrees of the intersected basis divisors are the entries of the intersection matrix.

**Comparison at the generic point.** Over any characteristic-zero field \(B\) the coefficient sequence yields the isomorphism
\[
 \partial:H^3(B,\mu_3^{\otimes2})\xrightarrow{\ \sim\ }
 H^4_{\acute et}(B,\mathbf Z(2))[3],
\]
since \(H^3_{\acute et}(B,\mathbf Z(2))=H^1_{\rm Zar}(B,\mathcal K_2)=0\). The boundary of \(u\) for multiplication by 3 on \(P^\vee\otimes\mathbf Z(1)\) is \(s\), and the reduction of \(s\) is \(\beta u\) by the Kummer diagram. The boundary projection formula therefore identifies \(\partial(a_T)\) with \(q_*(s\smile s)=C_\tau|_F\) up to a fixed unit modulo 3, harmless for all vanishing statements. To check the unit without a convention for the product, reduction of the weight-one product is a morphism between the rank-one degree-zero \(\mathbf F_3\)-sheaves \(\mu_3\otimes_{\mathbf F_3}\mu_3\) and \(\mu_3^{\otimes2}\), hence a scalar. It is nonzero by applying it to the hyperplane square on \(\mathbf P^2_{\bar k}\), the indivisible class of a point. The boundary identity follows by multiplying a mod-3 cochain lift by the integral cocycle for \(s\) before taking the boundary. This proves independence of \(u\). In the usual identification with \(H^3(B,\mathbf Q_3/\mathbf Z_3(2))[3]\), the finite class is unramified on \(X\) by compatibility of residues and the injection \(H^2(\kappa,\mu_3)\hookrightarrow\operatorname{Br}(\kappa)\) at each divisor.

Thus \(a_T=0\) makes \(C_\tau\) algebraic over \(k\). Clearing denominators prime to 3 gives a zero-cycle of degree prime to 3. Some closed point has degree prime to 3, so [Alexeev–Schreieder, Theorem 1.2](https://arxiv.org/pdf/2609.15930#page=2) gives a rational point. This direction requires no prior index-one assumption.


**Pointed torsors.** Suppose \(B\) has characteristic zero and \(\operatorname{cd}_3 B\le 2\), and \(x\in X(B)\) satisfies \(\tau(x)=0\). Then the following identity holds in \(E^4(X_B)\).
\[
 C_{\tau,B}=c_2(T_{X_B})-2[x]=3H^2-2[x].
\]
Here is a proof that also handles the possible arithmetic correction to the geometric decomposition of the diagonal. For \(Y=X_B\) or \(X_B^2\), Hochschild–Serre identifies
\[
 \ker(E^4(Y)\to E^4(\bar Y))\ \simeq\
 H^1(B,\operatorname{Pic}(\bar Y)\otimes\bar B^\times)_{(3)} .
\]
Indeed, the geometric group in degree three is \(\operatorname{Pic}(\bar Y)\otimes\bar B^\times\) by the product isomorphism for smooth projective rational varieties. The group in degree two is \(K_2(\bar B)\), uniquely divisible, by unramified \(K_2\) of a rational smooth projective variety and the algebraically closed field calculation. The group in degree one is uniquely divisible modulo \(\mathbf Q/\mathbf Z(2)\), and degree zero is zero. These facts give vanishing of all further graded pieces of the kernel and of the outgoing differentials from \((1,3)\). No surjectivity onto the whole invariant group in geometric degree four is used. See [Cao, §2 and the proof of Theorem 4.7](https://arxiv.org/pdf/1609.05117).

On \(X_B^2\) subtract from the diagonal class
\[
 p_1^*[x]+p_2^*[x]+q_*(p_1^*\tau\smile p_2^*\tau).
\]
The difference vanishes geometrically by the decomposition of the diagonal for a split rational surface, with middle term the inverse intersection matrix. Its restrictions along \(y\mapsto(y,x)\) and \(y\mapsto(x,y)\) vanish, since \(\tau(x)=0\) and the constant degree-four term over \(B\) vanishes at 3. Under the displayed kernel identification these restrictions are the two projections, since \(\operatorname{Pic}(\bar X^2)=P\oplus P\). Hence the difference vanishes over \(B\). Pullback along the diagonal and the self-intersection formula give the first equality. The normal bundle sequence of a smooth cubic in \(\mathbf P^3\) gives the second.

Equivalently, one can carry out this diagonal computation only with ordinary finite coefficients. Under \(\bmod 3\), the kernel for \(X_B^2\) is \(H^2(B,(P\oplus P)\otimes\mu_3)\) by Hochschild–Serre and vanishing of odd geometric cohomology. The two restrictions again detect it. Thus the proposed integral difference on \(X_B\) has degree zero and is divisible by 3 in \(E^4(X_B)\). A third still has degree zero, and the integral kernel above is killed by 3 by the exponent calculation. This proves the same identity.

In particular the generic restriction vanishes, so \(a_T=0\) whenever \(T(B)\ne\varnothing\), understood after base change to \(B(X)\). For \(B=k\), a rational point on \(X\) gives a universal torsor and twisting by its evaluation makes the torsor pointed at that point. This proves the criterion. The same argument works at every completion.

## Effective finite input

By [Skorobogatov, Theorem 4.3 and Corollary 4.4](https://www.ma.imperial.ac.uk/~anskor/IUM-IC.PDF#page=18), the algebraic Brauer–Manin set is the union of the images of the adelic points on universal torsors, with only finitely many locally soluble classes. Here the geometric Brauer group is zero. Run the existing negative Brauer–Manin search in parallel with enumeration of one universal torsor. For the latter, split the lines over a computable finite Galois extension \(L/k\), choose the line bundles of a blowup basis over \(L\), and form the product over \(X_L\) of their punctured total spaces with the sign fixed by the type. Descent isomorphisms are Laurent monomials on the fibres with the prescribed lattice action and rational-function coefficients. Enumerate coefficients and check the divisor identities and the finite descent identities. Any universal torsor becomes this one over \(L\) by Hilbert 90 and the type sequence, so the search succeeds if one exists.

Once a torsor \(T_0\) is found, spread \(X,S,T_0\) over the integers away from a finite set \(\Sigma\) including the bad primes, ramification of \(L\), 3 and infinity. Enlarge \(\Sigma\) to kill the ideal class group of \(\mathcal O_{L,\Sigma}\). A locally soluble twist by \(b\in H^1(k,S)\) must have \(b_v=0\) outside \(\Sigma\), since \(X\) is proper and \(H^1(\mathcal O_v,S)=0\) by Lang and Hensel. All such \(b\) come from the finite computable group
\[
 H^1\!\left(\operatorname{Gal}(L/k),P^\vee\otimes\mathcal O_{L,\Sigma}^{\times}\right).
\]
In fact the valuation sequence of \(L^\times\) outside \(\Sigma\) is then surjective onto the divisor group. Tensor with \(P^\vee\) and take Galois cohomology. The image in the degree-one cohomology of the divisor group is zero by Shapiro and the vanishing at each \(v\notin\Sigma\). The unit group is finitely generated and the acting group finite, giving ordinary integer-matrix computations. Duplicates are harmless. All twists from units extend outside \(\Sigma\), where smooth cubic reduction has a point by Chevalley–Warning, followed by Hensel and Lang for the lift. At the remaining places local solubility of each twist is decidable by the theories of real closed and \(p\)-adically closed fields.

**A fixed finite-group class.** Choose a marking of \(P\) and a primitive ninth root in a separable closure. Put \(M_i=P^\vee\otimes\mu_i\) for \(i=3,9\). The arithmetic action on \(M_9\) factors through \(W(E_6)\times(\mathbf Z/9)^\times\). The cocycle \(u\) and this action give a homomorphism
\[
 G_F\longrightarrow D=M_3\rtimes\big(W(E_6)\times(\mathbf Z/9)^\times\big).
\]
Let \(U\) be projection to the first coordinate as a crossed homomorphism. The fixed class \(q_*(U\smile\beta U)\in H^3(D,\mu_3^{\otimes2})\) pulls back to \(a_T\). This representation is effective. Trivialize the universal torsor at the generic point over \(L(X)\), take a cocycle for \(s\), find a coboundary witnessing \(3s=0\) by enumeration over \(L(X)\), and divide the corresponding zero-cochain by 3 over a finite splitting extension. Subtracting its coboundary gives \(u\) with values in \(M_3\). Hence the image group and its finite cocycle admit a uniform size bound. Vanishing on this image group is sufficient for vanishing over \(F\). Nonvanishing there does **not** certify nonvanishing after inflation to \(G_F\). A cochain killing the inflation could live over a further finite extension.


## Why several natural negative tests vanish identically on the remaining list

Fix one \(T\) with \(T(\mathbf A_k)\ne\varnothing\).

1. **All adelic cycle classes at once.** Choose local lifts with images \(x_v\). The global class
   \[
     e_T=(3H^2-C_\tau)/2\in E^4(X)
   \]
   has degree one and restricts to \([x_v]\) for every \(v\) by the pointed identity. In particular it supplies compatible global classes modulo every \(3^r\) matching these local classes simultaneously. Its image in the generic field is precisely the remaining obstruction up to a unit. Matching these degree-four étale classes, even at all places and every 3-power level, cannot by itself give a new negative certificate.

2. **All proper specializations.** For every integral curve in \(X\), take its function field \(K\) over its own constant number field. Form the same class using the restriction of the torsor to \(K\). At each completion of the constant field it is zero, since the pointed identity pulls back to \(K\) after that base change and any codimension-two cycle pulls back to zero over a field. Thus the class is zero over \(K\) by [Jannsen, Theorem 0.1 in transcendence degree one, due to Kato](https://arxiv.org/pdf/0910.2803#page=2). For closed points it is zero by cohomological dimension. These statements hold after arbitrary finite extension of the residue fields. The argument applies to curves on any proper smooth model dominating \(X\) as well.

3. **All nontrivial valuations of the surface function field.** For a valuation trivial on \(k\), properness extends the generic point over the valuation ring and its centre is nongeneric. In the henselization the extended torsor is still killed by 6, by the same factorization and the vanishing of Picard groups of finite étale algebras over a henselian local ring. Hence one can form the finite cup class there. Henselian invariance of étale cohomology for finite locally constant coefficients invertible in the residue field identifies it with the specialized class, zero by item 2. For a valuation nontrivial on \(k\), it extends a \(p\)-adic valuation. Its henselization contains \(k_p^h\), the henselization of \(k\) at \(p\). The smooth torsor \(T\) has a point over \(k_p^h\) by approximation of its \(\mathbf Q_p\)-point in an étale chart and Hensel's lemma. This henselian field has the same absolute Galois group as its completion. Apply the pointed identity over \(k_p^h\) and restrict to the henselization of \(F\). This also covers \(p=3\), without a residue calculation in characteristic 3. It follows that \(a_T\) dies in **every** nontrivial valuation henselization of \(F\), and in every rank-one completion. The same holds over finite extensions of \(F\), since any nontrivial valuation there restricts nontrivially.

4. **Higher cups reaching the top Hasse group.** For every finitely generated extension \(E/F\) of transcendence degree \(d\) over its constant number field and every \(b\in H^{d-1}(E,\mu_3^{\otimes(d-1)})\),
   \[
      (a_T|_E)\smile b=0\in H^{d+2}(E,\mu_3^{\otimes(d+1)}).
   \]
   It vanishes after completing the constant field everywhere, so [Jannsen, Theorem 0.1](https://arxiv.org/pdf/0910.2803#page=2) gives the equality. In particular cup products with arbitrary rational functions and subsequent residues see nothing. Jannsen's injectivity for a surface function field concerns degree **four** with twist three. Using it directly in degree three would assume the missing step.

These observations address the specified operations. They do not rule out obstructions using relations among choices of local trivializations, or independent global constructions.

## Remaining step

The exact residual question is whether **all** the displayed pullbacks to \(H^3(k(X),\mu_3^{\otimes2})\) are nonzero for a given finite list. A positive test for vanishing can enumerate finite Galois refinements and two-cochains. This provides no stopping rule on the nonzero side. The vanishing conjecture for the whole locally trivial unramified degree-three group in [Colliot-Thélène–Kahn, Conjecture 8.9](https://arxiv.org/pdf/1104.3350#page=46) would suffice, as would a proof for just one member of every nonempty list. Their Theorem 8.12 assumes index one and cannot be used to obtain that index here. The present reduction constructs the relevant classes without an index-one hypothesis. I do not have a proof of the necessary nonvanishing test or of general termination.
