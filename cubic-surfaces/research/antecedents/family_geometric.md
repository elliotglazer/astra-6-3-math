> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# A quaternionic companion of the E8 pencil and its integral intersection

Research note, 29 December 2026. Work over a number field \(k\) containing \(\mu_3\). Use a general plane pencil on any smooth cubic surface \(X/k\) with the twelve irreducible nodal members of [conductor_three, §20](conductor_three.md). Write \(B=\mathbf P^1\), \(U\subset B\) for the smooth locus, \(E/U\) for its relative Jacobian, \(D\) for the curve of nonzero labels, \(A\) for the anti Prym of \(D\), \(M=A[\lambda]\simeq E_8/3\), \(\eta\) for the distinguished first cocycle, and \(\lambda^2=-3\) for the skew Hecke endomorphism. The companion below has dimension twenty. Its two copies of the first mark on the full 3-kernel are linked by genuine endomorphisms. It also gives a residual representation with twelve new signed nodal coordinates. This does not by itself establish a stopping theorem.

## 1. The full symplectic frame

Fix \(\zeta\in\mu_3\) primitive. Let \(C\) be the normalization of \(B\) in the cover of symplectic frames \((T,W)\), \(e_3(T,W)=\zeta\). Let \(G=\mathrm{SL}_2(3)\) act by change of frame, with a consistent left action on divisor classes. The cover is geometrically connected by the two-transvection argument in [conductor_three, §20.1](conductor_three.md). The centre \(z=-1\) negates both labels. The map \(q:C\to D\) forgetting \(W\) is the quotient by \(P=\langle u\rangle\) of order three, where \(u\) shifts \(W\) by \(T\) up to orientation. Above each node the regular permutation has eight 3-cycles. The quotient by \(z\) has four 3-cycles. Thus the genera of \(C,C/z\) are 73 and 37. The involution is free, and the anti Prym \(J\) has dimension 36. Its restricted Jacobian polarization is perfect at three. The cyclic cover \(q\) has 24 ramification points, two over each nodal parameter corresponding to the unramified labels.

Put \(T_J=T_3J\), with its perfect alternating pairing from the Jacobian. The pullback \(i=q^*:A\to J\) is injective. Indeed \(q_*q^*=[3]\), and a nontrivial line bundle of order three in the kernel would make the connected cyclic cover of that line bundle split on \(C\). This would identify the degree-three cover with an étale one, contrary to ramification. Consequently
\[
      T_J^u=i(T_3 A),\qquad i^\dagger i=3 .
\]
For the first equality use the rational identity \(ii^\dagger=1+u+u^2\) followed by saturation. Adjoints here use the restrictions of the two Jacobian polarizations.

## 2. The integral decomposition at three

Let \(Q\) be the normal quaternion group of order eight in \(G\). On the \(z=-1\) summand its \(\mathbf Z_3\)-algebra is the quaternion order on \(1,I,J_0,K\), with \(I^2=J_0^2=K^2=-1\), \(I J_0=K=-J_0 I\). This is \(M_2(\mathbf Z_3)\). For example take
\[
 I=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
 J_0=\begin{pmatrix}1&b\\ b&-1\end{pmatrix},\quad b^2=-2,\ b\in\mathbf Z_3 .
\]
The four basis matrices are independent modulo three by the trace pairing. The element of order three \(\widetilde u\) among the Hurwitz units implementing conjugation by \(u\) exists over \(\mathbf Z[1/2]\). Indeed choose the names and signs of the three pure quaternion units in cyclic order, adjusting all signs if needed for their product convention. The two units \((-1\pm(I+J_0+K))/2\) implement the two rotations, by multiplication. Set \(c=\widetilde u^{-1}u\). It commutes with the whole algebra and with \(u\), has cube one, is an isometry, and is defined over \(k\) as an endomorphism with powers of two inverted. On \(T_J\) there is a decomposition
\[
             T_J = V\otimes L,\qquad u=\widetilde u\otimes c ,
\]
where \(V=\mathbf Z_3^2\) is the column module of the quaternion order and \(L\) is free of rank 36. The arithmetic action is on \(L\) only. The pairing is the product of the standard determinant on \(V\) and a unimodular symmetric form \(b_L:L\times L\to\mathbf Z_3(1)\). Indeed the \(Q\)-invariant bilinear forms on \(V\) consist of the multiples of its determinant, by the matrix algebra. This also verifies the claim about \(c\) being an isometry, since \(\widetilde u\) has determinant one.

Write \(S=L^c\), \(K_0=\ker(1+c+c^2:L\to L)\). These are primitive orthogonal complements. Choose \(v\in V\) so \(v,w=\widetilde u v\) are a basis. This is possible since the order-three matrix is nontrivial unipotent modulo three, as seen in the displayed quaternion order. In this basis \(\widetilde u=\left(\begin{smallmatrix}0&-1\\1&-1\end{smallmatrix}\right)\). Solving the two invariance equations gives an integral isomorphism
\[
       K_0 \longrightarrow T_J^u,\qquad x\longmapsto v\otimes x-w\otimes c^2x .                 \tag{1}
\]
Hence \(K_0\) has rank 16 and \(S\) rank 20. Use (1) and \(i\) to identify \(K_0=T_3 A\). Let \(d=\det(v,w)\). Direct pairing gives
\[
         d\, b_L(x,(c-c^2)y)=3\, e_A(x,y),\qquad x,y\in K_0.              \tag{2}
\]
The operator \(c-c^2\) on \(K_0\) is \(\pm\lambda\). To check it choose \(g\in Q-\{\pm1\}\). Then \(q_*gq^*\) is one of the two Weil-pairing correspondences. For a fixed \(T\), replacing its partner by the three possibilities gives exactly the three possible new first labels with the same prescribed nontrivial pairing. This holds on the smooth open and hence on the Jacobian. On (1) the matrix \(g=\left(\begin{smallmatrix}a&b'\\d'&-a\end{smallmatrix}\right)\) gives
\[
          (1+u+u^2)g\,i(x)=i((a+b'-d')(c-c^2)x).
\]
The coefficient is \(\operatorname{tr}(\widetilde u g)=\pm1\) by the pure quaternion formula. This proves the assertion, independent of common signs. In particular \(c\) on \(K_0\) is one of the two scalar cubic operators.

For the dual lattices under \(b_L\) formula (2) and \( (c-c^2)^2=-3\) on \(K_0\) give
\[
      K_0^\#=\lambda^{-1} K_0,\qquad
      K_0^\#/K_0\simeq M\simeq S^\#/S .                              \tag{3}
\]
For the last equality the projections of \(L\) onto each rational summand equal the dual lattices. This follows by extending a functional on a primitive sublattice and using unimodularity. Their common quotient \(L/(K_0\oplus S)\) is the graph identifying the two discriminant groups with opposite pairings. In particular \(3S^\#\subset S\), \((c-1)L=K_0\) and \((1+c+c^2)L=3S^\#\).

Let \(B_0\) and \(B_1\) be the abelian subvarieties of \(J\) defined by the rational idempotents \((1+c+c^2)/3\) and its complement, taking connected images after clearing denominators. Their Tate lattices are \(V\otimes S\) and \(V\otimes K_0\), by saturation. Thus \(B_0\) has dimension twenty and \(B_1\) dimension sixteen. In \(J\) the intersection at three is
\[
         (B_0\cap B_1)[3^\infty]=V/3V\otimes_{\mathbf F_3} M.             \tag{4}
\]
This follows from (3) by writing a torsion point in the rational Tate module modulo its lattice. In \(B_0[3]\) the second factor in (4) is \(3S^\#/3S\subset S/3S\). In \(B_1[3]\) it is the copy of \(A[\lambda]\) on each factor. In particular \(i(M)\) is the line of \(V/3V\) fixed by \(\widetilde u\), tensored with \(M\), by (1). The \(Q\)-translates span all of (4), and any translate by a noncentral quaternion unit gives a second independent line since its square is \(-1\), which is nonsquare in \(\mathbf F_3\). This conclusion uses the integral lattice, as the rational isotypic decomposition alone would lose the intersection.


## 3. The twelve extra coordinates

There is a natural arithmetic description, up to choices of a common scalar,
\[
 \begin{split}
          S/3S&\simeq H^1(\bar U,E[3]),\\
 0\longrightarrow M&\longrightarrow S/3S\longrightarrow
        D_{\rm nod}\longrightarrow0,\qquad
 D_{\rm nod}=\bigoplus_{a\in\bar B-\bar U} E[3]_{I_a}(-1).
                                                                  \tag{5}
 \end{split}
\]
The last module is the signed permutation module of the twelve nodes with the two unramified labels above each. Here \(I_a\) is a local geometric inertia group and the subscript means coinvariants. In particular the arithmetic statement is over the given field with \(\mu_3\). It does not assert independence of the twelve signs.

To prove this let \(C^\circ\) be the preimage of \(U\). Let \(\mathscr V\) be the local system on \(U\) with fibre \(V^\vee(1)\), associated to the frame torsor via the quaternionic lift of the standard representation. The reduction is the local system \(E[3]\) by the Weil pairing. More explicitly one can conjugate the displayed quaternion matrices modulo three to match the natural action of \(Q\) on the frame space. Both are simple modules over the same full matrix algebra. The two lifts of the action of \(u\) then agree on reduction, as they induce the same conjugation and the only scalar of order dividing three is one. The central element acting by \(-1\) kills all group cohomology of \(G\) on this coefficient, including degree zero. Consequently finite-cover descent gives
\[
 H^1(\bar U,\mathscr V)
      =\operatorname{Hom}_G(V,H^1(\bar C^\circ,\mathbf Z_3(1))).
\]
One can first take finite coefficients and then the inverse limit. Integrally this last space is unchanged on replacing \(C^\circ\) by \(C\). Indeed the extra residues embed in the permutation module of the punctures, with stabilizers cyclic of order three. There is no map from \(V\) to that lattice, since \(u-1\) is invertible on \(V\otimes\mathbf Q_3\). This proves \(H^1(\bar U,\mathscr V)=S\). Reduction commutes with this geometric \(H^1\) since a punctured sphere retracts to a finite graph and hence \(H^2\) vanishes, by finite-coefficient comparison. Equivalently use the complex computing cochains of that graph over \(\mathbf Z_3\). The curve formalism used here is also described in [Milne, Lectures on Étale Cohomology](https://people.mpim-bonn.mpg.de/gaitsgde/grad_2009/milneLEC.pdf) and [Stacks, cohomology of curves](https://stacks.math.columbia.edu/download/etale-cohomology.pdf#page=112).

Localization with compact supports maps this 20-dimensional reduction onto the twelve one-dimensional local \(H^1(I_a,E[3])=E[3]_{I_a}(-1)\). The next term \(H^2_c\) is zero by duality since there is no common fixed vector. Each coinvariant line is dual by the Weil pairing to the fixed line up to the stated twists. Since \(\mu_3\subset k\), the character on it is the sign of the two unramified labels. The geometric 3-Kummers of the Mordell–Weil lattice of the pencil lie in the kernel by connected good or \(I_1\) reduction. They inject, and the rank-eight calculation in [conductor_three, (49)](conductor_three.md) fills the kernel. Their image agrees with (4). Indeed after restriction to \(C^\circ\), pairing with the first frame vector is exactly the pullback via \(q\) of (51) there. The map from proper-curve cohomology modulo three to the open is injective, and the two independent label coordinates are obtained by the quaternion action. This also identifies the two actual marks on (4) before passing to the cohomology of an abelian variety.

## 4. What the extra factor provides arithmetically

All the preceding assertions hold for each individual ordinary pencil. There is no varying-field inference. The finite group action on the two label coordinates is constant over \(k\). If \((\eta,0)\) in a basis of (4) is a nonzero class in \(H^1(k,B_0[3])\), its two components under the quaternion action supply two linearly independent classes there, by (5) and the direct sum over \(V/3V\). If one is genuine then both are, by the same endomorphisms. This last implication is about \(B_0\), and is not an implication from the Kummer image on \(J\) to the Kummer image on \(B_0\). Even for genuinely realized classes their independence in the point space modulo torsion needs independence modulo torsion Kummers.

On \(B_0\), \(u=\widetilde u\), and \(\lambda_0=u-u^2\) satisfies \(\lambda_0^2=-3\). Its kernel is \(S/3S\) along the \(u\)-fixed line of \(V/3V\). Its dual first kernel carries the dual of (5) over \(k\). In particular the old fixed vectors in \(M\) are still present on this side. The restricted polarization has kernel (4) at three, so it cannot be used as a perfect pairing on that first space. A self-dual alternative at three is the lattice
\[
          V\otimes S+\lambda_0(V\otimes S^\#).
\]
Indeed \(V\) is free of rank one over \(\mathbf Z_3[\lambda_0]\) since the reduction of \(\lambda_0\) is nonzero. In the resulting basis \(1,\lambda_0\), the enlarged lattice is \(S\oplus\lambda_0 S^\#\). The determinant on \(V\) pairs these two coordinates by a unit, and \(S,S^\#\) pair perfectly. The residual kernel is the **split** sum \(D_{\rm nod}\oplus M\), by reducing modulo \(\lambda_0\). Thus this particular polarization repair also keeps old torsion. On the original lattice, the rational rank of \(B_0(k)\) is divisible by four because the rational Hamilton quaternion division algebra acts, but this does not prescribe the position of the Kummer image.

## 5. A geometric comparison for the cubic twists

With consistent signs let \(a=c|_A\) via (1). Let \(\chi:G_k\to\mathbf F_3\) be a cubic character. Twist \(C\) by the deck action \(u^\chi\), obtaining \(C_\chi\) with a map \(q_\chi:C_\chi\to D\) since \(u\) fixes the first label. Let \(J_\chi\) be its anti Prym. Set \(\gamma=I-J_0\) in the quaternion order. It has square \(-2\) and conjugates \(\widetilde u\) to its inverse. As \(c\) commutes with it, the identities
\[
              u\, i=i,\qquad u\,\gamma i=\gamma i\, a^2
\]
hold on \(J\) with powers of two inverted. They follow also on Tate modules from \(\widetilde u i=c^{-1}i\). Thus there are two maps to \(J_\chi\) from \(A\) and from the twist \(A_{- \chi}\) by \(a^{-\chi}\), respectively. The first-kernel images of the marks coincide up to a unit, since \(\gamma\) is invertible at three and preserves the \(\widetilde u\)-fixed line of \(V/3V\).

If the mark is genuine on \(A_{-\chi}\), the class \(q_\chi^*b\) vanishes, where \(b\in\operatorname{Br}(D)[3]\) is the obstruction of [conductor_three, §20.3](conductor_three.md). Indeed its Picard edge vanishes by the two maps, and its remaining constant class is zero by anti-invariance under \(z\) (which fixes constants and commutes with \(u\)). There is no need to identify \(\operatorname{Pic}^1(C_\chi)\) with its Jacobian for this argument. Over \(k(B)\) this is the mixed cubic splitting of [determinant-lift, §6](determinant-lift.md), now seen directly on abelian varieties. The cubic character of the full frame cover over \(k(D)\) is the restriction of the abelianization character \(G\to G/Q\), since \(P\) maps isomorphically to that quotient.

The new companion explains a precise lost integral step. The two maps from \(A\) and \(A_{-\chi}\) land in the twist of \(B_1\) and their images intersect at three in the whole common \(M\). Indeed the second is obtained by replacing the \(\widetilde u\)-fixed solution in (1) by the other solution \(v\otimes x-w\otimes cx\), up to an automorphism of \(K_0\) at three. Comparing the two coordinates gives the kernel of \(c-c^2\) in \(K_0\otimes\mathbf Q_3/\mathbf Z_3\), which is \(M\). The same intersection occurs within the much larger one in (4). Therefore these two maps alone explain the disappearance of the pulled-back mark. Neither a point on the quaternionic factor nor an untwisted point on \(A\) follows from that disappearance. The Euler degree for \(C_\chi\) is 24, so the direct degree argument there has no contradiction either.


## 6. A failed division by three on the frame surface

There is a useful exact cancellation in trying to turn §4 into a stronger point criterion. I give it because omitting the ramification-fibre contribution would give an apparent solution. Work on the **untwisted** full frame surface \(Y\) over \(C\), normal at its \(xy=w^3\) points. Its resolution replaces each node by an \(I_3\) fibre. Use the lifts of \(s=u\) to the surface, taking \(sW=W+T\), and \(N=1+s+s^2\). Quotienting by \(s\) gives the surface over \(D\). All classes below may be localized away from two.

Assume an actual horizontal divisor \(Q_0\) of generic class \(2W\), with \(NQ_0\) principal on the normal model. This is the extra structure supplied by genuine quaternionic marks. In fact take the geometric class \((O+W)-(O-W)\), with \(O\) a chosen pencil origin, and cancel its Galois difference using the quaternionic point as in [hecke-point, §3](hecke-point.md). The difference is the pullback of the corresponding label mark, by the translation calculation (53) in [conductor_three](conductor_three.md) followed by the frame map. The geometric class has zero \(N\) on the normal model since this holds generically and its translates all avoid \(O\), so the residual whole fibres are principal by restriction to \(O\). Also \(N\) kills the added base class on \(B_0\). Descent of the invariant anti class has at most a factor two obstruction since negation fixes constants. With compatible signs fix a function \(n\) with divisor \(NQ_0\) on the normal surface, invariant under \(s\). For instance take an anti representative \(Q_0\), anti-project \(n\), and note that \(sn-n\) is then an anti constant, hence zero after inverting two. The same argument works by first using the anti projection on the class and then choosing a general representative, adjusting \(n\) by the norm of the function.

Use \(P_0=\operatorname{div}v-(2+s)Q_0\) on the normal model, choosing the representative general, and subscript \(j\) for transport by \(s^j\) modulo three. These classes have generic values \(2W\) and \(-2T\). Their strict transforms can be chosen in the multidegrees of the corresponding signed section differences. Indeed on the resolution choose lifts in those multidegrees, unique up to whole fibres above the fixed normal class by the exceptional matrix. They are invariant, and anti for negation as classes, so descend after inverting two. Choose general representatives of the lifts as differences of ample divisors. These choices permit all transverse disjointness requirements at the finitely many specified fibres except the common intersections of translates on the pointwise fixed component. At these intersections choose transverse nonzero slopes in the base parameter upstairs. Avoid exceptional crossings and all coincident intersections under the rotations of the other components. These are open conditions on the restrictions and first jets of sufficiently ample systems. In particular a horizontal prime in one orbit can be taken distinct from all its nontrivial translates and from every member of the other orbit.

With additive notation for functions put \(m=(s-1)v-n\). On the normal surface
\[
        \operatorname{div}m=P_1-P_0-3Q_0,\qquad Nm=-3n .
\]
The symbol identity in \(K_2/3\) is exact,
\[
        \{m,sm\}=(s-1)w,\qquad
        w=(s-1)\{v,sv\}+\{m,n\}.                                  \tag{6}
\]
Indeed \(\{m+n,s(m+n)\}=N\{v,sv\}\) by expansion, and \(N=(s-1)^2\) modulo three. Unlike the mixed arithmetic calculation in hecke-point, all functions here are over the ground field and \(s\) acts geometrically.

Take \(Z=P_0P_1\) on the resolution, pushed to the normal surface, and \(J_*=m_2|_{P_1}\) with the indicated coefficients and transfers. The tame symbol convention is \(\partial\{a,b\}=a^{\operatorname{ord}b}b^{-\operatorname{ord}a}\) modulo cubes. Then \(NJ_*=\partial\{m,sm\}\), by the three horizontal restrictions and \(Nm=0\) modulo cubes. Hence \(A_*=(s-1)J_*-\partial w\) is \(s\)-invariant. Its support is in the free orbits of the horizontal components of \(P_j,Q_j\). It descends as a tuple of functions modulo cubes on the quotient by taking one representative per orbit. This much is a genuine descent.

Here is its divisor, keeping degrees modulo nine. At each of the 96 \(I_3\) fibres choose the two exceptional components \(C_1,C_2\) and put \(\Delta=C_1-C_2\). A signed torsion difference has multidegrees \((0,q,-q)\) with \(q=0,1,-1\) according to its component. Thus \(\Delta^2=-6\), and the correction to the divisor of a function of horizontal part \(3Q\) is \(q\Delta\), by intersection with the exceptional curves. Each \(P_j\) has the same multidegrees. Exactly 72 fibres have nonzero multidegree for \(P_0\), so
\[
                            \deg Z=-2\cdot72/3=-48
\]
by the vertical expression for \(3P_0\) up to whole fibres, or by the component matrix.

First take the labels with \(-T\) in a nonidentity component. The cover to \(D\) is étale there. Choose \(C_1\) so \(P_j\) has \(q=1\). If \(Q_j\) has coefficient \(q_j\), then \(q_{j+1}-q_j=-1\bmod3\). The correction to the divisor of \(m_2\) is \(-q_2\Delta\), yielding \(-2q_2\) at the contracted node in \(\operatorname{div}J_*-(1-s)Z\) modulo three. Applying \(s-1\) gives \(+2\) at each of the 24 corresponding nodes downstairs. Thus away from the branch fibres the descended divisor is \(-q_* Z\) plus this extra contribution. Here \(q_*\) means pushforward of surface cycles.

There remain 24 ramified frame points, where \(P_j\) has multidegree zero and \(Q_j\) has the same coefficient \(q=\pm1\) for all \(j\). The deck action fixes the main component pointwise, and rotates each exceptional component with no fixed point off the crossings, as seen in \(xy=w^3\). At a smooth point of the main component each translate of a chosen horizontal branch meets its other two translates simply. At a branch of \(P_0\) of coefficient \(e\), the term \(-\partial w\) on that representative gives order \(-e^2\). This is exactly the required contribution of \(-q_*Z\). The term \(J_*\) and its translates have zero order there by the equal orders in the quotient of the functions of the other two branches. At a branch of \(Q_0\) on the main component the tame orders vanish modulo three, since the three horizontal orders of each of \(v,sv,s^2v,m,n\) sum to a multiple of three. This checks descent at the fixed smooth points without dividing a cycle congruence by three.

At a general branch of \(Q_0\) meeting \(C_i\) with coefficient \(e\), the translates avoid it on the resolution. The horizontal orders of \(v,sv,s^2v,m,n\) are \((2e,0,e,-3e,e)\). Their vertical orders on \(C_i\) are \((a,a,a,-a,a)\) with \(a=q\) on \(C_1\) and \(-q\) on \(C_2\). This uses \(P_0\) of zero multidegree and the divisor identities above. The first part of \(w\) gives tame order \(3ae\), and \(\{m,n\}\) gives \(2ae\). Hence \(-\partial w\) contributes \(-2ae\) modulo three at this branch. Summed on the chosen representative the contribution is \(-4q^2=-4\) at the node downstairs. Branches of \(P_0\) on these components give terms cancelling by its zero multidegrees. For example \(\partial w\) contributes \(ae\) there from the first difference and \(ae\) from the second term, and the \(J_*\) restrictions also have order proportional to \(ae\).

On an index-three input all local congruences of cycles over the ground field modulo three give congruences of degrees modulo nine since the surfaces map to \(X\). The proposed degree test therefore reads
\[
                    -(-48)+24\cdot 2-24\cdot4=0 .
\]
In particular the explicit symbol primitive (6) does not supply a contradiction. The last term comes from the exceptional branches over the ramified frame labels, even with general divisors. The same cancellation is suggested by the tautological identity \(P_0+(2+s)Q_0=\operatorname{div}v\) on the normal model.


## 7. A torsion-free realization on the same pencil

This is independent of §§1–6. It is an alternative to [scalar_h3, §§42–44](scalar_h3.md), using a single axis and no further field extension. The auxiliary factor is a monomial twist of a power of one fixed CM elliptic curve. Both the resulting variety and its dual have zero rational primary torsion. Here a genuine mark gives the actual **untwisted** mark on the original pencil by projection. A perfect self-pairing on the new variety is not part of the assertion.

### 7.1. Input

Let \(k\supset\mu_3\), \(O=\mathbf Z_3[\zeta]\), \(\lambda=\zeta-\zeta^{-1}\), and identify \(\lambda\) on the pencil Prym with its skew-adjoint correspondence of square \(-3\). Put \(T=T_3A\), \(M=T/\lambda T=A[\lambda]\). Write the same letters for a Tate-lattice quotient and the torsion group identified by division by the specified power of \(\lambda\). Use the input from [conductor_three, §§25–26](conductor_three.md), at level three. Precisely assume

1. The three base labels have the full \(S_3\) action independently of the surface lines, and the perfect residual pairing is proportional to the intersection pairing.
2. There is a locally Kummer class \(x_3\in H^1(k,A[\lambda^3])\) with residual cocycle literally \(\eta_g=gE_1-E_1\).
3. On the kernel of the residual data, the joint image
\[
               (F_g,\xi_g)=\big((\rho_g-1)/\lambda\bmod\lambda,\
                          x_3(g)/\lambda\bmod\lambda\big)
\]
is the whole space of self-adjoint matrices on \(M\) times \(M\).

These hypotheses are finite. The auxiliary construction uses no additional Hilbert step, no finiteness of Sha, and no information about further digits. Assume \(\eta\ne0\) in \(H^1(k,M)\), since the other case already satisfies the original test.

Use the following subspaces, with \(H=-K_X\):
\[
 U_0=H^\perp\subset\operatorname{Pic}(\bar X)/3,\quad
 W=U_0^\perp\subset M,\quad R=M/U_0,\quad Q_0=M/W .
\]
Dimensions are \(6,2,2,6\). Here \(W\) is spanned by \(E_i-E_j\), and \(W\cap U_0=\langle H\rangle\) because \(H=\sum E_i\) in the fibre quotient. The action on \(W\) is that on the augmentation submodule of three letters. Its dual \(R\) is the permutation module modulo constants, with no invariants, and its only simple submodule is the sign line. Indeed a transposition has a fixed letter, so a class fixed by every transposition must have a constant representative. The augmentation hyperplane modulo constants gives the sign submodule with trivial quotient. We have \(Q_0\simeq(\operatorname{Pic}\bar X/3)/\langle H\rangle\) by taking the surface coordinate of a degree-zero vector. Every invariant in \(Q_0\) has a representative of degree zero. Otherwise rescale to a representative \(D\) of degree one. Then \(gD=D+a_gH\), and squaring gives \(2a_g=0\) since \(H^2=0\bmod3\). This would exhibit \(\eta=d(E_1-D)\) in \(M\).

Define
\[
 T_{\rm lo}=\{x\in T:\bar x\in U_0\},\qquad
 T_{\rm mid}=\{x\in T:\bar x\in W\},\qquad
 C_* = T_{\rm mid}/\lambda T_{\rm lo}.
\]
Then \(C_*\) is killed by \(\lambda^2\), with an exact sequence
\[
              0\longrightarrow \lambda R\longrightarrow C_*
                     \longrightarrow W\longrightarrow0 .             \tag{7}
\]
Its length is four and \(\lambda\) on it has rank one over \(\mathbf F_3\). The class \(x_3\) induces a literal cocycle \(\gamma\) in \(C_*\) since \(\lambda^2T\subset\lambda T_{\rm lo}\). On the residual kernel the action on (7) uses only \(F_g:W\to R\), and \(\gamma\) uses only \(\xi_g\bmod U_0\). In particular every element with
\[
          F_g W\subset U_0,\qquad \xi_g\in U_0                     \tag{8}
\]
there acts trivially on the joint linear and affine data. Every nonzero submodule of \(C_*\) contains the sign line in \(\lambda R\). Indeed if its projection contains nonzero \(w\), the displacements of a lift by self-adjoint first matrices exhaust \(\lambda R\). This uses the elementary extension of a functional at \(w\) to a symmetric bilinear form. The remaining assertion is the description of \(R\) above.

### 7.2. A signed monomial realization of the affine datum

Put \(O_2=O/3\), and take the \(O_2\)-module
\[
             \mathcal D=C_*\oplus O_2 e,\qquad ge=e+\gamma_g.
\]
The action factors through the finite joint affine image. Choose an \(O_2\)-linear functional \(l:\mathcal D\to O_2\) as follows. Let \(w_0=E_2-E_3\), of nonzero square, and fix the values
\[
        l(\lambda m)=\lambda(m\cdot w_0),\qquad
        l(w)\bmod\lambda=w\cdot w_0\ \ (w\in W),\qquad
        l(e)\bmod\lambda=0 .                                        \tag{9}
\]
The middle formula uses any lifts to (7). These conditions are compatible because \(\lambda\) sends the top \(W\) to its image in \(\lambda R\). Choose the extra coefficients on a vector-space splitting arbitrarily. On the finite joint group take an involution above \((23)\). It exists since the kernel over the permutation action consists of matrices of exponent dividing three on (7) and translations into \(\lambda R\), hence is a three-group. If necessary keep the labels in the group; (7) and \(e\) are unchanged. Replace \(l\) by \((l-l\circ\tau)/2\) for this lift \(\tau\). This preserves (9), since \(\eta_\tau=0\), and gives \(l\circ\tau=-l\).

The lines generated by the translates of \(l\) under \(O_2^\times\) give 27 coordinates. To count, the signed possibilities for the root are the six oriented differences of two labels. Once one is chosen, the top at \(e\) is determined too, by
\[
       (l\circ g^{-1})(e)\bmod\lambda
                =(g^{-1}E_1-E_1)\cdot w_0=E_1\cdot g w_0 .
\]
The three remaining coefficients are the lower entries on two lifts of \(W\) and on \(e\). All occur by the independent \(F,\xi\), since \(F\mapsto(w\mapsto Fw\cdot w_0)\) on \(W\) is onto. Thus there are \(6\cdot3^3\) functionals. All six units in \(O_2\) occur as scalar multiples within this orbit, by the sign and arbitrary lower digits. Their action on a functional is free since a top entry is nonzero. This gives 27. One may also simply use all the signed coordinates without quotienting by the order-three scalars.

Evaluate on one representative of each unit orbit. The target \(P/3P=O_2^{27}\) has the monomial action for which evaluation is equivariant. Lift this action to \(P=O^{27}\) using \(\mu_6\simeq O_2^\times\). Indeed \(\zeta\) has order three modulo \(\lambda^2\), and \(-1\) has order two. The composition law for the monomial matrices is preserved. The map
\[
              j:C_*\hookrightarrow P/3P,\qquad
              p\bmod 3P=\operatorname{ev}(e),\qquad
              gp-p=j(\gamma_g)\pmod {3P}                           \tag{10}
\]
is injective on \(C_*\), since (9) detects its simple sign submodule. The monomial representation modulo \(\lambda\) and its dual have no fixed vectors. It is transitive on coordinates and the stabilizer of the first coordinate contains \(\tau\) acting by \(-1\). It factors through the joint affine image, in particular the subgroup (8) is invisible.

To realize the lattice with the necessary Galois action at three, take \(E_0:x^3+y^3+z^3=0\) with origin \([0:1:-1]\). All nine flexes are rational over \(k\) and are the full three-torsion. Scaling \(x\) by \(\zeta\) is an automorphism fixing the origin, giving the Eisenstein action. Hence \(T_3E_0\) is free of rank one over \(O\), with trivial action modulo \(3\). Twist \(E_0^{27}\) by the indicated monomial matrices, which are actual automorphisms. Write \(Y\) for the result and now \(P=T_3Y\), using one basis of the elliptic Tate module. Above level \(3\) this lattice has also the common CM Galois character. Formula (10), the assertions modulo \(\lambda\), and the property (8) hold unchanged.


## 8. The dimension-35 variety, both torsion tests and the mark

Use §7. Inside the rational Tate space \(T_{\mathbf Q_3}\oplus P_{\mathbf Q_3}\) put
\[
   \Lambda=\{(a,y):a\in T_{\rm mid},\ y\in\lambda^{-2}P,\
                       \lambda^2 y\bmod3P=j(a\bmod\lambda T_{\rm lo})\}.
                                                                  \tag{11}
\]
This is the Tate lattice of a variety \(Z\) isogenous to \(A\times Y\), with the map from that product given in these coordinates by \((\lambda^2,1)\). Indeed quotient by the subgroup of \(A[\lambda^2]\times Y[\lambda^2]\) given by the graph on \(T_{\rm mid}/\lambda^2T\) of \(a\mapsto j(a\bmod\lambda T_{\rm lo})\), identifying both point groups by division by \(\lambda^2\). This gives (11) and a projection \(r:Z\to A\) induced by \((\lambda^2,0)\) on the original product. The exact lattice sequence is
\[
                  0\to P\to\Lambda\to T_{\rm mid}\to0 .            \tag{12}
\]

**Dual torsion.** The residual dual of \(T_{\rm mid}\) is isomorphic over \(k\) to the reduction of \(T_{\rm lo}\), by the perfect pairing on \(T\) and orthogonality of \(W,U_0\). The harmless factor \(\lambda^{-1}\) and the Tate multiplier have trivial residual action over \(k\). The latter reduction has no invariants. An invariant projecting to \(u_0\in U_0\) requires \(F_g u_0\in U_0\) for every first matrix on the residual kernel, so \(u_0=0\); what remains lies in \(R\), with no invariants. The dual of \(P/\lambda P\) has no invariants by §7.2. Dualizing (12) proves \(Z^\vee(k)[3^\infty]=0\).

**Primal torsion.** An invariant of \(\Lambda/\lambda\Lambda\) maps to an invariant of \(T_{\rm mid}/\lambda T_{\rm mid}\). Its top in \(W\) is zero by the full first matrices applied to \(W\) in place of \(U_0\). Its projection is therefore represented by \(\lambda\tilde m\), with \(m\in M\) representing an invariant in \(Q_0\). Choose \(m\in U_0\) by §7.1. Now \(\lambda\tilde m\) already maps to zero in \(C_*\), so a lift of the proposed vector is \((\lambda\tilde m,p_0)\) with \(p_0\in P\). Apply an element of the residual kernel satisfying (8). Then
\[
        (g-1)(\lambda\tilde m,p_0)/\lambda
                 =((g-1)\tilde m,(g-1)p_0/\lambda).
\]
The second component belongs to \(P\) by §7.2. Membership of the pair in \(\Lambda\) now requires \(F_g m\in U_0\), by (7) and injectivity of \(j\). If \(m\notin W\), choose a symmetric bilinear form zero on \(W\times W\) but nonzero on \(m\times W\), extending from a basis of \(W+\langle m\rangle\). Its self-adjoint matrix and \(\xi_g=0\) occur jointly, and satisfy (8). This contradicts the requirement. Thus \(m\in W\), and the proposed invariant lies in \(P/\lambda P\), which has none. This proves \(Z(k)[3^\infty]=0\). Both vanishings persist over any finite Galois extension generated by inertia groups at good places away from three, by unramifiedness of the primary torsion.

**The actual class.** Take any cochain lift \(\widetilde x_3\) in \(T_{\rm mid}\) and any lift \(p\) in (10). Then
\[
       z(g)=\big(\widetilde x_3(g),(g-1)p/\lambda^2\big)
                        \pmod{\lambda\Lambda}                       \tag{13}
\]
is a first cocycle on \(Z\). The pair belongs to (11) by (10) and the differential lies in \(\lambda^3T\oplus0\subseteq\lambda\Lambda\). Its image in \(H^1(k,Z)\) is exactly the image of \(x_3\in H^1(k,A[\lambda^3])\) under \(A\to Z\). In fact divide (13) by \(\lambda\) in the rational Tate space modulo \(\Lambda\). The first term is induced by \(\lambda^2:T\to\Lambda\), and the second is the coboundary of \((0,p/\lambda^3)\). This proves the Kummer assertion **at every completion**, including bad and three-adic places, since \(x_3\) was locally Kummer. No approximation of local images after twisting \(Y\) is needed.

The map \(r\) sends (13) to the original \(\eta\) on \(A[\lambda]\). In particular a genuine point realizing \(z\) gives the required untwisted point-class on \(A\), hence a zero-cycle of degree prime to three over the ground field of the pencil by [conductor_three, §20](conductor_three.md). For the application to \(\mathbf Q\), the degree of \(k/\mathbf Q\) must be prime to three. In that case the original degree-to-point implication applies. Neither vanishing of rational residual invariants nor the construction itself shows that \(z\) is genuine.

### 8.1. A rank distinction

The class (13) projects to a **torsion** Kummer under \(Z\to Z/A'\), where \(A'\) has lattice \(\lambda T_{\rm lo}\subset\Lambda\) on the first factor. Indeed the quotient has lattice \(P+\lambda^{-2}\widetilde{j(C_*)}\) in the second rational summand. By (10) the class of \(p/\lambda^2\) modulo this lattice is rational and killed by \(\lambda^2\), and (13) is its first Kummer there. Consequently any lift of \(z\) by points on \(Z\) projects into this torsion point plus a \(\lambda\)-multiple. It is not legitimate to count all rational point-rank of the auxiliary factor as contributing to recovery of the mark.

The two factors split only rationally at three. In particular the first matrix algebra of the original pencil should not be asserted on (11). A perfect pairing between the new representation and its Cartier dual is available as usual. A principal self-pairing or a comparison of all angular first obstructions is a separate question.


## 9. A smaller self-dual construction with a free scalar

This improves §§7–8. Use the same hypotheses of §7.1. The new variety \(Z\) has dimension **fourteen**, a polarization of degree prime to three, no rational primary torsion, and a locally Kummer mark mapping to \(\eta\) on \(A\). It works for every additional constant cubic character in a suitable family. These twists do **not** twist \(A\). The vanishing of the marked obstruction on one of them would suffice. The construction and its limitations are detailed below.

### 9.1. Coordinate description of the linking module

Use \(\mathbf f=\mathbf F_3\), \(D_0=\mathbf f^3\) with its usual dot product, \(h=(1,1,1)\), \(W=h^\perp\), and \(R=D_0/\mathbf f h=W^\vee\). We identify \(W\) with the span of the exceptional differences as in (7). In these coordinates \(E_i-E_j\) is the difference of the standard vectors \(e_i-e_j\), and the top cocycle is \(\eta_g=g e_1-e_1\). The action of \(g\) on ordinary triples below is its permutation of labels. Write \([\,]\) for \(D_0\to R\), and \(\odot\) for coordinatewise multiplication.

The module \(C_*\) of (7) has a perfect alternating form induced from \(e_A\) on \(T/3T\), since the radical on \(T_{\rm mid}/3T\) is precisely \(\lambda T_{\rm lo}/3T\). Indeed \(\lambda T/3T\) is Lagrangian and the cross pairing of \(\lambda T\) with \(T\) modulo three is the perfect residual symmetric form. Identify \(R\) in (7) by this cross pairing, scaled so that \(\lambda\) on the top \(W\) gives \([w]\). This is possible by the intersection normalization, with a unit \(\kappa\in\mathbf f^\times\) accounting for the overall scalar. Choose a vector-space splitting of the top on which the alternating form is zero. Such a splitting is obtained by adding half the alternating discrepancy on a chosen complement. The data on \(C_*=W\oplus R\) then read
\[
\begin{split}
       \lambda(w,r)&=(0,[w]),\\
       e((w,r),(w',r'))&=\kappa(w\cdot r'-w'\cdot r),\\
       g(w,r)&=(gw,gr+[s_g\odot gw]).
                                                               \tag{14}
\end{split}
\]
For the last assertion the shift on \(gw\) must be a symmetric bilinear form on \(W\), by invariance of \(e\) since \(\mu_3\subset k\). The map \(s\mapsto((w,w')\mapsto\sum_i s_i w_iw_i')\) identifies \(D_0\) with all symmetric forms on \(W\). In the basis \(e_1-e_3,e_2-e_3\) the off-diagonal entry is \(s_3\) and the diagonal entries are \(s_1+s_3,s_2+s_3\). The identification respects permutations, so \(s\in Z^1(k,D_0)\).

Write the image of \(x_3\) in this module as \(\gamma_g=(\eta_g,\xi'_g)\). The correction
\[
                y_g=\xi'_g-[s_g\odot g e_1]                           \tag{15}
\]
is a cocycle in \(R\). This follows directly from (14), using \(\eta_h=h e_1-e_1\) with \(h\) here a group element. The crucial point is that \(y\) lifts to a cocycle on \(D_0\).

### 9.2. The only scalar obstruction is a Kummer self-pairing

For \(0\to\mathbf f h\to D_0\to R\to0\), the obstruction to lifting \(y\) is, up to sign, \(\eta\cup y\) using the dot product. Indeed take the section of \(D_0\to R\) with first coordinate zero. The scalar coordinate of its differential at \(g,g'\) is
\[
           e_1\cdot g\widetilde y_{g'}
          =-(g e_1-e_1)\cdot g\widetilde y_{g'} .
\]
On \(C_*\) take the reference cocycle \(\gamma^0_g=(\eta_g,[s_g\odot g e_1])\). Its self-cup with (14) is zero in cohomology. To see this put a triangular action on \(D_0\oplus D_0\) by
\[
        (v_1,v_2)\longmapsto (g v_1, g v_2+s_g\odot g v_1).
\]
This preserves the alternating cross form with the same scalar \(\kappa\). The coboundary of \((e_1,0)\) has top in \(W\) and gives \(\gamma^0\) upon passing to the paired quotient \(W\oplus R\). Its cup can therefore be computed before taking the quotient and is zero.

The self-cup of \(\gamma\) is the self-cup of \(x_3\bmod\lambda^2\) in \(A[3]\) with the chosen polarization, by the radical calculation in §9.1. This class is locally Kummer for multiplication by three. The local Kummer image is isotropic under the Tate cup with the polarized Weil pairing, by local Tate duality and functoriality of the polarization. See [Česnavičius, p-Selmer growth in extensions of degree p, §4](https://www.math.uni-bonn.de/people/kestutis/selmer-growth.pdf#page=17). Its cup is consequently globally zero by Brauer reciprocity. Here we use \(H^2(k,\mathbf f)=\operatorname{Br}(k)[3]\) via \(\zeta\), and no assertion about the finiteness of Sha.

Now \(\gamma-\gamma^0=(0,y)\) has zero self-cup because its coefficient group is totally isotropic. The cup on degree-one classes with alternating coefficients is symmetric, so the difference of the first two self-cups is \(2\kappa\,\eta\cup y\). This proves
\[
        \exists d\in Z^1(k,D_0),\qquad [d_g]=y_g .                   \tag{16}
\]
One may adjust a cocycle lift by the differential of a lift of a zero-cochain to get literal equality. All other choices at the cochain level are \(d_g+\alpha(g)h\), where \(\alpha:G_k\to\mathbf f\) is an arbitrary cubic character.

The linear and affine image at the residual kernel surjects onto the \(s,y\) coordinates by §7.1. Make the additional character nonzero on the kernel of the full old finite data, including the initially chosen \(d\), for example by taking a Kummer character ramified at a fresh prime of residue characteristic different from three. It follows that \(s,d\) after this replacement range independently through \(D_0^2\) on the residual kernel. Furthermore, for each old \((F,\xi)\) satisfying (8), one can realize exactly these values with \(s=d=0\). Indeed (8) makes \(s,y\) zero, so the spare character corrects the remaining constant entry. These assertions require only the stated independence, not a prescribed Frobenius at the new ramified prime.


### 9.3. Two triples and the polarization

Let \(E_0\) be the Fermat elliptic curve of §7.2. On two copies of the triple \(E_0^3\) twist by the monomial automorphisms
\[
       g\longmapsto
         \operatorname{diag}\big(\zeta^{-(s_g\pm d_g)_i}\big)\,\sigma_g ,
\]
where \(\sigma_g\) permutes the labels. These are homomorphisms by the cocycle identities. Denote the resulting product by \(Y\), its Tate lattice by \(P\), and its product polarization by \(e_Y\) on Tate modules. Since \(\zeta^{-1}\equiv1+\lambda\bmod3\), in \(P/3P=(D_0\oplus D_0)+\lambda(D_0\oplus D_0)\) these twists add \((s_g\pm d_g)\odot\sigma_g v_\pm\) to the corresponding lower coordinates after permutation, where \(v_\pm\) are the two top triples. The original elliptic Tate character is trivial modulo three.

Take
\[
      W_Y=\{(w,w):w\in W\},\qquad
      U_Y=W_Y^\perp=\{(u,v):u+v\in\mathbf f h\}
\]
in \(P/\lambda P\), and let \(P_{\rm mid},P_{\rm lo}\) be their respective preimages. Then \(P_{\rm mid}/\lambda P_{\rm lo}\) is identified with \(C_*\) by
\[
       (w,w)+\lambda(u,v)\longmapsto
                          \big(w,[(u+v)/2]\big).                   \tag{17}
\]
This is equivariant since the mean of the two phases is \(s\). It respects \(\lambda\), and the reduced alternating form on the right gets coefficient \(2\kappa_0\) in place of \(\kappa\) in (14), where \(\kappa_0\ne0\) is the cross coefficient for one Fermat factor with the chosen Tate generator. The restriction to the chosen top vanishes since each of the six copies is a separate rank-one Eisenstein summand. Take \(p\in P\) with reduction modulo three equal to
\[
                (e_1+h,e_1-h)+\lambda(0,0).
\]
Then \(gp-p\in P_{\rm mid}\) and its image by (17) is \(\gamma_g\). Indeed the top is diagonal \(\eta_g\) and the bottom is the class of \(s_g\odot ge_1+d_g\).

In \(T\oplus P\) take the lattice
\[
      L=\{(a,b)\in T_{\rm mid}\oplus P_{\rm mid}:
                     a\bmod\lambda T_{\rm lo}=b\bmod\lambda P_{\rm lo}
                     \text{ under (17)}\}.                         \tag{18}
\]
Choose \(n\in\{1,2\}\) with \(\kappa+2n\kappa_0=0\) in \(\mathbf f\). The subgroup \(L/3(T\oplus P)\subset(A\times Y)[3]\) is totally isotropic for \(e_A\oplus n e_Y\) by construction. Its dimension is fourteen since the successive codimensions from the two top conditions and the common quotient are \(6,4,4\). It is therefore maximal isotropic. Quotient by it to obtain \(Z\). Polarization descent gives a polarization of degree prime to three on \(Z\), pulling back to three times the chosen polarization of \(A\times Y\). Equivalently the alternating form on \(L\) is \((e_A\oplus n e_Y)/3\), integral and perfect over \(\mathbf Z_3\). The identification of the Tate lattice with \(L\) uses \(\lambda^2=-3\) times the quotient lattice inside the rational space, so the quotient map from \(A\times Y\) is given in the new coordinates by \((\lambda^2,\lambda^2)\). The projections of \(L\) to the original summands give actual homomorphisms \(r:Z\to A,\ t:Z\to Y\) since \(\lambda^2\) kills the quotient kernel. These homomorphisms commute with the Eisenstein actions.

### 9.4. Torsion and all local conditions

There is an exact sequence
\[
 0\longrightarrow\lambda P_{\rm lo}/\lambda^2P_{\rm lo}
  \longrightarrow L/\lambda L
  \longrightarrow T_{\rm mid}/\lambda T_{\rm mid}\longrightarrow 0. \tag{19}
\]
The left term has no invariants. Its projection to \(U_Y\) could only be a pair of constants \((a h,b h)\). On the residual kernel the displacement in the lower quotient \(R\) is
\[
                   [((a+b)s_g+(a-b)d_g)/2].
\]
This has to vanish for all \(s_g,d_g\), forcing \(a=b=0\). The remaining \(R\) has no invariants. For the right term as in §8, a candidate invariant has representative \(\lambda\widetilde m\) with \(m\in U_0\). Hence a lift of it to the middle is \((\lambda\widetilde m,\lambda u)\), \(u\in P_{\rm lo}\). Use elements of the residual kernel satisfying (8) with \(s=d=0\). Their action on \(P/3P\) is trivial, so \((g-1)u\in3P\subset\lambda P_{\rm lo}\). Membership of
\[
                      ((g-1)\widetilde m,(g-1)u)
\]
in \(L\) forces \(F_g m\in U_0\). By the same symmetric-form argument as in §8, \(m\in W\). Thus the original candidate lies in the left term of (19) and is zero. The polarization gives the same vanishing on the dual. In particular both varieties have trivial rational \(3\)-primary torsion.

Now
\[
             z_g=(\widetilde x_3(g),gp-p)\bmod\lambda L             \tag{20}
\]
is a cocycle in \(Z[\lambda]\). Indeed (17) shows membership and \(\lambda^3T\oplus0\subseteq\lambda L\) kills the differential and any ambiguity of lift of \(x_3\). In \(H^1(k,Z)\) this class is the pushforward of \(x_3\) by the quotient restricted to \(A\), since division by \(\lambda\) gives that pushforward plus the coboundary of \((0,p/\lambda)\) modulo \(L\). Thus (20) is locally Kummer at every place. Its projection by \(r\) is \(\eta\), so an actual Kummer realization solves the original mark problem on the same pencil. This implication applies to every allowed choice of the spare global character.

There is again a rank caveat. The quotient by the connected image of \(A\) has lattice \(P_{\rm mid}\). The projection of (20) there is the first Kummer of the torsion point represented by \(p\bmod P_{\rm mid}\), rational by (17) and killed by \(\lambda\). It is a nonzero point since the two top triples in \(p\) do not coincide. Consequently the rational torsion vanishing on \(Z\) and its dual does not imply torsion vanishing on the isogenous factors. No rank on \(Y\) is asserted.


### 9.5. Input from the pencil and descent through the sign

Only the skew-adjoint correspondence \(U\) with \(U^2=-3\) on \(A\) is needed. In particular, even if \((-1+U)/2\) were initially given only in \(\operatorname{End}(A)\otimes\mathbf Z_{(3)}\), every map used on the \(A\) summand is an integral map. The twists by sixth or third roots in §§7–9 are on Fermat factors. Use \(U\) for \(\lambda\) on \(A\) throughout. Its sign may be reversed on the whole construction.

Suppose the hypotheses and conclusion on the specialized cocycle of [conductor_three, §§25–26.4](conductor_three.md) hold at \(j=3\). Take the actual resulting field \(k_0\) and ordinary pencil, then \(k=k_0(\mu_3)\). The finite group retained in §26.4 includes the basepoint \(S_3\) independently of the line and sign data by [e8-initial, §§17,19,21](e8-initial.md). Thus passing to \(k\) preserves that \(S_3\). The residual kernel in §26.4 already fixes the sign, so the two joint image conditions of §7.1 follow over \(k\). Multiplication of the common uniformizer by a unit sign and changes of the affine origin merely scale the first matrix or replace the second reading by its translate by \(F_g w\) for a fixed vector \(w\). Neither affects surjectivity. The polarization and kernel are those of [conductor_three, §20](conductor_three.md) with the intersection normalization of the monodromy input. In fact proportionality of the two symmetric forms also follows if the first matrices fill the self-adjoint space for the intersection form. They must be self-adjoint for the polarized form by invariance modulo three, so their common centralizer, containing the ratio of the two forms, consists of scalars by testing rank-one operators. No iterative specialization after level three is needed here. I use that finite-level result as an input, without an independent proof of its global moving-axis argument.

The construction descends to \(k_0\) when the given three-digit input has the corresponding descent, as in that note. Let \(\chi\) be the cyclotomic sign and work with \(T^\natural=T_3 A\otimes\chi\). Division by \(\lambda\) and by \(\lambda^3\) respectively gives \(A[\lambda]\) and \(A[\lambda^3]\) with their ordinary \(k_0\) actions. In (14) the second copy \(R\), and in (15)–(16) each new coefficient module \(D_0,R,\mathbf f\), must carry the extra sign. Thus \(g(w,r)=(gw,\chi_g gr+[s_g\odot gw])\) and \(s,d\in Z^1(k_0,D_0\chi)\). The scalar obstruction vanishes by restriction to \(k\) and corestriction, as the index divides two. A spare scalar in \(H^1(k_0,\mu_3)\) ramified at a fresh non-three place still supplies the asserted independence after extension to \(k\).

Use the quadratic twist by \(\chi\) of \(E_0\) before applying the two monomial twists. Indeed on the untwisted Fermat curve the \(\lambda\)-kernel consists of the three flexes on \(x=0\), with the two nonidentity points interchanged by the sign. The quadratic twist makes this kernel constant. On \(T_3(E_0^\chi)\otimes\chi\) modulo three one may then choose a generator whose top is nonzero and which is fixed under the action over \(k_0\), by averaging a lift over the order at most two image. Its \(\lambda\)-multiple transforms by \(\chi\). The monomial formulas now give descent cocycles for the automorphism group over \(k_0\), since the exponents transform by the required sign. Equation (17) holds with \(P^\natural=T_3Y\otimes\chi\). The graph defining the quotient is stable also upon undoing the simultaneous sign twist. Formula (20), in the signed lattices, is the ordinary first-kernel cocycle by division by \(\lambda\). Its image in \(H^1(k_0,Z)\) is again the quotient pushforward, as the divisions by \(\lambda,\lambda^3\) both cancel the sign. The torsion vanishing already holds over \(k\). This gives the same fourteen-dimensional construction over the field before the sign extension.

The point test uses the original local-solubility and Euler inputs for the pencil. If the construction is performed over \(k\), its degree over \(\mathbf Q\) is still prime to three. For a negative input this leaves index three over \(k\), so the same degree argument in [conductor_three, §§19–20](conductor_three.md) excludes a genuine \(\eta\). This last implication is independent of the positivity or parity of any auxiliary rank.


## 10. A geometric replacement with two primitive rational points

The auxiliary quotient in §9 has rational torsion. The following different realization eliminates this defect. It has dimension thirteen after gluing, uses the **same** pencil over \(k\supset\mu_3\), and projects the new mark to both \(\eta\) and two explicit primitive nontorsion point classes on elliptic curves. In contrast to taking two pencils, no simultaneous specialization is used. The only old input is §7.1, in particular one three-digit lift. This section is over \(k\), whose degree over the original ground field in the application is prime to three. No assertion here requires descent from \(k\) through the cyclotomic sign.

### 10.1. Linear data

Use §§9.1–9.2. Let \(L_0/k\) be the cubic field of the first label and \(\widetilde L_0/k\) its \(S_3\) closure. Write \(\epsilon\) for the sign of this label permutation, distinct from the cyclotomic character. Put
\[
        u=e_2-e_3,\quad q(w)=u\cdot w\quad(w\in W),\quad
        c_g=q(\eta_g).
\]
Thus \(q:W\to\mathbf f(\epsilon)\) is equivariant, \([gu]=\epsilon_g[u]\), and
\[
       [q(w)u]=-[w],\qquad [ge_1]=[e_1]-c_g[u],\qquad
       q(w)q(w')=-w\cdot w'.                                      \tag{21}
\]
These identities follow from \(u^2=-1\) in \(\mathbf f\) and the radical \(\mathbf f h\) in \(W\). The cocycle \(c\) has value \(1\) at \((123)\) and zero at \((23)\), so it is nonzero in \(H^1(k,\mathbf f(\epsilon))\).

For any \(b\in Z^1(k,\mathbf f)\) take a two-digit cocycle \((c_g,t_g)\) on the module
\[
         (z_0,z_1)\longmapsto
               \epsilon_g(z_0,z_1+b_g z_0).
\]
Then
\[
                     y(b,t)_g=b_g[ge_1]+t_g[u]                      \tag{22}
\]
is a cocycle in \(R\). Indeed \([ge_1]-[gg'e_1]=\epsilon_g c_{g'}[u]\) and
\(t_{gg'}=t_g+\epsilon_g t_{g'}+b_g\epsilon_g c_{g'}\). Its degree, given by summing the coordinates of a representative in \(D_0\), is \(b\). Restriction \(H^1(k,R)\to H^1(\widetilde L_0,R)\) is injective. To see this, \(H^1(S_3,D_0)=0\) by Shapiro, and \(H^2(S_3,\mathbf f)=0\) by restriction to the three-cycle group, since inversion acts by \(-1\) on its degree-two cohomology. Use the exact sequence with quotient \(R\).

### 10.2. A trace-zero element yields both digits

Fix a nonzero element \(v\in L_0\) of trace zero, and denote its three conjugates in order by \(v_1,v_2,v_3\). Put \(a=N_{L_0/k}v\) and \(b=\log a\), the cubic Kummer character with respect to \(\zeta\). Let
\[
        E_a:\ X^3+Y^3=a Z^3,\qquad
        O=[1:-1:0],\qquad
        \rho[X:Y:Z]=[X:Y:\zeta Z],\qquad \lambda=\rho-\rho^2 .
\]
Twist \(E_a\) by \(\epsilon\) acting by exchanging \(X,Y\). The exchange is inversion since it fixes \(O\) and is a nonidentity involution. Denote the twist by \(E_a^\epsilon\). On its geometric points the action is the original Galois action followed by this exchange when \(\epsilon_g=-1\). All computations below use that action unless specified.

Let \(X_v,Y_v\in\widetilde L_0\) be determined by
\[
        (v_1,v_2,v_3)=(X_v+Y_v,\ \zeta X_v+\zeta^2Y_v,\
                                         \zeta^2X_v+\zeta Y_v).
\]
This is possible by the trace equation. The product is \(X_v^3+Y_v^3=a\), so \(U_v=[X_v:Y_v:1]\) belongs to \(E_a\). The map
\[
            \tau[X:Y:Z]=[\zeta X:\zeta^2Y:Z]
\]
is translation by \(T=\tau O\). Indeed it has no fixed point on the smooth cubic, whereas any automorphism with nonidentity group part has a fixed point by surjectivity of the difference endomorphism. It commutes with \(\rho\), hence \(T\in E_a[\lambda]\), and \(T\ne0\). The action on \(T\) after the sign twist is \(\epsilon\). The Fourier coordinates show that a three-cycle \((123)\) sends \(U_v\) to \(\tau U_v\), while \((23)\) fixes \(U_v\) for the twisted action. Thus
\[
             gU_v-U_v=c_g T,\qquad
             P_v=\lambda U_v\in E_a^\epsilon(k).                   \tag{23}
\]
In particular the first Kummer of \(P_v\) is nonzero. As the kernel of \(\lambda\) has nontrivial sign, the elliptic curve has no rational three-primary torsion. Every rational prime-to-three torsion point is divisible by \(\lambda\). It follows that \(P_v\) is nontorsion and primitive for \(\lambda\) over \(k\).

Choose a basis \(\theta,T\) of \(E_a[3]\) with \(\lambda\theta=T\), compatible with the same choice for \(E_1\) by scaling \(Z\) by \(a^{1/3}\). In this basis the action is the two-digit action above with \(b=\log a\). Indeed the original flexes of \(E_1\) are rational over \(k\), and transport of the Galois action by that isomorphism contributes \(\rho^{-b_g}\), congruent to \(1+\lambda b_g\) modulo three. Choose \(Q_v\) with \(\lambda Q_v=U_v\), and write
\[
             gQ_v-Q_v=c_g\theta+t_gT.
\]
This is a Kummer representative for \(\lambda^2\) on \(P_v\). We claim the exact class identity
\[
           [\,y(b,t)\,]_{H^1(k,R)}
              =\text{image of }v\in L_0^\times/L_0^{\times3}
                    \simeq H^1(k,D_0)\ \text{in }H^1(k,R).       \tag{24}
\]

Here is a check including the sign of the bottom coordinate. On the untwisted elliptic curve take the rational function
\[
                f=-\frac{\zeta X+\zeta^2 Y}{\zeta^2X+\zeta Y}.
\]
Its divisor is the difference of the two flex tangents, equivalently \(3(-T)-3(T)\), and \(f(O)=1\). The divisor \(\lambda^*((T)-(-T))\) is principal since the dual isogeny kills \(2T\). There is a unique function \(r\) with \(r^3=f\circ\lambda\) and \(r(O)=1\). Existence follows first geometrically from this principal divisor, and uniqueness descends \(r\) to \(k\) on the untwisted model. We have \(r(Q+T)=\zeta^m r(Q)\) for a unit \(m\) modulo three. If the character were zero, \(r\) would descend through \(\lambda\), making \((T)-(-T)\) principal. The exponent \(m\) is independent of \(v\) and \(a\) by the isomorphism scaling \(Z\) and preserving \(T,f,\rho,O\).

Put \(\ell_i=\log v_i\) on \(G_{\widetilde L_0}\). At any \(h_0\) in this group,
\[
      m t_{h_0}=(\ell_2-\ell_3)(h_0),\qquad
      b_{h_0}=(\ell_1+\ell_2+\ell_3)(h_0).
\]
The first equality is evaluation at \(Q_v\) since \(f(U_v)=-v_2/v_3\), and the minus sign is a cube. For \(g\) over \((123)\) conjugation sends the triple of readings on \(h_0\) to \((\ell_3,\ell_1,\ell_2)(h_0)\), whereas the cocycle identity gives \(t_{gh_0g^{-1}}=t_{h_0}-b_{h_0}\). It follows that \(t_{h_0}=(\ell_3-\ell_2)(h_0)\) with this normalization. To justify fixing the sign even when the given norm becomes a cube, first take any trace-zero \(v\) for which the norm does not become a cube. Such \(v\) exists by weak approximation on the trace-zero plane at a completely split good prime of \(k\), with one component of valuation one and the other two units. The two conjugation rules then force \(m=-1\), a universal coefficient as proved above. Therefore
\[
        y(b,t)_{h_0}
              = b_{h_0}[e_1]+(\ell_3-\ell_2)(h_0)[u]
              = [(\ell_1,\ell_2,\ell_3)(h_0)] .
\]
Restriction injectivity proves (24). The identification with Shapiro uses the embedding of \(L_0\) at label one and the fixed \(\zeta\).


### 10.3. Exact matching by two trace-zero elements

Take the class \(d\) lifting \(y\) from (16), and \(x\in L_0^\times\) representing it by Shapiro and Kummer. There exist nonzero trace-zero \(v,v'\in L_0\) such that \(x=v/v'\). Indeed the trace-zero plane and its inverse image under multiplication by \(x\) have nonzero intersection in the three-dimensional \(k\)-space. Take \(v'\) in that intersection and \(v=xv'\). Write \(a_1=Nv,a_2=Nv'\) and use \((b_i,t_i)\) from §10.2 for these elements. By (24),
\[
                y=y(b_1,t_1)-y(b_2,t_2)
                    \quad\text{in }H^1(k,R).
                                                                    \tag{25}
\]
In particular \(B=b_1-b_2=\deg y\) as a literal character. Put \(s_0=s+B h\). This is a cocycle with values in \(D_0\).

For the new auxiliary \(Y\) take a single triple of Fermat curves twisted as in §9.3 but with phase \(s_0\), together with \(E_{a_1}^\epsilon\times E_{a_2}^\epsilon\). Let \(P=T_3Y\). The residual space is \(D_0\oplus\mathbf f(\epsilon)^2\). Use diagonal pairing coefficients \(1,1,-1\) on these three summands, realized by the positive polarization weights \(1,1,2\) after normalizing the Tate generators. Indeed scaling \(Z\) over the algebraic closure gives the same polarized elliptic curve and the same operator on each factor. In particular the cross coefficient of each generator before weighting is the same, as the residue of any change of generator has square one.

Take now
\[
    W_Y=\{(w,q(w),q(w)):w\in W\},\qquad
    U_Y=W_Y^\perp
        =\{(p_0,p_1,p_2):p_0+(p_1-p_2)u\in\mathbf f h\}.
\]
Let \(P_{\rm mid},P_{\rm lo}\) be their preimages. On the paired quotient \(P_{\rm mid}/\lambda P_{\rm lo}\) use
\[
  (w,q(w),q(w))+\lambda(p_0,p_1,p_2)
            \longmapsto\big(w,[p_0+(p_1-p_2)u]\big).                \tag{26}
\]
This respects \(\lambda\), the alternating form up to a common scalar, and the action (14). Indeed the lower shift on \(gw\) is
\[
     [s_{0,g}\odot gw]+ B_g[q(gw)u]=[s_g\odot gw]
\]
by (21). Notice the choice of the plus sign in \(s_0=s+B h\).

Take a locally Kummer three-digit cocycle \(x_3^Y\) on \(Y\) as follows. On the triple take the coboundary of a lift of \(e_1\) with zero lower entry modulo three. On the two elliptic factors use the actual Kummers of \(P_v,P_{v'}\) from (23), lifting the chosen two-digit representatives by choosing one more division point. Its top is \((\eta,c,c)\). Its common quotient under (26) has lower value
\[
       [s_g\odot ge_1]+ B_g[ge_1]+(t_{1,g}-t_{2,g})[u].
\]
This agrees with \(\xi'_g\) up to a coboundary of \(R\), by (25). Correct by the coboundary of a lift in \(\lambda P\) to obtain literal agreement. This uses no arithmetic approximation and preserves global genuineness of \(x_3^Y\). In particular on the two individual elliptic factors the first classes are the actual primitive point classes (23).

### 10.4. Gluing, vanishing of torsion, and the point directions

Use (18) with the new \(P\) and (26) in place of (17). The index exponents are now \(6,3,4\), totaling thirteen. Scale the auxiliary polarization by \(1\) or \(2\) to make its cross coefficient opposite to \(\kappa\). The same maximal-isotropic quotient gives a polarized \(Z\) of dimension thirteen with polarization of degree prime to three. It has the two projections \(r,t\) to \(A,Y\) as before.

Here both \(P_{\rm lo}/\lambda P_{\rm lo}\) and \(P_{\rm mid}/\lambda P_{\rm mid}\) have no invariants. Their tops have as possible invariants only multiples of \((h,0,0)\). On the residual kernel \(s_0\) fills \(D_0\). Indeed \(s\) and \(y\) fill \(D_0\oplus R\) jointly by the old first image, and \(B=\deg y\). Thus for the first top a nonzero multiple has displacements in the bottom quotient \(R\) reading all of \([s_0]\), impossible for an invariant. For the second top the displacements \((s_0,0,0)\) cannot all be in \(W_Y\). The first bottom \(R\) has no invariants. The second bottom
\((D_0\oplus\mathbf f(\epsilon)^2)/W_Y\)
has none either. It is an extension of the trivial degree quotient by the two signs, with boundary of \(1\) equal to \((-c,-c)\), nonzero by (21). This proves both assertions.

For \(L/\lambda L\) use (19). The image of a proposed invariant on the right admits the representative \(\lambda\widetilde m\) with \(m\in U_0\) as before, and the full lift is \((\lambda\widetilde m,\lambda p_*)\) with \(p_*\in P_{\rm lo}\). If \(m\notin W\), take a symmetric form zero on \(W\times W\) and nonzero on \(m\times H\), where \(H\) corresponds to \(h\in W\). Take its first matrix with \(\xi=0\) on the residual kernel, so \(s=y=B=s_0=0\). The displacement of \(p_*\) in \(\lambda P/\lambda P_{\rm lo}\) has zero degree under (26) since the triple phase is zero and the elliptic contributions are multiples of \([u]\). But the displacement of \(\widetilde m\) in the common bottom has nonzero degree, since degree is pairing with \(H\) up to a unit. Hence \(((g-1)\widetilde m,(g-1)p_*)\notin L\), a contradiction. Thus \(m\in W\), and the left term of (19) has no invariants either. No independence assertion about the two elliptic phases separately was used. Consequently both \(Z\) and its dual have trivial rational three-primary torsion.

Finally the pair
\[
                     (\widetilde x_3,\widetilde x_3^Y)
                                       \bmod\lambda L               \tag{27}
\]
is a first-kernel cocycle, since the two components agree on the common quotient and the differential belongs to \(\lambda^3(T\oplus P)\subset\lambda L\). As in (20), division by \(\lambda\) identifies its image in \(H^1(k,Z)\) with the quotient pushforward of the two three-digit classes. It is therefore locally Kummer everywhere, and its projection to \(A[\lambda]\) is exactly the original mark. Its projections to the two sign elliptic factors are the first Kummers of \(P_v,P_{v'}\). The two points placed in the separate direct factors of \(Y\) generate independent primitive directions in \(Y(k)/\lambda\), as each separately is nonzero. The class (27) projects to their **sum** in the two-factor product. This is one simultaneous marked class. It does not by itself give two independent lifts on \(Z\) with the same first \(A\) component.


### 10.5. Two independent primitive **on** \(Z\)

There is a stronger consequence than the last projection statement. Let \(\iota_i:E_{a_i}^\epsilon\to Z\) be induced by the quotient map on the individual factors. Put \(P_1=P_v,P_2=P_{v'}\). There are points
\[
        Q_i\in Z(k),\qquad \lambda Q_i=\iota_i(P_i),\qquad
        rQ_i=0,\qquad t_j Q_i=\delta_{ij}\lambda P_i              \tag{28}
\]
where \(t_j\) is projection to the \(j\)-th sign curve. They are independent modulo \(\lambda Z(k)\), and their two first Kummers together with (27) are independent in the Selmer group.

For existence factor \(\iota_i\) through the abelian subvariety \(Y'\) with lattice \(\lambda P_{\rm lo}\) on the second rational summand. The map \(Y\to Y'\) on Tate lattices is \(\lambda^2\). The map on first kernels therefore factors through the bottom
\(\lambda^2P/\lambda^2P_{\rm lo}\simeq R\)
of \(\lambda P_{\rm lo}/\lambda^2P_{\rm lo}\). It sends the two Kummers supported in the sign factors to \(c_g[u]\) and \(-c_g[u]\), respectively. Each is a coboundary in \(R\) by (21). Hence \(\iota_i(P_i)\) is divisible by \(\lambda\) in \(Y'(k)\). This gives (28), since \(r\) kills \(Y'\), \(t_j\iota_i=\delta_{ij}\lambda^2\), and the sign factors have no rational \(\lambda\)-torsion.

Suppose \(a_1' Q_1+a_2' Q_2=\lambda R_*\) with integral coefficients. Then \(rR_*\in A[\lambda](k)\) and \(t_j R_*=a_j'P_j\). For any point of \(Z(k)\), its first Kummer projects by the common top in (18), (26) to a cocycle \(w\) in \(W\). The first class in \(A[\lambda]\) is represented by \(w\), and both sign classes are represented by \(q(w)\). For \(R_*\) the invariant \(rR_*\) corresponds to \(m\in M\). Its first Kummer on the residual kernel reads \(F_g m\), by dividing this torsion point once more. It therefore cannot be \(W\)-valued unless \(m=0\), by the full first matrices. Thus \(w\) is a coboundary in \(M\).

If \(w_g=(g-1)m'\in W\), the class of \(m'\) in \(Q_0\) is invariant, hence has a representative in \(U_0\) by §7.1. Changing \(m'\) by an element of \(W\) changes \(q(w)\) by a coboundary. On a representative in \(U_0\) its differential lies in \(U_0\cap W=\mathbf f H\), killed by \(q\). Hence both sign classes vanish. As \(c\ne0\), this forces \(a_1',a_2'\) divisible by three. The Kummers of (28) are therefore independent, and projection to \(A\) separates (27) from them since \(\eta\ne0\).

This argument also proves a useful restriction on the manufactured directions. If \(\eta\) is not genuine, the class (27) is independent of the **entire** genuine subspace, since its projection to \(A\) is \(\eta\). The \(Q_i\) supply actual point directions in the kernel, without changing that nongenuine obstruction by addition.


## 11. Endomorphisms, arbitrary multiplicity and a sharp local limitation

### 11.1. Endomorphism relations

In §10 put \(d_1=1,d_2=-1\). Let \(D_i\) act by zero on \(A\), by \(d_i\) on the auxiliary triple, by one on the \(i\)-th sign curve and by zero on the other. Then
\[
                          J_i=\lambda D_i
\]
is an actual skew-adjoint endomorphism of \(Z\). Indeed \(D_i\) sends the common top into \(U_Y\) by (21), so \(\lambda D_i\) preserves the defining quotient kernel. The adjoint follows from the product polarization before gluing. These endomorphisms send the marked class \(z\) of (27) exactly to the two primitive Kummers of (28). To see this, map the resulting cocycle into \(Z[\lambda^2]\). It is now the pushforward by the quotient of \(D_i\) applied to the two-digit pair. The triple is a coboundary, so the class is the \(\lambda^2\) Kummer of \(\iota_i P_i=\lambda Q_i\). The map on first cohomology from \(Z[\lambda]\) to \(Z[\lambda^2]\) is injective by absence of rational \(\lambda\)-torsion. Thus
\[
                       J_i z=\partial_\lambda Q_i .                \tag{29}
\]
Every pure first Selmer condition defined by Frobenius coboundaries at some unramified good places and ordinary Kummer conditions elsewhere is stable under the \(J_i\). More generally, any image on the first Selmer group obtained by scalar deformation with functorial local conditions is stable, since these endomorphisms commute with the scalar action. Hence if such an image contains the mark it also contains these two genuine independent directions. This is a restriction on proofs by isolation of a marked line.

### 11.2. Arbitrarily many point directions

For any even \(r\ge2\), choose \(d_i=\pm1\) in equal numbers, with \(d_{r-1}=1,d_r=-1\). Write the class \(x\) in §10.3 as a product of \(r\) nonzero trace-zero elements \(v^{(i)}\in L_0\) with exponents \(d_i\), modulo cubes. Choose the first \(r-2\) arbitrarily and use the same two-plane intersection on the remaining quotient. Use one sign curve for each \(v^{(i)}\), with its polarization weight \(1\) or \(2\) reducing to \(d_i\). The phase on the triple is \(s+B h\) for \(B=\sum d_i b_i=\deg y\). In (26) replace the last two entries of the top by \(r\) copies of \(q(w)\) and the bottom combination by \([p_0+\sum d_i p_i u]\). All identities follow from \(\sum d_i=0\) and (24). The dimension is \(11+r\). In the proof of vanishing of invariants the extra signs have no invariants and the degree quotient has boundary \((-c,\ldots,-c)\), still nonzero. The proofs of (28) and (29) apply to all \(r\) projections, giving \(r\) independent genuine directions together with the mark.

It is possible to require the first \(r-2\) norm characters and the last norm character to be independent even on the kernel of any predetermined finite Galois data containing the initial \(x\), its Kummer data and the labels. For the first \(r-2\) choose their trace-zero elements with one component of valuation one and two units at their own completely split prime away from three, and all components units at the other chosen primes. Each such local condition is open on the trace-zero plane. To obtain the last character let \(x_*\) be the remaining quotient. Replace \(x_*\) by \(x_* z^3\) with \(z\in L_0^\times\). Choose a fresh prime split completely on all earlier data including the conjugates of \(x_*^{1/3}\), with large residue field. Denote by \(a,b,c_*\) the three conjugates of \(x_* z^3\). By weak approximation and the unit cube roots of the three original components one can require \(b,c_*\) to be units with difference of valuation one, and \(a\) to be a unit reducing to a different value. Then
\[
             \Delta (b-c_*,\,c_*-a,\,a-b)
\]
is the triple of conjugates of an element \(v^{(r)}\in L_0\), where \(\Delta\) is a fixed nonzero generator of the sign line in \(\widetilde L_0\), a unit at this prime. Both its trace and the trace after multiplication by \(x_* z^3\) vanish. Put \(v^{(r-1)}=x_* z^3 v^{(r)}\). The last norm has valuation one at the fresh prime and all preceding \(r-2\) norms are unramified there. The inertia tests give the independence claimed, with the only constraint on all \(r\) characters being their prescribed weighted sum. This assertion concerns first phases, not the full higher Galois images.

### 11.3. A strict place must have a longer primary factor

There is a local obstruction specific to this realization. Let \(v\) be a good place away from three and the ramification of all the finite data. Write \(F\) for Frobenius and \(N=L/\lambda L\). Suppose the marked cocycle \(z(F)\) vanishes modulo \((F-1)N\). Then **\(\lambda\) does not kill all primary local points on \(Z\)**. Thus the construction does not directly permit the completely shallow strict sites of [e8-parity, §67](e8-parity.md).

Here are details covering arbitrary residual action of the surface lines. Put \(V=M\oplus P/\lambda P\), with the product residual symmetric pairing used for the polarization and with sign chosen on each summand accordingly. Let \(D_\Delta\subset V\) be the common diagonal top, isomorphic to \(W\). It is isotropic by the polarization matching. The filtration of \(N\) by its orders in the original Tate lattice has successive quotients, top to bottom,
\[
                D_\Delta,\quad D_\Delta^\perp/D_\Delta,\quad
                D_\Delta^\vee.                                    \tag{30}
\]
Indeed \(L\) has top \(D_\Delta\), \(\lambda\)-layer \(D_\Delta^\perp\) by equality of the two bottom coordinates, and all higher layers unrestricted. Taking the quotient by \(\lambda L\) gives (30).

A three-cycle on the labels is impossible since the projection to each sign curve would give \(c(F)\ne0\) and \(\epsilon_F=1\). Thus the label permutation \(\sigma\) is trivial or a transposition. Projection \(V\to D_\Delta^\vee\) has an \(F\)-equivariant linear section on this cyclic group since the restriction to the triple \(D_0\) is surjective and \(\sigma\) has order prime to three. The section can be made isotropic by subtracting half the symmetric Gram discrepancy in \(D_\Delta\). Hence \(D_\Delta\) and its section give a hyperbolic summand in \(V\) with complement \(D_\Delta^\perp/D_\Delta\). Therefore
\[
                             \dim N^F\le\dim V^F .                  \tag{31}
\]
The valuation of \(\det(F-1)\) on the full rational Tate space is the same on \(L\) and on \(T\oplus P\). It is at least \(\dim V^F\), with equality exactly when the primary group of the original product is killed by \(\lambda\), by the elementary divisors. If the primary group on \(Z\) were killed by \(\lambda\), the valuation would be \(\dim N^F\). Thus equality would hold in (31), the original product would be shallow too, and every element of \(D_\Delta^F\) would lift to \(N^F\).

On the triple let \(\bar s_0\) be the average of \(s_{0,F}\) over \(\langle\sigma\rangle\). The lift of each \(w\in W^\sigma\) to \(N^F\) would force \(\bar s_0\odot w\in W\). Indeed take a representative in \(L\), apply \(F-1\), divide by \(\lambda\), project to the triple, and average the top over \(\sigma\). Its top is in \(W\) by membership in \(L\), and averaging removes the displacement of the lower coordinates. Therefore \(\bar s_0\) is a constant \(\beta h\). For \(\sigma=1\) this is orthogonality to \(W\), and for a transposition use \(h\in W^\sigma\) and the fact that a fixed vector of degree zero is constant.

Finally choose a representative \(l\in L\) of a coboundary for \(z(F)\) with common top \(w\). Its triple component \(l_D\) satisfies
\[
               (F-1)(p-l_D)\in\lambda\,\operatorname{pr}_D L ,
\]
where \(p\) is the lift of \(e_1\) defining the triple coboundary in §10.3, including any lower correction. Thus \(e_1-w\) is \(\sigma\)-fixed and has degree one. Dividing and averaging as above shows \(\beta(e_1-w)\in W\), forcing \(\beta=0\). But on the whole triple this makes the first displacement from \(\ker(\sigma-1)\) to \(\operatorname{coker}(\sigma-1)\) zero. Every fixed top therefore lifts to a fixed vector modulo \(\lambda^2\), contradicting shallowness of the original triple. This proves the obstruction.


## 12. Two actual pencils matching on the required quotient

Here is a repair of §11.3 that gives two independent compulsory marked directions. This section uses the geometric inputs of [conductor_three, §§25.4 and 26.4](conductor_three.md). I detail the additional equalizer and specialization step.

Start with an actual ordinary pencil \(A_0\) and class \(x_3^0\) over \(k\) as in §7.1. Require also the full pure translations \(\lambda E_3\) in the old affine representation \((\rho_3^0,x_3^0)\), where \(E_3=T/\lambda^3T\). This is part of [conductor_three, §26.4](conductor_three.md). The geometric inputs are the full self-adjoint first image on the ordered axes, and extension of the Prym after the finite frame cover in codimension one. We can keep any specified finite old data.

### 12.1. The equalizer

Take the projective parameter construction of [conductor_three, §25.4](conductor_three.md), starting from the **already locally Kummer** \(x_3^0\). Recall its properties. On a smooth geometrically integral open \(Y\subset\overline Y\) of a projective variety, with complement of codimension at least two, we have an abelian scheme and a universal three-digit class. On the ordinary open this is an actual moving pencil with the old labelling and surface data on its residual kernel. There is a point \(P\in Y(k)\) over the original ordinary pencil with the original class. With a frame and affine origin there, the geometric image on the universal three-digit representation with its cocycle is
\[
                            H^0=\lambda E_3\rtimes G ,
\]
where \(G\) is the geometric linear group on the ordered pencil, acting trivially on \(M\). Indeed over a splitting field a component of the defining free cover is the product of the connected frame cover with the free projective open, after selecting a point of the first torsor. Its stabilizer is just \(H^0\). We use a literal representative of the top \(\eta\). The point \(P\) splits the arithmetic fundamental group with old action \((\rho_3^0,x_3^0)\).

Every element of this affine image acts affinely on \(C_*\) in (7), since the linear action preserves the defining layers and the translation has top in \(W\). Let \(H^1_*\) be the kernel of the **geometric** action there. Explicitly write a geometric element as \((g,\delta)\), with \(F=(g-1)/\lambda\bmod\lambda\) and \(\delta\in\lambda E_3\). The conditions are
\[
             F W\subset U_0,\qquad
             \delta/\lambda\bmod\lambda\in U_0.                    \tag{32}
\]
This subgroup is stable under the old arithmetic image by functoriality. The inverse image of \(H^1_*\) in the geometric fundamental group, together with the section from \(P\), defines a finite étale pointed geometrically connected cover \(Y_1\to Y\). Equivalently use the action on comparisons with the old arithmetic affine \(C_*\)-representation and take the component through the identity comparison. There is a rational lift \(P_1\) of \(P\). Over \(Y_1\) the two affine representations on \(C_*\) agree literally in the pointed coordinates. The relative geometric image is the entire subgroup (32), with no restriction on the last pure translations.

### 12.2. One arithmetic point

Normalize the projective compactification in this connected cover. Over the old smooth open this is \(Y_1\), with complement of codimension at least two by finiteness. Take a sufficiently general high-degree complete-intersection curve \(C\) through \(P_1\) in that normalization. It is smooth, projective and geometrically integral and lies entirely in \(Y_1\). Its inverse image in the connected relative geometric cover for \(H^1_*\), after adjoining a sufficiently large finite Galois field \(K/k\) splitting all fixed data, can also be made geometrically integral. Indeed on the normalization in the geometric cover pull back the cutting systems through \(P_1\). They have only a finite base set, and away from it the maps have generically finite image on each successive cut since the source map is finite and the original high-degree systems separate points there. Before the last cut the image still has dimension at least two. Bertini irreducibility applies at each step, and the final curve lies in the étale open, so no singularity or extra component at a fixed base point survives. This is the finite-cover argument of §26.4 of that note.

On \(C\) the abelian scheme and finite class extend everywhere. Spread them outside a finite set of places including those over three. All specializations over local extensions outside that set are Kummer, by good reduction and the unramified Kummer condition. At the remaining places all points sufficiently close to \(P_1\), over all finite extensions, have locally Kummer class. Indeed a local point on the smooth covering defining the isogeny condition at \(P_1\) lifts in a small analytic neighbourhood by an étale chart, and the same Hensel estimates persist after extension.

Take a large \(N\) prime to three for which \(\mathcal O_C(NP_1)\) is very ample. At the specified places approximate the section with divisor \(NP_1\), so all zeros lie in these Kummer neighbourhoods. The universal zero divisor in the whole linear system is a projective bundle over \(C\). Its pullback to the connected cover of \(C_K\) above is integral as a \(k\)-variety and has generic degree \(N[K:k]|H^1_*|\) over the linear system. Hilbert irreducibility with the stated weak approximations gives a section retaining this degree in one point and avoiding the finitely many nonordinary points of \(C\). The field \(k'\) of the zero on \(C\) has degree \(N\), is disjoint from \(K\), and retains the full relative group over \(Kk'\). The initial pencil is base changed to \(k'\). The new pencil \(A_1\) and its specified \(x_3^1\) satisfy all local conditions. This argument uses the rational point with all local conditions and needs no local replacement of a defect curve.

Work now over \(k'\), again denoted by \(k\). The old and new data have the same \(M,W,U_0,C_*,\eta,\gamma\), with the same affine action on \(C_*\). On the common residual kernel we have any old affine reading accompanied by the **identical** reading on the new pencil in the chosen frames. Indeed any lift of the old reading differs from it on the new pencil by an element of \(H^1_*\), and the kernel over the old data supplies every such element. In addition we can vary the new first matrix by any symmetric form zero on \(W\times W\), with independent new second translation in \(U_0\) and arbitrary last translation. This follows from (32) and the full first image on \(G\). These statements use only finite data. They do not assert equality of higher Tate actions or an isogeny between the two pencils.


## 13. A nilpotent endomorphism linking two marked classes

Use §12. Take any even \(r\ge2\), indexed by pairs \(+,-\). For each pair use two copies of the same sign curve \(E_{Nv}^\epsilon\) of §10.2 and its same primitive point \(P_v\), with \(v\) a nonzero trace-zero element in the label cubic field. Use the same tower of divisions on the two copies. Write \(d_i=1,-1\) on each pair. Denote the full product by \(B\), its Tate lattice by \(T_*\), and put
\[
       V=T_*/\lambda T_* = M_0\oplus M_1\oplus\mathbf f(\epsilon)^r.
\]
The residual scalar products are the normalized form on \(M_0\) restricting to the dot product on \(W\), its negative on \(M_1\), and \(d_i\) on the sign factors. These normalizations use positive integral polarization weights \(1\) or \(2\) modulo three.

### 13.1. Lattice and marks

Use the top \(D_\Delta=\{(w,w,(q(w))_i):w\in W\}\subset V\). Define \(L\subset T_*\) with this top, containing \(\lambda^2 T_*\), by one additional equality. Read the two pencil coordinates in \(C_*\) as \((w,r_0),(w,r_1)\), and the elliptic coordinates modulo three as \((q(w),t_i)\) in the bases of §10.2. Require
\[
                       r_0-r_1+\sum_i d_i t_i [u]=0.               \tag{33}
\]
It is equivariant by the common action on \(C_*\) and cancellation of the phase shifts in each elliptic pair. It is compatible with \(\lambda\) since \(\sum d_i=0\). Thus \(L\) has layers \(D_\Delta,D_\Delta^\perp,V,\ldots\) inside the product lattice and \(N=L/\lambda L\) has filtration (30). The top splitting used to impose (33) is isotropic by (14) and the separated elliptic coordinates. Hence \(L/3T_*\subset B[3]\) is totally isotropic. Its dimension is \(\dim B=16+r\) by (33). The quotient \(\pi:B\to Z\) gives a polarized variety of dimension \(16+r\), of polarization degree prime to three. As before \(\pi\) is \(\lambda^2\) in lattice coordinates, and the projections \(r_0,r_1,t_i\) from \(Z\) to the individual original factors are genuine homomorphisms. We use these letters as homomorphisms from now on.

Take the three-digit cocycles \(x_3^0,x_3^1\) of §12 and the three-digit Kummers of the elliptic points. Their cochain lifts lie jointly in \(L\) by (33). Reducing modulo \(\lambda L\) gives a first cocycle \(z\) since the differential belongs to \(\lambda^3 T_*\). Its image in \(H^1(k,Z)\) is the pushforward by \(\pi\) of the original three-digit classes. Thus \(z\) is locally Kummer everywhere. It projects to \(\eta\) on both pencils and to \(c\) on each elliptic factor.

Let \(D_i\) act as \(d_i\) on \(A_0\), as \(1\) on elliptic factor \(i\), and as zero elsewhere. The operator \(J_i=\lambda D_i\) descends to a skew-adjoint endomorphism of \(Z\), since \(D_i D_\Delta\subset D_\Delta^\perp\) by (21). For a positive index \(i_+\) put \(J=J_{i_+}\). It satisfies \(J^2=\lambda J\), hence \(J^2=0\) on \(N\). Put
\[
                            z'=J z.                               \tag{34}
\]
This is another locally Kummer cocycle. Its common top is zero. On the middle term in (30) the difference map \((m_0,m_1,\ldots)\mapsto m_0-m_1\) to \(M\) is well defined and equivariant. The middle of \(z'\) maps to \(\eta\), and that of \(\sum a_i J_i z\) maps to \((\sum a_i d_i)\eta\).


### 13.2. What a point for the second mark would give

If \(z'\) is a genuine Kummer, choose a rational point \(R_*\) and a \(\lambda\)-division \(\widetilde R\) of it giving exactly this representative, changing the division by a first-kernel point if necessary. Then \(r_j\widetilde R\) on each pencil is rational since the projected first cocycles are literally zero. Choose one further \(\lambda\)-division of \(\widetilde R\). Its Galois differential in \(Z[\lambda^2]\) is a lift of \(z'\) from \(L/\lambda L\) to \(L/\lambda^2L\). Since the top is zero, on the two pencils its projections are first-kernel points, obtained by dividing the projected lattice coordinates by \(\lambda\) and reducing modulo \(\lambda\). The difference of these two readings is independent of the lift, since a change by \(\lambda L\) has the same top on both pencils after division. It follows that
\[
         \eta=\partial_\lambda^{A_0}(r_0\widetilde R)
                         -\partial_\lambda^{A_1}(r_1\widetilde R)
                                \quad\text{in }H^1(k,M).            \tag{35}
\]
These first Kummers live on **different** abelian varieties. By itself (35) does not establish the mark on either one.

More precisely there is a cocycle \(a\in Z^1(k,W)\) such that the first Kummers on both pencils and every sign curve have representatives
\[
                         \eta+a,\quad a,\quad
                            \delta_{i,i_+}c+q(a).
                                                                    \tag{36}
\]
Indeed the difference between the two-digit lift cochain and the displayed representative for \(Jz\) is in \(\lambda L\), giving the common top \(a\) after division. Since the second pencil reading is a cocycle it is a cocycle already in \(W\). In particular \(q(a)\) lies in the intersection of the genuine spaces on every sign curve. Moreover \(z'\ne0\) in cohomology if \(\eta\ne0\). Otherwise use \(R_*=0\). The projections of \(\widetilde R\) are rational first torsion, and their Kummer readings on the residual kernel are \(F_j m_j\) for fixed \(m_j\). Since both readings are \(W\)-valued and each full first image is present, \(m_0=m_1=0\), contradicting (35). Thus \(z,z'\) are independent first Selmer classes by projection to \(A_0\).


### 13.3. Torsion and explicit points

An invariant in \(N\) projects to a top \(w\in W\). Use a pure relative first variation (32) on just the new pencil, taking the elliptic data trivial if needed by the independence chosen in §13.4. The displaced middle has first two entries \((0,F_1w)\), so invariance forces \(F_1w=0\). The symmetric forms zero on \(W\times W\) separate every nonzero \(w\) in this calculation, by pairing \(w\) with a vector outside \(W\). Thus the top is zero.

In the middle write an invariant representative as \((m_0,m_1,e)\). The images of \(m_j\) in \(Q_0\) are invariant, so subtract a common element of \(D_\Delta\) to put \(m_0\) in \(U_0\) by §7.1. Its displacement lies in \(U_0\cap W=\mathbf f H\). Then \(e\) is invariant, hence zero, and \(m_1\in U_0\) too. For the latter write \(m_1=m'_1+w_1\) with \(m'_1\in U_0\). The class of \(w_1\) modulo \(\mathbf f H\) is invariant and that quotient is the nontrivial sign. Now vary the first matrix on the new pencil alone as above. The bottom displacement being zero forces \(F_1 m_1\in U_0\) for every such matrix. Thus \(m_1\in W\) by the argument of §8. Subtract this common element and obtain \(m_1=0\), \(m_0\in U_0\). The simultaneous first variation on both pencils is now unrestricted. It forces \(F_0m_0\in U_0\) for every symmetric matrix, giving \(m_0=0\). The bottom \(R\) has no invariants. This proves \(Z(k)[3^\infty]=Z^\vee(k)[3^\infty]=0\).

As in §10.5 there are points \(Q_i\in Z(k)\) with
\[
            \lambda Q_i=\pi(P_i),\quad r_0Q_i=r_1Q_i=0,\quad
                       t_jQ_i=\delta_{ij}\lambda P_i ,
\]
where \(P_i\) is placed in the corresponding direct factor. Indeed apply \(\pi\) to a division \(U_i\) in (23). The Galois differential of \(\pi(U_i)\) is \(d_i c_g[u]\) in the bottom \(R\) by (33), cancelled by adding the bottom point \(d_i[e_1]\) by (21). This point projects to zero on all original factors. The independence modulo \(\lambda Z(k)\) follows by exactly the proof of (28) using \(r_0\). For \(\sum a_i d_i=0\) we have
\[
                  \sum a_i J_i z=\partial_\lambda\sum a_i Q_i      \tag{37}
\]
as classes. To check, apply inclusion into \(Z[\lambda^2]\) as in (29). The pencils cancel using integral lifts of the coefficients with weighted sum zero. Consequently any functorial pure scalar image containing \(z\) also contains \(r-1\) independent genuine classes.

The remaining \(z'\) is independent of all the \(Q_i\) as soon as one has a prime in §13.4. At such an \(F\), \(z'(F)=0\) and the readings \(Q_i(F)\) of the Kummers equal a common nonzero multiple of \(d_i[e_1]\) in the bottom. To see this, the sign Kummers through level two are zero at \(F\), so the contribution from \(\pi(U_i)\) has zero first reading by choosing a further division of \(U_i\) on its own factor. For the correction point use a lift represented by \(\lambda^2\widetilde m\) in \(L/\lambda L\) with \(\widetilde m\) in the first pencil projecting to \(d_i[e_1]\). Its first Kummer at \(F\) is represented by \((F-1)\lambda\widetilde m\), giving \(\beta d_i[e_1]\) there. Thus any dependence uses only coefficients with \(\sum a_i d_i=0\). By (37) this would make \(\sum b_i J_i z=0\) for \(\sum b_i d_i=1\), already excluded by the proof after (36) applied to that combination.


### 13.4. Strict shallow split probes

The auxiliary curves can be chosen with independent \((b_i,t_i)\) per pair on the kernel of all old pencil data at the indicated levels. At a new completely split good prime away from three take the three conjugates of \(v\) of valuations \(1,0,0\) subject to trace zero by weak approximation, with unit components for all other curves. Over the splitting field this inertia and its conjugates span the full three Kummer readings of the conjugates of \(v\). The formulas of §10.2 give arbitrary pairs \((b_i,t_i)\). This can be done simultaneously for finitely many pairs, also allowing any other compatible open conditions at finitely many distinct places.

Use a simultaneous old reading on both pencils from §12.2, with trivial residual action, first matrix \(\beta I\) for a nonzero scalar \(\beta\), and \(x_3^0=x_3^1=0\) on this element. This is possible by the full pure translations. Take \(b_i=\beta,t_i=0\) in each pair by the preceding independence. The resulting finite choices are realized at good primes by Chebotarev. On the original product
\[
                           F-1=\lambda\beta I+\lambda^2 C
\]
where the reductions of \(C\) on the two pencils coincide in their frames and those on each elliptic pair coincide as well. Thus \(C D_\Delta\subset D_\Delta^\perp\bmod\lambda\), giving \((F-1)L\subset\lambda L\). On the product the determinant valuation of \(F-1\) equals \(\dim B\) and this is unchanged on \(L\). Hence \((F-1)L=\lambda L\), the full shallow condition. Furthermore \(z(F)=0\) in \(N\), since only the last elliptic digits can remain and their equal values cancel pairwise in (33) after division by \(\lambda\). These are strictly shallow residual-split Frobenius probes. This proves availability of individual probes, not arbitrary scalar characters with specified active sets. The assertion includes the case \(r=0\) with the corresponding elliptic conditions omitted.

### 13.5. Signs and the paired scalar test

For descent before adjoining \(\mu_3\), §12 uses exactly the signed three-digit convention of the input and the signed common quotient in §9.5. The ordered-frame relative group comparison and the pointed finite étale cover use that sign too. For the elliptic curves in §13 take the quadratic twist by \(\epsilon\chi\) of \(E_a\), where \(\chi\) is the cyclotomic sign. The Fourier coordinates in §10.2 are exchanged when \(\zeta\) is inverted, so this extra twist gives \(gU_v-U_v=c_gT\) in the ordinary first kernel still of sign \(\epsilon\). The point \(P_v=\lambda U_v\) now transforms by \(\chi\). Its odd Kummer is the ordinary first or third kernel cocycle in the signed convention. It is enough to work with all assertions over \(k\supset\mu_3\) and apply the sign idempotents. The operator \(J\) changes the cyclotomic sign.

In particular the version with \(r>0\) cannot satisfy the **one-dimensional** ordinary scalar radical condition of [e8-parity, §108.3](e8-parity.md) with \(z\) as that direction, whenever the compared conditions are functorial for \(J\). Indeed the obstruction radical, being the image of the two-digit scalar deformation, is stable under \(J\) on the sum of signs. It would then also contain \(z'\), independently of whether (35) can occur. With more pairs (37) adds further independent directions. This is a restriction on substituting a new representation into the scalar argument of [conductor-audit, §§51–53](conductor-audit.md).

For \(r=0\), the two-pencil construction of §§12–13 still gives torsion vanishing and shallow strict primes, and avoids the specific extra endomorphisms \(J_i\). It has the ordinary operator \(\lambda^2\operatorname{pr}_{A_0}\), acting from the top to the bottom by \(w\mapsto[w]\). On \(z\) this gives \([\eta]\), which is a coboundary in \(R\). This variant requires a new moving-line and first-switch check. In particular, taking the second pencil locally arbitrarily close to the first at each designated simple tangency duplicates the moving rational summand. The local one-line hypotheses cannot just be imported from the single-pencil test.


## 14. Cyclic Jacobians with a programmable common quotient

This section repairs the issue in (35) when used with several genuine pencils and **one different auxiliary**. It also allows a single moving contact away from every original pencil. The new auxiliary can be chosen after all the arithmetic pencils are fixed. It requires no further field extension.

Let the field \(k\) contain \(\mu_3\) and the label cubic field be \(L_0=k(\alpha)\), with separable monic cubic \(f\) and conjugates \(\alpha_1,\alpha_2,\alpha_3\). We will also record the descent when all labels, old marked data and the cubic are over \(k_0\) with \(k=k_0(\mu_3)\). Take \(n\ge6\) divisible by three. For the separation in §16 use \(n=12\). Write \(m_*=3+n\). Use a monic polynomial \(g\) of degree \(n\) with roots \(\beta_j\), such that \(fg\) is separable. Take the smooth projective normalization and its Jacobian
\[
             C:\quad y^3=f(x)g(x),\qquad Y=\operatorname{Jac}(C).
\]
Use the deck automorphism \(\rho:y\mapsto\zeta y\) on points and \(\lambda=\rho-\rho^2\). The dimension is \(m_*-2=n+1\) by Riemann–Hurwitz. The norm to the quotient of genus zero gives \(1+\rho+\rho^2=0\), so \(\lambda^2=-3\) and \(\lambda\) is skew-adjoint.

### 14.1. The residual module and first readings

Order all the roots as \(\theta=(\alpha_1,\alpha_2,\alpha_3,\beta_1,\ldots,\beta_n)\), with ramification points \(P_i\). Write \({\bf1}\) for the constant vector on this set. The differences \(P_i-P_j\) give a Galois-equivariant identification
\[
              V_Y=Y[\lambda]
                  =\{\textstyle\sum d_i=0\}\,/\,\mathbf f{\bf1}
                              \ \subset\ \mathbf f^{m_*}/\mathbf f{\bf1}.
                                                                    \tag{38}
\]
Indeed three times each difference is principal. An integral degree-zero divisor on the branch set that is principal is the divisor of a deck eigenfunction, hence of \(y^a u(x)\), so its coefficients are all equal modulo three. Conversely \(\sum P_i-m_*P_1\) is principal by \(y/(x-\alpha_1)^{m_*/3}\). The dimension gives equality. The polarized residual form is a nonzero multiple of the dot product. In the family with all roots free, the form is preserved by the monodromy permuting the roots by the full symmetric group. The minus eigenspace of each transposition is its root line, so invariance forces the pairing with the root to be a multiple of the dot product with that root. The multiples agree by permutation and roots span. This applies to every fibre by the same relative branch-point identification. Embed \(W\) by the differences on the first three labels. Let \(U_Y=W^\perp\) in \(V_Y\). The quotient \(V_Y/W\) is \(\mathbf f^n/\mathbf f{\bf1}_n\) by the last \(n\) entries. In particular it has no invariants under a full \(S_n\).

Here are formulas with a fixed unit \(\varepsilon_0\in\mathbf f^\times\) depending only on the common Kummer and polarization convention for this family. In a field splitting all roots put \(\delta_{ij}=\log(\theta_i-\theta_j)=\delta_{ji}\). Define the symmetric matrix
\[
           A_{ij}=\delta_{ij}\ (i\ne j),\qquad
           A_{ii}=-\sum_{j\ne i}\delta_{ij}.
\]
The first linear displacement on the residual kernel is \(\varepsilon_0 A\) on (38). This assertion is about matrices of cubic characters, evaluated on a Galois element. In fact the first displacement on \(P_i-P_j\) is its \(\lambda\)-Kummer. For any degree-zero divisor \(D\) the \(\lambda\)-Kummer paired with \(P_i-P_j\) is the Kummer of
\[
                      ((x-\theta_i)/(x-\theta_j))(D)
\]
up to the same fixed unit. To see this use the usual Weil-pairing formula for the three-Kummer with a function of divisor \(3(P_i-P_j)\). Multiplication by \(-\lambda\) gives the first Kummer from the three-Kummer, so the pairing with the first kernel is exactly the cross pairing with the second digit as in §9.1, up to sign. The evaluation may use leading units at overlapping points, since the omitted uniformizer has order a multiple of three. Equivalently move the divisor and use Weil reciprocity. At \(P_i\) the leading unit of \(x-\theta_i\) relative to \(y^3\) is \(1/\prod_{j\ne i}(\theta_i-\theta_j)\), giving the displayed diagonal. At any of the three unramified points over infinity the ratio has value one.


### 14.2. Matching any old \(s,y\) with a genuine point

Let \(a,b\) be distinct ground-field numbers and require \(f(a)g(a)\) and \(f(b)g(b)\) to be nonzero cubes. Use rational points \(Q_a,Q_b\) over them, and a rational point \(Q_\infty\) over infinity using monicity. On \(Y\) put
\[
           D=P_1-Q_\infty+Q_a-Q_b,\qquad P_Y=\lambda[D].
\]
The divisor class has differential \(\eta\) in \(Y[\lambda]\), hence \(P_Y\) is rational with the specified first Kummer, and it has actual point Kummers through all orders. Denote its three-digit Kummer by \(x_3^Y\).

Use coordinates (14) on the common paired quotient of \(Y\), choosing the cross normalization via the dot product on \(W\). On the subgroup fixing the first three labels write
\[
   \Delta=\prod_{i<j\le3}(\alpha_i-\alpha_j),\qquad
   w_i=\alpha_j-\alpha_k \quad ((i,j,k)\ \text{cyclic}).
\]
The formulas for \(s_Y,y_Y\) there are
\[
 \begin{split}
 (s_Y)_i &=\varepsilon_0\big(\log\Delta-\log g(\alpha_i)\big),\\
 y_Y &=\varepsilon_0\big[(-\log w_i+\log(a-\alpha_i)
                                      -\log(b-\alpha_i))_{i=1}^3\big].
 \end{split}                                                       \tag{39}
\]
Indeed use the first three rows and columns of \(A\), with the contributions from all \(\beta_j\) in the diagonal summed as \(-\log g(\alpha_i)\). These evaluations work already when only the first three labels split, by pairing the Kummers of their differences against those same differences. In that block write
\(A=\operatorname{diag}(s_Y/\varepsilon_0)+v h^{\mathsf t}+h v^{\mathsf t}\)
where \(v_i=(\delta_{ij}+\delta_{ik}-\delta_{jk})/2\). This gives the first equation. For \(x_3^Y\) the lower digit on that subgroup is the Kummer of \([D]\) by division once more. Its \(R\)-image, after subtracting \([s_Y\odot e_1]\), is \(\varepsilon_0[v+(\log(a-\alpha_i)-\log(b-\alpha_i))_i]\). Since \(v_i=(\log\Delta)/2-\log w_i\), the second equation follows.

Suppose now \(s_*\in Z^1(k,D_0)\) and \(y_*\in Z^1(k,R)\) are given, with \(y_*\) lifting to \(D_0\). They can be chosen to be the weighted averages needed in §16. Both can be prescribed in (39) as classes. Indeed \(\Delta^{-2}\) is a ground-field element with the same Kummer as \(\Delta\) on the label subgroup. The triple \((\Delta w_i)\) is equivariant and hence comes from \(L_0^\times\). The lift of \(y_*\) corresponds to an element of \(L_0^\times/L_0^{\times3}\). Thus the second equation asks for a prescribed class of \((a-\alpha)/(b-\alpha)\) in
\(L_0^\times/(k^\times L_0^{\times3})\).
All classes are possible. In fact for a representative \(u_*\) intersect the plane spanned by \(1,\alpha\) with its image under multiplication by \(u_*\). A nonzero intersection gives the quotient of two linear polynomials at \(\alpha\). After multiplying \(u_*\) by a cube one may assume both polynomials have degree one and their roots are distinct. These are nonempty open conditions, since for a quotient with distinct finite roots the representation is unique up to common scalar by cross multiplication and the degree three of \(\alpha\). Multiplication by a variable cube is dominant on the restriction-of-scalars torus, whose ground-field points are dense.

The first equation now prescribes \(g(\alpha)\) modulo cubes. If the prescribed representative is \(b_*\in L_0^\times\), impose
\[
      g(\alpha)=b_* t_\alpha^3,\qquad
      g(a)= t_a^3/f(a),\qquad g(b)=t_b^3/f(b).                      \tag{40}
\]
Here \(t_\alpha\in L_0^\times\), \(t_a,t_b\in k^\times\) are variables. Ordinary interpolation modulo \(f(x)(x-a)(x-b)\) with arbitrary monic quotient of degree \(n-5\) gives a rational parameter space. The resulting \(Q_a,Q_b\) have respective \(y\)-coordinates \(t_a,t_b\). The generic \(g\) is separable and disjoint from \(f\), as this parameter space dominates the space of monic polynomials over the geometric field.

Equality on the label subgroup implies equality of the classes globally by \(H^1(S_3,D_0)=H^1(S_3,R)=0\) as in §10.1. Change the isotropic splitting on the common quotient by a symmetric map \(w\mapsto[d\odot w]\) to make the first equality \(s_Y=s_*\) literal. This changes \(y_Y\) only by a coboundary, as seen from (15). Correct the three-digit point Kummer by the coboundary of a lift in \(\lambda T_3Y\) to make \(y_Y=y_*\) literal too.

If working first over \(k_0\) without \(\mu_3\), take the signed data as in §9.5. Then all the classes to be lifted in (40) and for \(a,b\) are precisely Kummer classes over the cubic field over \(k_0\). Choose the parameters over \(k_0\). Restriction to \(k\) is injective on the relevant three-primary cohomology by corestriction, so the matching can be made literally over \(k_0\) in the signed coordinates. The point \(P_Y\) transforms by the cyclotomic sign, as required for its odd Kummers. In contrast to the label permutation sign in §10, this sign comes solely from \(\lambda\).


## 15. Full relative readings and the local choices on the cyclic Jacobian

### 15.1. Geometric image of the interpolation family

Over algebraically closed constants order the \(n\) new roots \(\beta_j\). The geometric function field is the free ordered-root field with the cube roots of the five evaluation products in (40) adjoined. The products for \(\alpha_1,\alpha_2,\alpha_3,a,b\) are independent modulo cubes by their disjoint linear prime divisors. Thus this ordered cover is connected and the full permutation image is \(S_n\). In this field the logarithms of the following factors have only the five indicated row-sum relations:
\[
     \alpha_i-\beta_j,\qquad \beta_l-\beta_j\ (l<j),\qquad
                            a-\beta_j,\quad b-\beta_j .
\]
Indeed they are independent in the free field by distinct linear prime divisors, and on the Kummer extension the kernel on cube classes is exactly the span of the five adjoining classes.

The first matrix and second affine reading on this geometric kernel fill the direct sum
\[
     \{F: F^\dagger=F,\ F W\subset U_Y\}
                                 \ \oplus\ U_Y .                   \tag{41}
\]
For the linear assertion the permitted off-diagonal entries in §14.1 are an arbitrary \(3\)-by-\(n\) block of row sums zero and arbitrary \(n(n-1)/2\) new-new entries. The initial \(3\)-by-\(3\) block including its diagonal is zero. Complete the diagonal by zero row sums. The resulting form induces zero on (38) exactly if its full matrix is \({\bf1}t^{\mathsf t}+t{\bf1}^{\mathsf t}\). This follows by choosing a basis of the sum-zero hyperplane and one complementary vector. The initial three entries of \(t\) have to vanish and its remaining entries have sum zero. Thus the kernel has dimension \(n-1\), leaving
\[
       3n-3+n(n-1)/2-(n-1)=(n+1)(n+2)/2-3
\]
independent symmetric forms, precisely the claimed dimension. The additional independent evaluations at \(a,b\) change the second Kummer digit by the classes of arbitrary vectors on the last \(n\) letters of sum zero. They identify with \(U_Y\) by subtracting a common constant to make the first three entries zero. Any affine change of the representative by a fixed linear coboundary only translates these second readings at fixed \(F\). This proves (41).

We need two consequences one digit deeper. For two residual-trivial affine elements of first readings \((F_i,\xi_i)\), their commutator has first readings zero and second matrix and last translation
\[
                  [F_1,F_2],\qquad F_1\xi_2-F_2\xi_1              \tag{42}
\]
up to simultaneous sign for the order of the commutator. This follows by matrix multiplication in the augmented affine matrices modulo \(\lambda^3\). The restrictions of the second matrices as bilinear forms on \(W\) include every skew form. Indeed choose a nonisotropic \(u_*\in U_Y\), for example a difference of two new letters. Take \(F_1,F_2\) carrying the two basis vectors of \(W\) to \((u_*,0)\) and \((0,u_*)\) respectively, and zero affine first readings. Such self-adjoint extensions exist since the corresponding prescribed rows are symmetric on \(W\times W\). The skew form on \(W\) is nonzero by \(u_*^2\ne0\). Independently every last translation in the bottom quotient \(R\) occurs with zero second matrix. Take \(F_2=0,\xi_2=u_*\) and let \(F_1\) send \(W\) into arbitrary multiples of \(u_*\).

All of these are finite geometric image statements. They persist on one ground-field specialization of (40) with any finitely many compatible open local choices, by Hilbert irreducibility with weak approximation on its rational parameter space. Include in the finite cover the full affine data on \(Y\) through three digits, all old finite data as constants, and the ordering of the roots. Taking a Hilbert point retaining full degree preserves the entire finite joint image, thus the relative kernel as well. In particular the new orderings are independent of the old finite data. This step changes neither the pencils nor their fields.


### 15.2. Contacts detecting every unramified label cocycle

Fix any finite set of sufficiently large good places splitting the three labels over \(k\supset\mu_3\). Use \(n=12\). At each, arrange all twelve new roots rational locally. For each \(\alpha_i\) place three new roots at distance of valuation one from \(\alpha_i\) and from each other. Keep all other distances between roots units. There are three free new roots, with distinct reductions avoiding the prescribed collisions, \(a,b\) and all labels.

These choices are compatible with (40). At \(a,b\) the residues of the first nine factors of \(g\) are already cubes. Choose the three free residues so that the two desired unit cube classes occur. In fact after two arbitrary admissible choices the last residue \(t\) can have any prescribed pair of cubic characters on \(a-t,b-t\). Over a residue field of large order \(Q\), the number of such \(t\) is \(Q/9+O(\sqrt Q)\), by expanding the two order-three character indicators. The nonconstant mixed sums reduce after scaling to Jacobi sums of size at most \(\sqrt Q\). For this bound one can square the Gauss sum of a nontrivial multiplicative character in absolute value and sum over the ratio of its two inputs to obtain \(Q\). The product of two such Gauss sums is the Jacobi sum times the product-character Gauss sum when the latter character is nontrivial, by summing over the sum of the two inputs. With inverse characters the Jacobi sum has absolute value one by changing to their ratio. The terms with only one nontrivial character are bounded by one. Thus excluding finitely many further residues causes no problem. Now \(g(\alpha_i)\) has valuation three and its remaining unit class can be prescribed separately by the product of the three nonzero distinct first-order deviations in that cluster. These do not affect any other prescribed residue. Hensel gives the local variables of (40). All choices are open.

At such a place let \(F,I\) be Frobenius and a tame generator. The entire residual action on \(V_Y\) is trivial. Every unramified first Kummer on \(Y\) with values in \(W\) has
\[
                              a(F)=0 .                              \tag{43}
\]
Indeed any first Kummer lifts locally to a two-digit Kummer. In its two-digit cocycle equation the tame relation \(F I F^{-1}=I^Q\) yields
\(F_I a(F)=F_F a(I)=0\),
where \(F_I\) and \(F_F\) are first displacement matrices. Here \(Q\equiv1\bmod3\), the second module is killed by three, and the residual action is trivial. The finite images on these two digits and the translation are three-groups, so there is no wild inertia issue. In §14.1 the matrix for \(I\) has off-diagonal entries a common nonzero unit within each cluster of four and zero elsewhere, by the valuations. On a vector supported on the first three labels its new entries in the cluster of \(\alpha_i\) are the common unit times the \(i\)-th entry, and the initial entries are zero since the diagonal is \(-3\) times that unit. This is injective on \(W\) even modulo constants, proving (43). In particular this test does not rely on a semistable model at the contact primes.

If these choices are made over \(k_0\) before the cyclotomic sign, take the places split in \(k/k_0\), choosing one of the two places of \(k\) in each case. Prescribed Frobenius evaluations over \(k\) are still available by Chebotarev over \(k_0\) on a normal closure, taking the corresponding prime above the base prime.

### 15.3. Separate moving lines

At any other finitely many sufficiently large places of \(k_0\) inert for the cyclotomic sign and split on the labels, the old pencils being good there, impose one simple collision of **two new roots**. Take a quadratic pair with distinct roots after a ramified quadratic, discriminant of valuation one, keeping all other roots and evaluation points at unit distance from this cluster. All five values in (40) are units, hence cubes since the residue size is \(-1\bmod3\). Thus this is again a permitted open condition. The old and new ordered data need not be split on the surface lines there.

For clarity, the relevant inertia is the usual order-six rotation on one elliptic summand. Write the local equation as
\[
                  y^3=((x-b_*)^2-\pi u)\,h_*(x),
\]
with \(h_*(b_*)\) a unit and the other roots separated. On the tame extension with \(\pi u=t^6\) use \(x=b_*+t^3X,\ y=t^2Y\). The exceptional component is \(Y^3=(X^2-1)\overline h_*(b_*)\), of genus one, with one point over infinity. The other component is the normalization of the original reduction, with one point over the double root. These components meet in one separating node. This follows also by separating the pair on the marked line before taking the cyclic cover. At the attaching point the two exponents are \(2,1\), prime to three. In completed local coordinates the base node has thickness three with equation \(uv=t^3\); after taking a cube root of a unit over the strict henselization its normalized cover is \(u=U^3,v=V^3,\ UV=t\). Away from the node the separated branch sections give the smooth normalized cover. Thus the stable Jacobian has good reduction over this tame extension. Inertia on the elliptic component acts by the sign on \(X\) and a primitive third root on \(Y\), hence has order six on its Tate line, and fixes the other component. Before the final ramified quadratic the two inertia parts are integrally separate at three, as the involutory part has opposite signs. The elliptic line reduces to the root of the transposition of the two new labels by (38). Its residual pairing with \(W\) is zero.

In the glued lattice of §16 this summand is exactly the old local line multiplied by \(\lambda\). Its top is absent and its entire \(\lambda\)-multiple is allowed since it is perpendicular to \(W\). The local projector is the involutory inertia idempotent. All the other directions are unramified here. Thus a single moving line, with order-three inertia after the ramified quadratic, can be arranged independently at each of these places. Multiplying the line by \(\lambda\) changes the cyclotomic sign in comparing its two exterior actions. One must include this change when choosing the ramified quadratic type.


## 16. Arbitrarily many compulsory directions and a single moving line

**Conditional geometric reduction.** Use the initial three-digit ordinary pencil, finite monodromy and compactification inputs specified in §12, and assume the original point test has not succeeded. In particular on a negative input \(\eta\) is nongenuine on every actual pencil below, since each field degree over \(\mathbf Q\) is prime to three. For every \(m\ge1\) there is a polarized abelian variety \(Z\) of dimension \(8m+13\), over a field of degree prime to three, with the following properties.

* The polarization has degree prime to three. Neither \(Z\) nor its dual has rational primary torsion, also after adjoining \(\mu_3\).
* Its first Selmer group contains \(m\) specified classes independent modulo the entire genuine Kummer subspace on a negative input. A realization of any nonzero linear combination gives the original point criterion on some actual pencil.
* The first class \(z\) directly projects to the mark on all pencils. The other \(m-1\) are images of \(z\) under commuting skew-adjoint endomorphisms. Their products annihilate \(z\) on first cohomology.
* The construction permits finitely many separate moving places as in §15.3 and arbitrarily many individual strictly shallow split probes as in §17.

This is a reduction; existence of a genuine nonzero combination or a general negative decision test is not a conclusion. Use \(k\) for the field after adjoining \(\mu_3\).

### 16.1. Choice of the pencils and the finite detection test

Produce \(m\) ordinary pencils \(A_i\) with three-digit classes \(x_i\) and the same labelled residual modules, starting with \(A_1\) equal to the old pencil. For each further one apply §12 **without** the equalizer of §12.1, retaining all earlier data as constants. The projective and Hilbert steps apply unchanged. At the end the first matrices, second affine readings and pure translations through level three on the common residual kernel are independent across pencils. This is inductive because the relative geometric image \(\lambda E_3\rtimes G\) gives the full new first matrix and all pure translations. The old field changes through extensions of degree prime to three only. We can make these steps over \(k_0\) with the signed data before adjoining \(\mu_3\).

Choose \(d_i\in\{1,-1\}\) with nonzero sum modulo three, and \(e\in\mathbf f^\times\) with \(\sum d_i+e=0\). Put the old common modules in coordinates (14), (15) with respective \(s_i,y_i\), and set
\[
                 s_*=-e^{-1}\sum d_i s_i,\qquad
                 y_*=-e^{-1}\sum d_i y_i.                           \tag{44}
\]
Each \(y_i\) lifts by §9.2, so (44) can be imposed on one cyclic Jacobian \(Y\) by §14.

Before specializing \(Y\), let \(\mathcal S\subset H^1(k,W)\) be the space of all classes unramified outside the finitely many places over three, bad reduction places of the \(A_i\), and ramified places of the residual data, with archimedean places included. It is finite, e.g. by passing to a finite splitting field and using the finite unit and class groups modulo cubes with these primes inverted. At good places outside this list the inverse image in \(H^1(k,W)\) of a Kummer class on any \(A_i\) is necessarily unramified, by injectivity of \(W\hookrightarrow M\) on inertia, with trivial action there.

Use sufficiently many good places split on the **labels** to detect the restriction of this whole space to the kernel of the labels. Such places exist by Chebotarev, since the restrictions are homomorphisms on that kernel and adding a coboundary does not affect the values. Do not require splitting of the surface lines at these tests. Avoid all finitely many exceptions of (40), and impose the contacts of §15.2 at all the chosen places. This does not change the field or the old pencils. Consequently for any \(a\in\mathcal S\) whose image on \(Y\) is Kummer,
\[
                             a=t\eta\quad\text{in }H^1(k,W)
                             \quad(t\in\mathbf f).                 \tag{45}
\]
Indeed (43) makes its restriction zero, so it is inflated from \(S_3\). The sequence \(0\to W\to D_0\to\mathbf f\to0\) computes \(H^1(S_3,W)=\mathbf f\eta\), since the degree of the invariant \(h\) is zero and \(H^1(S_3,D_0)=0\).

The auxiliary \(Y\) is now specialized by §15.1 keeping these contacts and any desired moving places as in §15.3. No new field is needed. If working with signs, all old finite data are first fixed over the final \(k\), and §15.2 chooses the detection places with split cyclotomic sign over \(k_0\). All further assertions about nongenuineness apply also after any subsequent prime-to-three extension by restriction and trace of Kummers.


### 16.2. Paired lattice and torsion

In the Tate lattice \(T_*\) of \(B=\prod_i A_i\times Y\) take the top
\[
                 D_\Delta=\{(w,\ldots,w,w):w\in W\}
\]
of the residual product \(V=M^m\oplus V_Y\). Use positive polarization weights on the factors giving respective cross coefficients \(d_i,e\) in (14), by multiplication by \(1\) or \(2\). The lattice \(L\) with this top and containing \(\lambda^2 T_*\) is cut out by the equality on the lower entries of (14)
\[
                            \sum d_i r_i+e r_Y=0.                  \tag{46}
\]
This is equivariant by the first equation of (44) and respects \(\lambda\) because \(\sum d_i+e=0\). Its layers are \(D_\Delta,D_\Delta^\perp,V,\ldots\), and \(N=L/\lambda L\) has filtration (30). The same alternating cross calculation as in §13 proves that \(L/3T_*\) is maximal isotropic. Let \(Z\) be the quotient of \(B\) by it with the resulting polarization of degree prime to three. In these coordinates the quotient map is \(\lambda^2\) and the projections to the old product are actual homomorphisms.

An invariant of \(N\) must have top zero. Indeed on the residual kernel an arbitrary old first matrix applied to the proposed top would have to take it into \(W\). Now an invariant of the middle \(D_\Delta^\perp/D_\Delta\) has a representative with last coordinate zero, since \(V_Y/W\) has no invariants. Once so represented, each other coordinate is invariant in \(M\). For a candidate lift in \(N\) apply any element of the residual kernel. The displacement in the bottom must vanish, thus
\[
                   \sum d_i (F_i m_i\bmod U_0)=0
                                  \quad\text{in }R,
\]
where \(m_i\) are the old middle representatives. All \(F_i\) vary independently, still with the new labels split by §15.1. This forces every \(m_i=0\). Finally the bottom \(R\) has no invariants. Hence \(Z\) has no rational three-primary torsion and neither does the dual. This argument persists over an extension preserving the finite data just used, and over any finite Galois tower normally generated by inertia at good places away from three where the primary representations are unramified.

### 16.3. The compulsory subspace

Use \(x_i\) and the point Kummer \(x_3^Y\) from §14 in one cochain. Its top is diagonal \(\eta\); the lower entries satisfy (46) by both equations of (44) and (15). Reducing modulo \(\lambda L\) gives a cocycle \(z\), with local Kummer at every completion by the pushforward argument of (27). It projects to \(\eta\) on all the original pencils.

For integral \(c_i\) with \(\sum d_i c_i=0\bmod3\) let \(D_c\) be the diagonal operator with entries \(c_i\) on the old pencils and zero on \(Y\). Then \(J_c=\lambda D_c\) descends to an actual skew-adjoint endomorphism of \(Z\) since \(D_c D_\Delta\subset D_\Delta^\perp\). The endomorphisms so defined commute. On \(N\) the products \(J_cJ_b\) read from the top \(w\) to the bottom \((\sum d_i c_i b_i)[w]\). In particular \(J_cJ_b z\) is zero as a first cohomology class because \([\eta_g]=[ge_1-e_1]\) is a coboundary in \(R\). The class \(J_c z\) depends only on \(c\bmod3\).

Every combination with nonzero \(z\)-coefficient already projects to a nonzero multiple of \(\eta\). For the other combinations suppose \(J_c z\) genuine. Repeat the two successive divisions of §13.2. The common top of \(J_c z\) is zero, so the projections of the first division to every factor are rational. Their first Kummers after the second division have representatives
\[
                     c_i\eta+a\quad\text{on }A_i,\qquad
                     a\quad\text{on }Y,                            \tag{47}
\]
for one cocycle \(a\in Z^1(k,W)\). As in (36) this uses only that the change from the chosen lift of the first cocycle to the two-digit division cochain is in \(\lambda L\). In particular the class of \(a\) belongs to \(\mathcal S\), using any old pencil and unramifiedness of \(\eta\) at the remaining places. Equation (45) now applies. Thus \((c_i+t)\eta\) is genuine on each \(A_i\). Unless a pencil already satisfies the point criterion, \(c_i=-t\) for every \(i\). The nonzero sum of the \(d_i\) and the equation \(\sum d_i c_i=0\) then imply \(t=0\) and every \(c_i=0\bmod3\). This proves the asserted independence of \(z\) and the \(m-1\) classes \(J_c z\) modulo points.

The auxiliary Jacobian being supplied with a genuine mark causes no loophole here. It is used to test \(a\) in (47), whereas the weighted zero relation on the old pencils has nonzero coefficient sum. For \(m=2\) one may take \(d_1=d_2=e=1\) and \(J=\lambda(\operatorname{pr}_{A_1}-\operatorname{pr}_{A_2})\), obtaining exactly two prescribed independent nongenuine classes under failure. For \(m=1\) one gets just the original projected mark. If working with signs the first class is of the same sign as the geometric mark and each \(J_c z\) has the opposite cyclotomic sign.


## 17. Strict shallow Frobenius on the variety of §16

Take any tuple \(B_i,B_Y\) of self-adjoint endomorphisms on the residual factors that carry \(W\) to itself by the **same** endomorphism on each factor. Require each \(B\) invertible. There are good primes with all residual product data split, with prescribed first matrices \(B_i,B_Y\), with \((F-1)L=\lambda L\) and \(z(F)=0\) in \(N\). In particular the same scalar \(\beta I\) for all factors, \(\beta\ne0\), is allowed. The claim concerns the indicated first matrices on the original factors. It does not prescribe an arbitrary first matrix on the glued variety.

On the old residual kernel take the \(B_i\) and pure translations making the old three-digit cocycles vanish on this element. Use §15.1 to lift this choice with all new labels split. By the first equation of (44) and common action on \(W\), the new first matrix already has the required form on \(W\times W\). The second reading \(\xi_Y\) is zero modulo \(U_Y\) by the equality of the weighted lower entries of the mark and vanishing on the old factors. Thus (41) allows the exact choice \(B_Y,\xi_Y=0\).

Write the product action as \(F-1=\lambda B+\lambda^2 C\bmod\lambda^3\) in compatible integral frames, with \(B\) lifting the specified first matrices. Choose the lifts of the basis of \(W\) in each particular frame to give the isotropic section of the lower coordinate in (14). We may arrange that the lift of \(B\) acts on these basis vectors by the same matrix exactly on all factors, and is self-adjoint for the polarized Hermitian form modulo \(\lambda^2\) if that form is taken constant through this order. Here is one precise way to use such frames. Complete the chosen \(W\)-sections modulo three to an isotropic section of \(T/\lambda T\) in \(T/3T\) on each factor for the alternating pairing, then lift to \(O\)-bases. The Hermitian Gram matrices have zero odd coefficient at first order in these bases: for a Tate alternating pairing \(E\) with \(E(\lambda x,y)=-E(x,\lambda y)\), the form \(E(\lambda x,y)+\lambda E(x,y)\) is Hermitian with linearity in its first entry, and isotropy gives exactly this vanishing. Use integer lifts for the matrix entries of \(B\) with zeros off \(W\) on the \(W\)-columns. Self-adjointness then holds modulo \(\lambda^2=-3\).

The only remaining condition for \((F-1)L\subset\lambda L\) is
\[
                         C D_\Delta\subset D_\Delta^\perp
                                      \pmod\lambda .               \tag{48}
\]
Indeed \(B\) preserves the common top and its orthogonal complement and respects (46) on the lower coordinates by self-adjointness and the common action on \(W\). Thus \((B+\lambda C)L\subset L\) is precisely (48). The symmetric part of the defect bilinear form on \(D_\Delta\) is automatically zero. Expanding \(F^\dagger F\) through order two, the sum \(C^\dagger+C\) equals \(B^2\) plus a scalar modulo \(\lambda\), with common scalar from the cyclotomic multiplier. Both terms pair to zero on \(D_\Delta\) since it is isotropic and \(B\)-stable. The remaining skew discrepancy on the two-dimensional \(D_\Delta\) can be cancelled on \(Y\) by (42), keeping all first readings fixed.

The marked cochain at \(F\) is now in \(\lambda^2 T_*\), so the only remaining condition for \(z(F)=0\) is the bottom equation on the last digits. The second use of (42) cancels its value in \(R\) without changing (48). Finally, the determinant valuation on \(L\) is \(\dim Z\), since it is so on the original product by the invertible first matrices. Therefore the inclusion is equality. These are finite Frobenius conditions. Chebotarev supplies good primes with them, choosing the corresponding place above each ground-field prime to fix the frames.

The presence of the endomorphisms imposes restrictions on the glued first matrices. For example even at \(m=1\), \(\lambda^2\operatorname{pr}_{A_1}\) descends and acts on \(N\) by a nonzero scalar multiple of the top-to-bottom map \(w\mapsto[w]\). Every residual-trivial first displacement on the glued lattice commutes with that map. Consequently arguments using the whole self-adjoint space on \(N\) would need alteration. Likewise for \(m\ge2\), every functorial scalar lifting image that retains \(z\) retains all \(m-1\) classes \(J_c z\) as well. This multiplicity is a genuine constraint, not an assertion that a one-line primary radical can hold unchanged.


## 18. A scalar derivative obstruction and the different middle option

A full-cochain comparison on the paired variety must account for the following issue, even for \(m=1\).

### 18.1. A ramified first class forced by a second lift of the top

On \(N\) put \(K=d_i^{-1}\lambda^2\operatorname{pr}_{A_i}\) for any old factor. Here a nonzero residue is lifted by an integer. This is integral on the defining lattice, and on \(N\) it takes the common top \(w\) to \([w]\) in the bottom \(R\), independently of \(i\). Thus
\[
              K z_g = (g-1)e_*,\qquad e_*=[e_1]\in R .
\]
The degree of \(e_*\) is one but \(\deg(KN)=0\). Let \(\alpha\) be a scalar mod-three character and suppose \(z+t z_1\) is a cocycle for the scalar perturbation \((1+t)^\alpha\) on \(N[t]/t^2\). The leading representative can always be made literally \(z\) by adjusting a coboundary. Then
\[
        b_g=\left(K(z+t z_1)-d_{\alpha,t} e_*\right)_g/t\bmod t
                = K z_1(g)-\alpha(g)\,g e_*
\]
is a global cocycle with values in \(R\subset N\), of degree \(-\alpha\) there. At every good residual-split place of active scalar inertia,
\[
                            \deg b(I)=-\alpha(I).
\]
Thus it gives a nonzero and non-strict cohomology class on \(N\). This is literal inertia of an unramified coefficient module, so it cannot be removed by a coboundary.

For the pure formal comparisons this class belongs to the first space if the lift satisfies the indicated local conditions. At split controls the condition is coefficientwise and \(K\) is induced by a genuine endomorphism. At unramified places take unramified representatives. At active places the Frobenius-zero condition with zero scalar Frobenius is preserved under the calculation above, since the subtracted coboundary has no higher term on that Frobenius. At the new moving places of §15.3 the ordinary complement in the formal comparison is unramified, \(K\) kills the moving line and \(e_*\) has no component on it. The same argument acts through further scalar digits whenever those local comparisons are used throughout. In particular a three-digit scalar lift forces \(b\) itself into the first radical.

It follows that if the entire formal first space is strict at active split probes, then the top mark \(z\) cannot be in the scalar radical. This obstructs that substitution into [e8-parity, §108.3](e8-parity.md) and [twist_point_seed, §116](twist_point_seed.md) even though \(N\) has no invariants. Relatedly, the arbitrary preimage deficit of [xu_reciprocity, §61.1](xu_reciprocity.md) cannot hold for every nondiagonal submodule in this setting. In one copy of \(N\) take the first kernel of the connected old factor, with lattice \(\lambda T_{\rm lo}\). The pulled-back ordinary condition contains its own ordinary Kummers at every place by functoriality. The Poitou–Tate deficit with its Cartier dual is therefore bounded above by the global invariant difference, since the local logarithm contribution above three cancels the complex places. At contacts where such an ordinary condition is retained, increasing their number cannot make this deficit arbitrarily large. A bounded number of formal moving replacements adds only bounded error. This identifies a second failure in transferring the old switch argument intact.

### 18.2. Middle representatives

For \(m\ge2\) the direction \(J_c z\) admits a different representative. Choose a geometric surface line \(\ell\) and \(p=E_1-\ell\in M\). A vector in \(L\) with orders at least one and leading entries \((c_i p,0)\) after division by \(\lambda\) exists by (46), since \(\sum d_i c_i=0\). Subtract its coboundary from \(J_c z\). The resulting representative has zero top and middle entries \((c_i(g\ell-\ell),0)\). These lie in \(U_0\) on each old factor. Hence \(K\) and all \(J_b\) annihilate this representative **literally**, by the bottom equation. The divided-coboundary argument of §18.1 does not apply to this representative. More strongly, choosing a common cochain lift of \(p\), the representative comes from the first kernels of the connected old factors separately since every component is in \(\lambda T_{{\rm lo},i}\). This is an option for a scalar test that retains a mandatory middle class while excluding the top. The first-switch issue for submodules and the local compatibility with an isolated moving line still need a solution.


## 19. A Poitou–Tate obstruction to the all-strict middle substitution

Here the comparison space is the formal pure first space \(S\) in [e8-parity, §108.3](e8-parity.md), over the field containing \(\mu_3\) with **all** exterior signs put together. Assume the additional prime-to-three sign extensions retain the finite images of §16. The formal conditions use Frobenius zero at residual-split active primes, unramified on the moving lines of §15.3, the ordinary unramified condition on their good complement, and ordinary Kummer elsewhere. Suppose the scalar \(\alpha\) for \(x\bmod3\) is split at the old controls and zero at the moving places, and has nonzero inertia at some active prime. These are the low-digit conditions of the delayed comparison. Call \(S\) strict if all its classes restrict to zero at the active primes. Assume \(C_\alpha\) is the scalar first obstruction pairing on \(S\) with the usual local lifts.

**Claim.** Strictness of \(S\) and perfection of \(C_\alpha\) are incompatible with a mandatory middle direction \(J_c z\in S\), \(c\ne0\), satisfying
\[
                  C_\alpha(J_c z,-)=F_R
\]
for a linear combination of readings on the auxiliary moving lines. This failure does not depend on the number of mobile witnesses or on the precision of the scalar tower.

Write \(V_A,V_Y\subset N\) for the first kernels of the connected subvarieties of \(Z\) supported on all the original pencils together, and on \(Y\), respectively. Their Tate lattices are the intersections of \(L\) with the respective rational summands. They are saturated and mutually perpendicular by the product polarization form. Their dimensions sum to \(\dim N\), so they are orthogonal complements, though they can intersect. In particular \(N/V_Y=V_A^*\) and \(N/V_A=V_Y^*\) by the perfect residual pairing. Write \(S_i,S_i^*\) for the pullback to \(V_i\) and pushforward to \(V_i^*\) of the indicated local conditions. They are dual by the local self-annihilating condition. Write \(\overline S_i\) for the image of \(S_i\) in \(S\), \(n_i=\dim\overline S_i,\ t_i=\dim(V_i^*)^{G_k}\). We have \(V_i^{G_k}=0\).

In this construction \(t_Y=0\). In fact \(V_Y^*\) is the residual reduction of \(P_{\rm mid}\), the inverse image of \(W\) in the auxiliary Tate lattice \(P\). Its bottom \(V_Y^{\rm orig}/W\), using (38) for \(V_Y^{\rm orig}\), has no invariants. Its top has no invariant lift by (41), since each nonzero \(w\in W\) can be moved by a first matrix \(F\) with \(FW\subset U_Y\) and \(Fw\notin W\).

Let \(d_A\) denote the sum of local excesses of the pullback condition on \(V_A\) over the ordinary first Kummer dimension on its abelian subvariety. At ordinary controls this excess is nonnegative by functoriality. At moving places the subvariety is unramified and its Kummer condition is still included. At active split primes the excess is zero. The local logarithms above three cancel the complex places since \(\lambda^2=-3\). The global Poitou–Tate difference, with the kernel of \(S_A\to S\) given by the connecting classes of \((V_Y^*)^{G_k}\), therefore gives
\[
                n_A=\dim S_A^*-t_A+d_A .                         \tag{49}
\]
The \(t_A\) classes \(\alpha v\), \(v\in(V_A^*)^{G_k}\), belong to \(S_A^*\). At the active primes this uses residual splitting on \(N\), so every invariant vector admits a local invariant lift for the inertia reading. They are independent and disjoint from the projection of \(S\) by strictness and the nonzero inertia of \(\alpha\). The kernel of that projection is \(\overline S_Y\) by the pullback definition, so
\[
                        n_A+n_Y\ge\dim S+d_A .                    \tag{50}
\]

Moreover \(C_\alpha(\overline S_A,\overline S_Y)=0\). To compute it lift representatives with values in the respective submodules. At the active primes strictness is literal zero on the residual-split module, so one may take zero lifts. At old controls and moving places the scalar is split and constant lifts suffice. Elsewhere unramified lifts preserve the submodules. Thus the cochain products defining the obstruction vanish by orthogonality. If the pairing is perfect, (50) forces \(d_A=0\) and
\[
                             \overline S_A^\perp=\overline S_Y .
\]
Now \(J_c z\) belongs to \(\overline S_A\) by §18.2, and \(F_R\) vanishes there since all its moving lines are on \(Y\). Hence the displayed prescription would give \(J_c z\in\overline S_Y\).

This is impossible already in residual cohomology. Compare a representative in \(V_Y\) with the one from §18.2. Their difference is a coboundary of a vector in \(N\) with top \(w\in W\). On the common residual kernel the middle part of that coboundary reads \((F_1w,\ldots,F_m w,F_Yw)\) modulo the common diagonal. Taking the difference of any two old coordinates must give zero since the old middle representatives in §18.2 are inflated from the surface group. The independent first matrices force \(w=0\). The middle difference of a coboundary with zero top is then a coboundary in \(M\). But the old middle difference is \((c_i-c_j)(g\ell-\ell)\), nonzero in cohomology for a pair of unequal coefficients. Such a pair exists since the \(c_i\) are nonzero as a vector with \(\sum d_i c_i=0\) and \(\sum d_i\ne0\). This proves the claim.

In particular neither the top nor the compulsory middle classes can simply be substituted into the all-strict, perfect formal first test with the moving lines of §15.3. This is not a contradiction to the Galois or local geometric constructions of §§14–17.


## 20. Another abelian variety from the same axis, using the flex curve

The geometric criterion in [scalar_geometric_escape, §58](scalar_geometric_escape.md) uses a genus-sixteen Jacobian. I give an independent proof here for the two-dimensional label submodule, including a genus argument for its injectivity, and simultaneous local Kummer conditions over the original field in §20.4. The cited note obtains the larger seven-dimensional incidence kernel. It has a natural order-three mark, but a rational torsion direction persists. Write \(B=\mathbf P^1\) for a Lefschetz pencil on \(X\) with transverse axis and twelve geometrically irreducible one-node singular fibres. Write \(S\) for the blowup of its three geometric basepoints, \(E_i\) for the exceptional sections and \(H\) for the hyperplane pullback. Let \(p:C\to B\) be the smooth projective normalization of the cover of flexes over the smooth pencil locus. Write \(j:C\to S\) for the incidence morphism, extended by properness, and \(D_i=j^*E_i\).

### 20.1. Connectedness and genus

These computations work over algebraically closed fields of characteristic zero or greater than three. Take \(E_1\) for the zero section of the geometric generic elliptic curve \(E\). The flexes form the three-division torsor of
\[
             H-3E_1=E_2+E_3-2E_1
\]
on the generic fibre. The Mordell–Weil group is \(f^\perp/\mathbf Z f\) for \(f=H-\sum E_i\). Indeed restriction gives the degree-zero Picard group on the generic fibre since there is a section, every divisor extends by closure and every vertical prime is a whole fibre. The Picard lattice is torsion-free, \(f\) primitive, and the indicated element is nonzero modulo three. For the last assertion the representative \(E_2+E_3-2E_1\) has square \(-6\), which could not be divisible by nine if it were three times a vector modulo \(f\).

The geometric linear image on \(E[3]\) is \(\mathrm{SL}_2(\mathbf F_3)\). It is generated by the conjugates of nodal inertia transvections since the line has no connected nontrivial finite étale cover. They cannot all have the same fixed direction by torsion-freeness of the section group. Two with different fixed lines generate the stated group by the elementary matrices in their two directions. The affine translation kernel for the flexes is then the full two-dimensional module. Otherwise it would be zero by irreducibility, giving an inflated Kummer class, impossible by the central \(-1\) and the preceding nondivisibility. This proves geometric connectedness.

At each node the section defining the flex torsor is locally three-divisible over the geometric complete base field there. Indeed the component group is trivial and multiplication by three is onto on the torus and the formal group. Thus affine inertia has the cycle decomposition of a transvection, with three fixed points and two cycles of length three. Riemann–Hurwitz now gives
\[
                         2g(C)-2=-18+12\cdot4=30 .
\]

### 20.2. Rational functions from the flex tangents

Each \(D_i\) is an effective divisor of degree two, and their supports are disjoint. For the degree one can use the bordered Hessian of the cubic with its border the varying plane equation, evaluated at the fixed basepoint. This is homogeneous of degree two in the pencil parameter. It is the ordinary Hessian criterion on the plane, by putting its equation in one coordinate of the four-space. It does not vanish identically by §20.1. At a smooth point of a member, including a smooth point of a nodal cubic, the flex locus is reduced along the geometric fibre in characteristic zero. For a smooth cubic this is the étale three-division criterion, and the Hessian cuts the nine distinct flexes in degree nine. For the nodal cubic one can use the model \(y^2z=x^2(x+z)\), or the three distinct flexes of the multiplicative group with the remaining Hessian intersection at the node. Explicitly the Hessian in this model is a nonzero constant times \((3x+z)y^2-x^2z\), whose finite smooth intersections have \(x=-4/3\) and are simple, and the smooth intersection at infinity is simple as well. Consequently at every basepoint the relative flex equation gives the local section of the normalization, and its restriction to \(E_i\) counts exactly the pullback intersection. The basepoints are smooth on every member by transversality.

On the generic fibre over \(C\) let \(l_P\) be the tangent line at the chosen flex. Fix homogeneous lifts of the three basepoints. Then
\[
                 \operatorname{div}_C
                   \frac{l_P(E_i)}{l_P(E_j)}=3(D_i-D_j).            \tag{51}
\]
Here both evaluations are in the same member plane. To see the absence of extra vertical terms, extend the line at each local ring of \(C\) with primitive coefficients in the plane bundle. Its intersection with the plane cubic is finite flat of degree three since every member is integral. Its generic divisor is three times \(P\), so the special intersection is supported on the specialization of \(P\). If the latter is a node, neither basepoint is there and both evaluations are units. Near a basepoint the relative cubic is smooth, and the line section has Cartier divisor exactly three times the flex section since it has no vertical component. Restrict this equality to the basepoint section, obtaining (51).

Thus the assignment \(e_i-e_j\mapsto[D_i-D_j]\) gives a Galois-equivariant map
\[
                        W\longrightarrow J(C)[3],                  \tag{52}
\]
where \(W\) is the augmentation of the three-label permutation module. In fact it is injective in characteristic zero. I give the geometric argument, which does not assume anything about the arithmetic label image. If the diagonal \(h=(1,1,1)\) mapped to zero, then \(D_j+D_k\sim2D_i\) for all three choices of the index. For \(i=1,2\) use functions \(t_i\) with these displayed zero and pole divisors. They have degree four and generate different rational subfields. Otherwise their zero divisors, meeting at \(D_3\), would be equal. Write \(\Gamma\) for the smooth curve of the compositum of those two subfields. If the compositum is the whole field, the image of bidegree \((4,4)\) has normalization of genus at most nine, impossible. Hence \(C\to\Gamma\) has degree two, and the bidegree \((2,2)\) gives \(g(\Gamma)\le1\). The maps to \(\Gamma\) and \(B\) now have coprime degrees two and nine. They generate the full field, so the genus bound in the product is \(2g(\Gamma)+(2-1)(9-1)\le10\), again impossible. Finally, any further kernel would give a dependence between the divisors \(D_1-D_3,D_2-D_3\) in the three-torsion. The cases other than the diagonal give an equivalence of two distinct \(D_i\), hence a degree-two map to the line, ruled out by the same product bound. In particular (52) gives the nonzero rational torsion direction \(h\).

### 20.3. The point criterion

The mark
\[
                  \eta_C(g)=[gD_1-D_1]\in J(C)[3]
\]
is the image of the usual label cocycle. It is genuine on \(J(C)\) if and only if \(\operatorname{Pic}^2_{C/k}(k)\ne\varnothing\), by exactness of the three-Kummer sequence and the coboundary with values in the degree-two Picard torsor. Any invariant degree-two divisor class is represented by an actual divisor over \(k\). Indeed its Brauer obstruction is killed by nine by the pencil map, and also by \(\chi=2+1-16=-13\) by the determinant of cohomology. For the latter, the scalar two-cocycle obstructing descent acts to this exponent on the determinant line, so that power is a coboundary. This argument also works over completions. Pushing the divisor to \(X\) gives a degree-two zero-cycle. Over a field of degree prime to three over \(\mathbf Q\), the project's zero-cycle-to-point input as in [e8_lattice_audit, §4](e8_lattice_audit.md) applies.

Conversely, if \(X(k)\ne\varnothing\), a general rational point on the surface is available by the usual unirationality input. Take an axis through it general in the plane of directions. The general point can be chosen off the lines and all exceptional incidence loci. A general such axis is transverse, misses the lines of the surface and is contained in no cuspidal member plane. Indeed a general point is in only finitely many cuspidal planes, since those planes form at most a curve and no one contains \(X\). The corresponding \(D_i\) is rational. Requiring a full label group in this converse is unnecessary.



### 20.4. Simultaneous local Kummer over the original field

Suppose \(X\) is everywhere locally soluble over a number field \(k\). One can choose the Lefschetz axis over \(k\) itself with all local Kummer conditions for \(\eta_C\), retaining the full \(S_3\) on the three labels even after adjoining any specified finite extension.

Here is the exceptional-set argument. On the four-dimensional Grassmannian remove a closed set \(Z\) of dimension at most two containing the following loci over the algebraic closure.

* Lines contained in \(X\), and axes of triple contact with \(X\).
* Axes meeting two distinct surface lines.
* Axes contained in two distinct irreducible cuspidal member planes.

For the dimension calculation, the tangent directions of triple contact at a fixed point are the zeros of the second fundamental binary quadratic, finite unless the tangent section has a triple point. In that case the section splits into lines through the point and such points are finite. Lines meeting two fixed lines form a set of dimension at most two, including both components for intersecting lines. The family of cuspidal tangent planes has dimension at most one since the general tangent plane section has one ordinary node, by the generic full rank of the Gauss map in characteristic zero and finiteness of the surface lines. Two distinct planes determine their common axis. These bounds also apply to the closures.

Choose a general point \(z\) off \(X\) over \(k\). The exceptional set \(Z_z\) in the plane \(\Pi_z\) of axes through it is finite, by the incidence dimension bound \(2+1=3\). After inverting finitely many primes the same containment of the three bad loci, smoothness of \(X\), and a uniform bound \(b\) for the number of geometric points of \(Z_z\) hold in reduction. This follows also by spreading the incidence sets and taking the constructible images of any exceptions. Enlarge the fixed finite control set to include all places of characteristic at most three, the archimedean places, and residue fields too small for \(q+1>b\) and \(q+1-32\sqrt q>108\). Here characteristic refers to the residue prime.

At any remaining place take **any** axis through \(z\) whose reduction is outside \(Z_z\). We may assume the global axis is Lefschetz. There are four cases in the reduction.

1. A nontransverse axis has a simple remaining rational root by the exclusion of triple contact. Its lift is a rational basepoint over the local field, hence gives a rational divisor \(D_i\).
2. A transverse axis meeting a surface line meets just one such geometric line. The intersection is rational and the same argument applies.
3. In the other cases no member can be reducible, since a line in a member plane would meet the axis. If there is a cuspidal member, it is unique and rational. It has a unique smooth geometric flex, which is rational and is a simple Hessian intersection. This is seen on the model \(y^2z=x^3\) at \([0:1:0]\). Choose a nearby local member with smooth generic fibre, lifting the residue parameter. The simple intersection lifts by Hensel, giving a point of \(C\).
4. Otherwise the reduced pencil is itself Lefschetz. Indeed a singular member is irreducible with one ordinary node and the base locus misses that node. The pencil smooths it transversely by evaluating the other defining plane at the node. There are twelve such fibres by the plane cubic discriminant degree. The computation of §20.1 applies to the finite-field pencil. The genus bound gives a rational point on its smooth flex cover away from the twelve singular parameters, since at most \(12\cdot9\) geometric points lie above them. This point lifts using étaleness on the smooth locus.

Thus the local condition holds in all four cases. No good integral model of the normalization is required in cases 1–3.

At the initial controls choose small open sets of axes through \(z\) having a transverse rational basepoint. Such opens exist by projecting the local surface from \(z\), using local density on its smooth locus and avoiding the branch locus. Choose a projective line \(L\subset\Pi_z\) over \(k\) meeting all those opens by weak approximation in the dual plane. Require also that it miss \(Z_z\) geometrically and that the corresponding plane through \(z\) cut out a smooth cubic on \(X\). The geometric requirements are open and nonempty, so they can be met simultaneously. At all but finitely many further places the reduction of \(L\) misses \(Z_z\) by properness. At each of the extra places where it meets \(Z_z\), choose an open set on \(L\) avoiding the reduction of \(Z_z\), using \(q+1>b\).

The label cover over \(L\) is projection of the smooth plane cubic just chosen from \(z\). It is geometrically connected of degree three and simply branched since \(L\) misses the triple contacts. Its geometric Galois group is \(S_3\). A general member is Lefschetz, since for a general \(z\) the non-Lefschetz directions form a proper closed subset of \(\Pi_z\) and we choose \(L\) general as well. Hilbert irreducibility with weak approximation gives the asserted specialization, keeping any fixed finite constant data. By §20.3 its mark is locally Kummer everywhere.

This construction alone does not force a global realization. The residual space in (52) is visibly reducible and contains the indicated fixed point. The Jacobian in §20 is used with multiplication by three and its ordinary alternating pairing. No extra Eisenstein endomorphism or transfer of the Prym switch tests is asserted.



## 21. A residual correction on the full point lattice in a metacyclic tower

The next observation applies on the original variety with old rational torsion. It permits full point cochains on certain short quotients of **growing** widths even when \(H\ne1\). Only a null horizontal prime at the first **two** old digits is needed for this correction. It does not assert a splitting on every quotient.

### 21.1. Setup

Use \(O=\mathbf Z_3[\lambda]\), \(\lambda^2=-3\), \(V=A[\lambda]\), with the action defined over the base field \(K\). Let \(G=\langle x\rangle\rtimes\langle h\rangle\) be the full tower group realized over \(K\), with the two cyclic groups of orders \(3^n,3^m\) and \(hxh^{-1}=x^{1+Q}\), \(Q=3^a\). Assume the completed point group upstairs has torsion \(T\subseteq V\) fixed pointwise by the base absolute group. Work on a saturated stable free point sublattice \(B\) modulo torsion, with dual \(M=B^\vee\) over \(O\), and put \(D=M/\lambda M\). Use the contragredient actions on \(M,D\). Require that \(x^{3^{n-1}}\) and \(h^{3^{m-1}}\) act trivially on \(B\). Thus the realization has one spare exponent in each variable beyond the selected free points.

At a good place away from three assume the normalized local tame inertia and Frobenius have tower images \(x^s,h^d\) with both exponents units and old action trivial on \(A[\lambda^2]\). This is the null place, as in [xu_reciprocity, §121](xu_reciprocity.md). In particular its decomposition image is the full \(G\). All assertions below are conditional on these finite requirements, with no claim that an arbitrary arithmetically selected last level has the spare exponents.

Choose an \(O\)-linear section \(j\) from \(B\) into completed points, and a linear division \(v\) with \(\lambda v=j\) over a larger finite field. The latter exists by dividing a finite set of Mordell–Weil generators, including torsion. On homomorphisms from \(B\) use the diagonal action, so
\[
          e(g)={}^{g}j-j\in T\otimes D
\]
is a cocycle factoring through \(G\). Choose a free \(O/\lambda^2\)-lift \(\widetilde T\subset A[\lambda^2]\) of \(T\) under multiplication by \(\lambda\), without imposing equivariance. Use any lifts \(r(g)\in\widetilde T\otimes_O M\) of \(e(g)\) under multiplication by \(\lambda\), depending only on the tower element and with \(r(1)=0\). Put
\[
 Z_0(g)={}^{g}v-v-r(g)\in V\otimes D.
\]
Write \(d_{\rm tw}\) for the cochain differential using the action only on the dual point coordinate. Then
\[
 d Z_0(g,g')=-d_{\rm tw}r(g,g')
                  -(\rho(g)-1)\otimes g\, r(g').                  \tag{53}
\]
Here \(\rho\) is the old action. The first term has values in \(T\otimes D\), because \(e\) is a cocycle, and the second term depends linearly on \(e(g')\). More precisely, it is obtained by applying the old torsion Kummer matrix \(b_g:T\to V\), \(u\mapsto(\rho(g)-1)\tilde u\) for our fixed lifts, to the first coordinate of \((1\otimes g)e(g')\). Changing the lifts \(r(g')\) inside \(\widetilde T\otimes M\) has no effect there.

### 21.2. Correcting the part of the differential from the coefficient action

On the decomposition group at the null place \(Z_0\) factors through \(G\) itself. Here is the descent check. The action on \(B,A[\lambda^2]\), the division map \(v\) and the tower together has finite three-group image there. Indeed on the kernel of the tower the differences of \(v\) are \(\lambda\)-torsion and the action on that torsion is trivial, so this adds only an elementary three-group. The image is tame and generated by a tame inertia lift and a Frobenius lift with cyclic normal inertia. A local element \(g\) trivial on \(B\) has \({}^{g}v-v\) in \(A[\lambda^2]\otimes M\), since \({}^{g}j-j\) is killed by \(\lambda\). The difference is fixed by \(g\), so \(g^3\) fixes \(v\) since \(\lambda^2=-3\). Apply this to the powers \(3^{n-1},3^{m-1}\) of the respective local generators. The image has order at most \(3^{n+m}\) and maps onto \(G\) of this size. This proves the descent.

Now choose any linear retraction \(\pi:V\to T\) and let \(c:G\to T\otimes D\) be \((\pi\otimes1)Z_0\) on the null decomposition group, descended as just proved. There the second term of (53) vanishes and the old action is trivial, hence
\[
              d_{\rm tw}c=-d_{\rm tw}r
\]
on the whole tower group. Inflate \(c\) back to the base absolute group. This inflation uses the actual trivial action on \(T\). Then \(Z=Z_0-c\) satisfies
\[
          d Z(g,g')=-(b_g\otimes g)e(g').                          \tag{54}
\]
In particular for **any** equivariant quotient \(D\to C_0\) on which all \(e(g)\) vanish, \(Z\) gives an honest residual cocycle with coefficients \(V\otimes C_0\). It restricts on the upper absolute group to the ordinary full Kummer cocycle of the chosen section. No assertion about \((L:\lambda)\) for the kernel \(L\) of a projection is needed. The correction is identity on the original restrictions in the sense that \(r,c\) vanish there. Thus all restriction tests that annihilate ordinary point torsion Kummers and coboundaries see the full saturated free point lattice, by the ordinary Kummer injection and saturation. Explicitly for \(0\ne b\in B/\lambda B\) even \(j(b)\) modulo old torsion is not divisible by \(\lambda\) upstairs; the same applies on the dual subspace \(C_0^\vee\). The statement concerns restriction modulo those classes, not raw evaluations on individual Galois elements.

At a split control \(Z\) is an ordinary Kummer coefficientwise. At good places away from three and unramified throughout the tower it is unramified. If a moving place is unramified in the tower and its old integral moving summand kills the projection of \(T\), then the projected moving inertia values are the original full point values. In fact on the moving summand the section itself is locally equivariant on passing to the completed local points, since every defect has zero projection. The contribution of \(c\) vanishes there, and the projection of \(r\) to this summand factors through \(e\bmod\lambda\), since its projection is killed by \(\lambda\). Thus on \(C_0\) the moving Frobenius equation is also the ordinary one. At residual-split active sites the tame equation on \(C_0\) follows from the actual cocycle law. For example, on a cyclic quotient of length two with trivial \(h\), unit \(x\)-inertia and normalized tower Frobenius a power of \(h\), its first Frobenius is zero. In the version with \(N=H-1\) nonzero one still needs the specified \(N\)-terms in that equation.

### 21.3. The long cyclic summands

Use also a good mixed place away from three, with full residual splitting, \(\rho(F)-1=\lambda B_F\) for a unit matrix \(B_F\), trivial normalized tower Frobenius, and inertia \(U=x^s h^d\) with \(s\) a unit. At a chosen place upstairs the residue field degree is one, so the primary reduction of \(j\) there lies in \(V\), by the displayed old displacement. Projection onto the fixed \(T\) by a linear retraction gives \(\Theta\in T\otimes D\), and
\[
                        e(U)=(U-1)\Theta .
\]
Indeed physical inertia acts trivially on reduction, and the action on the dual coordinate is the remaining term. Change the section by subtracting this row in the point torsion. We now have \(e(U)=0\) before carrying out §21.2.

Take an equivariant quotient \(C_0\) of \(D\) which is cyclic of length \(l\ge3\) over \(\mathbf F_3[t]\), with \(t=x-1\), \(t^l=0\), \(l\le Q-1\), and \(N^2=0\). Then \(x,h\) commute on \(C_0\), and the projected defect cocycle also sees commuting generators. Indeed
\[
                  e(x^Q)=(1+x+\cdots+x^{Q-1})e(x)
                         =t^{Q-1}e(x)=0 .
\]
Commuting \(U\) with either generator thus gives \((U-1)e(g)=0\) for all \(g\). On the cyclic module \(N\) is multiplication by a scalar series in \(t^{\lceil l/2\rceil}\) since \(N^2=0\). Hence \(U-1\) is \(t\) times a unit, and every defect is in \(T\otimes t^{l-1}C_0\). Formula (54) gives the full Kummer cochain on \(C_0/t^{l-1}C_0\), in particular the full first **two** digits on every such long quotient. The same result applies to arbitrary cyclic projections of a quotient on which \(H=1\).

For a second version assume the mixed place used to set \(e(U)=0\) has \(3\mid d\). On any equivariant residual quotient with \(N^2=0\) and \(t^{Q-1}=0\), the formulas \(H^3=1\), \(e(h^3)=N^2e(h)=0\) give \(e(x)=0\) and \(t e(h)=0\). If there is a further good shallow mixed place with residue degree one and inertia \(x^{s'}h^{d'}\) with \(3\mid s'\), \(3\nmid d'\), then on the quotient by \((N,t^2)\) this inertia acts trivially and its defect is \(d'e(h)\). The same local reduction argument forces it to vanish. Thus both first digits are available on this quotient too. This latter arithmetic input requires care: at the further place the initial \(x\)-character is inactive, so its **local comparisons** for the two-digit argument do not follow from the unit-inertia calculation.

For a length-two cyclic quotient with \(N=0\), the first mixed place alone leaves the possibility \(e(h)=t v\). This is a real algebraic distinction. The relations and restrictions to cyclic groups generated by \(x^s h^d\) with \(s\) a unit admit \(e(x)=0,\ e(h)=t\) on \(\mathbf F_3[t]/t^2\) with trivial \(h\)-action. Such a cocycle has no global primitive. Consequently the null-place correction alone has not provided the full two-digit strict test on every short summand of [twist_point_seed, §§116–117](twist_point_seed.md).


## 22. Lifting the torsion defect, and the positive transition at a unit supplementary exponent

Here is a way to use the divided map of [twist_point_seed, §118](twist_point_seed.md) on the point-torsion obstruction itself. This is a conditional result on the indicated finite modules. It does not presume full unsplit cochains on all of them.

### 22.1. Lifting the defect through a second digit

In §21 the cocycle \(e\) itself lifts to a cocycle
\[
          \widetilde e:G\longrightarrow
                      (O/\lambda^2)^{\dim T}\otimes M
\]
for the coefficient action alone. Indeed on the null decomposition group take \({}^{g}v-v\) before subtracting \(r\), and project \(A[\lambda^2]\) onto the chosen free lift of \(T\) by an \(O/\lambda^2\)-linear retraction. This is equivariant for the trivial old action there, and the descent argument of §21.2 applies before the projection. Reduction modulo \(\lambda\) is \(e\) in the chosen basis. Any subsequent change of \(j\) by a torsion row preserves the existence of such a lift, by the same construction.

Write \(t=x-1,\ N=H-1\) on the dual. The relation in \(G\) gives
\[
     t\widetilde e(h)=N\widetilde e(x)
                   \pmod{t^{Q-1}M+\lambda^2 M}                     \tag{55}
\]
in each coordinate. Indeed the target has characteristic three, \(x^Q=1+t^Q\), and the sum of the first \(Q\) powers of x is \(t^{Q-1}\). No unramified action hypothesis on the old Tate module away from the null place is used for (55).

### 22.2. Module hypotheses and conclusion

Use a signed paired top list as in [multiscale_norm, §7](multiscale_norm.md). The following notation isolates exactly the assumptions used. Write \(M\) for the full free point dual over \(O\), \(D=M/\lambda M\) as in §21, and now use \(D_j\) with a subscript for the different module \(M_j/S_j W\) of principal parts at width \(j\). Use the **full** moving q inertia \(W\) in this latter notation, with the positive part taken if necessary, and put \(C_j=D_j/\lambda D_j\). The width under consideration is \(j=c+1\) in [twist_point_seed §116](twist_point_seed.md); if this is an odd list take \(M\) on the paired top list above it. For the argument we require the following.

* There is a surjection \(D\to C_j\), through the full residual module at width \(j\), on which \(N,t\) commute, \(N^2=0\) on \(C_j\) and \(D_j/\lambda^2 D_j\) is killed by \(t^{Q-1}\). The projections from \(M\) to each \(M_i\) used for the action commute with \(x,H\). The principal parts give \(D_{j-1}\simeq\lambda D_j\) by multiplication by \(\lambda\), with the conventions of (A191). The relative signs on those principal parts are inherited from the paired presentation. At the residual width before removal of \(W\), when using signs on \(M_j/\lambda M_j\) not supplied by an odd list, one can instead work throughout with the common paired top \(M\) modulo the inverse relation at that width, provided it has the same actions and signs. A version avoiding this issue is given below.
* On \(C=C_j^+\) assume
\[
       N m=p_z(m)v_0,\qquad t v_0=0,\qquad
       p_z(tC)=0,\qquad p_z(v_0)=0,\quad p_z\ne0.                  \tag{56}
\]
Here \(v_0\ne0\) belongs to the new cyclic kernel \(K_j=\ker(C_j\to C_{j-1})\). There is a regular positive projection at least through \(t^3\) **before** removing \(W\), equivariant with \(H=1\), whose leading coefficient is \(p_z\) on descent and which sends \(W\) to \(t\) times a unit. Use also the second exterior sign \(\Delta\) inverting x and fixing h. The sign of \(p_z\) is that of \(v_0\), opposite to the sign of \(W\), in this sign. For this assertion it suffices to have these actions modulo \(t^2\) on the regular projection. The \(+\) in \(C_j^+\) is the different sign for the involution fixing \(x,h\) and negating \(\lambda\).
* On \(\ker(t:C\to C)\) use the divided map
\[
 {\cal B}:\ker t\longrightarrow C_{j-1}^-/tC_{j-1}^-,
              \qquad [A]\longmapsto[t A/\lambda].                 \tag{57}
\]
As in (301) it suffices that \(t[A]=0\) to define it on this domain. Multiplication by \(\lambda\) identifies the lower principal part module with \(\lambda D_j\), and changing \(A\) by an element of \(\lambda D_j\) contributes a multiple of \(t\) to the result. Require
\[
           {\cal B}(v_0)\ne0,\qquad N C_{j-1}^-\subset t C_{j-1}^- .
                                                                    \tag{58}
\]
For the unit table (18) of multiscale_norm the first condition follows if \(d_c=L\), the last-digit pole \(L\) in \(C_c\) is primitive modulo t, and the preceding tails have been removed as there. Indeed for \(v_0=N E_z\) multiply the last pole \(L+1\) by t and divide by \(\lambda\), obtaining the stated pole \(L\) one width earlier. Corrections in \(\lambda D_j\) do not affect (57).
* Use §21 with two shallow mixed places of different ratios \(d/s\bmod3\), with unit \(s\). Two conjugate mixed places suffice when the conjugating sign inverts x and fixes h.

The last input is the following precise use of the **arithmetic tests**. On any quotient with the full corrected cochain of §21, assume the positive two-digit exclusion (292) of twist_point_seed §116.2 is valid, also modulo old scalar inflations. This includes the case \(N=0\) and the case that its image in the cochain is a single multiple of the strict z. Require the strict identification of \(p_z\) by the regular free quotient through \(t^3\) at the start of §116, after the projected defects vanish through \(t^2\) there. Equivalently this particular condition can be checked by §51.2 of conductor-audit with the full cochain supplied on that quotient. These hypotheses include the prescribed \(C_h(z,W_x)=0\) and all active and moving conditions used there.

**Conclusion under these hypotheses.** \(v_0\notin tC\). In particular \(K_j\) has length one, so \(d_{c+1}=d_c+1\). In contrast with the long cyclic test in §21.3, the essential case here is a possible new length-two block with bottom \(N E_z\).

### 22.3. Proof, including the \(W\) term

Suppose \(v_0\in tC\). In this argument work first with the image of \(D^+\) in \(C\oplus\mathbf F_3[t]/t^3\) via the principal and regular projections. On this image both \(N,t\) commute, and \(N^2=0\). The image is the entire fibre product with equal leading coefficients \(p_z\): one can fill both higher regular coordinates freely by \(W,tW\). On it \(N\) maps into \(t\) times the image. Indeed choose \(k\in C\) with \(t k=v_0\), taking \(k\) of opposite \(\Delta\)-sign to \(v_0\) by replacing \(t\) here by \((x-x^{-1})/2\) if necessary. This only changes \(k\) by a unit; on \(v_0\) the unit has constant one. Then \(p_z(k)=0\), and the pair \((k,0)\) gives the preimage of \((v_0,0)\).

The two shallow mixed places as in §21.3 imply that \(e(x),e(h)\) on this image belong to its t-multiple. In fact modulo that multiple all actions are trivial and the equations are \(s e(x)+d e(h)=0\) at each place. Change the section by a torsion row so that \(e(x)=0\) there. It follows that \(t e(h)=0\) there by the commutation calculation of §21.3. In particular \(e(h)\) vanishes through the first two digits of the regular projection. At this point any length-three cyclic quotient of \(C/\langle v_0\rangle\) would contradict §21.3 and the positive two-digit test with trivial \(H\). Thus \(t^2 C\subset\langle v_0\rangle\). If \(v_0\in t^2C\), choose a linear functional \(l\) with \(l(v_0)=1\); then \(t^3 C=0\) and
\[
                y\longmapsto l(t^2 y)+t\,l(t y)
\]
maps onto a length-two cyclic module with \(N=0\) and kills \(\ker t\). Again both defects vanish there, impossible by the same test. Hence \(t^2 C=0\).

We need \(e(x)\) to vanish modulo the **full** residual coefficient at the indicated width, or an equivalent control of its \(W\) ambiguity, in order to use (55). Here is the direct check. Lift the preceding choices to \(D\) so that the positive part of \(e(x)\) has zero \(C_j\) and regular readings. At width \(j\) its projection therefore belongs to the image of \(S_j W\) modulo \(\lambda\), and is \(f(t)W\) there. If the regular projection factors through the full residual width \(j\), the zero regular reading implies \(t\mid f\). This factorization holds for a regular projection obtained at a fixed earlier prefix, as in the fixed-axis argument. In particular it does **not** require a compatible sign action on the full odd width before passing to principal parts. One only needs signs on \(M\), the regular prefix and the principal parts, and the surjection on the positive sign induced by \(M\).

In a coordinate of (55) take positive parts on \(M\) using the involution fixing \(x,h\) and negating \(\lambda\), and then project to \(M_j\). The resulting lift of \(e(x)^+\) equals \(f(t)W+\lambda y\) modulo \(\lambda^2\), with \(t\mid f\). Since \(NW=\lambda\widehat F\), after dividing by \(\lambda\) the first term gives zero modulo t in the lower principal parts. More explicitly the action on \(fW\) gives
\[
        N(f W)=(\sigma(f)-f)W+\lambda\,\sigma(f)\widehat F .
\]
The first term vanishes in \(D_j\) and the second contributes a t-multiple. The other term in (55) gives \(N y\) at the lower width, whose negative part is zero modulo t by (58). Here \(N\) acts on \(C_{j-1}\), since \(NW\) is a multiple of \(\lambda\). This proves
\[
                             {\cal B}\big(e(h)^+\big)=0             \tag{59}
\]
coordinatewise, with the defects projected to \(C\). In particular the possible error on \(v_0\) is excluded by (58).

To be explicit, take a linear functional \(l\) on \(C\) extending a functional on \(\ker t\) obtained from (57), nonzero on \(v_0\), and normalize \(l(v_0)=1\). It kills every coordinate of \(e(h)^+\) by (59). The quotient given by the three linear coordinates
\[
                   y\longmapsto\big(l(t y),l(y),p_z(y)\big)
\]
has images \(k_*,v_*,z_*\) as coordinate vectors, with only \(t k_*=v_*\) and \(N z_*=v_*\) nonzero among the actions of \(t,N\). Indeed \(p_z\) is independent of \(l t\) by the opposite \(\Delta\)-sign of a preimage \(k\), and \(l\) is nonzero on the common socle element \(v_0\). The quotient kills both defects: \(p_z(e(h))=0\) follows from the regular projection. Thus §21.2 supplies the actual full cochain here with **the same** regular leading class. The \(N\)-image is a multiple of z. The positive two-digit test now excludes the displayed length-two block. This proves the conclusion.

The force of (59) is that it does not require a last gauge change by \(z_*\). Such a change could alter the strict leading class by a non-strict Kummer of an old torsion point. The statements above are confined to the assumed branches and comparisons; in particular (58) cannot be switched to an arbitrary nonunit supplementary exponent.


## 23. Full point cochains on scalar projections, including the residual direction

This applies to the two successive limits in [multiscale_norm, §11](multiscale_norm.md). It works in either order of the valuations of the scalar parameters. The only interpolation hypothesis is availability of the indicated scalar projection to every requested fixed precision on sufficiently late actual finite towers.

### 23.1. A useful integral form

Use §21.1 and choose a compatible family \(j_0=j,\lambda j_{i+1}=j_i\) of linear divisions into completed points. Each finite level can be chosen over a finite extension. For each \(g\), the difference \({}^{g}j_i-j_i\) takes values in \(A[\lambda^{i+1}]\), by applying \(\lambda^i\). Thus there is a genuine integral cocycle
\[
          b(g)=({}^{g}j_i-j_i)_{i\ge0}
                  \in {\cal T}\otimes_O M,\qquad
          {\cal T}=T_\lambda A,
\]
with reduction \(e\). On the upper absolute group it is \(\lambda\) times the ordinary integral point Kummer cocycle of \(j\). The extra factor is due to using \(A[\lambda^{i+1}]\) rather than \(A[\lambda^i]\).

At a null place as in §21 with old action trivial through \(\lambda^r\), this cocycle through \(\lambda^r\) descends to the tower group when there are \(\lceil r/2\rceil\) spare exponents in each variable beyond the action on \(B\). In fact an element acting trivially on \(B\) there has difference in \(A[\lambda^r]\) at level \(j_{r-1}\), and raising to \(3^{\lceil r/2\rceil}\) kills the difference. The tame order argument of §21.2 applies. Projecting onto a free lift of \(T\) therefore gives a lift \(\widetilde e\) to precision \(\lambda^r\) for the tower action alone. In particular \(r=2\) is exactly the lift of §22.1.

### 23.2. A finite scalar with nonzero \(\lambda\)

Let \(O'\) be the integers of a finite extension of the coefficient field, with valuation \(v\), and let
\[
                 x\mapsto 1+t_0,\qquad h\mapsto1+s_0
\]
be scalar actions on the target, \(v(t_0),v(s_0)>0\). Put \(d=\min(v(t_0),v(s_0))<\infty\), and assume equivariant surjections after extending coefficients from \(M\) to \(O'/\lambda^J\) for the required precision \(J\). Choose
\[
             r\ge 1+\lceil d/v(\lambda)\rceil,\qquad r\ge2,
             \qquad J\ge \max(r,L+1).
\]
Use the null-place and spare-exponent conditions of §23.1 at this \(r\). Require \(a\) large enough that the projected defect cocycle modulo \(\lambda^r\) sees commuting generators. This holds at every fixed precision as \(a\to\infty\): both \((1+t_0)^Q-1\) and its geometric sum divided formally by \(t_0\) tend to zero, including when \(t_0=0\).

Use one shallow mixed place with actual inertia \(U=x^u h^w\) satisfying
\[
                v\big((1+t_0)^u(1+s_0)^w-1\big)=d .
\]
Two places with \(u,w\) units and distinct ratios suffice. If the valuations differ there is no cancellation, while at equal valuations only one ratio can cancel. Set \(e(U)=0\) by the local section adjustment of §21.3 before lifting the defect. On the scalar projection,
\[
       (U-1)\widetilde e(g)=(g-1)\widetilde e(U)
                         \pmod{\lambda^r},\qquad g=x,h .
\]
The right side is divisible to valuation at least \(d+v(\lambda)\). Dividing proves \(e(x)=e(h)=0\) on the scalar projection modulo \(\lambda\). This argument uses a single section choice for all coordinates of any common scalar quotient, including a free target of higher rank.

Consequently the scalar image of \(b\) through precision \(L+1\) is divisible by \(\lambda\). Divide to obtain a genuine **full** Kummer cocycle through \(\lambda^L\), with the ordinary full restriction rows by saturation. At split controls this is coefficientwise the local Kummer condition. At all good unramified places it is unramified. At moving summands killing \(T\), even the unprojected local cocycle on that summand is divisible by \(\lambda\), and after division it is the ordinary point Kummer of the projected section. In particular there is no shift in the inertia orders. If original scalar projections are specified with finite extra precision, take that precision also in \(J-1\). On passing to the residue field a surjective coefficient projection still gives a nonzero first restriction class modulo ordinary boundaries, old torsion Kummers and scalar inflations. Indeed the first two types are excluded by the saturated free inclusion as in §21.2, and scalar inflations vanish on restriction.

For the comparisons with \(v(\lambda)\ge d\) only \(r=2\) and one spare exponent are needed, independently of the number of digits desired for the Kummer cocycle. In particular a finite branch with \(v_T(t_0)=B,\ v_T(s_0)=A,\ v_T(\lambda)\ge A+B\) has these properties.

### 23.3. Characteristic-three branches

Let a scalar projection instead have target \(k'[[T]]/(T^{L+d})\) of characteristic three, with \(d=\min(\operatorname{ord}_T t_0,\operatorname{ord}_T s_0)\) finite and positive. Assume a shallow mixed place attaining this order as above. Gauge \(e(U)=0\) there. The commuting relation itself now gives \((U-1)e(g)=0\), so \(e\) vanishes through \(T^L\). Commutation is available for \(Q\) large since \(t_0^{Q-1}=0\) on the larger target. Use §21.2 with the depth-two null place and a spare exponent in each variable. It gives a full cocycle through \(T^L\). Merely dividing a projection of \(b\) by \(\lambda\) would not suffice in this case.

The assertion applies in particular when the invariant parameter dominates and \(s_0\) has order \(A<B\) for \(B=\operatorname{ord}_T t_0\). At a good mixed place with unit h-exponent and split normalized Frobenius the leading Frobenius is zero. At an x-only place with unit invariant Frobenius exponent the leading inertia is zero and the first possible term of inertia is at order \(B-A\), by the tame relation. This last term need not vanish in the first h comparison when \(B-A\le A\). The point-cochain result does not by itself show such vanishing.

### 23.4. Identifying the finite lattices

The isomorphism \(B\to(x-1)B\) is used only when \(x-1\) is rationally injective, as on the chosen primitive levels. Precomposition on duals identifies the x-actions, and the two h-actions differ by a unit involving
\[
                         \frac{x^{1+Q}-1}{x-1}.
\]
At all these scalar projections the unit and its inverse tend to one through every fixed finite precision. This follows from the same geometric sum as in §23.2, or immediately in the residual case. Thus scalar projections supplied on the dual of the t-multiple can use the **full** Kummer calculation here. An actual Kummer cocycle of the t-multiple should not simply be divided by t on a residual branch where such division loses precision. With the exterior involution inverting x the precomposition also changes the initial sign by minus, while the involution fixing x leaves it unchanged.


## 24. The residual rank on nonzero invariant branches

Here is a bound relevant to [multiscale_norm, §11](multiscale_norm.md) and its continuation to smaller \(v_t(H-1)\). The scope is a residual projection of the limiting presentations with the indicated arithmetic comparisons.

### 24.1. Setup and bound

Use \(A=\mathbf f[[t]],\,L=\mathbf f((t))\), with \(\mathbf f=\mathbf F_3\) or a finite residue extension. Suppose \(Q_0\) is a finite-dimensional \(L\)-quotient of the residual presentation with \(x=1+t\) and \(H=1+N\) commuting. Assume the following.

* The actions and projections on an \(A\)-lattice of \(Q_0\) are supplied through every fixed precision by sufficiently late finite towers satisfying §21. Take the lattice to be the image of the integral residual presentation, with the coefficient maps onto it surjective at the chosen finite precision. The operator \(N\) is topologically nilpotent and invertible over \(L\).
* At the shallow mixed active places use residue degree one, a split normalized Frobenius and unit x and h exponents on inertia. The displacement \(x^u H^w-1\) of inertia at each such place is invertible on \(Q_0\) over \(L\). There are also x-only places with inertia \(x^{u_v}\) and normalized Frobenius \(H^{d_v}\), both exponents units. The active old residual modules are split and at least two x-only places are available. Let \(D\) be the total dimension of the x-only old residual spaces and \(\tau=\dim_{\mathbf f} T\). The old first form \(\beta\) is perfect in the ordinary numerical Tate convention.
* The moving lines have unramified tower action and old inertia of order three as in the unit-invariant setup, with trivial first action on the moving summands and unit h Frobenius. The projection of \(T\) to those lines is zero. Write \(r_R\) for the number of moving lines for which the tower Frobenius displacement on \(Q_0\) is **not** invertible over \(L\). The q line contributes zero since \(N\) is invertible. For the supplementary pair at h exponent one \(r_R\) is at most two. It is zero if neither exact eigenvalue \((1+t)^{\pm\nu v}-1\) for \(N\) occurs.
* At the old split controls use coefficientwise Kummer and elsewhere the usual unramified comparison. Write \(\mathcal H\) for the h first space, with pure Frobenius-zero condition at mixed places, unramified at x-only and moving places, modulo ordinary coboundaries and \(b_h T\). Here \(b_h\) is the invariant character modulo three. Assume the h first obstruction on this quotient is perfect, in particular a two-digit h lift with those conditions forces its first class to be zero in \(\mathcal H\).

Then
\[
                 \dim_L Q_0 \ \le\ \dim \mathcal H+D-2\tau+r_R.     \tag{60}
\]
In particular \(r_R\) is zero on any sum of the branches with \(0<v_t(N)<1\). Such branches also avoid every mixed resonance when the h inertia there is a unit.

### 24.2. Cochain lattice and gauges

Use one mixed place to set \(e(U)=0\) as in §21.3. On a finite residual jet the relations commute for sufficiently large \(Q=3^a\), with the same assertion on \(e\) by the geometric sum formula. Consequently \((U-1)e(g)=0\) for \(g=x,h\). The inverse of \(U-1\) on \(Q_0\) costs a bounded t-denominator. Use this many spare digits to kill \(e\) on the requested jet. Section 21.2 now provides the full cochain there, with the restriction span modulo old torsion Kummers and ordinary coboundaries. The passage from the t-multiple presentation to the full dual is allowed by §23.4.

Write \(\Lambda\) for the fixed lattice and first work through \(t^l\Lambda\) for large \(l\). Normalize the old boundary columns by a left inverse on a complement to \(T\), using evaluations on the upper absolute group as in [quartic_centralizer, §149.1](quartic_centralizer.md). Choose the complement as the kernel of a projection \(\pi:V\to T\). The relevant ordinary minor is a unit since the residual invariants upstairs are exactly \(T\). Fix one x-only prime \(v_*\). Next subtract a boundary with primitive in \(T\otimes Q_0\) to set
\[
                     \pi Z(F_{v_*})=0 .
\]
Use \((H^{d_{v_*}}-1)^{-1}\) on the coefficient of this reading, with only a bounded denominator since \(N\) is invertible. This leaves the first normalization unchanged because the extra boundary is zero upstairs. On all x-only places the tame relation is
\[
               (H^{d_v}-1)Z(I_v)=(x^{u_v}-1)Z(F_v),
\]
so \(\pi Z(I_{v_*})=0\) as well, losing at most another fixed number of digits. At the mixed places the normalized F is zero by the invertible inertia displacement. At a moving line with invertible displacement the inertia is zero, and on every other moving line one has \((x^{u_v}H^{d_v}-1)Z(I_v)=0\). At each split control any boundary just used preserves the coefficientwise Kummer conditions, and the torsion boundary has no moving projection.

Choose lifts of all coefficient entries of the adjusted cochain and take their \(A\)-span \(J\) together with \(t^{l-C}\Lambda\) for a fixed \(C\) large enough for every loss above. This lattice lies in \(t^{-C}\Lambda\), and contains \(\Lambda\) by the saturated restriction rows, which are unchanged modulo the boundary columns. More explicitly the ordinary restriction evaluation matrix on the upper group is injective on the dual modulo the subspace of ordinary boundaries and torsion Kummers. Linear combinations annihilating those subspaces therefore span every coefficient row of the input lattice at the finite precision. Their adjusted values agree through \(t^{l-C}\Lambda\), proving the inclusion. The cocycle law gives \(N J\subset J\), by applying it to an element above h and using invertibility of each old residual action. The added negligible lattice is stable. For \(l>C+1\) the error belongs to \(tJ\). Thus \(S=J/tJ\) has dimension \(\dim_L Q_0\) and an actual cochain with coefficient entries spanning it. The operator N on S is nilpotent by topological nilpotence on \(Q_0\). The gauges and local comparisons hold exactly on S. This argument only uses individual late experiments.

### 24.3. Two losses of \(\tau\) and the moving contribution

Let \(E\subseteq S\) be the span of the x-only and moving inertia entries. Then \(N E=0\) by the residual tame equations and unit h-Frobenius exponents. A nonresonant moving line contributes zero, and a resonant moving line contributes at most one entry.

On \(S/E\) a cyclic N-quotient of length two gives a first h cocycle in the radical by its second digit, hence a scalar inflation \(b_h v\) modulo ordinary boundaries. The latter boundaries are removed by the first gauge. The evaluation \(\pi Z(F_{v_*})=0\) removes \(b_h v\), since \(b_h(F_{v_*})\) is a unit and the old module is split there. This contradicts generation. Thus \(N(S/E)=0\), and the same gauges give
\[
                            \dim S/E\le\dim\mathcal H.
\]
In particular \(N^2 S=0\).

The x-only entries satisfy in S the additional relations
\[
          \sum_v d_v\,\beta\big(u,Z(I_v)\big)=0\qquad(u\in T),       \tag{61}
\]
with the usual nonzero local factors if different tame frames are used. To prove this, take any \(\ell\in S^\vee\). The coefficient action is now \(1+b_h N\), with dual \(1-b_h N^\top\). The genuine dual cocycle
\[
         u\otimes\left(b_h\ell-
                    \binom{b_h}{2}\,N^\top\ell\right)
\]
is well defined by the binomial identity and \(N^2=0\). Pair it globally with the adjusted cochain. At the split controls the dual cocycle is zero, and all good unramified contributions vanish. The moving inertia lies on the moving line, orthogonal to \(u\). At a mixed place both cocycles have zero normalized Frobenius. To check local vanishing in this unipotent case, both restricted classes factor through the order-three inertia quotient, since \(1+H+H^2=N^2=0\) on S and likewise on its dual. Their scalar cup inflates through that quotient. The character lifts to an order-nine character there by the available h depth with unit inertia, so the pullback of degree-two cohomology of the order-three group with trivial scalar coefficients is zero by the Bockstein description. At an x-only place the dual is unramified and the inertia columns are killed by N. Hence the local term is \(d_v\ell(\beta(u,Z(I_v)))\) up to the indicated tame frame factors. Global reciprocity proves (61).

There are \(\tau\) independent linear constraints on the x-only columns at \(v_*\) from \(\pi Z(I_{v_*})=0\). The further \(\tau\) equations (61) are independent of them by restricting the coefficient rows to any other x-only slot and using perfection of \(\beta\). It follows that \(\dim E\le D-2\tau+r_R\), proving (60).

A leading valuation \(\nu\) alone does not decide whether a supplementary line is resonant. The two possible exact eigenvalues really must be included unless their columns have been eliminated by another argument.


## 25. Unequal signs in the two local graph comparisons

The next three sections extend the *conditional* branch count of [multiscale_norm, §§11–12](multiscale_norm.md) to nonzero old torsion and unequal sizes of the two c rows. They concern the algebraic implications of the tests specified below. They do not construct those tests arithmetically.

### 25.1. First spaces and the gauge with old torsion

Use the two signs of [e8-parity, §106](e8-parity.md). Write \(s_0\) for the c sign of the formal class z. Use \(X=\mathcal W_x\) after quotienting by the \(a_xT\) inflations, and \(H=\mathcal W_h\) after quotienting by \(b_h T\). To simplify notation let H denote this first space only in §§25–27. Require that X has strict representatives on **all** active places and that these representatives give a subspace of H. As in multiscale_norm, §12 assume
\[
                  C_h\text{ perfect},\qquad X=X^{\perp_{C_h}},
                  \qquad C_x|_X\text{ perfect}.
\]
Use the unramified formal comparison at q and the supplementary pair, the pure comparison at mixed places, and for H the unramified comparison at x-only places. The scalar h character has unit Frobenius \(d_i\) and zero inertia there. The x character has unit inertia \(u_i\) and normalized zero Frobenius there. Put \(D_i=u_i/d_i\) in the residue field. Keep the scalar and first-comparison hypotheses of multiscale_norm, §11, including the nonzero constant in (37) there and the arc supplying the equality weight at \(\nu\). We only need the scalar projections through any prescribed fixed precision.

On the slopes below one, write \(s=cT^A,t=T^B\) with \(0<A<B\), c a unit lifted from the residue field and \(v_T(\lambda)\ge A+B\). Here T in powers is a uniformizing parameter up to finite ramification, distinct from the old torsion group T. Section 23 gives the full scalar cochain whenever its null and spare-exponent assumptions hold. Equally the scalar gauge of multiscale_norm, §3.1 can be used when its own restriction hypotheses hold. After ordinary boundary normalization kill the residual \(b_h T\) columns by subtracting the divided boundaries
\[
                         s^{-1}d_{s,t}\tilde v\qquad (v\in T).
\]
The leading reductions are \(b_h v\). At a split control these are integral ordinary torsion Kummers or boundaries. To see integrality and the ordinary assertion there, the old difference on \(\tilde v\) is divisible by \(\lambda\), and \(d\tilde v/\lambda\) is the Kummer of the corresponding rational residual point. At moving summands one may use local lifts zero on that summand, since changing the lift adds a boundary divisible by \(\lambda/s\). Thus these subtractions respect the moving equations. The first residual class remains nonzero by restriction. Use any left inverse on the ordinary and \(b_hT\) columns, averaging over the signs on the residual data. This ensures all coefficients used below as classes of H are represented in a fixed complement to \(b_h T\). An alternative for the latter columns is the average of \(\pi Z(F_{v_*})/d_{v_*}\) from §24 over the signed orbit. The first gauge may be taken on ordinary boundary columns from a complement to the residual invariants. On signed components it suffices to repeat both gauges after projection. These gauges do not affect strict representatives at the x-only slots when the class was strict there.

In the old residual problem relaxed at the x-only places, the graph condition is \(I_i=rD_iF_i\) with \(r=t/s\). Set
\[
 B_1(y,y')=\sum_iD_i\beta_i(y(F_i),y'(F_i)).
\]
The local numerical factors are included in \(\beta_i\). This form annihilates X by strictness and \(b_h T\) by reciprocity with \(a_x T\). Indeed the latter has x-only inertia \(u_i T\), mixed normalized Frobenius zero, and no other contribution. On the radical of \(B_1\) choose linear corrections \(y^{[1]}\) in the relaxed old problem with \(I_i=D_i y(F_i)\). These corrections are supplied by the ordinary first reciprocity test when H is the full dual first space, or may be included in the hypotheses. They can be chosen zero on strict X. On \(b_h T\) one may take \(a_x T\). Define on the radical
\[
 B_2(y,y')=\sum_i D_i\beta_i(y^{[1]}(F_i),y'(F_i)).
\]
Changes of correction contribute zero there. Reciprocity on two corrections proves symmetry. The choice on \(b_hT\) and symmetry show descent in both arguments. The signs for the two symmetric forms are respectively \(\delta\) and \(\epsilon\), where \(\epsilon\) denotes the c character. These are the signs of the numerical invariant times respectively one and two changes of graph exponent.

The two c differences of X at fixed \(\delta\) are \(\Delta=\dim T_{++}-\dim T_{-+}\) in the signed geometry of e8-parity, §106. Since H has zero such differences, \(B_2\) cannot be perfect on all of \(H/X\) if \(B_1=0\) and \(\Delta\ne0\). The mixed comparison below avoids this restriction.

### 25.2. Blocks and prescribed forms

Write the four signed spaces of X as
\[
      X_1=(s_0,+),\quad X_2=(-s_0,-),\quad
      X_3=(s_0,-),\quad X_4=(-s_0,+).
\]
Use dual bases for \(C_x\) on the pairs \(1,3\) and \(2,4\), so its forward matrix from \(X_1+X_2\) to \((X_3+X_4)^\vee\) is the identity. The reverse matrix is minus the transpose. The moving form is
\[
       \mathcal R=b_q q^2+b_+ r_1^2+b_- r_2^2,
       \qquad q=F_q|_{X_3},\quad r_i\in X_i^\vee\ (i=1,2),
\]
where a square denotes the tensor square, all three constants are nonzero and \(r_1(q)\ne0\) in the dual coordinates. This is exactly the diagonalization at the coalesced supplementary denominators of multiscale_norm, §12.3.

Write \(n\) for the common smaller size in the two c rows and \(n+k\) for the larger, \(k=|\Delta|\), and \(p=\dim X=4n+2k\). Suppose \(B_1\) on \(H/X\) has rank \(2k\), pairing only the two \(\delta\) components in the c sign opposite to the larger X row. Denote its radical on this quotient by \(V'\), and choose a signed complement \(W'\). Require \(B_2|_{V'}\) perfect. Define
\[
       W=\operatorname{ann}_{X,C_h}(V'),\qquad
       V=\operatorname{ann}_{X,C_h}(W').
\]
Thus \(X=V\oplus W\), with V of size n in each signed component, and W of size k in the two components of the larger row. Use the perfect symmetric forms
\[
 S_V(y,x')=-C_h\big((B_2|_{V'})^{-1} C_h(y,-),x'\big),
 \qquad S_W(y,x')=-C_h\big((B_1|_{W'})^{-1} C_h(y,-),x'\big),
\]
on V and W respectively, extended by zero on the complementary space. They have sign products \(\epsilon,\delta\) respectively. The inverse form notation uses the first variable as the vector. Any common numerical sign change in the comparison can be absorbed in these forms. At the purely linear algebra level these prescriptions can be reversed since \(C_h\) pairs X perfectly with \(H/X\).

### 25.3. Scalar comparisons close to \(3/4\)

Put \(b=B-A>0\). When \(A\ge3b\), the comparison of multiscale_norm, §12.2 still gives (42) there with \(S=S_V\). In particular for \(A=3b\) the left side is \(C_x+c^4S_V\). Here are details valid also for the smaller slopes used next. Through orders up to B in the initial scalar calculation the only x-only graph term needed in the comparison against H at or below A is the leading ratio \(r=T^b/c\) times \(D_i\). Higher corrections to that ratio have order at least \(A+b\) by the tame equation. Mixed Frobenius starts at least at order B, as do the moving inertias. On the old module the character has only h at A and x at B before quadratic terms, which have order at least \(2A>B\).

Suppose \(A\ge2b\). The coefficients strictly below b are in X. Indeed by induction they are unramified at x-only places since all earlier X terms are strict. They belong to H. Test a coefficient at order \(i<b\) against X at order \(A+i<B\). Strictness removes all x-only errors, and \(C_h\) on that H coefficient is zero against X. Thus the coefficient belongs to X. In this statement and below, at a nonintegral valuation use every uniformizer degree in the stated interval. The same induction works with shifts by \(T^A,T^B\) using filtration quotients and their leading units.

Consequently through order strictly less than \(2b\) the cochain is still ordinarily H-valued, since x-only corrections start at least at \(2b\). For \(A\ge3b\) one may alternatively use the graph induction of multiscale_norm, §12.2, now in two stages. Any leading old coefficient at order \(i<A-2b\) has \(B_1=0\) by the first correction. Test the second correction against \(V'\) to put that coefficient in X. Earlier strict terms need no graph correction. The \(W'\) components at order \(A-2b\) are zero by \(B_1\) before order A. At A the \(V'\) component at \(A-2b\) is therefore given by the \(B_2\) equation against \(V'\). The \(W'\) component at b is zero since \(2b<A\), using strictness below b. Testing X at B gives precisely the asserted form. If \(A>3b\) all the H terms at b are already strict X. This also proves the usual continuation of the equality weights down to \(3/4\).

At the endpoint set
\[
       P(c)=\begin{pmatrix}1&c^4 A_1\\ c^4 A_2&1\end{pmatrix}
\]
for the forward matrix of \(C_x+c^4S_V\). The two matrices may now be rectangular. The reverse matrix is \(-P(c)^\top\) with \(c^4\) negated. The same elimination as in multiscale_norm, §12.3 gives, with \(z=c^8\) and \(D=A_1A_2\),
\[
  z_3=
  \frac{c^2\det(1-zD)^2}
  {b_q\big(b_+r_1(\operatorname{adj}(1-zD)q)^2
   -b_-z r_2(A_2\operatorname{adj}(1-zD)q)^2\big)} .             \tag{62}
\]
Here and below c in residue equations means its leading residue. A generic nonzero c suffices, since all the Newton face implications are polynomial identities over an infinite algebraic closure.


## 26. Matching the sign of the excess and setting up the opposite case

Assume the indicated matrices are available. Work first on a balanced part with dimension \(m\) in each sign. For \(m>0\) choose \(D_0\) as multiplication by \(\gamma^{-1}\) on the degree m extension of \(\mathbf F_3\), where \((b_-/b_+)\gamma\) is a multiplicative generator. Thus \(\det(1-zD_0)\) is irreducible of degree m and \((b_-/b_+)\gamma\) is nonsquare. For \(m=0\) omit this block. If \(q_0,r_{10}\) are the respective projected q and \(r_1\), require \(r_{10}(q_0)\ne0\) when \(m>0\). The first summand in the denominator of (62) is then nonzero at every root of \(\det(1-zD_0)\), since the adjugate contraction has degree less than m and nonzero constant term. The nonsquare choice excludes cancellation by the second summand. Terms from a zero block in D are multiples of the same determinant and do not affect this argument.

We use this elementary Newton consequence of multiscale_norm, §11.3. If the generic finite residue value for \(z_3\) on an equality face is \(f(c)\), and h is the maximal positive digit index attaining equality there, the digit-zero and digit-h face polynomials satisfy
\[
                         P_0(c)=P_h(c)(-f(c))^h .
\]
In particular the numerator of \(f(c)\) in lowest terms divides \(P_0\). Any numerator factor with nonzero constant term forces at least its degree in the difference of the largest and smallest s exponents on that face. To continue to smaller \(u=A/B\), compare the **highest** s exponents in this identity. If the degree at infinity of f is d, they differ by \(dh\). Hence the same matching monomials continue equality to the left with new affine weight for 3 having slope d, provided the new inequalities for that weight hold. This is the one-sided version of the finite piecewise-linear argument there. In particular d may be negative.

### 26.1. Excess in the \(s_0\) row

Here \(\dim X_1=\dim X_3=n+k\). Take V and W orthogonal for \(C_x\), with
\[
                    A_1=\binom{D_0}{0},\qquad A_2=(1\ \ 0),
                    \qquad m=n .
\]
On the k-dimensional summand use \(q_1,r_{11}\) with \(r_{11}(q_1)\ne0\) if \(k>0\). The prescribed nonzero \(r_1(q)\) can be split as the sum of two nonzero values when both summands occur. One chooses the basis and projections accordingly. In (62) the numerator supplies at least \(16n\) roots of slope \(3/4\), counting multiplicities. If \(k=0\) this gives total deficit \(4n=p\) by itself. If \(k>0\), the degree at infinity of (62) is two because of the nonzero constant summand \(r_{11}(q_1)\) in the contraction with \((1-zD)^{-1}\).

For \(2/3\le A/B<3/4\), continue \(v_T(\lambda)\ge A+B\). The induction of §25.3 gives X through orders \(<b\). In the comparison at A against \(V'\), all corrections vanish since \(A<3b\), the first possible ramification from the H terms is at \(2b\) and \(B_1\) is zero on \(V'\). Thus the leading term belongs to W. At order b its \(W'\) coefficient is zero if \(2b<A\), by \(B_1\) at \(2b\). When \(2b=A\) it is given by the equation with \(c C_h\) and \(c^{-1}B_1\). Testing at B against W gives
\[
        M_W(y,-)=\frac{\xi}{c}\mathcal R_W(y,-),\qquad
        \xi=\overline{\lambda/T^{A+B}},
\]
with \(M_W=C_x|_W\) except at \(2/3\), where \(M_W=C_x|_W+c^3S_W\). The two moving rows on W are \(q_1,r_{11}\). In the open interval this gives \(z_3\) a nonzero constant times \(c^2\). At \(2/3\) take coordinates with \(q_1,r_{11}\) multiples of the first column and first coordinate row. Choose the forward matrix \(1+c^3 J\), J a cyclic permutation matrix on k letters. The reverse is \(-(1-c^3 J)^\top\). The relevant contraction of either adjugate is constant nonzero, since deleting the first row and column breaks the cycle. Thus
\[
                    z_3=\mathrm{const}\cdot c^2
                        \det(1+c^3J)\det(1-c^3J).
\]
Generic invertibility excludes \(\xi=0\) throughout, which supplies the needed Newton inequalities. The face identity and continuation from \(3/4\) force at least \(6k\) roots of slope \(2/3\). Together these slopes have deficit at least \(4n+2k=p\).

### 26.2. Excess in the row opposite to \(s_0\)

Now suppose \(\dim X_2=\dim X_4=n+k\), with \(0<k\le n\). Choose \(m=n-k\). Write \(X_1=L_0+L_1\) of sizes \(m,k\), and \(X_2=E_0+E_1+E_2\) of sizes \(m,k,k\), with dual coordinates for \(X_3,X_4\). Take
\[
              A_1(e_0,e_1,e_2)=(D_0e_0,e_2),\qquad
              A_2(l_0,l_1)=(l_0,l_1,0).
\]
Then \(D=\operatorname{diag}(D_0,0)\). Here
\[
       W_2=E_1,\quad W_4=E_2^\vee,\quad
       V_2=E_0+E_2,\quad V_4=E_0^\vee+E_1^\vee ,
\]
and \(V_1=X_1,V_3=X_3\). In particular W is **isotropic** for \(C_x\). Both \(V,W\) are defined using the \(C_h\) duality of §25.2. Require \(r_2(A_2(0,q_1))\ne0\), where \(q=(q_0,q_1)\) are the two components in \(L_0+L_1\). This is possible as a change of dual bases with any nonzero \(r_2\). When \(m>0\) use \(r_1(q_0,0)\ne0\) as before.

At \(3/4\), formula (62) gives at least \(16(n-k)\) roots of that slope. The degree at infinity of (62) is now **minus six**, because \(r_2 A_2 (1-zD)^{-1}q\) tends to a nonzero constant. Thus the continuing weight of 3 must be
\[
                         8-6u ,\qquad u=A/B .
\]
The next section proves the scalar inequalities for this new weight, and an endpoint contribution of \(22k\) roots of slope \(8/11\). In particular the two deficits add to \(4(n-k)+6k=p\).


## 27. An endpoint at \(8/11\) for the opposite excess

Continue §26.2. For \(8/11\le A/B<3/4\), let
\[
 b=B-A,\qquad g=3B-4A,\qquad A=3b-g,\qquad B=4b-g.
\]
Thus \(g>0\) and \(b\ge3g\), with equality precisely at \(8/11\). Test an arc with \(v_T(\lambda)\ge A+B+g\) and write \(\xi=\lambda/T^{A+B+g}\). In this section the letter g refers to this weight, independently of the earlier bounds on numbers of generators.

### 27.1. Two rescaled components

Let the L component have \(\alpha=c_{\rm ext}\delta\) sign \(s_0\), thus corresponding to \(X_1+X_2\), and the R component the opposite sign, corresponding to \(X_3+X_4\). The letter R here denotes a component, with the two supplementary places still understood separately. On the scalar cochain project to these components, divide the L component by \(T^g\), and normalize the pair by a common scalar so both are integral and at least one has nonzero leading class. This only requires the projections on characteristic-three jets through order \(B+3g\) before division. The old action is residual in that range and \(\alpha\) fixes the scalar exponents. The sign projections on cohomology followed by the ordinary and divided gauges of §25.1 suffice. In more detail, a lift acting on a finite cochain quotient may be taken of two-power order in the corresponding finite extension by the sign, and one averages with the indicated character. Its square acts by an inner automorphism on cohomology. The remaining representatives differ by boundaries and the gauges remove them. At the very first nonzero residual degree the same statement uses the gauge also on \(b_hT\). The common normalization only multiplies by an integral scalar once the L division has been performed, since initially the summed first class was nonzero. At the split places all these operations use saturated coefficientwise ordinary conditions.

Use \(o(T^d)\) to mean valuation strictly greater than d, measured in the actual coefficient DVR with \(v(T)=1\). After division the important off-diagonal moving factors are
\[
 \begin{array}{c|c|c}
  \text{target component}&\text{moving F of the source}&
          \text{multiplier before the numerical local units}\\ \hline
     L&q\text{ on R}&c^{-1}\xi T^B\\
     R& r_1,r_2\text{ on L}&c^{-1}\xi T^{B+2g}.
 \end{array}                                                     \tag{63}
\]
Indeed the common factor before rescaling is \(\lambda/s\) since the supplementary x powers have order \(\nu B\) and \(\nu\) is large. The signs of the F and I readings on each line are opposite. Higher terms of the denominator, changes by units from group conjugation, and F coboundaries all cause errors of relative order at least A or \(v_T(\lambda)-A\), either of which exceeds \(3g\). This also follows by doing the comparison on the original cochain before projecting, with both scalar exponents fixed by \(\alpha\). The local scalar of a change of frame is \(1+O(T^A)\). On moving inertias the ordinary coboundary vanishes through the required residual range. A divided boundary from T has moving projection divisible by \(\lambda/s\) in its primitive since the old residual projection is zero, so causes no additional leading term.

On mixed places the normalized F starts at order B even with the possible division loss g. The x-only graph has the same leading \(rD_i\), \(r=T^b/c\), as before. The old displacement correction in the equation for I there is a multiple of \((\lambda/s)I\) before rescaling. These estimates suffice to repeat the induction of §25.3 for both components, yielding X through orders \(<b\). The mixed I readings consequently have order at least b, and so the mixed F now have order at least \(B+b>B+2g\). At the x-only places the graph corrections due to old displacement have order at least \(B+b\) as well. Any higher term of the scalar ratio has order at least \(A+b=B\). The scalar action itself has no nonlinear terms through \(B+2g\), since \(2A>B+2g\).

### 27.2. Eliminating the h partners

For either of the normalized components, denote its initial ordinary H coefficients by \(y_V+y_W+u_V+u_W\) in \(V+W+V'+W'\), using any fixed signed representatives. These coefficients are defined through \(b+2g<2b\), as the first graph corrections start only at \(2b\). The terms \(u_V,u_W\) have valuation at least b.

Against \(W'\) through A, the comparison is
\[
           s C_h(y_W,-)+r B_1(u_W,-)=o(T^A).
\]
Indeed a second graph step has order at least \(3b>A\). In particular \(u_W\) has order at least \(A-b=2b-g\). Against \(V'\) through \(A+2g\) the result is
\[
           s C_h(y_V,-)+r^2 B_2(u_V,-)=o(T^{A+2g}).
\]
For this precision the first graph corrections of \(u_V\) give the indicated second form. All contributions through \(B_1\) vanish against \(V'\). The first possible graph corrections from \(u_W\) followed by another graph step are at \(A+b>A+2g\). The third graph step from \(u_V\) is at least \(4b>A+2g\). The h-action on either u also starts at \(A+b\), and terms from x are too late for this comparison. In particular these calculations only use the corrections on the radical of \(B_1\).

At a strict X test through \(B+2g\), the h term uses ordinary H coefficients only through \(b+2g<2b\), and the x term uses strict X coefficients through \(2g<b\). Thus there is no mixed term from the first graph lift. Dividing by \(T^B\), substitution of the two preceding equations contributes
\[
             c^4 T^{-g}S_V y_V\pmod {o(T^g)}
           \quad\text{and}\quad
             c^3 T^{b-g}S_W y_W\pmod {o(T^{2g})}
\]
in the V and W tests respectively. The second accuracy uses \(b-g\ge2g\).

### 27.3. Weighted matrix calculation

Use \(C_{PQ}\) for the block of \(C_x\) from Q to \(P^\vee\), and \(S=S_V|_V\). Denote the V and W coefficients of the two components by \(v_L,w_L,v_R,w_R\). Put \(r_*=r_2|_{W_2}\). By (63), and \(C_{WW}=0\), the equations are
\[
\begin{aligned}
 (c^4T^{-g}S+C_{VV})v_L+C_{VW}w_L
                 &=c^{-1}\xi b_q q(v_R)q+o(T^g),\\
 (c^4T^{-g}S+C_{VV})v_R+C_{VW}w_R&=o(T^g),\\
 C_{WV}v_L+c^3T^{b-g}S_W w_L&=o(T^{2g}),\\
 C_{WV}v_R+c^3T^{b-g}S_W w_R
                 &=c^{-1}\xi b_-T^{2g}r_*(w_L)r_*+o(T^{2g}).
\end{aligned}                                                     \tag{64}
\]
In the last equation one first sees the full L reading of \(r_2\). Each v has order at least g by the first two equations and invertibility of S, justifying the replacement by the W reading. The \(r_1\) row is supported only on V.

Set
\[
 D_* = C_{WV}S^{-1} C_{VV}S^{-1} C_{VW},\qquad
 q_*=-q S^{-1} C_{VW}.
\]
The term \(C_{WV}S^{-1} C_{VW}\) is zero since one \(S^{-1}\) changes the c sign, whereas W has only one c sign. The matrix \(D_*\) is skew and \(C_{WV}S^{-1}q=q_*^\top\) in row coordinates. The choice of §26.2 gives \(D_*\) an invertible forward block from \(W_2\) to \(W_4^\vee\), and \(r_*((D_*^{\rm forward})^{-1}q_*)\ne0\). Indeed \(S^{-1} C_{VW}\) sends the \(E_1\) and \(E_2^\vee\) blocks to \(L_1\) and its dual up to signs, and \(C_{VV}\) pairs those last two spaces perfectly.

Expand the inverse in the first two equations through the second term
\[
   (c^4T^{-g}S+C_{VV})^{-1}
       =c^{-4}T^g S^{-1}-c^{-8}T^{2g} S^{-1}C_{VV}S^{-1}+o(T^{2g}).
\]
Then \(q(v_R)=c^{-4}T^g q_*(w_R)+o(T^g)\). Substitution in the last two equations of (64), division by \(c^{-8}T^{2g}\), and reduction give
\[
 \begin{aligned}
      M a&=-c^{-1}\bar\xi b_q q_*(d)q_*,\\
      M d&= c^7\bar\xi b_- r_*(a) r_* ,
 \end{aligned}                                                    \tag{65}
\]
where \(a,d\) are the residues of \(w_L,w_R\), the blocks of M are used in their respective directions, and
\[
       M=D_* \quad (b>3g),\qquad
       M=D_*+c^{11} S_W \quad (b=3g).
\]
The sign of the first scalar in (65) may equivalently be absorbed in \(b_q\). At least one of a,d is nonzero since both v terms have positive order.

Choose bases with \(D_*^{\rm forward}=1\) and \(q_*,r_*\) multiples of the first coordinate vector and row. Program \(S_W\) with forward block the cyclic permutation J on k letters. Thus at equality the two matrices are \(1+c^{11}J\) and \(-(1-c^{11}J)^\top\). Generic invertibility forces \(\bar\xi\ne0\). The same constant adjugate contractions as in §26.1 give
\[
 z_3=-\bar\xi^2=\mathrm{const}\cdot c^{-6}
 \begin{cases}
       1&8/11<A/B<3/4,\\
       \det(1+c^{11}J)\det(1-c^{11}J)&A/B=8/11 .
 \end{cases}                                                     \tag{66}
\]
This proves the upper bound \(v_T(\lambda)\le4B-3A\) on every tested arc. It supplies the Newton inequalities and the continuation from §26.2 to the endpoint, where the numerator with nonzero constant term has degree \(22k\).

### 27.4. What is proved by the count

Combining (62), (66) and §26.1 proves the conditional lower bound p for the sum of \(1-v_t(N)\) over h-dominant branches with multiplicity. On such branches use the cochain lattice of §24. For a two-letter h quotient of its first reduction the leading class lies in H and the comparison against X has no x-only contribution by strictness. Every moving inertia is zero. Thus its leading class is in \(X^{\perp_{C_h}}=X\). The two gauges of §24 show independence of these leading classes, so the rank of the reduction of N is at most p. The elementary-divisor argument of multiscale_norm, §12.4 now yields equality and \(tN^{-1}J\subset J\). This extends that equality calculation to the stated nonzero T inputs. It allows other slopes at or above one, including exact supplementary resonances. It is not yet a contradiction.


## 28. Sign changes at the invariant axis

This addresses additional moving lines unramified in x of h exponent \(\nu=3^j\), with the original supplementary pair split in h of x exponent \(\pm\nu\). Write \(R=O[[t]]\) and \(k=O/\lambda\). The involution \(\alpha\) fixes t and the h operator, and conjugates \(\lambda\) to \(-\lambda\).

### 28.1. A measure of the defect

For a finite torsion-free R module M let \(F=M^{**}\), free over R, and \(D=F/M\) of finite length. For an initial module with torsion take its torsion-free quotient before making these comparisons. Let \(A_\lambda\) be the image of \(M/\lambda\) in \(F/\lambda\), and \(A_t\) the image of \(M/t\) in \(F/t\). These are respectively the \(k[[t]]\)-free and O-free quotients of the two reductions. The signs on \(A_\lambda[1/t]\) are the residual signs in \(F/\lambda\), since \(D/\lambda D\) has finite length. The signs on \(A_t/\lambda A_t\) need not be those of \(F/(\lambda,t)\).

A diagonalization of \(A_t\subset F/t\) can use signed bases, matching a sign \(\epsilon_i\) in \(F/(\lambda,t)\) with \((-1)^{d_i}\epsilon_i\) in \(A_t/\lambda A_t\), where \(d_i\) is the corresponding elementary-divisor exponent. Indeed take a minimum valuation vector of the sublattice. One of its signed projections attains that valuation. Dividing by its power of \(\lambda\) gives a primitive signed vector of the ambient lattice. Extend to a signed basis by lifting residue vectors with the averaging idempotents, subtract the chosen sublattice vector with integral coefficients and repeat on the complement. On \(A_\lambda\) the same argument gives no sign change since t is fixed. A decrease by h in the negative count therefore costs at least h in \(\ell_O(D/tD)\).


There is a stronger cost for moving Frobenii. Suppose \(A_\lambda\) has rank r and the span of a family of F-readings has cokernel of length at most c there, possibly after taking all their h translates. Suppose each satisfies a tame identity on M of the form
\[
                     \lambda F_i=\Delta_i I_i,\qquad
                     \Delta_i\in(t^\nu,\lambda^2).
\]
Include local numerical units in the readings. Then
\[
                          \dim_k(D/\lambda D)\ \ge\ \nu r-c .    \tag{67}
\]
In F, reduction modulo \(t^\nu\) followed by cancellation of \(\lambda\) shows \(F_i\in t^\nu F+\lambda F\). The same holds for its translates if the h operator preserves M, since its extension preserves F. Comparing with \(F/(\lambda,t^\nu)\), of dimension \(\nu r\), proves (67). The bound also applies to one residual signed subspace by projection.

### 28.2. A module with the full defect and exact local equations

The quadratic size in (67) is possible in the local algebra. Let
\[
       \Delta_R=(1+t)^\nu A_R-1,\qquad
       \Delta_{q'}=(1+s)^\nu A_{q'}-1,\qquad
       B=R[s]/(\Delta_{q'}+\Delta_R)
\]
where \(A_R,A_{q'}\in1+3\mathbf Z_3\), and s acts as the invariant displacement. B is free of rank \(\nu\) over R. Use an ambient frame e of negative sign, with \(\alpha\) acting by coefficient conjugation and fixing s, and put
\[
 M=(\Delta_R,\lambda)B e,\quad
 I_R=\lambda e,\quad I_{q'}=-\lambda e,\quad
 F_R=\Delta_R e,\quad F_{q'}=-\Delta_{q'} e .
\]


Both tame equations \(\Delta I=\lambda F\) hold exactly, \(F_R=F_{q'}\), and h translates of the readings generate M. The double dual is \(B e\) and its quotient by M has dimension \(\nu^2\) over k, since \(\Delta_R\bmod\lambda=t^\nu\). The full generic residual rank \(\nu\) has negative sign. The t specialization modulo its O-torsion is \(\lambda(B/t)e\), hence all \(\nu\) dimensions now have positive sign after reduction. Before dropping the O-torsion there are \(\nu\) additional negative directions. The conjugate copy with \(1+t\) replaced by its inverse allows a second involution exchanging the two copies.

This is a test of the lattice, generation and local tame equations only. It does not impose the global first obstruction or any arithmetic point realization. A count on the free specialization cannot bound the generic sign count on these hypotheses alone.

### 28.3. A borderline vertical chain

There is another sharp case at the level of the invariant operator. Over O take a positive chain P of length \(\nu+1\), a negative chain Q of length two and define the operator N by successive shifts and
\[
                 N^{\nu+1}P=\lambda Q,\qquad N^2 Q=\lambda P .
\]
The signs are consistent with conjugation of \(\lambda\). This gives \(N^{\nu+3}=\lambda^2\) and characteristic polynomial \(s^{\nu+3}-\lambda^2\), since one generator is cyclic after inverting \(\lambda\). Thus the valuation \(v_\lambda(s)=2/(\nu+3)\) is compatible with a negative count of just two and the residual bounds \(N I_q=0,\ N^\nu I_{q'}=0\) for \(I_q=NQ,\ I_{q'}=NP\). The first Frobenius readings \(P,Q\) are obtained by the respective divided relations \(NI_q/\lambda,\ N^\nu I_{q'}/\lambda\). This calculation uses the leading terms only and is separate from §28.2.


## 29. Opposite rational ranks on the quaternionic companion

Here the frame pencil of §§1–5 is defined over \(k_0\), with \(k=k_0(\mu_3)\) quadratic and \(c\) the nontrivial automorphism. The quaternionic operator is \(\widetilde u\), and \(\lambda_0=\widetilde u-\widetilde u^2\). The rational Hamilton quaternion action on \(B_0\) has coefficients over k. Let \(\chi:G_k\to\mathbf F_3\) be **invariant** under c, including \(\chi=0\). Twist \(B_0\) by \(\widetilde u^\chi\), obtaining \(B_{0,\chi}\).

### 29.1. A rational operator

Identify the conjugate frame curve by negating the second label, the change by \(r=\operatorname{diag}(1,-1)\). Conjugation on the deck group sends \(u\) to its inverse and acts on Q by the corresponding automorphism. Use \(\widetilde u=(-1+I+J_0+K)/2\) with the orientation of the quaternion units chosen accordingly. This is the unique order-three lift inducing its cyclic permutation. Thus conjugation sends \(I+J_0+K\) to its negative. It is a signed permutation with all three signs negative, and has determinant one on the pure quaternions by preservation of quaternion multiplication. Its permutation is therefore a transposition. Relabel cyclically to make it exchange \(I,J_0\). The action is conjugation by
\[
                  \gamma=I-J_0,\qquad \gamma^2=-2,\qquad c(\gamma)=\gamma.
\]
The operators needed on three-primary lattices are integral since their denominators are prime to three.


Choose a lift of c with \(\chi(c^2)=0\), possible by modifying the lift by an element of \(G_k\) since two is invertible on the image of \(\chi\). Conjugation carries the twist to the opposite twist. Multiplication by \(\gamma\) carries it back, since it too inverts \(\widetilde u\). Consequently on \(B_{0,\chi}(k)\otimes\mathbf Q\) the operator
\[
                  D=\gamma c,\qquad D^2=-2,\qquad D\lambda_0=\lambda_0D
\]
is linear over \(E=\mathbf Q(\sqrt{-3})\). The square uses \(\chi(c^2)=0\). The same assertion holds on the dual, using the contragredient action for the quaternion units. As \(X^2+2\) is irreducible over E, the rational E-rank is even.

At three fix \(d\in\mathbf Z_3^\times\) with \(d^2=-2\). The idempotents \((1\pm D/d)/2\) split the completed free point lattice as a sum of two free \(\mathbf Z_3[\lambda_0]\)-lattices of **equal** rank. Indeed D on the rational E-space makes it a vector space over \(E(\sqrt{-2})\), and this quadratic extension splits into the two local factors. In particular the two residual dimensions of genuine first Kummers agree after dividing out torsion Kummers. These are the signs of \(D/d\), compatible with the c signs on the multiplicity space up to the choice of d. One way to see the latter is to use the order-two lift \(\gamma/d\) on V in the tensor description of §2. After removal of that lift the action commutes with the full matrix algebra on V. Thus \(\gamma c/d\) acts on the multiplicity space by its remaining involution.


### 29.2. The untwisted frame obstruction as a sum of two genuine groups

Use the original polarization \(\psi:B_0\to B_0^\vee\) from J, ignoring prime-to-three factors as in §2. Let
\[
           \mathcal K_A=\delta_\lambda A(k),\qquad
           \mathcal K_0=\operatorname{pr}_M
                         \delta_{\lambda_0^\vee}B_0^\vee(k)
                     \ \subset H^1(k,M),
\]
where the second projection is \(S^\#/3S^\#\to S^\#/S=M\). Signs and the common scalar for the discriminant identification are immaterial to the subgroups. In this paragraph there is **no** cubic twist. Then
\[
  i_*(\eta)=0\text{ in }H^1(k,J)
          \quad\Longleftrightarrow\quad
                      \eta\in\mathcal K_A+\mathcal K_0 .           \tag{68}
\]
Likewise the image in \(H^1(k,B_0)\) of the fixed-line copy of \(\eta\) in (4) vanishes precisely when \(\eta\in\mathcal K_0\).

Indeed write \(D=(V/3V)\otimes M\) for the common intersection at three. In \(H^1(k,D)\) the kernel of passage to \(H^1(k,B_0)\) is the Kummer image for \(B_0\to B_0/D\), or \(\psi\) at three. This image is
\[
                            (V/3V)\otimes \mathcal K_0.
\]
To check it, identify the target Tate lattice with \(V\otimes S^\#\). Integral Kummer on this target followed by reduction modulo \(V\otimes S\) gives the indicated isogeny Kummer. Projection to \(V/\lambda_0 V\) gives exactly the projection of the first \(\lambda_0^\vee\) Kummer modulo S in the definition of \(\mathcal K_0\).


Stability under the quaternion order and its dual gives the full matrix algebra on \(V/3V\), so one nonzero coordinate projection determines the whole subgroup. The same proof on \(B_1\) gives kernel \((V/3V)\otimes\mathcal K_A\). Here one can also take the two copies of A given, at three, by a basis of quaternionic matrix units applied to (1). More precisely projection to a single V coordinate of (1) is either the identity on \(K_0\) or the unit \(-c^2\) of the lattice notation of §2. Applying the matrix units to the identity coordinate gives an isogeny \(A^2\to B_1\) of degree prime to three. Its restriction identifies the two copies of M with D. This verifies that the kernel on this side uses actual A points.

The kernel of \(B_0\times B_1\to J\) at three is the anti-diagonal D. Thus for \(l\) a nonzero vector of the fixed line of \(\widetilde u\) in \(V/3V\), the class \((0,l\otimes\eta)\) maps to zero precisely when \(l\otimes\eta\) belongs to the sum of the two kernels computed above. Projection along l gives (68). No injectivity of the maps on first cohomology of the intersection is required.

In particular a nonzero residual frame obstruction and a vanishing obstruction with \(\mathcal K_0=0\) are different cases. In the latter case the untwisted mark is already genuine. The equal rank conclusion in §29.1 applies to the full free point lattices, not automatically to their singular reductions via \(\operatorname{pr}_M\).


## 30. A single middle mark without a prescribed top

There is a variant of §16 requiring only one old pencil, with **no top class among its inputs**. It uses a different twist of the cyclic Jacobian and one more local test. In particular the compulsory middle mark now comes directly from a connected old subvariety. The obstruction in §18.1 does not apply to its scalar derivative.

Use the original \(A/k\), with \(\mu_3\subset k\), full independent label group \(S_3\), \(M,W,U_0=W^\perp\) and \(R=M/U_0\) of §7. Require full first linear image on the residual kernel and the geometric residual form of §7.1. Suppose the mark \(\eta\) has a locally Kummer lift \(x_2\) in \(A[\lambda^2]\). No affine third letter is needed for this section. The signed version uses the original input over \(k_0\) before adjoining \(\mu_3\), with the independent label action over k and the signed comparison of §9.5.

Then there is a polarized Z of dimension 21 with polarization degree prime to three and no rational primary torsion on either side. Put \(A'=A/U_0\), with first quotient map \(\pi:A\to A'\). It embeds as a connected subvariety of Z. After arranging \(\lambda x_2\) literally in \(U_0\), the class
\[
              z_m=\operatorname{incl}_*\,\pi_* x_2
                          \in\operatorname{Sel}_\lambda(Z/k)          \tag{69}
\]
has zero top and satisfies
\[
         z_m\text{ genuine on }Z
                      \quad\Longrightarrow\quad
         \eta\text{ genuine on }A .                               \tag{70}
\]
This implication survives extension of the testing field by any degree prime to three, by trace. The proof will in fact work on all first classes of \(A'\) at once.


### 30.1. The scalar twist at one inert label prime

Keep the monic cubic f with roots \(\alpha_i\) giving the labels and use a monic polynomial g of degree twelve. Replace the curve of §14 by
\[
                              y^3=d f(x)g(x),
                  \qquad d\in k^\times .
\]
In the signed version all defining coefficients are over \(k_0\). Denote its Jacobian by Y. Formula (38), the residual pairing and the label embedding of W are unchanged. On the splitting field the matrix of §14.1 becomes
\[
                          \varepsilon_0(A-\log d\,1_V).
\]
Indeed the leading unit at \(P_i\) of \(x-\theta_i\) with respect to \(y^3\) now has additional factor \(d^{-1}\). In the evaluation on two degree-zero divisors supported on the branch points this subtracts \(\log d\) times the dot product. Equivalently this is the scalar character of the deck twist. The first quotient in (39) therefore becomes
\[
                (s_Y)_i=\varepsilon_0
                      (\log\Delta-\log d-\log g(\alpha_i)).       \tag{71}
\]
Only \(s_Y=s_A\) is required. The \(y_Y\) reading and the two extra points of (40) are omitted.

Let \(\mathcal S\subset H^1(k,W)\) be the finite space of §16.1 for the original pencil. Enlarge its finite ramification set if desired before starting. We will arrange
\[
       a\in\mathcal S,\quad a|_{V_Y}\in\operatorname{Sel}_\lambda(Y/k)
                        \quad\Longrightarrow\quad a=0 ,          \tag{72}
\]
where \(a|_{V_Y}\) denotes the image by \(W\hookrightarrow V_Y\). Use the label-split detection places of §16.1. In addition choose a sufficiently large good prime p, off the ramification set, at which the three labels form a single unramified Frobenius orbit. Use Chebotarev over k with the independent labels. In the signed version take p split over the cyclotomic quadratic, and impose the indicated local conditions on the underlying place of \(k_0\). Use integral f with discriminant unit at every selected place, excluding the finitely many exceptions.


Take d a local cube at the old detection places and of valuation two at p, by weak approximation. By (71) and the class comparison of §14.2, the condition on g is
\[
                      g(\alpha)=b_* t_\alpha^3
\]
for a fixed representative \(b_*\) in the label cubic field and a variable \(t_\alpha\) in its multiplicative group. At p this representative has valuation one modulo three. In fact \(\Delta\) is a unit, \(s_A\) is unramified by good reduction and \(-v_p(d)\equiv1\). Adjust its valuation to one there by a cube. At the old detection places its class is the old class of (40) with unramified values.

Locally at p choose all roots unramified and permuted by Frobenius in triples. For the first triple of g use
\[
                  \beta_i=\alpha_i+\varpi a_i\quad(1\le i\le3)
\]
for conjugate units \(a_i\) in the unramified cubic and a ground uniformizer \(\varpi\). Take the other nine roots in three further orbits of exact residue degree three with different reductions and disjoint from the original three residues. Such choices exist for large residue size. The reduction of \(g(\alpha_1)/\varpi\) is then a fixed nonzero factor times \(\bar a_1\). Varying the latter realizes the required unit class, and the other two values follow by conjugation. Hensel's lemma therefore supplies \(t_\alpha\) locally. At the split detection places the clusters of §15.2 still realize the required classes. With no a or b constraints, one needs only three clusters of four, each around an \(\alpha_i\), and three remaining separated roots. Inside each cluster the product of the three distinct nonzero first deviations can have any prescribed unit class, since for large residue size two factors can be fixed and the third can avoid them within its class.

These are open conditions on the interpolation variety. This variety is rational by ordinary monic division by f after specifying the remainder at \(\alpha\). The geometric permutation group of g is still \(S_{12}\), independently of all the old finite data. For example the full-root permutation extension over the unrestricted monic polynomial space has group \(S_{12}\) geometrically. After adjoining the three cube roots of the prescribed values over the geometric field, the intersection is trivial since \(S_{12}\) has no nontrivial abelian three-quotient. Thus Hilbert specialization with these approximations preserves the label permutations and any required old finite data. As in §14.2, change the isotropic section to make the equality of \(s_Y,s_A\) literal.



### 30.2. Checking the unramified Kummer test

At p choose tame I with \(\log\varpi(I)=1\). The residual action on \(V_Y\) is unramified. The first inertia displacement \(F_I\) is invertible. Indeed the only nonzero off-diagonal entries of \(A(I)\) are the symmetric paired entries for \(\{\alpha_i,\beta_i\}\), with value one. On the pair difference lines the eigenvalue is \(-2\), and on the simultaneous complement it is zero. After subtracting \(v_p(d)=2\) the two eigenvalues are \(-4,-2\), both units modulo three. This holds also on the indicated augmentation subquotient. On \(W\times W\) the form is zero since all three diagonal entries on the first labels are \(-1-2=0\bmod3\). This is why the new test is compatible with the old gluing condition.

Every unramified first local Kummer class at p is zero. Indeed take its lift to a second Kummer cocycle \(z_2\) and write \(z_2(I)=\lambda w\) on the two-digit module. On the residual space let F denote the Frobenius action. The tame relation for a Frobenius \(\phi\) gives
\[
                 F_I z_1(\phi)=(F-1)w .
\]
Here the two-digit module is killed by three, the residue cardinality is one modulo three, and wild inertia is trivial on the second action and on this cocycle. For the last assertion the residual action is unramified, and the kernels on one further linear and affine digit are three-groups. Also \(F_I\) commutes with F by the same tame relation. Invertibility therefore gives \(z_1(\phi)\in(F-1)V_Y\), as asserted.

In contrast \(\eta(\phi)=(F-1)e_1\) on the fifteen labels is nonzero in \(V_Y/(F-1)V_Y\). If it vanished, a vector v of coordinate sum zero would satisfy
\[
                          (F-1)(e_1-v)=a{\bf1}
\]
for some a. The three entries of \(e_1-v\) on each Frobenius triple would be \(b,b+a,b+2a\) in some cyclic ordering and would sum to zero. This contradicts total sum one. By the split detection places of §15.2 any a in (72) is a multiple of the label mark, as in (45). The test just proved kills that last multiple. This proves (72).


### 30.3. Transfer of any genuine first class in the old subvariety

Apply (46) for one old factor, \(d_1=1,e=-1\), using (71). The polarization and torsion calculations of §16.2 require only the linear equality. They apply unchanged, giving the stated Z. Let \(T_{\rm lo}\) be the inverse image of \(U_0\) in \(T=T_3 A\), so \(T_3A'=\lambda^{-1}T_{\rm lo}\). The intersection of L with the old rational summand is \(\lambda T_{\rm lo}\). Under the quotient map \(\lambda^2\) this identifies \(A'\) with the corresponding connected subvariety. In fact the kernel on the old factor of the quotient defined by \(L/3T_*\) is exactly \(U_0\subset A[\lambda]\). The map \(p:A'\to A\), with \(p\pi=\lambda\), on first kernels is
\[
              T_{\rm lo}/\lambda T_{\rm lo}\longrightarrow U_0
                                      \hookrightarrow M .
\]
Inclusion on first kernels sends v in the source to \((\lambda v,0)\bmod\lambda L\).

For every \(b\in\operatorname{Sel}_{\lambda}(A'/k)\),
\[
        \operatorname{incl}_* b\text{ genuine on }Z
                    \quad\Longrightarrow\quad
                         p_* b\text{ genuine on }A .             \tag{73}
\]
Indeed choose a first division of the proposed Z point giving literally the displayed first cocycle for b. Its projections to A and Y are rational since that cocycle has zero top. The second division now gives first Kummer cocycles on A and Y, respectively, of the form
\[
                               p_* b+a,\qquad a
                              \quad(a\in Z^1(k,W)).             \tag{74}
\]
To check the ambiguity explicitly, the two-digit representative has form
\((\lambda v,0)+\lambda l\) modulo \(\lambda^2L\) for a cochain l in L. Divide both projected entries by \(\lambda\) and reduce in the original factors. Their adjustment is the common top of l in W. Since the Y entry is a cocycle and W embeds in \(V_Y\), the adjustment is a W cocycle. This is the diagonal correction before any coboundaries are discarded.


The first class \(p_* b\) is locally Kummer on A by functoriality. Hence so is the difference a on A. In particular a belongs to \(\mathcal S\) since at good unramified places away from three its inertia vanishes already in W. By (72) and the second class of (74), a is zero in cohomology. The first class in (74) proves (73).

Finally choose a geometric surface line \(\ell\) and change \(x_2\) by the coboundary of a lift of \(E_1-\ell\) so that its reduction is literally \(g\ell-\ell\in U_0\). This makes \(\pi_*x_2\) a first class on \(A'\) lifting \(\eta\). It is locally Kummer: for a local division \(D\) with \(\lambda^2 D\) rational representing \(x_2\), the differences of \(\pi D\) are killed by \(\lambda\), so \(\lambda\pi D\) is rational. Thus (73) proves (70). On the chosen representative K of §18.1 vanishes literally, since K acts through the common top.

Equation (73) does not claim that the class b is itself genuine on \(A'\). In particular the construction retains the original three-primary problem. For an all-strict perfect scalar test, the obstruction of §19 to using only auxiliary moving lines still has to be considered.


## 31. A private old moving line after gluing

The following complements §30. The point is to make one numerical comparison on the old subvariety itself. A single ordinary contact of the old pencil will generally be lost in the gluing. Two suitable simultaneous contacts give one surviving line.

### 31.1. Local old input

Take a pair of distinct intersecting geometric lines \(\ell,\ell'\) on X meeting at a non-Eckardt point p. The construction certainly applies at sufficiently large primes split on the surface lines, chosen **before** the projective movement of the old axis. One can find such a pair geometrically. Indeed fix a line and use the degree-two map to the pencil of planes through it given by the intersection with the residual conic. There are five distinct tritangent planes through the line. At most two can have coincident intersections by the degree-two ramification formula. Either intersection in one of the remaining planes works.

Choose a general axis through p, transverse to X with other intersections distinct and off all surface lines. In this pencil the planes containing \(\ell,\ell'\) respectively are different and give two transverse line-plus-conic sections. These are open conditions. In detail a general direction through p gives a general member of either conic bundle pencil, and avoids the unique plane spanned by both lines. Other reducible sections would need the axis to meet one of the remaining lines. Ordinary simple singular sections suffice elsewhere. To see their generality, the pencil is a general line in the plane of planes through p. Away from planes tangent at p the two-dimensional system has independent value variation at every prospective singular point, since its only base point is p. In characteristic zero the polar curve of singular points and the Gauss map show that nonordinary tangencies are avoided provided no curve of parabolic points has tangent planes all containing p.


Here this last issue can be checked directly. Use \(p=[1:0:0:0]\) and write the cubic in the remaining coordinates \(U,V,W\) as
\[
                     X_0^2 W+X_0 Q_2(U,V,W)+Q_3(U,V,W).
\]
Its tangent plane at p is \(W=0\), and the only lines through p are \(\ell,\ell'\). Off \(W=0\), projection from p is the double cover branched along \(Q_2^2-4WQ_3=0\), smooth in this open by smoothness of X. A tangent plane through p at a point over this open is the pullback of a tangent line to the branch curve. A contact of order two gives an ordinary node. Components of the branch curve meeting this open cannot be lines, since that would give a tangent plane tangent along a curve, impossible for the finite Gauss map of a smooth hypersurface. Thus higher contacts occur at only finitely many points, by the ordinary flex criterion in characteristic zero. On \(W=0\) singular points different from p for a plane through p can only lie on \(\ell,\ell'\), since \(Q_2=Q_3=0\) at their projected directions there. These give just the two line incidences already treated. Any section singular at two distinct points is reducible. This proves the asserted ordinary open.

In the ordered axis space the two boundary equations are the two line incidences of the first label. They meet transversely since that label varies smoothly on X and \(\ell,\ell'\) have independent tangent directions. There is no further boundary through the general point in this construction. Take both local parameters of valuation one. By the local input of [e8_lattice_audit, §6.1](e8_lattice_audit.md), the two old moving lines are orthogonal with residual roots
\[
                    r=\ell-E_1,\qquad r'=\ell'-E_1 .
\]
Each has norm one modulo three and their mutual pairing is zero. Both inertia rotations have the same primitive cubic multiplier.


One can check simultaneous use of the two meridians on the smooth parameter space by adjoining cube roots of both normal parameters at the crossing. The meridians commute, since this is a normal crossing, and the rational moving lines are distinct by their reductions. Each is fixed by the other's meridian, so they are orthogonal also integrally. After the base change the Tate action is unramified in codimension one. Purity for each finite torsion torsor gives the simultaneous comparison on the transverse trait. For specialization at sufficiently large residue characteristics, use the two separated singular parameter discs and the same cubic rescaling in each disc as in the cited §6.1. Equivalently, the local potential good model is obtained by attaching the two elliptic components there to the complementary normalization. The nodes of attachment are separating on the anti-parts, so the Jacobian anti-part acquires good reduction. This uses the simple line-plus-conic contacts at two different parameters.

For the following local calculation take all line and label data split and residue cardinality congruent to one modulo three. One can require Frobenius to have the same scalar on the two old moving directions by changing the unit parts of the two transverse parameters. Indeed the two elliptic components have the same cubic orientation and are forms of the same elliptic curve with cubic action, given by a cube root of a quadratic polynomial with two simple roots. Over the algebraic closure of the residue field the curves with the indicated action are isomorphic by affine change and scaling, respecting the point at infinity. Their Frobenius scalars therefore differ by a unit of order dividing six, using the automorphisms of this elliptic curve with its origin in characteristic greater than three. The ratio reduces to one by splitting, so is cubic. Changing the Kummer class of the unit of just one local parameter multiplies its Frobenius on that component by either chosen cubic multiplier since the meridian is primitive. The other component is unchanged.


For clarity on spreading the inertia argument, take the local parameter chart over a ring of integers away from finitely many primes, with the two boundary equations part of a smooth coordinate system. On its cubic-root chart the vertical generic point is in the ordinary abelian-scheme locus. The other codimension-one points needing extension are the two horizontal divisors just treated. Purity on the regular chart applies separately to every finite torsion level with the same removed primes. Thus the integral inertia statement needs no bound growing with the Tate level.

### 31.2. The residual line surviving on Z

Use the old local input just described, with first label at the intersection and the other labels distinct. In §30 impose that d be a local cube here. In (71), choose \(\alpha_i\) with distinct residues. The class of \(g(\alpha_i)\) prescribed by \(s_A\) has valuation zero modulo three for \(i\ne1\) and nonzero for \(i=1\). In fact each of the two old roots has restriction to W a common nonzero multiple of the first coordinate. Their two forms add to twice its square times a common unit. In the diagonal description this gives just the first diagonal entry, by injectivity of the three diagonal entries as forms on W. The equality of the two meridian orientations is needed here.

Consequently at this place the new g can be made to have precisely one root \(\beta\) near \(\alpha_1\), of distance valuation one or two as prescribed, with all others separated. To see the available unit choices, take eleven separated roots with residues away from the \(\alpha_i\). Retain one of those eleven residues as a variable. The two required cubic classes at \(\alpha_2,\alpha_3\) are prescribed simultaneously by varying that one residue, using the two linear-factor character sum of §15.2 for sufficiently large residue field. The leading unit of \(\beta-\alpha_1\) now gives the remaining class independently. This realizes the local interpolation constraint and gives one new moving line with root \(n=\beta-\alpha_1\) in branch-vector notation. The local inertia is cubic with nontrivial scalar on that line by the rescaling in §15.3 applied to two ordered roots separating to order one or two. No match of its full multiplier with that of an individual old root is assumed.


Choose integral unit generators \(\tilde r,\tilde r'\) of the old moving lines reducing to the indicated roots. Use the line generated by \(d_0=\tilde r-\tilde r'\) and its orthogonal complement inside their sum, generated by \(m_0\) reducing to \(r+r'\). These are integral direct summands since the difference has unit norm. Both lines are stable by the scalar inertia and the common old Frobenius. The line of \(d_0\) is orthogonal to W modulo \(\lambda\), and has
\[
            \operatorname{pr}_{d_0} L=L\cap E_\lambda d_0
                                =\lambda O d_0 ,                 \tag{75}
\]
where \(E_\lambda=\operatorname{Frac}(O)\). The containment follows from the top, and the reverse by the lower equation (46). Thus it is an integral orthogonal summand on Z as well. After the division of the product polarization by three the restriction on (75) has unit discriminant. This is a moving line supported on the old factor in the subvariety \(A'\), with nontrivial cubic inertia and trivial residual action.

Remove (75) from L and write \(L'\) for the orthogonal remainder. In the product of the remaining two moving lines use the lattice \(P=O m_0+O\tilde n\). Let \(P^+\) be the projection of \(L'\) to their rational span, and \(P^-\) the intersection. Then
\[
                   [P:P^+]=3,\qquad [P:P^-]=3^3 .
\]
Indeed the top projects to a single line, both coordinates being nonzero multiples of the first coordinate of W. Every pair of terms of order at least one can be projected from \(L'\), since the good old complement maps onto \(W^*\) modulo \(\lambda\). This last surjectivity is dual to the fact that W misses the span of the two old roots, by independence of the two intersecting lines in the Picard coordinates modulo three. Explicitly a dependence modulo the fibre relation would express a combination of \(\ell,\ell'\) as a multiple of the hyperplane class, which is impossible. The degree would force opposite coefficients, and the line difference has square \(-4\), whereas the hyperplane has square zero modulo three.



For the intersection the top is zero, and on \(\lambda P\) equation (46) removes one residue dimension because both roots read nontrivially on W, with proportional readings. This gives the second index. With I a tame inertia generator, both multipliers on the remaining rational moving span have displacement valuation one. It follows by containment and index that
\[
                          (I-1)L'=P^- .                         \tag{76}
\]
In particular the ordinary condition on the complement of (75) is exactly the unramified one at the first kernel, even though residual inertia there need not be trivial. To see this, any local integral Kummer cocycle is a rational coboundary away from three. On this complement its inertia value belongs to \(P^-\), so by (76) subtract an integral coboundary to make it zero. The result is unramified. The standard first Kummer dimension and unramified dimension are both the dimension of the local residual fixed space, by the finite kernel-cokernel equality on the primary point group and on inertia invariants under Frobenius. The same equality holds independently on the two summands since their full Tate lattices split at this place. This proves equality of local conditions.

Thus in the calculation of the first formal comparison a surviving line can be taken in the old factor, escaping the auxiliary-only restriction of §19. The proof here treats the split local configuration. It does not assign the signs of global mobile tests at inert primes.


## 32. One old pencil and a signed permutation of three copies

There is a simpler construction than §30. It uses only one old abelian variety, its restriction of scalars from a cubic field and a quadratic twist. No auxiliary Jacobian or matching displacement of two different pencils is necessary. The vanishing of the ambiguity in (74) now follows already from lifting a finite module cocycle.

Keep the one-pencil input of §30. On the old kernel write \(W\subset M,\ U_0=W^\perp,\ R=M/U_0\), and on the old Tate lattice T let \(T_{\rm mid},T_{\rm lo}\) be the inverse images of \(W,U_0\). The output is a polarized variety Z of dimension 32 with no rational primary torsion, even over the ground field containing \(\mu_3\). It contains \(A'=A/U_0\) as a connected subvariety and satisfies (73) for every first Selmer class there. The particular class (69) therefore works. The ordinary conditions on Z at the new ramified places require a separate calculation.

### 32.1. The auxiliary representation

Take a second, independent \(S_3\)-extension with quotient \(\rho\), permutation module \(P=\mathbf f^3\), augmentation \(W_\rho\), sign \(\epsilon\), and \(\mathbf f=\mathbf F_3\). Write
\[
        V_{\mathbf Z}=\mathbf Z e_0\oplus\epsilon\mathbf Z^3,
       \qquad V=V_{\mathbf Z}/3,\qquad
        U=\{\,\phi(u)e_0+u:u\in\epsilon W_\rho\,\}
\]
where \(\phi:\epsilon W_\rho\to\mathbf f\) sends the signed versions of \(e_1-e_2,e_2-e_3\) to one. The three directed differences in cyclic order agree modulo the diagonal. Thus \(\phi\) is equivariant and its kernel is the signed diagonal. With the direct dot product, both named differences have norm two and mutual product minus one. Hence the graph is isotropic, and \(U^\perp=U\) by dimension.


Here \(U^{S_3}=0,\ (V/U)^{S_3}=\mathbf f\bar e_0\). Indeed the signed permutation has no invariants and the invariant functionals on \(U\) are multiples of \(\phi\), realized by pairing with \(e_0\). The extension
\[
        0\longrightarrow\epsilon\longrightarrow U
                          \xrightarrow{\phi}\mathbf f\longrightarrow0
\]
is nontrivial on the order-three subgroup, where the generator acts by one unipotent block of length two.

Let \(B=A\otimes V_{\mathbf Z}\), the form of \(A^4\) given by this finite signed permutation. In particular its first factor is the original A. Its other factor is the quadratic twist, by \(\epsilon\), of the restriction of scalars of A from the nonnormal cubic field of \(\rho\). Its product polarization descends. For the lattice formulas tensor with \(\mathbf Z_3\) without additional notation, and let \(\widetilde U\subset V_{\mathbf Z_3}\) be the inverse image of U modulo three. Inside \(T_*=T\otimes V_{\mathbf Z_3}\) put
\[
                 L=T_{\rm mid}\otimes\widetilde U
                         +\lambda T_{\rm lo}\otimes V_{\mathbf Z_3}.   \tag{77}
\]
This is stable integrally and contains \(\lambda^2 T_*\). Its top and next layers are
\[
     D=W\otimes U,\qquad
     D^\perp=M\otimes U+U_0\otimes V .
\]
Here powers of \(\lambda\) are understood in identifying successive layers. These equalities follow by choosing lifts of a basis of U and a complement. The alternating form on the old \(T/\lambda^2 T\) pairs the two layers by the residual symmetric form. Within the first term of (77) all pairings vanish modulo three since U is isotropic modulo three. Cross pairings with the second vanish by orthogonality of \(W,U_0\), and the second term is itself isotropic.


The layer dimensions add to 32. Thus \(L/3T_*\) is maximal isotropic, giving the claimed polarized quotient Z with Tate lattice L in the convention of §16.2. This operation also works before adjoining \(\mu_3\) whenever the old data descend with the usual signed action on \(\lambda\). The lattice depends only on its principal ideal. Since \(e_0\notin U\),
\[
                       L\cap T e_0=\lambda T_{\rm lo}e_0 .
\]
This gives exactly the embedding of \(A'\) used in §30.3, sending a first class represented by \(v\in T_{\rm lo}/\lambda T_{\rm lo}\) to \(\lambda v e_0\bmod\lambda L\).

### 32.2. Vanishing of rational torsion

Require \(\rho\) disjoint from the old residual and first linear data. The successive layers of \(N=L/\lambda L\) are \(D,D^\perp/D,R\otimes(V/U)\). The top has no invariant by \(U^{S_3}=0\). The bottom has none by \(R^{G_k}=0\) and independence. In the middle use
\[
   0\longrightarrow (M/W)\otimes U
     \longrightarrow D^\perp/D
     \longrightarrow U_0\otimes(V/U)\longrightarrow0 .
\]
The invariants under the auxiliary permutation group are exactly \(U_0 e_0\) in the middle. Indeed these lift all the invariants on the right and the kernel on the left has none. Suppose the middle term \(v e_0\) is the image of an invariant of N. On the common residual kernel with arbitrary old first matrix F its bottom displacement is
\[
                        (Fv\bmod U_0)\otimes\bar e_0 .
\]
An arbitrary value of \(Fv\) is possible for \(v\ne0\) by the full old self-adjoint image. Thus \(v=0\), proving \(N^{G_k}=0\). The polarization gives the same conclusion for the dual.


### 32.3. The ramified auxiliary extension

With the finite old W space \(\mathcal S\) of §30.1, choose a finite collection of large good primes away from three and from the fixed ramification set for which
\[
               \mathcal S\longrightarrow\bigoplus_v H^1(k_v,W)
                               \quad\text{is injective}.         \tag{78}
\]
Indeed the restriction to the kernel of the labels is detected by split label primes by Chebotarev, as in §16.1. The remaining inflated line is detected at a prime with a label three-cycle. Its generator \((F-1)e_1\) is nonzero in \(W/(F-1)W\), since all three coordinates of any invariant in the full permutation module coincide, so its degree is zero. One can prescribe that the remaining bounded old extensions be unramified everywhere on this list. In the signed version use primes split in the cyclotomic quadratic and fix one place above each in the application of Chebotarev.

Choose the auxiliary \(S_3\) extension split on the quadratic character and totally ramified on the cubic at every place of (78). To construct it, work over the unsigned or signed defining field \(k_0\), taking \(k_0=k\) when \(\mu_3\) is already present. Choose a quadratic character \(\epsilon\) independent of the old finite Galois data and split at the selected places. Let \(\kappa\) be the cyclotomic character modulo three. Over the quadratic field of \(\epsilon\kappa\), choose \(u\) of valuation one at one of the two selected primes over each ground place, and zero at the other, by weak approximation. Use the cubic Kummer class \(u/\bar u\) where the bar is the nontrivial automorphism of this quadratic field. Its Kummer class has sign \(\epsilon\kappa\). On identifying \(\mu_3\) with \(\mathbf f\), the resulting additive character therefore has sign \(\epsilon\).


Explicitly over the elementary two-extension of both signs this is a nonzero cubic character conjugated via \(\epsilon\). By inflation-restriction it gives a crossed additive character with coefficients \(\mathbf f(\epsilon)\) on the ground field, since higher cohomology of a two-group on a three-module vanishes. Combining with \(\epsilon\) gives the required surjection to \(S_3\). It is disjoint from the old data since every nontrivial normal quotient of \(S_3\) has the same quadratic subfield. Local splitting may also be retained at any separate finite list, by prescribing \(\epsilon\) split and the variable u sufficiently close to one there.

For this choice the connecting map has the consequence
\[
       \mathcal S\ \cap\
       \operatorname{im}\bigl[H^1(k,W\otimes U)
                      \xrightarrow{\ \phi\ } H^1(k,W)\bigr]=0 . \tag{79}
\]
To prove it locally take a lift z of an unramified a at a selected prime. For a tame inertia generator I, \(z(I)\) lies in \(W\otimes\ker\phi\), with trivial inertia there. On U write \(\rho(I)-1=\iota\phi\) for a nonzero map \(\iota:\mathbf f\to\ker\phi\). Frobenius acts trivially on this last line since \(\epsilon\) is split. Thus the tame relation for an arithmetic Frobenius F gives
\[
             (1\otimes\iota)a(F)=(F_W-1)z(I) .
\]
The residue norm is one modulo three, and wild inertia acts trivially also on the values of the cocycle by its prime-to-three order. This identity puts \(a(F)\) in \((F_W-1)W\), proving local triviality. Now (78) proves (79). This argument uses lifting as a cocycle and no local Kummer condition on the auxiliary factor.


### 32.4. The implication on old points

Take \(b\in\operatorname{Sel}_\lambda(A'/k)\) and suppose the included class is genuine on Z. As in §30.3 arrange its literal representative \(\lambda v e_0\) with \(v\bmod\lambda\) in \(U_0\) representing \(p_*b\). Projection to B of the first division of the point is rational since the representative has zero top. Its ordinary first Kummer is obtained by dividing the two-digit representative by \(\lambda\) on B, yielding
\[
                    (v\bmod\lambda)e_0+a_* ,
                     \qquad a_*\in Z^1(k,W\otimes U).
\]
Indeed the discrepancy in the two-digit representative is in \(\lambda L\); the residual discrepancy after division is in D, and it is a cocycle by subtraction of the two genuine cocycle identities. The \(e_0\)-projection gives the genuine old class \(p_* b+a\), where a is represented by \((1\otimes\phi)a_*\). Thus a is in \(\mathcal S\), since \(p_* b\) is locally Kummer on A and the old residual inclusion is injective on inertia outside the fixed set. Now (79) proves \(a=0\), establishing (73). Taking \(b=\pi_*x_2\) as in §30 proves (69)–(70) on this variety as well.

This argument keeps track of the actual integral lattice. Merely observing that the rational multiplicity space contains the old line would not suffice to give the conclusion, because projection of an included first class to that line on the original product is zero.




## 33. A detector with one deeply split prime

Here work over \(k\supset\mu_3\). Keep the notation of §32, in particular \(\bar M=M\) denotes the old first module, and continue to write \(\lambda\) for a uniformizer with \(\lambda^2=-3\). Denote the signed auxiliary quadratic field by \(E/k\) and its character by \(\epsilon\). This section gives a different choice of the extension \(\rho\). An additional hypothesis is one old mobile
\[
               z\in H^1(k,M(\epsilon)),\qquad
               z|_E\in\operatorname{Sel}_\lambda(A/E),             \tag{80}
\]
with full translation image on the residual kernel over E. Assume E independent of the old residual and label fields. In constructing (80) the variety must already be fixed when choosing the final auxiliary cubic character. We state the result conditional on (80).

Let \(\mathcal D\) be the **image** in \(H^1(k,M)\) of the finite W-correction space \(\mathcal S\) of §30.1, intersected with the old first Selmer group. It contains \(\eta\). We may equivalently enlarge \(\mathcal D\) to the whole old first Selmer group, provided the fields of its chosen cocycles have no new quadratic quotient over the residual fields. This last property is automatic for ordinary first cocycles, since over the residual field their values are additive in a three-group. Put \(\mathcal K=\mathcal D\cap\kappa_\lambda A(k)\).

**Claim.** For any nonzero linear functional \(l:\mathcal D\to\mathbf f\) vanishing on \(\mathcal K\), there is an auxiliary \(\rho\) as in §32 with the following properties.

* The cyclic cubic extension over E is ramified at exactly the two primes over **one** k-prime q. This q is split in E and in the labels, in arbitrarily many fixed old Tate levels, and in the cocycle fields of z and the old first classes. One may include fixed finite old three-primary layers over the old residual and label fields, for example the two-digit mark. The extension over E is split over a prescribed finite list away from q.
* For every \(b\in\operatorname{Sel}_\lambda(A'/k)\) with \(p_*b\in\mathcal D\), genuineness of the included b on the variety Z of (77) implies \(l(p_*b)=0\).

In particular, if the old mark is nongenuine, one of these choices retains its nongenuineness while losing all rational primary torsion. This is a separation argument over a finite vector space. There is no assumption that we know the old genuine subspace algorithmically.

### 33.1. Opposite twists carrying the same old class

Write \(\chi:G_E\to\mathbf f\) for the nonzero cubic character. It has sign \(\epsilon\) over k. Let \(\zeta\) denote the old order-three scalar. For \(s=1,-1\), write \(A_s/E\) for A with the action multiplied by \(\zeta^{s\chi}\). All three first modules identify with M.

Suppose the included b is genuine on Z. By §32.4 there is an old genuine class \(p_*b+a\), with \(a\in\mathcal D\) represented by a W-cocycle, and a point y on the signed permutation factor of B with first Kummer cocycle
\[
             (c_0,c_1,c_2)\in W\otimes\epsilon W_\rho,\qquad
               \sum c_i=0,\qquad \phi(c)=a .
\]
Indeed this is the other projection of the same rational first division in §32.4. We use literal representatives here, choosing the division of y accordingly. Index the permutation by \(0,1,2\) so the cubic generator shifts by one. Over E write the division as \(P=(P_0,P_1,P_2)\) with \(\lambda P=y\). Then
\[
             Q_0=\sum P_i\in A(E),\qquad
             Q_s=\sum \zeta^{si}P_i\in A_s(E).
\]
For the first assertion the sum of the cocycle is zero. For the second, the evaluation map intertwines the permutation action with the indicated scalar twist, and on the residual coefficients all weights act as one.

Put \(d=\kappa_\lambda Q_0\). Choose a further division R of P. The cocycle \(r=gR-R\) on the permutation module has \(\lambda r_i=c_i\) and \(\lambda^2 r_i=0\). Thus
\[
       \kappa_\lambda Q_s=\sum_i\zeta^{si} r_i
                         =d+s e\,a|_E,\qquad e\in\mathbf f^\times . \tag{81}
\]
Indeed \(\sum i c_i=-\phi(c)\) and \((\zeta-1)/\lambda\) is a unit. In (81) the nonzero constant absorbs the orientation. This obtains **both** opposite genuine classes with a common d genuine on the original A. It uses the extra division on the permutation variety. Separate twist points alone would give no common d.

### 33.2. A reciprocity test

For each member a of a basis of \(\mathcal D\), choose a literal cocycle on k and a cochain \(u_a\) on k with
\[
                      d u_a=\beta(a\cup z),                        \tag{82}
\]
where \(\beta\) is the perfect old pairing with the sign of z left on the values. The product vanishes in cohomology by the local self-orthogonality of the old first condition after restriction to E, the Brauer local-global injection there, and transfer of degree two. Extend the choices linearly on \(\mathcal D\). Include all ramification of these cochains, of the old data, E and the primes over three in the finite list of controls. The cochains are continuous and may be taken through finite quotients. At the good prime q chosen below, z and each of the a are literally zero locally, and each \(u_a\) is unramified.

For the a of (81) choose global second Kummer cocycles \(r_s\) on \(A_s/E\) lifting the representatives \(d+se\,a\), and \(r_0\) lifting d on A. Here we freely change a representative of a by a coboundary, since (81) gives genuine classes and liftable coboundaries on the finite modules. On the underlying old two-digit module \(r_1+r_{-1}-2r_0\) has top zero. In the bottom first module its differential is a nonzero fixed multiple of \(\chi\cup a\). Indeed the change of differential for \(r_s\) is the operator \(\zeta^{s\chi(g)}-1\) applied to the first translate of its value, hence a multiple of \(s\chi\cup(d+se\,a)\). The d terms cancel. Rescaling the sum gives a cochain C with
\[
                            d C=\chi\cup a .                       \tag{83}
\]
At the old controls assume \(\chi\) locally zero. Then C is locally old first Kummer. In fact the sum is locally second Kummer with zero first class, so the point is divisible by \(\lambda\) locally. The ambiguity in a first lift is a Kummer of a rational first torsion point, also allowed. Away from the controls and q all second Kummer cocycles and C are unramified since the varieties have good reduction there.

Now \(\beta(C\cup z)+\chi\cup u_a\) is a two-cocycle on E by (82)–(83). Its local invariant is zero at the controls by old Kummer orthogonality and the vanishing of \(\chi\). It is zero at all remaining primes except those over q by unramifiedness. At the two primes above q the first term vanishes identically. In the second term the arithmetic Frobenius values of \(u_a\) at the two conjugate places have opposite signs, as do the tame \(\chi\) readings. For the first sign use (82) on k and the literal vanishing of both first cocycles on the local group, whose action on M and E is trivial. Thus the two invariants are equal. Reciprocity gives, for the chosen prime above q,
\[
                             u_a(F_q)=0.                          \tag{84}
\]
Here we used nonzero tame ramification and the local pairing between the tame and unramified lines, with three invertible at the place.



### 33.3. The single auxiliary prime

Let \(G=G_E\), and \(J\subset G\) be the common kernel of the old data imposed at q, including the a but excluding z and the \(u_a\). We have \(z(J)=M\). To see this, first take the kernel of the old residual and label fields over E. On this kernel z is additive and onto by (80), taking the residual field to include labels. On the additional old quotient a lift of the quadratic involution fixing every old datum acts trivially by conjugation. Such a lift exists by the independence of E, since the extra layers are three-extensions. It acts by minus one on z translations. Commutators with this lift therefore belong to J and give all translations. This proof also allows any old auxiliary field independent of E jointly with the fixed old data.

On \(J\cap\ker z\cap [G,G]\) the functions \(u_a\) for a basis of \(\mathcal D\) are independent additive characters. Indeed suppose the function of a linear combination a vanishes there. Its restriction to J is additive since \(a(J)=0\). On \(J\cap[G,G]\) it therefore factors as a linear functional of z, which extends to a linear functional \(b_0\) on M. For \(h\in G,\ j\in J\), (82) gives
\[
      b_0((h-1)z(j))=u_a(hjh^{-1}j^{-1})
                             =-\beta(a(h),h z(j)).
\]
Surjectivity on J and perfection of \(\beta\) now make a a coboundary over E, hence over k by restriction and transfer. This proves the stated independence. In particular one can impose \(u_a(F)=l(a)\) simultaneously on an element F of that intersection. Using a commutator here avoids any assumption about extending a character of a subgroup of a ray class group.

Take a ray modulus on E stable under the involution and sufficiently large at every control that congruence to one ensures a local cube. Since F is in the commutator, its value in the ray class field is trivial. Chebotarev over k with a fixed choice of prime above q realizes F in all the stated finite data. The chosen prime of E is therefore principal with a generator \(\pi\) congruent to one modulo the ray modulus. The Kummer character of \(\pi/\bar\pi\) gives exactly the required \(\chi\). It is ramified to order three at the two primes over q and unramified away from them, including the controls. Its sign is negative under the quadratic involution. The associated \(S_3\) extension is independent of the old data by the quadratic quotient test of §32.3.

This proves (84) with \(u_a(F_q)=l(a)\). Since \(p_*b+a\) is old genuine and in \(\mathcal D\), we get \(l(p_*b)=0\). This proves the claim. The test nowhere assumes that the twists have finite Tate–Shafarevich groups.

### 33.4. The special local conditions at q

There is a reason to allow q itself among the scalar-active primes. Here is the local comparison in isolation, with its precision stated explicitly. Write \(L\) for (77) and \(N=L/\lambda L\). At q let I act by the auxiliary order-three permutation \(\tau\) and choose a Frobenius F trivial on that permutation. Choose the deep old splitting in §33.3 so that the old Frobenius is identity through \(\lambda^{r+2}\) on T. Then \(F-1\) maps L into \(\lambda^r L\), since \(L\supset \lambda^2 T_*\). In particular for \(r\ge1\) it acts trivially on N.

Suppose a primitive scalar specialization multiplies I by \(x\), of order a power of three greater than three, and acts trivially on F. In the coefficient ring with uniformizer \(\pi_x=x-1\) write \(e_x=v_{\pi_x}(\lambda)\), assuming a primitive cyclotomic uniformizer. The new inertia displacement is rationally invertible with
\[
       (x\tau-1)^{-1}=\frac{1+x\tau+x^2\tau^2}{x^3-1}.
\]
The denominator has valuation three. Consequently in local Kummer cochains the inertia value can be arbitrary in the extended Tate lattice, and the Frobenius value is
\[
                    (F-1)(x\tau-1)^{-1}c(I)
                              \in\pi_x^{r e_x-3} L_x.              \tag{85}
\]
This holds when \(r e_x\ge3\). In fact an arbitrary inertia value gives a rational coboundary by this inverse, integral on I and F and hence on the entire local group. Its class is Kummer from the fixed primary point in the rational lattice modulo the integral one. Conversely Kummer cochains at a place away from three are rational coboundaries. The conclusion applies equally to the corresponding finite-kernel images through the indicated precision.

Thus through any positive precision at most \(r e_x-3\), q has the Frobenius-zero condition with unrestricted inertia on cochains, despite residual inertia \(\tau\). On the first kernel this is the subspace \(N/(\tau-1)N\) in cohomology. Its dimension equals \(\dim N^\tau\) and it is self-annihilating under the residual pairing. One can see isotropy by using cochains on the procyclic inertia quotient alone, with F acting trivially on N and with residue norm one modulo three. Equivalently the first local Tate product is the Frobenius-inertia cross pairing. For a direct cochain check choose the norm of q congruent to one modulo nine in the Chebotarev selection. Given inertia cocycles, their tame classes factor on the cyclic order-nine quotient. The cup primitive on procyclic inertia may be taken to factor on order nine since the cocycles factor on order three and inflation of \(H^2(C_3,\mathbf f)\) to \(H^2(C_9,\mathbf f)\) is zero. The primitive then extends with F value zero. One may impose this extra congruence by the commutator choice.

For the connected old subvariety \(A'\) the pullback first condition at q is again Frobenius zero, since F acts trivially and a coboundary changes no Frobenius value. It has dimension \(\dim A'[\lambda]\), precisely the local ordinary first dimension. Thus the excess in (49) at q is zero for this condition. The scalar-times-invariant local cochains on the dual of this subvariety lift as well, since any inertia vector lifts and F is identity. This is a local assertion. It requires scalar activity at q with the stated Frobenius normalization, and gives no estimate on specializations on which the scalar inertia has order at most three.



## 34. A proper special curve of arbitrary genus for the signed movement

This generalizes the local correction in [prime_values-norm-audit, §§48.2–4](prime_values-norm-audit.md) and the degree-six variant [e8-parity, §108.2](e8-parity.md). It is useful if the nonzero reading is on a proper abelian part of dimension greater than one and cannot be read on any given elliptic subgroup. The key is the **ramification at the chosen origin** of the sign cover.

Use the same tame smooth group model in residue characteristic \(p>3\) for the auxiliary product on which the new quadratic sign acts simultaneously by minus one. In the connected special fibre let B be a proper abelian subgroup of positive dimension carrying the desired three-primary point. In the potentially good situation of the cited construction one can take the full proper subgroup there. Indeed the connected kernel over the abelian reduction is killed by a power of p, and the image after multiplication by this power is a proper subgroup mapping by a p-power isogeny to the abelian reduction. Let \(P_0\) be the image on the simultaneous Kummer quotient of the desired rational special point of B away from the two-torsion. Blow up the two-torsion and take the quotient by sign, as there. At the identity take a rational tangent line in B giving \(o_0\) on the exceptional divisor. All constructions are over the finite residue field \(\kappa\).

### 34.1. The curve and its double cover

In the quotient of the strict transform of B, choose a smooth projective geometrically integral curve \(C_0\) through \(o_0,P_0\), transverse to the exceptional divisor at \(o_0\). For dimension one take the entire quotient. In larger dimension use successive finite-field Bertini with prescribed first jets (Poonen's Bertini theorem with Taylor conditions), each time cutting by a high ample divisor. Geometric connectedness of each smooth cut follows from the structure sheaf exact sequence and vanishing for the sufficiently negative twist in degrees zero and one by duality. The ambient quotient is smooth, as is seen in the odd-coordinate blowup charts. The strict transform of B is embedded in the blowup, and its quotient is a closed subvariety by exactness of invariants for a group of order two. Locally the double cover on \(C_0\) has equation \(w^2=t\) with t a uniformizer at \(o_0\). Consequently its normalized double cover is geometrically connected and ramified at \(o_0\).

Include \(C_0\) as the proper component in the local specialization of the global comparison curve through o just as in the cited §48.3. The normal-jet prescription only uses that \(C_0\) is a smooth embedded proper curve. In particular one prescribes the local transverse smoothness at \(o_0,P_0\) and the remaining intersection with the exceptional divisor. Denote by Z the finite scheme of intersection of \(C_0\) with the rest of the special curve, including the required thickening there. It is disjoint from \(o_0,P_0\). We are free to avoid finitely many additional points in the choices of supports below.

### 34.2. Moving a degree-zero class to two inert points

For any given positive M there are two distinct closed points \(D_1,D_2\) of \(C_0\) of the **same** sufficiently large degree divisible by M, avoiding all the exclusions, inert in the normalized double cover, with
\[
                [D_1-D_2]=[P_0-o_0]\quad\hbox{in }
                   \operatorname{Pic}^0(C_0,Z)(\kappa).           \tag{86}
\]
Here the generalized Jacobian uses the scheme modulus Z. One proof pulls the Lang isogeny \(F-1\) of this generalized Jacobian back under the Abel map \(x\mapsto[x-o_0]\) on \(C_0\setminus Z\). Its Frobenius translation at a closed point D is \([D-\deg(D)o_0]\) with the arithmetic convention. Equivalently this is the degree-zero ray class cover, split at \(o_0\). For clarity, the pullback is geometrically connected. Its arithmetic image contains the classes of all closed points under this degree-zero map, and these generate by the divisor description of the generalized Jacobian. Each rational class can be represented over the finite field by a divisor away from Z, by choosing a rational meromorphic section with its specified values on Z via Riemann–Roch. The fibre over \(o_0\) is split, so the arithmetic and geometric images agree.

The ray class cover is unramified at \(o_0\) while the double cover ramifies there. They are therefore geometrically disjoint. In the geometrically connected product prescribe the nontrivial quadratic component and, in the ray component, respectively \([P_0-o_0]\) and zero. Finite-field Chebotarev on curves gives such closed points in every sufficiently large common degree. In the case of identical prescribed elements one can choose distinct points, since each count tends to infinity. This proves (86). It gives a rational function f with
\[
                 \operatorname{div}(f)=P_0-o_0-D_1+D_2,
                               \qquad f|_Z=1 .
\]
In particular it glues with the constant one on the rest of the special curve.

### 34.3. The local readings and the lifting correction

Include in M six and the orders of a chosen Frobenius on **all** the finite first kernels of the auxiliary product in the fixed local sign model. Include also the degrees needed to split any fixed sign fields and make the scalar defined. Lift each \(D_i\) in the smooth locus over the unramified local field of its degree. The lifted sign is nonsplit unramified because the points are inert off the branch locus. On the new sign twist the Frobenius is therefore minus the identity on every such finite first kernel. Its rational first torsion over that local field is zero. Division by the scalar on the local point group is onto, by prime-to-p divisibility on the formal part and the kernel-cokernel equality on its finite quotient. Hence the auxiliary Kummers vanish, also after restriction to the sign field. Older unramified first classes can be required to vanish at the extra places by including the finite orders of the corresponding affine Frobenii in M.

Here is the lifting argument. The special relation (86) implies that the class of the lifted \(P-o-D_1+D_2\) lies in the kernel of specialization to the special Picard group of the proper flat curve. Its image in any finite continuous quotient of the local Jacobian is of p-power order. For example take the congruence filtration of line bundles on the proper model trivial on the special fibre. The successive kernels for nilpotent thickenings are quotients of additive coherent cohomology in characteristic p, by the exact sequence of units. Equivalently one can use the formal Picard argument of the cited §48.4. The two \(D_i\) are admissible terms there. In the quotient by the open subgroup generated by admissible terms, the class of \(P-o\) thus has p-power order.

In the application the designated class has only unramified first readings, all killed over an unramified cubic extension once the fixed local signs have been taken, with Frobenius identity on the surviving summand. Perturb over that extension, or an extension of degree six in the degree-six variant, to obtain a point of exact such degree with vanishing readings. The trace and openness then also kill \([P-o]\) by three or six in the same quotient. Since \(p>3\), this proves its vanishing. If the extra admissible terms are required in degrees divisible by six, take the degree-six perturbation and the open subgroup from the submersive traces in degree six throughout. The remaining effective approximation and padding are as in the cited constructions. No rationality property of \(C_0\) is required.



### 33.5. Prescribing extra local cubic characters in the detector

The preceding result of §33 permits arbitrary additional local \(\chi\) over finitely many controls, compatibly with the negative sign, **provided z is locally trivial there** over E. No vanishing hypothesis on the cochains \(u_a\) there is needed. We give the details as this permits a ramified auxiliary permutation at a moving line of the original family.

At such a control write \(z=d w_v\) on the local group. The local invariant of the two-cocycle in §33.2 is that of
\[
                      \chi\cup(u_a+\beta(a\cup w_v)).
\]
Indeed \(\beta(C\cup d w_v)\) differs from \(\beta(d C\cup w_v)\) by a coboundary. The expression in parentheses is a local cocycle by (82). This extra sum is a **known linear functional** of a, entirely determined before choosing the new prime q. At q the contribution is a fixed nonzero multiple of the freely prescribable \(u_a(F_q)\). Thus one uses the latter to make the total functional equal l. At q z and a are still required to vanish literally.

For the simultaneous existence, use an invariant ray modulus on E as in §33.3, including every prescribed local place. Let \(\mathcal R\) be the ray class group modulo cubes. Choose a global Kummer element r realizing the local prescriptions by weak approximation, projected to negative sign by taking \((r/\bar r)^2\). Write \(D\in\mathcal R\) for its divisor outside the modulus. It has negative sign. Let \(G_0\) be the finite image of \(G_E\) on the old data imposed at q together with z. Every negative additive character of \(G_0\) is an invariant linear functional of z. In fact §33.3 gives all translations over the old group, and a lift of the quadratic involution fixing the old data can be chosen with zero z coordinate after a translation. It fixes the old subgroup in the semidirect product and inverts the z translations. The assertion follows by conjugation. In particular every such additive character vanishes locally where the prescribed character of r is nonzero. By global reciprocity any character of \(\mathcal R\) factoring through \(G_0\) therefore vanishes on D. Its positive part does so by signs, and its negative part by the local evaluation of the principal idele r.

It follows that \(D/2\) is in the image in \(\mathcal R\) of the kernel of \(G_0\). Choose a lift there and then multiply by an element of the intersection with the commutator as in §33.3, prescribing the desired joint primitive values without changing the ray class. Chebotarev gives the prime \(\mathfrak q\) over q. Its quotient by the conjugate prime has ray class D modulo cubes. Multiply r by a principal element congruent to one at the modulus to obtain divisor \(\mathfrak q/\bar{\mathfrak q}\) modulo cubes outside it, and project once again to the negative sign. The old prescriptions are unchanged and the ramified valuation at \(\mathfrak q\) is one modulo three. This proves the variant, including the asserted independence of the joint primitive test.



## 35. The spectrum of the contact-preserving endomorphisms

For the 32-dimensional N in §32, the allowed endomorphisms in the isolated translation test need not be just the scalars. Nevertheless they have only one eigenvalue each, with a square-zero radical of dimension two, **uniformly in the surface group**. Here is the precise linear statement.

Continue to assume independent full labels and auxiliary \(S_3\), and the full first old symmetric matrices on the residual kernel. For each
\[
     \delta=\ell-\ell' \quad(\ell,\ell'\ \text{distinct intersecting lines}),
                 \qquad w=E_i-E_j\quad(i\ne j)
\]
take any lift d or t in T and consider the subspaces
\[
      N_\delta=\lambda d\otimes V\subset N,\qquad
      N_w=t\otimes\widetilde U/3\widetilde U\subset N .             \tag{87}
\]
Here multiplication denotes the indicated map into L followed by reduction modulo \(\lambda L\). Both maps are injective, since the first old vectors have nonzero projections respectively to \(U_0/\langle H\rangle\) and \(W/\langle H\rangle\), where \(H=W\cap U_0\) denotes the radical line with a chosen generator. This also follows by extending the two old vectors separately to bases adapted to W and \(U_0\).

Write P for zero on the old factor and the all-ones three-by-three matrix on the signed permutation factor, and Q for three times projection to the old factor. These actual endomorphisms of the product preserve L. On \(V\), Q is zero and P maps into the signed diagonal in U and kills U. On \(\widetilde U/3\widetilde U\), P is zero since the sum of the signed coordinates of any member is a multiple of three and the signed diagonal itself belongs to \(\widetilde U\). Here Q maps nontrivially to the line of \(3e_0\). Both operations preserve (87). We claim
\[
   \{\,D\in\operatorname{End}_{G_k}N:D(N_\delta)\subset N_\delta,\
                       D(N_w)\subset N_w\text{ for all (87)}\,\}
                   =\mathbf f\,1+\mathbf f P+\mathbf f Q .         \tag{88}
\]
In particular \(P^2=PQ=QP=Q^2=0\) on N, and a member of this algebra is invertible exactly when its scalar term is nonzero.

### 35.1. Determining the restrictions

Put \(Z_0=M/W\), \(R=M/U_0\), \(Q_0=V/U\). Under the old group alone one can split N as copies of \(T_{\rm mid}/\lambda T_{\rm mid}\) indexed by U and copies of \(T_{\rm lo}/\lambda T_{\rm lo}\) indexed by \(Q_0\), by choosing lifts of bases in the multiplicity lattice. In particular the common old shear images are the two subspaces \(Z_0\otimes U\) and \(R\otimes Q_0\), with quotients \(W\otimes U\) and \(U_0\otimes Q_0\) in this splitting. The planes of (87) and their old shear translates span N. In detail the differences of intersecting lines span \(U_0\). The incidence graph of the lines is connected, so one gets all line differences. In a blowup marking these include the differences of the six exceptional curves and \(h-E_1-E_2-E_3\), a basis of the primitive lattice on the surface. Its reduction is precisely \(U_0\). The w span W. On applying an old first matrix F to the two types of (87), the respective displacements are
\[
                (F\delta\bmod U_0)\otimes\bar v,\qquad
                (Fw\bmod W)\otimes\bar u ,                        \tag{89}
\]
up to the fixed unit used in identifying successive layers. Here \(\bar v\in Q_0\) and \(\bar u\in U\) are the reductions. Self-adjoint F give every possible first vector in either expression.

Let D satisfy the left side of (88). On \(N_\delta\) it commutes with the auxiliary \(S_3\). The signed permutation has no fixed vector or fixed covector, and the commutant of the ordinary three-letter permutation consists of the identity and the all-ones matrix. Thus this restriction is diagonal between the two factors with entries \(d_0\) and \(d_1 I+p_\delta P\). The common kernel of (89) there is U, so D preserves U, forcing \(d_0=d_1\) by the graph definition. The action on \(R\otimes Q_0\) is then scalar by (89), and this scalar d is independent of \(\delta\).

On \(N_w\) the bottom \(Q_0=3V_{\mathbf Z_3}/3\widetilde U\) is contained in \(R\otimes Q_0\), with the factor \(w\bmod U_0\) nonzero. Hence D acts on it by d. On its quotient U the endomorphism is a scalar e, since the two distinct simple factors of U form a nontrivial extension. If \(d\ne e\), the two eigenprojections would split \(N_w=Q_0\oplus U\) as an auxiliary representation. But a three-cycle \(\tau\) on \(N_w\) has \((\tau-1)^2\ne0\), whereas each of these two length-two modules is killed by that square. For instance apply the square to \(e_0+e_1-e_2\) in \(\widetilde U\). In characteristic three this is the norm operator on the quotient, giving the nonzero \(3e_0\). Thus \(d=e\). The space \(\operatorname{Hom}_{S_3}(U,Q_0)\) is one-dimensional, since \(Q_0\) is the dual nonsplit extension with invariant line and there is no isomorphism. The restriction has the form \(dI+q_w Q\). The labels act transitively on the directed differences w. A lift taking one residual difference to another can be adjusted by an old first matrix so that it sends the chosen lift t to the other modulo \(\lambda^2T\). This suffices for its action on \(N_w\), since \(\lambda^2 T\otimes\widetilde U\subset\lambda L\). Consequently all \(q_w\) are equal.

### 35.2. The 45 directions

It remains to prove that all \(p_\delta\) agree, without a surface transitivity assumption. Subtract \(dI+qQ\). By (89) the resulting endomorphism vanishes on \(R\otimes Q_0\). Fix one v with \(Pv\ne0\). Any residual relation among the \(\delta\) in \(U_0\) gives, on the lifts \(\lambda d\otimes v\), a vector in \(R\otimes Q_0\). Its image is zero. Projecting the resulting relation to \(Z_0\otimes U\) shows that there is a well-defined linear map
\[
                   U_0\longrightarrow X_0=U_0/\langle H\rangle,
                         \qquad\delta\longmapsto p_\delta\bar\delta .
\]
For a triangle of lines in a tritangent plane, the difference between consecutive directed differences is \(H\) up to sign, modulo three. Their images in \(X_0\) are equal up to sign. Since there are nonparallel such images, the map kills H. The induced endomorphism on \(X_0\) has every one of the 45 tritangent directions as eigenline.

For detail, let \(e_i\) be the six exceptional classes of the surface, h the plane class, \(\ell_{ij}=h-e_i-e_j\) and \(q_i=2h-\sum_{j\ne i}e_j\). The tritangent triples \(e_i,\ell_{ij},q_j\) for \(i\ne j\) give the thirty vectors \(-h-e_i+e_j\) modulo three and H. The h coefficient fixes the sign and the classes are distinct, since two exceptional differences differ on at most four coordinates and cannot differ by a nonzero constant vector. The other triples are perfect matchings of the six indices, with directions \(-e_i-e_j+e_k+e_l\). The partition into the three pairs of equal coefficient is unchanged under signs and addition of a constant, giving fifteen further distinct directions. In particular none is zero. On a five-dimensional space over \(\mathbf f\) a nonscalar endomorphism has at most \((3^4-1)/2+1=41\) rational eigenlines, by summing the projective sizes of the eigenspaces. The map is therefore scalar. This gives the common p. The spanning assertion above now proves (88).

The argument of (88) is a necessary distinction in the mobile counting problem. One may force a coefficient map to be in this local algebra from enough private contacts. To infer that it is scalar on Selmer would require a further argument, since \(P,Q\) are actual nonzero operations on a mobile with full translations.



## 36. Smaller mobile images with scalar cyclic tests

The two nilpotents of (88) can be avoided on the retained translations. Here is a construction and an exact test for the resulting smaller images. Write
\[
\begin{array}{ll}
   V_+=T_{\rm mid}/\lambda T_{\rm mid},&
               0\to Z_0=M/W\to V_+\to W\to0,\\
   V_-=T_{\rm lo}/\lambda T_{\rm lo},&
               0\to R=M/U_0\to V_-\to U_0\to0.
\end{array}
\]
Denote the inverse images of the line H in these modules by \(V_H,V'_H\) respectively. On the auxiliary three letters write \(f_0,f_1,f_2\) for the signed coordinates, keeping \(e_0\) for the separate trivial summand. Put
\[
       d=f_0+f_1+f_2,\qquad b=e_0+f_0-f_1,\qquad r=f_0,\qquad
       Q_0=V/U .
\]
Then \(d,b,e_0,r\) are an integral basis at three with the first two reducing to a basis of U. A bar denotes the image in \(Q_0\).

### 36.1. The two submodules

The splitting over the old group used in §35 is
\[
             N=(V_+\otimes U)\oplus(V_-\otimes Q_0).
\]
It denotes the old-group splitting given by these lifts, without asserting a splitting for the auxiliary group. In N the following are genuine submodules for the full group:
\[
\begin{split}
   A_1'&=V_H\otimes\mathbf f d ,\\
   K_+&=V_H\otimes\mathbf f d + Z_0\otimes U,\\
   K_-&=V'_H\otimes\mathbf f\bar e_0 + R\otimes Q_0.                \tag{90}
\end{split}
\]
Their dimensions are respectively seven, thirteen and five. Their restrictions of both P and Q in (88) vanish. On each of (90) the action really is the tensor action displayed.

For verification, when the auxiliary group moves b the correction from the chosen U-lift to the complementary summand has coefficients divisible by three. On N the resulting map \(V_+\to V_-\) factors through \(W\to R\). The correction is zero on \(V_H\), and d itself transforms by the exact sign. In the opposite direction the correction from moving r factors through \(U_0\to Z_0\), hence vanishes on \(V'_H\), and \(e_0\) is fixed. These are the only corrections. The assertion about the two nilpotents follows from the same formulas or directly from \(P r=d,\ Q b=3 e_0\).

For any submodule K here, one can use the inverse image \(L_K\) of K in L as the Tate lattice of a variety mapping isogenously to Z. Concretely take the quotient by K in the first kernel of Z, with the complementary isogeny induced by \(\lambda\). The first image of this complementary isogeny on finite kernels is K. In particular points on the new variety can give K-valued first cocycles on Z. This is a statement about the allowable images, not a claim of full translation for arbitrary points.

### 36.2. Maps into N before cyclic tests

The isotypic subspaces for the auxiliary trivial and sign representations are
\[
                   N^{S_3}=V_-\otimes\bar e_0,\qquad
                   N^{S_3,\epsilon}=V_+\otimes d .                \tag{91}
\]
The first equality follows by the three layers of §32.2, taking invariants under the auxiliary group alone. Every invariant in the bottom and the allowed middle lifts on \(V_-\otimes\bar e_0\). For the second, \(U^\epsilon=\mathbf f d\) whereas \(Q_0^\epsilon=0\) in the sense of sign eigenvectors. The layers therefore allow at most \(W\otimes d\) in the top and \(Z_0\otimes d\) in the middle. These are realized by \(V_+\otimes d\).

On \(A_1'\), the equivariant maps into N are the inclusion times a scalar plus
\[
         V_H\otimes d\longrightarrow H\otimes d
                        \xrightarrow{\,v\,} Z_0\otimes d,
                                  \qquad v\in Z_0^{G_k}.           \tag{92}
\]
Here and below an arrow labelled v uses the chosen generator of its one-dimensional source. To prove this, use (91) and the full shears \(W\to Z_0\). These are full because a prescribed \(W\to M/W\) gives a bilinear form on \(W\times U_0\) with only the symmetry condition on \((W\cap U_0)^2\). That condition is automatic on a line, and a symmetric form on M can be completed in a basis adapted to the two subspaces. The shears with zero value on H force the image of a lifted H to project into H again. Then arbitrary shear values on H force the action on \(Z_0\) to be the same scalar. This leaves precisely (92).

Every map from \(K_+\) to N has the same description, extending (92) by zero on \(Z_0\otimes U\). Indeed after subtraction it factors through \(Z_0\) with trivial auxiliary action, so its image belongs to \(V_-\otimes\bar e_0\). The old shears \(U_0\to R\) are full by the same symmetry argument. Hence this image belongs to \(R\otimes\bar e_0\). There is no map from label-trivial \(Z_0\) to R, which has no label invariants.

On \(K_-\) the maps are the inclusion times a scalar plus
\[
           K_-\longrightarrow (R/R_w)\otimes
                         (Q_0/\mathbf f\bar e_0)
                  \xrightarrow{\,v\,}Z_0\otimes d,
                         \qquad v\in Z_0^{G_k},                    \tag{93}
\]
where \(R_w\) is the image of W in R. First restrict to \(V'_H\otimes\bar e_0\). Exactly as in (92), the full shears force the scalar, and now a further map from H to R vanishes by the labels. After subtraction the map factors through \(R\otimes\epsilon\) and lands in \(V_+\otimes d\) by (91). The old shears force the image into \(Z_0\otimes d\). Since \(R_w\) has label sign and \(R/R_w\) is trivial, one gets exactly (93).

### 36.3. Killing the remaining maps

For any source in (90), test maps D by the necessary property
\[
       y\in K\cap(g-1)N\quad\Longrightarrow\quad D y\in(g-1)N .
                                                                    \tag{94}
\]
For a mobile with free translations in K this is the condition of testing on elements with its ambient local reading zero. In using it for a finite list one needs the translations independently of the tested linear and other affine data.

For (92) take g with trivial surface and auxiliary actions and a three-cycle on the labels, lifting this action on the old two digits without a shear. Such a lift exists by the full first matrix assumption. More explicitly at \(\lambda^2\) one may use an orthogonal constant lift of the residual action, in a frame with the old form constant, and correct the difference by a first matrix. Thus on \(V_+\) the displacement image is a lift of H in the top disjoint from \(Z_0\). Apply (94) to this H displacement in \(V_H\otimes d\). The extra vector \(v\otimes d\) must be zero.

For (93) use trivial old residual and auxiliary actions and a first matrix B whose induced \(W\to Z_0\) sends H to an arbitrarily chosen degree-one class x and an independent second vector to zero. Here degree is the functional pairing with H, normalized on \(Z_0\). Such a B exists by the preceding symmetry argument. Its map \(U_0\to R\) sends H outside \(R_w\). The displacement of a lift of \(H\otimes\bar r\) thus belongs to \(R\otimes Q_0\) and is nonzero in the quotient of (93). On \(V_+\otimes d\) the displacement space is exactly \(\mathbf f x\otimes d\). The test puts v in this line for each x. Two nonproportional choices give zero. This proves that the three tests leave just the inclusions times scalars, **separately on each source**, independently of the surface image. These tests allow coboundary readings in N, and do not require that the reading be zero as a vector in K.



## 37. A rank-one local movement and its obstruction on the diagonal factor

Take a simple old line contact with moving root \(s=\ell-E_1\) and primitive multiplier \(\zeta\). Suppose the auxiliary permutation is simultaneously totally ramified of order three, with inertia moving the letters by \(\tau:f_i\mapsto f_{i+1}\). One can choose the local Frobenius lift trivial on those letters. Consider old residual Frobenius trivial on the surface and either trivial on the labels or interchanging the other two labels. In the following local computation assume sufficiently deep Frobenius identity on the positive old part.

### 37.1. The effective line

The old line has unit norm and nonzero pairing with H. Split it off the old Tate lattice and take an old lift \(t=g+s\) of a nonzero multiple of H, with g in the good part. Its g projection has unit norm modulo \(\lambda\). Put \(a=\zeta-1,\ h=a s\). The old two-plane has the same lattice
\[
                        D=O t+O h
\]
in \(T_{\rm mid}\) and \(T_{\rm lo}\). It carries \(I t=t+h,\ I h=\zeta h\). The remaining old orthogonal summands may be taken to lift the independent \(w=E_2-E_3\) direction in W and a five-dimensional good complement to H in \(U_0\). Indeed w is orthogonal to s and H, and the H,s plane is nondegenerate modulo \(\lambda\).

On this two-plane the lattice (77) is
\[
              D\otimes_O L_\rho,\qquad
              L_\rho=O\widetilde U+a V_O,\qquad
              L_\rho/a L_\rho=U\oplus Q_0 .
\]
On inertia reduction D is a single length-two block \(J_2\), and U and \(Q_0\) are also single length-two blocks. Thus the reduction is twice \(J_3+J_1\), since \(J_2\otimes J_2=J_3+J_1\). The rational inertia multiplicities for \(1,\zeta,\zeta^2\) are \(3,3,2\). A \(J_3\) summand always lifts as a split integral free \(O[C_3]\) summand. Lift the cyclic generator and project onto its orbit basis by translating an O-linear functional extracting its initial coefficient. After removing two such free summands, I on the remaining rank two is identity modulo a with rational eigenvalues one and \(\zeta\). The projector \((I-1)/a\) is integral, so the remaining summands are \(O_1,O_\zeta\). Each other old direction gives one free summand and \(O_1\), by the permutation representation or the length-three block of §35.1.

In particular the possible inertia readings of ordinary first Kummer have dimension one before taking Frobenius invariants. Indeed each rational coboundary on inertia gives an integral class in \(H^1(C_3,L)\), and only \(O_\zeta\) contributes. On the two-plane the following integral vector maps to a generator:
\[
                     t\otimes a(f_0-f_1)-h\otimes b .             \tag{95}
\]
The norm vanishes because the g component has augmentation zero and the s component is \(-a e_0\) in its multiplicity coordinates. In the two copies of \(J_2\otimes J_2\) the images modulo \(I-1\) are respectively a nonzero top-times-tail and a nonzero tail-times-top. These are both nonzero in the coinvariants, by the length-two tensor calculation. Their representatives belong to \(K_-,K_+\) respectively. The corresponding unramified first reading after cancelling the moving scalar also lies in \(K_++K_-\) on this plane. Indeed every invariant of \(J_2\otimes J_2\) has zero top-times-top coordinate. The two allowed subspaces there in (90) contain all the other coordinates.

### 37.2. Why the all-strict substitution fails at this place

There is another connected subvariety to test besides the old factor. The signed diagonal rational factor has integral lattice \(T_{\rm mid} d\), with kernel \(N_1=V_+\otimes d\). On each of the other five good old coordinates the ambient residual auxiliary module is V and the line of \(N_1\) is d, the tail of the length-three permutation block. If Frobenius is trivial there, the pullback of the unramified first condition from N to \(N_1\) allows **every** inertia value in the tail, since \(d\in(\tau-1)V\). It also allows every unramified value. This gives a local excess of five on these summands, where the ordinary first dimension on the diagonal subvariety would be only five in total. The calculation is unaffected by replacing just the effective moving line in §37.1 by its unramified condition.

In fact \(N_1\) and \(N_1^*\) have no rational invariants by the independent auxiliary sign. Thus one cannot ignore this excess in the all-strict perfect-form test of §19. At the other ordinary places the pullback excesses are nonnegative. At the indicated unramified comparison place the remaining summands also give at least the ordinary dimension, since the pullback contains every unramified first class and that dimension equals the local first Kummer dimension away from three. Ordinary split pure places with Frobenius zero have excess zero, as does the active good place treated in §33.4. In that setting the argument (49)–(50) on the diagonal subvariety contradicts a perfect scalar form with strictness. Thus the effective line calculation (95) alone does not supply the needed rank-one substitution.



## 38. Transporting a terminal pairing against every common first class

This gives another way to resolve the ambiguity (35). It uses a **cochain with prescribed differential** over a pointed projective parameter space. The test works against first classes arising only after the specialization, without enumerating these classes beforehand. It does not require a ramified auxiliary detector.

Work over a number field \(k\supset\mu_3\). Let A be an old polarized variety as above with the Eisenstein scalar, polarization of degree prime to three and first module M. Write \(E_i=A[\lambda^i]\) with \(E_1=M\). Suppose a marked first Selmer class \(\eta\) has a terminal witness
\[
             y_m\in\operatorname{Sel}_{\lambda^m}(A/k),
                  \qquad \langle y_m,\eta\rangle_{\rm CT}\ne0.    \tag{96}
\]
The pairing uses the polarization and the fixed order of the entries. Such a finite witness follows from nongenuineness if the relevant primary Tate–Shafarevich group is finite, by perfection modulo divisible elements and the Kummer sequence. No choice of a lift of the witness to the next Selmer group is required. In particular one can take a witness whose next lift is obstructed in global cohomology.

### 38.1. The affine action with a defect

Choose a continuous cochain r lifting a literal cocycle representing \(y_m\) through \(\lambda:E_{m+1}\to E_m\), and put
\[
                    \Omega=d r\in Z^2(k,M).
\]
Let \(n\ge m+1\) and use a sufficiently large finite frame level \(E_n\). Let G be any geometric linear group at this level stable under the old arithmetic representation \(\rho_0\), acting trivially on M. It is harmless to replace A by \(B_0=A\times D\) with extra old factors and replace all old cochains by their inclusions on A. In the affine group for the action on \(E_{m+1}\), put
\[
       H=\lambda E_{m+1}\rtimes G,\qquad
       b_0(g)=(r(g),\rho_0(g)).
\]
We keep the linear coordinate through level n. Conjugation by \(b_0(g)\) preserves H, because G acts trivially on the first quotient. Although \(b_0\) need not be a homomorphism,
\[
                 b_0(g)b_0(h)=(\Omega(g,h),1)b_0(gh)
\]
and every translation by M centralizes H. Conjugation therefore gives a genuine finite Galois action on H. Regard H as the corresponding finite étale group over k.

For any H-torsor over an extension field with cocycle \(h(g)\), the affine cochain \(b'(g)=h(g)b_0(g)\) has a linear representation \(\rho'\) and translation \(r'\) satisfying
\[
                  d_{\rho'} r'=\Omega,\qquad
                          \lambda r'\in Z^1(E'_m).                \tag{97}
\]
Here the residual module is unchanged. This follows by multiplying the two affine terms and moving the defect past H. The equality is literal with the chosen frames. Changing the torsor lift by \(h_0\in H\) conjugates the affine cochain by \(h_0\). On the translation this is a linear change of frame, identical on M, and a coboundary.

### 38.2. Parameter space and specialization

The geometric input is a pointed smooth geometrically connected projective-open frame space \(\mathcal F\) with the indicated varying abelian scheme, frame and action of G by changing the frame. Use a normal projective compactification on which G acts and whose omitted set has codimension at least two. Here projective-open means an open in this compactification. In the pencil case this is precisely the level construction of [conductor_three, §§25.4, 26.4](conductor_three.md). Only the geometric component with the old residual frame is used. G may be a subgroup of the full geometric frame group. The following section gives a second input using unitary moduli.

Let V be a sufficiently large direct sum of regular representations of H with its descended action. Take
\[
     \bar Y=(\overline{\mathcal F}\times\mathbf P(V))/H,
     \qquad Y=(\mathcal F\times\mathbf P(V)^{\rm fr})/H .
\]
The H-action on the frame space is through G. Its arithmetic compatibility follows by taking the linear part of the conjugation above. The free locus has complement of codimension at least two, since every nonidentity element has proper eigenspaces and copies increase their codimensions. Thus Y is smooth and geometrically integral with the same codimension property in the projective quotient. There is a rational point P given by the old frame and a rational free coordinate. The abelian scheme descends and its level n at a point represented by a torsor is exactly the linear part in (97). Indeed for a frame \(\iota\) with \(g\iota=\iota\gamma(g)\), one has \(\iota^{-1}\rho'(g)\iota=\gamma(g)\rho_0(g)\) in the original coordinates. At P the torsor is trivial and the chosen old cochain is r.

Use the construction of §12.2. A general high-degree complete-intersection curve C through P lies wholly in Y. Over a prescribed finite old splitting field the pulled-back geometric H-torsor on C can be required geometrically integral by finite-cover Bertini. Enlarge the old splitting field to include all the finite cochains above, and any previous fixed data. Spread the proper curve, abelian scheme and finite étale torsor outside a finite set S including all old bad places, all ramification of the cochains and the places above three. For the finitely many places of S take small neighborhoods of P. The frame and torsor lift exist locally there on the same branch as P by étaleness. The finite local Kummer lifts needed below can be retained as well. Explicitly, for each fixed local point giving a required Kummer, a smooth chart lifts the point to the nearby abelian fibres. The torsor of division by \(\lambda^{m+1}\) is étale, so its class in the pointed frame is locally constant. This may also be checked at once on the entire finite diagram of division points over a finite splitting field, using the uniqueness of the lifts in disjoint neighborhoods and their Galois conjugates. These choices persist under local extensions.

As in §12.2 choose a large degree prime to three and a section of the system with pole divisor this multiple of P. At S approximate the section supported at P, and impose the single Hilbert condition on the pulled-back finite cover. The resulting residue field K has degree prime to three, remains disjoint from the stated old data, and realizes the full relative H on their kernel. At every place of K above S the new cochain is related to r by an affine change of frame as in §38.1. At other places the new variety has good reduction and \(r'\) is unramified. In particular \(y_m'=\lambda r'\) is Selmer everywhere.

### 38.3. The comparison, including classes arising after specialization

Identify the residual modules by the fixed frame. For every
\[
       a\in H^1(K,B_0[\lambda])
          \quad\text{first Selmer on both }B_0\text{ and }B'
\]
one has
\[
             \langle y_m',a\rangle_{\rm CT,B'}
                    =\langle y_m,a\rangle_{\rm CT,B_0}.           \tag{98}
\]
Here \(B'\) is the specialized variety. The equality uses residual pairings from the same polarized frame. In the product case the assertion applies in particular to classes a included on A alone.

To see (98), recall the finite cochain computation for the exact sequence
\[
      0\longrightarrow M\longrightarrow E_{m+1}
                    \xrightarrow{\lambda}E_m\longrightarrow0,
\]
with the analogous notation on a product. Use r for the global cochain above the first input and \(r_v\) for local Kummer cocycles lifting its local representative. The bottom discrepancies \(r-r_v\) have common differential \(\Omega\). The pairing against a is computed by their cup with a, corrected by a global two-cochain whose differential is \(\beta(\Omega\cup a)\), summed by local invariants. This is the usual cochain definition of the Cassels–Tate obstruction pairing. The fixed convention for the dual scalar may introduce a common unit on both sides. The correcting cochain exists by cohomological dimension two and is **identical for both computations** by (97), even when a does not come from k.

At old controls, before any local extension, choose the original \(r_v\) as a Kummer through order \(m+1\) of a point giving the m-digit Kummer. A coboundary adjustment realizes the desired literal projection. With the local choices of §38.2 the new Kummer above \(y_m'\) is obtained from this one in the changed frame, with the very same coboundary adjustment as for r. Its bottom discrepancy is identical because the frame change fixes M. Hence the two local contributions agree there. Elsewhere both global lifts and both local Kummer lifts may be taken unramified. The difference of the bottom discrepancies is then an unramified cocycle. Its cup with a is zero in local cohomology since a is unramified, proving (98). No uniform control of the global correcting cochain for varying a is necessary.

For a signed ground field \(k_0\) with \(k=k_0(\mu_3)\), use an eigenspace of the witness pairing nontrivially with the signed mark. If its module at order m has been twisted by a sign \(\sigma\) to descend the cocycle, take its lifting cochain at order \(m+1\) with the extra cyclotomic sign on the module. This makes \(\lambda\) equivariant between the given twists. The restriction to k of the descended witness gives the chosen class by the order-two inflation-restriction argument. The construction of H uses these twisted translation modules and the usual semilinear action on the linear coordinates. The centralization argument is unchanged. Compare the local pairings after adjoining \(\mu_3\). The comparison requires the same pointed frame and codimension assumptions over \(k_0\).



## 39. A unitary frame space with the required first matrices

The moduli input used here is the characteristic-zero fine moduli of polarized abelian varieties with an Eisenstein action and sufficiently deep full level, together with the minimal compactification of its unitary components. We specify the standard moduli theorems used, since no arithmetic good reduction statement for the whole compactification is needed.

### 39.1. Pointed component

Let \(\mathcal O=\mathbf Z[\zeta]\) and \(B_0\) a polarized abelian variety of dimension d with this action over k, Rosati inducing conjugation, with polarization degree prime to three. Use a signature \((p,q)\) with \(p,q>0\) and \(d=p+q\ge3\). If the original action is given only by the integral skew-adjoint operator \(\lambda^2=-3\), one may pass to the \(\mathcal O\)-saturation of the integral homology lattice at two. Algebraically this enlarges the original lattice \(\Lambda\) inside \(\tfrac12\Lambda\) by \((\lambda-1)\Lambda/2\), a finite subgroup of the two-torsion defined over the old field. Multiplying the Riemann form by four makes it integral on the enlarged lattice. The isogeny and its inverse up to a power of two preserve the primary data at three, and the scalar factor is a unit there.

Use an even n large enough so full level \(3^{n/2}\) is available. The frame moduli use the polarization type of \(B_0\), the action, and an isomorphism of level modules with that of \(B_0\) compatible with the action and the pairing. This is the usual full-level moduli with the arithmetic level frame twisted to give the identity frame at \(B_0\). Use the connected geometric component \(\mathcal F\) through this point. It is defined over k since the point is rational. Over the complex numbers, with integral homology \(\Lambda\) and Riemann form e of the old point, write
\[
             h(x,y)= e(x,\zeta y)-\zeta e(x,y).
\]
This is a Hermitian form linear in x. The group of \(\mathcal O\)-linear automorphisms of the lattice preserving e is exactly \(U(\Lambda,h)\). The component is the quotient of the connected unitary period domain of dimension \(pq\) by the level subgroup of \(U(\Lambda,h)\). In particular **all** integral unitary automorphisms act by changes of frame on that component. One can see this last point directly from the period description, since changing the integral marking by such an automorphism carries the domain to itself. Its finite group of frame changes contains the image at the chosen level, which is also the geometric monodromy image there.

We use the standard PEL moduli and Baily–Borel minimal compactification theorems in this form. The component is smooth at full level, carries the universal abelian scheme, and has a normal projective minimal compactification over its field of definition with the finite frame-change action. Equivalently use the canonical minimal compactification with full level, and descend the finite twist of the level by its functoriality. A boundary attached to an isotropic subspace of dimension a has period dimension \((p-a)(q-a)\). Thus the omitted locus has codimension at least \(p+q-1\ge2\). These are characteristic-zero inputs only. In §38.2 the integral models are required on a fixed proper curve inside the open, and there they are obtained by spreading out. With semilinear action over a signed defining field, twisting the level and the two embeddings of the Eisenstein ring together gives the same pointed description over that field.

### 39.2. Elementary first-matrix calculation

We will use an explicit hyperbolic summand in the integral lattice. One can arrange it by adjoining two \(j=0\) elliptic curves with opposite choices of the Eisenstein action. With principal polarizations their combined Hermitian lattice is \(\langle1,-1\rangle\), integrally hyperbolic. For example the vectors \((1,1),(1+\zeta,\zeta)\) are isotropic and have product one. One further elliptic curve can adjust the parity of the dimension. The curves can be taken as \(y^2=x^3+b\) for b nonsquare over k, so their first kernels have no invariants, being the order-three groups on \(x=0\) with nontrivial quadratic sign. Here \(\lambda=\zeta-\zeta^2\) up to reversing the two actions.

More generally suppose
\[
              \Lambda=(\mathcal O e_1+\mathcal O e_2)\perp D,
              \quad h(e_i,e_i)=0,\quad h(e_1,e_2)=c,
                          \quad c\in\mathbf Z,\quad 3\nmid c .
\]
Every vector of D modulo \(\lambda\) is represented by some \(a\in cD\). The transformations
\[
  e_1\longmapsto e_1,\qquad
  x\longmapsto x-\frac{h(x,a)}{c}e_1\quad(x\in D),\qquad
  e_2\longmapsto e_2+a+b e_1,\qquad
            b+\bar b=-h(a,a)/c
\]
are integral isometries, since the trace of \(\mathcal O\) is all of \(\mathbf Z\). Together with interchange of \(e_1,e_2\) their reductions take every nonisotropic residual line into the hyperbolic plane. If one plane coefficient is nonzero one first puts it on \(e_2\), then removes the D component by the displayed transformation. If the vector is entirely in D, use perfection modulo \(\lambda\) to make its \(e_1\)-coefficient nonzero first. Each of the two nonisotropic lines of a hyperbolic plane over \(\mathbf F_3\) lifts to an integral orthogonal rank-one summand by the hyperbolic basis of the preceding paragraph, now scaled by c. Hence every nonisotropic residual line lifts to an orthogonal direct rank-one summand.

The automorphism acting by \(\zeta\) on such a summand and trivially on the orthogonal complement fixes the residual frame. Its first matrix is a fixed unit times the orthogonal projector onto the line. These projectors span all self-adjoint matrices. In an orthogonal basis the diagonal terms occur directly. For two entries of equal norm use their sum and difference. For two entries of opposite norms use signed sums of both with a third basis vector, all nonisotropic, and the alternating combination over the two signs isolates the required cross term. Thus the first matrix of the residual-kernel geometric group is onto the full self-adjoint space. This uses elementary integral isometries in the given component and no density assumption on the original arithmetic Galois image.

On the two-digit space the subgroup imposing
\[
                            F W\subset W^\perp                    \tag{99}
\]
for a given residual subspace W has exactly all first matrices satisfying that condition. This is the inverse image of a linear subspace under the first homomorphism, and is stable under the original arithmetic conjugation when W is stable. Choosing this subgroup in §38.2 still gives the entire relative subgroup on specialization. For further restrictions on the geometric image one must check the corresponding stability again.



## 40. Odd dimension, zero rational torsion and preservation of the marked obstruction

This construction combines §§38–39 with a single gluing to the original pencil. The finite terminal assumption is (96). Suppose as before that the first residual image includes all independent labels, the first self-adjoint matrices occur on their common residual kernel, and that the mark has a second Selmer lift \(x_2\). Work over the field containing the cube roots of unity.

Take \(B_0=A\times D\) with three elliptic factors D as in §39.2, so that its dimension is eleven. Identify \(W\subset M\) with the original W in \(M_B=M\oplus D[\lambda]\). Use the terminal cochain on A inserted into this product. In the specialization (97) impose precisely (99) on the geometric first matrices. Denote the resulting eleven-dimensional variety by B over the new field K, whose degree is prime to three. The old data have retained their image and the relative first matrices are all self-adjoint matrices satisfying (99). The old and new first kernels need not be simple.

### 40.1. The matching and polarization

For either lattice T write \(T_{\rm mid}\) for the inverse image of W and \(T_{\rm lo}\) for the inverse image of \(W^\perp\) on that lattice. The two-digit module
\[
                            C_*=T_{\rm mid}/\lambda T_{\rm lo}
\]
has top W and bottom \(R=W^*\) by the residual pairing. For B this quotient agrees with the old one literally in the level frames. The extra elliptic factors of \(B_0\) make no contribution to the quotient. Condition (99) makes every geometric change of frame trivial on it. Thus on \(T_*=T_A\oplus T_B\) take the lattice L of pairs in the respective \(T_{\rm mid}\)'s with equal images in \(C_*\). Its two successive layers are the diagonal W and its orthogonal complement for the product with weights one and two. To see isotropy modulo three, it suffices in the pointed frame to check the original product \(A\times(A\times D)\). Two diagonal lifts on the A factors pair to three times the original pairing. A term in \(\lambda T_{\rm lo}\) pairs trivially modulo three with \(T_{\rm mid}\) by the residual orthogonality, and terms with two factors of \(\lambda\) pair trivially as well. The dimensions give maximal isotropy.

The resulting polarized quotient Z with lattice L has dimension nineteen and polarization of degree prime to three. As before there is a connected embedding of \(A'=A/U_0\) whose lattice inside L is \(\lambda T_{\rm lo}^A\), and likewise the other connected factor is \(B'=B/W^\perp_B\). The maps to the original factors are induced by \(L\subset T_*\), with the quotient in the other direction given by \(\lambda^2\). The residual kernel N of Z has layers
\[
                  W,\qquad W_\Delta^\perp/W_\Delta,\qquad R.
\]

### 40.2. Torsion

An invariant cannot have nonzero top w. On the kernel of the old data an arbitrary relative B first matrix subject to (99) would give middle displacement \((0,Fw)\) modulo the diagonal W. For each nonzero w we can make this nonzero. Indeed in (99) the map \(W\to W^\perp_B\) is arbitrary, since the specified bilinear form on \(W\times M_B\) is symmetric on \(W\times W\), and can be completed symmetrically.

For an invariant with zero top and middle representative \((m_A,m_B)\), the same relative group forces \(m_B\in W\). Otherwise some \(Fw\in W^\perp_B\) pairs nontrivially with \(m_B\), so the bottom displacement read against w does not vanish. Subtract the diagonal to obtain \((m,0)\) with \(m\in U_0\). The old full first image on the common residual kernel forces \(m=0\) by the same bottom test. Finally R has no invariants by the independent labels. Thus \(N^{G_K}=0\), and the same holds on the dual by the polarization. This also excludes all rational primary torsion.

### 40.3. The mark and its finite bound on liftability

As in §30 choose a geometric line \(\ell\) and arrange \(x_2\) by a coboundary so that its first projection is \(g\ell-\ell\in U_0\), representing the original mark. Let b be the class on \(A'\) obtained by the quotient map on \(x_2\), and \(\xi\) its inclusion in the first Selmer group of Z. It maps on the original old factor after the first division to \(\eta\) up to the common W correction as below. It has a representative in \((\lambda T_{\rm lo}^A,0)\) modulo \(\lambda L\).

In fact
\[
       \xi\notin\operatorname{im}\bigl[
               \operatorname{Sel}_{\lambda^{m+2}}(Z/K)
                       \longrightarrow\operatorname{Sel}_\lambda(Z/K)
                                         \bigr] .                 \tag{100}
\]
Suppose such a lift exists. In \(L/\lambda^{m+2}L\) arrange its literal first projection to be the chosen representative, via a coboundary. Its cocycle values on the original product are divisible by \(\lambda\), since they differ from the chosen representative by \(\lambda L\). Divide the product values by \(\lambda\) to obtain cocycles at length \(m+1\) on A and B. They are locally Kummer. Indeed for any local division point giving the projected cocycle at length \(m+2\), its multiple by \(\lambda^{m+1}\) is rational by the literal top vanishing. That point is therefore a division of a local point at length \(m+1\). This argument also applies after adjusting the local division by a torsion point to match the literal representatives.

On projecting these two length-\((m+1)\) classes to the first kernels we obtain
\[
                      \eta+a\quad\hbox{on A},\qquad
                         a\quad\hbox{on B},                       \tag{101}
\]
where a is a single W-cocycle, by the diagonal top of L. That it is a cocycle on W follows by subtraction and the residual module inclusions. In particular its old class is first Selmer on A as well as on B. Its pairing with the transported \(y_m'\) vanishes, since its class on B lifts through \(m+1\) and the scalar is adjoint to its negative. Hence by (98) its pairing with the original \(y_m\) on A vanishes. The same adjoint argument applied to the first entry of (101) now gives \(\langle y_m,\eta\rangle_K=0\). But this is the old nonzero pairing multiplied by \([K:k]\), a unit modulo three. This proves (100). In particular \(\xi\) is nongenuine, also after arbitrary further extensions of degree prime to three by restriction and corestriction. This step needs no separate finiteness theorem for the Tate–Shafarevich group of Z.

If the original mark also has a chosen Selmer lift of length \(j+1\) compatible with \(x_2\), the new \(\xi\) has a lift of length j by projecting that class to \(A'\) and including. The adjusted first projection in \(U_0\) makes this land in the stated finite kernel, and the local Kummer assertion follows by the same literal division argument. This preserves any specified finite lower bound in this manner, with loss of one digit.

### 40.4. Local pullbacks

We may include the local first-kernel conditions of the whole glued variety in the closeness prescription of §38.2. The finite group defining the isotropic quotient and its maps are available on the parameter family since the two-digit comparison is constant there. At a control, the local first Kummer subspaces of the fixed old product, of the new glued variety and of its connected factors agree in the chosen frames with those of the pointed model. Indeed one can retain all elements of each finite old Kummer image by the smooth-point argument of §38.2. Equality follows from the local dimension formula, since the finite kernels and the local scalar degrees are unchanged. Equivalently use both a subspace and the dual first condition. For this equality over the finite extensions occurring in the specialization, one can first choose the degree and local extensions, and use neighborhoods small enough for all of them. Over each nonarchimedean number-field completion only finitely many isomorphism types occur up to the chosen degree. This does not affect the freedom to approximate the section supported at P.

In the pointed model the two copies of A are identical. The invertible change of coordinates at three taking their half-sum and half-difference identifies L with
\[
                  T_{\rm mid}^A\ \oplus\ \lambda T_{\rm lo}^A\
                                           \oplus\ \lambda T_D .
\]
Both connected factors have a projection to the half-difference component that is a unit on their original A part. The extra D component of the second factor projects identically. These maps are induced by isogeny coordinates with denominators prime to three. Consequently the pullback of the ordinary first condition to each of the two factors is exactly its own first Kummer condition. Away from the controls all the varieties have good reduction, and inertia is trivial on the kernels, so the same assertion follows from the unramified condition. This removes the auxiliary local excess of §§19 and 37 in this particular construction. It does not impose a later scalar support or prescribe the local condition of a subsequent ramified twist.



## 41. A nonzero marked Tate–Shafarevich class with full residual movement

There is a stronger version of §§38–40. It starts on a **single** isogenous quotient of the original pencil. One side of its residual duality has vanishing cyclic kernel, which makes the next lift of the terminal witness a global cocycle. This removes the restriction on the deformation group in §38. The output has an absolutely irreducible residual module, no rational primary torsion and no cyclic kernel. The transported first class stays nonzero in the Tate–Shafarevich group.

Use a number field \(k\supset\mu_3\), a polarized old pencil A of dimension eight with degree prime to three, full independent label action, full old first matrix image, an old second locally Kummer lift \(x_2\) of the marked first class and a nonzero pairing (96). The last condition follows under nongenuineness and the old primary finiteness input. The geometric moduli input is §39. We allow the signed ground-field version explained below. The argument does not assert that the new variety remains a pencil on X or that the transported class still arises from labels.

### 41.1. The isogenous first class and a globally liftable dual test

Let \(D=A/U_0\), \(U_0=W^\perp\), with \(\pi:A\to D,\ p:D\to A\) and \(p\pi=\lambda\). Use the old second lift to obtain \(b=\pi_*x_2\in\operatorname{Sel}_\lambda(D/k)\) as in §30.3. Thus \(p_*b=\eta\). For clarity, before taking this image adjust the first projection of \(x_2\) to the representative \(g\ell-\ell\) in \(U_0\). The projection to D of a local second division then has rational first multiple, giving the local first Kummer on D. Write \(V_-=D[\lambda]\), with exact sequence
\[
                    0\to R=W^*\to V_-\to U_0\to0.
\]
We have
\[
                            H^1_{\rm cyc}(G_k,V_-)=0.             \tag{102}
\]
This is the elementary case of [e8-parity §119.1](e8-parity.md). The old residual kernel acts by all shears \(B:U_0\to R\), by the symmetry argument of §36.2. A cyclically trivial cocycle vanishes on the kernel of the entire linear image. On the shear group it is an additive function \(l(B)\in\operatorname{im} B\). Every such function is \(B\mapsto B u\) for one \(u\in U_0\), by considering a single column at a time and using that the corresponding map of R preserves each line. Subtract the associated coboundary. The remainder descends to the old residual group with values in R. Under the independent label group \(S_3\), the module \(R=\mathbf f^3/\mathbf f\mathbf1\) has no invariants and no first cohomology. For the latter use the permutation sequence and \(H^2(S_3,\mathbf f)=0\), which follows by restriction to the cyclic three-group where inversion negates degree-two cohomology. Inflation-restriction gives zero on the full old group. This proves (102).

In particular the everywhere locally trivial \(H^1(k,V_-)\) vanishes by Chebotarev. Global finite-module duality then gives
\[
                   \Sha^2(k,D^\vee[\lambda])=0.                   \tag{103}
\]
The Eisenstein action on the dual is the conjugate dual, so its scalar is the negative dual of the original and the finite module in (103) is the Cartier dual of \(V_-\).

Take the witness in (96), mapping first via the polarization to \(A^\vee\) and then by \(p^\vee\) to \(D^\vee\). Denote the result by \(u_m\). It is an m-digit Selmer class and its Cassels–Tate pairing with b is nonzero by functoriality and \(p_* b=\eta\). The local connecting obstructions to a lift through \(\lambda:D^\vee[\lambda^{m+1}]\to D^\vee[\lambda^m]\) vanish by the local point Kummers. Therefore (103) gives an **honest global cocycle**
\[
                 u_{m+1}\in Z^1(k,D^\vee[\lambda^{m+1}])
                    \quad\text{above }u_m.                       \tag{104}
\]
It is not required to be a local Kummer everywhere. Its local discrepancies give the nonzero pairing. This use of duality requires no finiteness of the Tate–Shafarevich group of D.

### 41.2. A polarized product

Use \(D\times D^\vee\), with the Eisenstein action just described on the second factor. Choose compatible polarizations \(\phi,\psi\) on the two varieties by averaging over the finite scalar automorphism group if necessary. For a sufficiently large integer n the symmetric matrix
\[
                           \begin{pmatrix}
                               3n\phi & 1\\ 1 & 3n\psi
                           \end{pmatrix}                          \tag{105}
\]
to \(D^\vee\times D\) is an actual polarization with degree prime to three. Indeed the off-diagonal entries are induced by the Poincaré bundle, and the large positive product polarization makes its tensor product ample. On three-torsion the map is just interchange. Compatibility with the action follows from using the conjugate dual. Insert b on D and (104) on \(D^\vee\). The paired value with respect to (105) is the old nonzero one, since the component paired with D is exactly the identity on \(D^\vee\).

Add \(l\ge2\) auxiliary elliptic factors with the first two of opposite signatures as in §39.2. Write \(B_0\) for this product with (105) and the added principal polarizations. Its dimension is \(d=16+l\), so **either parity** with \(d\ge18\) is available. No rational-torsion hypothesis is needed on this starting product.



### 41.3. A finite local formula for the obstruction

For a polarized product or deformation as here let \(x\in\operatorname{Sel}_\lambda\) be the first test and let \(u\in Z^1(B[\lambda^{m+1}])\) be a global cocycle with \(\lambda u\) locally m-digit Kummer. At each place choose \(c_v\) an \((m+1)\)-digit local Kummer with \(\lambda c_v=\lambda u|_v\) literally. The equality can be imposed by lifting a coboundary. Then \(e_v=u|_v-c_v\) is a cocycle in the first kernel. The scalar obstruction is
\[
                  \mathcal P(u,x)=
                     \sum_v\operatorname{inv}_v
                        \big(\beta(e_v\cup x_v)\big).              \tag{106}
\]
Here \(\beta\) is the first isogeny pairing using the polarization, with a consistent order of the two inputs. Changing the local Kummer above the same representative changes \(e_v\) by a local first Kummer. Indeed a local Kummer with zero lower projection is a first Kummer, by taking the multiple of its division point whose differential is literally zero. Thus (106) is independent by local Kummer duality. In the global-cocycle case (106) is precisely the Cassels–Tate finite obstruction formula up to the common sign of the adjoint scalar. One can see this directly in the definition using the exact sequence \(0\to B[\lambda]\to B[\lambda^{m+1}]\to B[\lambda^m]\to0\). The obstruction two-cocycle of the chosen global lift is zero, so the global correcting cochain is zero and the local discrepancies are exactly \(e_v\). In particular for (104) paired with b, (96) gives
\[
                            \mathcal P(u_{m+1},b)\ne0 .
\]

For the implication on the **new** variety one need not assume any nondegeneracy theorem. If x is genuine, take a global \((m+1)\)-digit Kummer X of the same point, with first projection x. The cup of u with X through the level-\((m+1)\) dual isogeny pairing has total invariant zero by global reciprocity. At each place the product of \(c_v\) with X has invariant zero by local Kummer orthogonality. By naturality of the isogeny pairings, restriction to the first kernel in the first argument is the first pairing against the first projection of X, up to the common adjoint sign. This proves \(\mathcal P(u,x)=0\). The same proof works if x admits a global \((m+1)\)-digit Selmer lift. Thus nonzero (106) proves that x represents a nonzero class in \(\Sha(B)[\lambda]\) and bounds its liftability.

### 41.4. Varying both honest cocycles and the residual representation

Let \(b_j\) be a locally Kummer lift of b to any retained length j available, with \(j=1\) always allowed. If the original lift on A is available through length \(j+1\) then the quotienting above supplies j digits as in §40.3. Fix a frame level \(n_0\) even and at least \(\max(j,m+1,2)\). This time take **the entire** group G of geometric frame changes on the component of §39.1 at this level. Use
\[
                   H=(B_0[\lambda^j]\oplus B_0[\lambda^{m+1}])
                                                       \rtimes G .
\]
The arithmetic action is conjugation by the affine homomorphism
\[
                 a_0(g)=(b_j(g),u_{m+1}(g),\rho_0(g)).
\]
The cocycles are inserted in their designated product factors. Since this is a homomorphism, G need no longer fix the residual module. The linear action of \(\rho_0\) normalizes G by the pointed arithmetic descent of the frame component. Additional finite lists of genuine cocycles or zero cocycles can be included at stated levels, increasing the level and translation product as necessary.

Form the free quotient Y of §38.2 with this H. It carries the polarized abelian scheme and two finite affine classes. In detail, on a point with chosen lift in its H-cover giving \(h(g)\), the affine cochain \(h(g)a_0(g)\) is a homomorphism by the cocycle equation for the conjugation action. Its linear part is the actual framed Tate action and its translations give the new cocycles. This construction also applies to the fundamental group of Y, by the same torsor and the pullback of \(a_0\) from the arithmetic group. It therefore gives finite étale classes on Y. At the distinguished rational point P they are the two original cocycles and the underlying variety is exactly \(B_0\). The finite geometric torsor above Y is connected because the component and the free projective-coordinate open are geometrically integral.

Choose the complete-intersection curve C through P retaining the connected geometric cover as in §38.2. **Choose the bad list after making this curve.** Spread out the proper curve, the polarized abelian scheme, its endomorphisms, the finite étale cover and both finite classes away from a finite set S of places of k. Include in S all archimedean places, those over three, all old bad places, and all ramification of the finite data. At every place outside S, every local point of C over every finite local extension extends by properness. The specialized abelian variety has good reduction there, and the specialized finite classes are unramified because they extend étale over the local integers. Consequently both classes, **including the top lift of the terminal witness**, are local Kummers there. Indeed the unramified subgroup equals the finite local Kummer subgroup at good reduction away from the isogeny degree. Thus (106) has zero local contribution at all new places outside S, without assumptions on how the selected number field ramifies there.



### 41.5. Retaining every nonzero local contribution

At a place \(v\in S\), fix old local Kummer representatives for \(b_j\) and for **the local comparison class \(c_v\) of (106)**. The second representative is through level \(m+1\). No condition says that \(u_{m+1}|_v\) is Kummer there. Keep this distinction throughout.

Choose a large degree N prime to three with \(\mathcal O_C(NP)\) very ample. For each finite place in S there are only finitely many isomorphism types of local extensions of degree at most N. For each type the following gives a neighborhood of P over that local extension.

* Lift points in the free quotient on the same branch of the finite H-cover as the rational lift of P. This is possible by étaleness at the rational point. In this lift the local torsor cocycle is trivial, so the two affine cocycles in the given frames are literally the old restrictions. The frames respect the polarization.
* The two old local points giving \(b_j,c_v\) persist as local points on nearby fibres by smoothness of the abelian scheme. Their finite division torsors agree with their original ones in the chosen level frames after possibly shrinking the neighborhood. Indeed over a fixed finite local splitting field all the individual division points lift uniquely in disjoint small neighborhoods by étaleness of the division map. The action of each Galois conjugation on these neighborhoods and the differences between division points are unchanged, hence the framed cocycles can be chosen literally equal. This also proves the claim with any prior coboundary adjustment on the chosen representatives. The argument holds at primes over three in characteristic zero by the local inverse function theorem.
* It follows that the local j-digit marked class and the m-digit terminal class are Kummer, and that the bottom discrepancy of \(u_{m+1}\) from the retained \((m+1)\)-digit Kummer has exactly the original value in the frame. Thus its local pairing with the first class is the restriction of the original one, with local invariant multiplied by the extension degree. If a different branch of the global frame is used, both entries undergo the same polarized linear change. The affine coboundary on the terminal lift is also applied to \(c_v\) and cancels. The coboundary on the first input does not change the cup invariant of the closed discrepancy.

Choose one bound for closeness at each v valid for all these extension types. At archimedean places the three-primary local groups cause no condition. Approximate the section with divisor NP on the whole linear system at all these places, so every point of the specialized divisor lies in the chosen neighborhoods over its field of definition. This follows from continuity of effective divisors on the proper curve, or directly by excluding the compact complement of each neighborhood for the finitely many extension types.

Use Hilbert irreducibility with these open conditions on the sections. Over the parameter space of sections the universal zero set is a projective bundle over C, and after base change to the connected finite cover of C over a prescribed finite old splitting field it remains integral. Thus we obtain a single point of degree N retaining the full relative affine group and disjoint from the prescribed old field. Write K for its field and B for the specialized polarized variety. Write \(b'_j,u'_{m+1}\) for the new classes, with projections \(b',u'_m\). The preceding paragraphs prove at all places that
\[
           b'_j\in\operatorname{Sel}_{\lambda^j}(B/K),\qquad
           u'_m\in\operatorname{Sel}_{\lambda^m}(B/K).
\]
At every old place the sum of local extension degrees is N. At every new place outside S the local contribution is zero, by §41.4. Hence
\[
                 \mathcal P(u'_{m+1},b')
                      =N\mathcal P(u_{m+1},b)\ne0.                \tag{107}
\]
By §41.3 the transported marked first class is nonzero in \(\Sha(B/K)[\lambda]\). This needs no finiteness input for the new variety. It persists after any further extension of degree prime to three by restriction and corestriction. The torsion and image conditions below persist when the appropriate finite image is retained.

### 41.6. The residual image and signs

The geometric group in this specialization contains the reductions of all the unitary isometries of §39.2. In particular on \(N_B=B[\lambda]\) it contains \(-1\) and every orthogonal reflection in a nonisotropic line, by using the negative sign on the corresponding rank-one summand. The resulting algebra is the full matrix algebra over \(\mathbf f\). Indeed the projectors are obtained from the reflections and the identity, and they span the self-adjoint space. In an orthogonal basis this gives every diagonal matrix unit and the symmetric pairs of opposite entries, from which multiplication gives all matrix units. Hence the residual module is absolutely irreducible, its equivariant endomorphisms are scalar, and \(N_B^{G_K}=0\). The polarization gives the same for the dual. The central \(-1\) gives zero first cohomology on the finite residual image and in particular no cyclic kernel. The geometric residual kernel supplies every first self-adjoint matrix by §39.2. The finite Hilbert condition supplies, independently of the prescribed old data, all translations on both retained cocycles through their stated levels and all geometric frame changes. Thus \(b'\) here is a mobile class.

In a signed construction choose an eigenspace of the old terminal witness pairing nontrivially with the signed mark. Project the obstruction-free lift (104) onto the required eigenspace by averaging, using the extra sign of \(\lambda\) between consecutive levels. It descends in the appropriately twisted module since the quadratic extension has order invertible at three. Use the signed translation factors in H. At the finitely many control places carry out the local comparisons after adjoining the cube roots of unity, imposing the resulting neighborhoods on the lower-field divisor. Hilbert disjointness includes that quadratic field. The assertions on (107) and the full geometric subgroup are over the field containing the cube roots of unity.

This is a transfer of **obstructions**. Under the old nongenuineness, finite terminal and second-lift hypotheses it produces a nongenuine first class with the retained finite levels. The construction uses only the cohomological input of §41.1 from the pencil. In particular no implication sending a geometric point of the new variety directly back to X is being asserted. A later argument forcing genuineness would need its own additional hypotheses.



## 42. Additional specializations with a prescribed local action

Here are local freedoms in §41, stated separately from any requested global scalar characters.

### 42.1. Frame stabilizers

Throughout §§39 and 41 the group G of frame changes is the **matrix image on the level module** of the integral isometries. Its action on the moduli scheme alone need not be faithful. For example a scalar automorphism can fix the framed moduli point up to isomorphism. On the universal object the stabilizer acts by the actual automorphism, and the additional projective factor makes the combined action free. Concretely, over a point \((B,\iota)\) the change to the frame \(\iota\gamma\) keeps the underlying B and acts by the natural identification of the two underlying objects. If the two framed points coincide, the isomorphism identifying their frames is the corresponding automorphism of B. Uniqueness at full level gives the group law. This distinction retains the central sign and allows the following local twists.

Take a large good finite place split in the finite old data in §41.4, away from three. At the distinguished frame of the product \(B_0\) take a cyclic group of polarized automorphisms generated by a scalar in \(\mu_6\) on one direct product factor and identity on the others. It is a group of integral unitary isometries. A tame twist at this place with these values can be realized in Y, the free quotient of §38.2. In fact choose the linear frame cocycle to be the given twist in the stabilizer. On its twisted local variety choose actual local Kummer cocycles at the specified two lengths. The lifted terminal comparison at this new place is required to be Kummer **through the last level**. Taking both cocycles zero always works. The resulting affine representation differs from the old one by a cocycle in H, by the formula \(h(g)=a'(g)a_0(g)^{-1}\). This also works if the old action is not split, provided the relative automorphisms form the appropriate crossed cocycle. The full translations in H allow the two local cocycles to be chosen independently.

The required torsor has an equivariant map to the frame factor by the fixed moduli point. On the projective factor the twist of the regular representation is a vector space by linear descent. Its free projective open has a rational local point, since the local field is infinite. Together these choices give a local point of Y with the asserted local polarized twist and cochains. All its finite-level conditions hold on an open neighborhood by étaleness and smooth-point lifting. If the full inertia is needed one may work after the fixed finite local extension killing the chosen inertia. At sufficiently large good primes the auxiliary fine level moduli and its universal polarized family with frame-change maps spread out. In the chosen local frame over this extension, nearby points reduce to the same special point as the distinguished product. The descent isomorphisms are the fixed frame-change maps, so reduction preserves them as well. Smooth proper base change over that extension then gives the same prime-to-residue-characteristic Tate module with its descent action.

### 42.2. A single distinguished branch and possible extra copies

For finitely many such extra places chosen before the curve C in §41.4, require C to pass locally through the designated neighborhoods. At the generic fibre over each completion cut through P and a second point of the indicated open with independent local first jets. The second point can be taken different from P. Global high-degree sections through P can approximate these local equations and jets, so the second intersection persists by smoothness. The same geometric Bertini conditions on the curve and its connected cover are Zariski open and can be retained.

At a designated place let Q be the resulting second local point on C. There is a positive integer r for which we can use r rational points close to Q, with all other points close to P, on a divisor of class NP for every sufficiently large N. Indeed on the local Jacobian the sums of \([P_i-P]\) with \(P_i\) in a prescribed small neighborhood of P contain an open set. Use \(g(C)\) points where the Abel differentials are independent and the inverse function theorem. For genus zero there is nothing to prove. The open set contains a coset of an open subgroup U. The local Jacobian is compact, so a positive multiple of that coset is U. Thus every element of U is obtained by a bounded number of such summands with positive coefficients. Choose r killing \([Q-P]\) modulo U, and take r distinct rational points close to Q with classes unchanged modulo U. Offset their sum by the points close to P, and pad with P to degree N. The points close to Q can all be simple. This realizes the indicated divisor class. A nearby section retains one simple local root in each of their disjoint neighborhoods. The other points stay near P by properness. One can first fix the neighborhoods for these good local data uniformly over extensions, using the smooth and étale charts at P. Equivalently here the old finite classes are zero and stay so near their split point.

At the remaining controls use the original divisors near NP of §41.5. The degree N is taken sufficiently large for the finite list and prime to three. Hilbert irreducibility as before gives the single global field. At the designated places each new copy has zero value of (106) by its chosen Kummer through the last level. At the points near P the old contribution was already zero there. Thus (107) still holds. This construction makes at least one branch available at each designated place. It may make extra copies, which must be treated as additional controls if a later scalar character is to act at only one branch.

### 42.3. Seven good coordinates or one moving line

In §41.2 take seven elliptic factors, so \(d=23\). At a place as above put the tame scalar \(-\zeta\) on the entire sixteen-dimensional \(D\times D^\vee\), with the other seven coordinates unchanged. Its inertia displacement on the first summand is a unit and the good part consists precisely of the seven elliptic coordinates. The retained two cocycles can both be taken zero locally. At an inert place for the cyclotomic quadratic over a signed ground field, this option requires the stated good old local data after the quadratic extension. The sextic character of a uniformizer has the required signed descent, since the Frobenius conjugates a sixth root of unity to its inverse there. Over the upper field the construction gives the same seven-dimensional good part. To prescribe the involution on the individual good lines one can use \(y^2=x^3+b_i\), varying the quadratic characters of the \(b_i\). On their first kernels the points at \(x=0\) have ordinates \(\pm\sqrt{b_i}\). Opposite choices of the Eisenstein action are still available on these elliptic factors. At an inert place the lower-field Frobenius must be compatible with the earlier old choices. In particular this paragraph does not infer the existence of an involution over a given quadratic character in an arbitrary finite extension.

At a separate split place one may instead put the scalar \(\zeta\) on just one of the explicit elliptic factors. Then inertia is residual-trivial, with first matrix a unit times the projector onto that line. On the line a first Kummer with nonzero inertia is supplied by the rational first torsion point at a split place. Indeed in a division of this point by \(\lambda^j\), inertia reads \((\zeta-1)/\lambda\) times a primitive vector in the corresponding normalized cyclic kernel, so its first reading is nonzero. The other coordinates may be zero. This is also a legitimate local choice for any added affine test, with the designated terminal test still Kummer through the required length. The two opposite-sign elliptic factors supply both residual norms. Conjugation by the retained geometric group realizes the corresponding residual directions, and independently chosen full translations on separate tests can be included as in §41.4.

### 42.4. Arithmetic output and limitations

The verified output of §41 is a mobile first class with a nonzero terminal pairing and any available old lift length reduced by one. The finite geometric kernel supplies the full first self-adjoint image, absolute irreducibility, scalar endomorphisms, no rational primary torsion on either side, and no first inflations from the finite residual image. The last statement also holds on adding disjoint bounded characters on which the old central minus sign still acts centrally and by minus one on the coefficients. These are the corresponding inputs for first-cohomology and translated-column tests. The first linear and affine fields can be retained at every fixed finite level specified in advance. The construction above allows designated local Kummer coordinates on honest affine test cocycles.

It does not compute the entire Selmer group after specialization. It does not show that every retained mobile is a genuine point, prescribe Cassels–Tate pairings other than the ones actually retained, construct the scalar characters of a metacyclic tower, or prove a comparison of all higher point sections in that tower. The arbitrary finite length retained in this argument cannot be read as a simultaneous infinite lift on a fixed variety. To transfer a conclusion back to the surface by contradiction one must force genuineness of the **transported** class, under further hypotheses actually met by the construction. The original point implication applies on the original nonglued pencil.



## 43. Cyclic triple covers mapping to the actual surface, simultaneously over an affine family

This is independent of §§38–42. In particular it keeps a geometric implication for **every** twist in a prescribed finite affine space. The construction below uses unirationality, ordinary triple-point curves, and a second smoothing with rational tails to arrange local solubility. We give the intermediate arguments separately.

Let X be a smooth cubic surface over a number field of degree prime to three, everywhere locally soluble. We consider the case in which no zero-cycle of degree prime to three has yet been obtained, and can work conditionally under its nonexistence. We may make auxiliary number-field extensions of degree prime to three. Include the cube roots of unity in the ground field. Fix \(s\ge0\) and write \(I=\mathbf F_3^s\). The desired family has equations
\[
          C_a:\quad y^3=d_a F(t),\qquad
                 d_a=d_0\prod_{i=1}^s u_i^{a_i}\quad(a\in I),      \tag{108}
\]
with the \(s+1\) cubic characters of \(d_0,u_1,\ldots,u_s\) independent. We will require a morphism \(C_a\to X\) for every a, over the **same** final number field. At the end F is separable of degree a multiple of three and the smooth projective models are understood. The size of this degree is not bounded independently of s here.

### 43.1. Uniform parametrizations over a field with a point

For a non-Eckardt point P on a smooth cubic X over an infinite field of characteristic zero or sufficiently large characteristic, there is a rational map
\[
                           \Phi_P:\mathbf P^b\dashrightarrow X
\]
dominant, with geometrically integral generic fibre, of uniformly bounded complexity. It can be given by one rational recipe in P and the cubic equation. In applications only a dense open of its domain, where it is smooth with nonempty geometrically integral fibres over a dense open of X, is used for prescribed values. At other parameter points a morphism into its domain of definition suffices.

Here are details. A general tangent line through P gives its third point \(\tau(P)\) on X. Use independent ambient vector parameters at each step to generate a general direction in the tangent plane. For example if l is the tangent linear form, use \(l(v)w-l(w)v\) with v,w variable, modulo P. The third point formula is rational and homogeneous, and this construction needs no preferred basis of a varying tangent plane. A tangent section through a point off all lines is an irreducible singular plane cubic parametrized by the tangent lines. Through a point on just one line it is the line and a smooth conic, and the same construction parametrizes the conic. Through an intersection of two lines which is not an Eckardt point the third component is a line not passing through that point. Thus after two successive tangent steps the image contains a curve whose general point is off all lines, or is already dense. In the two-line case a general point of the third line is on that line alone. After a third step the image is dense, since the varying irreducible tangent sections have distinct planes generically up to finite repetition by finiteness of the Gauss map. This gives a dominant parametrization \(\Phi_0\).

Take for \(\Phi_P\) the third point on the secant joining two independent values of \(\Phi_0\). We check the generic fibre over an algebraic closure of the constant field. For a general point x of X the map \(\iota_x(y)\) taking the third point on xy is birational and involutive. The geometric generic fibre in question is birational on its dense open to the fibre product of the two maps \(\Phi_0,\iota_x\Phi_0\) over X, with x now a generic parameter. Take the finite separable part of the function-field extension of \(\Phi_0\) and its Galois closure. In high characteristic separability and generic smoothness can be imposed uniformly here. For example the fixed rational recipe is separably dominant in characteristic zero for every non-Eckardt P. The condition of nonzero generic differential of full rank is constructible on the finite-type parameter space of smooth cubics and such points. The possible exceptions after spreading thus lie over finitely many residual characteristics.

Over the algebraic closure of the field of x, the two finite Galois closures just described are disjoint. One can see this on the blowup at the general point x, on which the secant involution is regular. Indeed the projection from x gives the degree-two anticanonical map of that blowup, with the secant involution as deck involution. There is no contracted line since x is off the surface lines. The branch curves of the first finite closure are the strict transforms of fixed curves on X, and there is no ramification on the exceptional over x, which is outside the fixed branch set. No fixed curve is taken to another fixed curve from this finite list for the generic parameter x. For a fixed general point y of the first curve, \(\iota_x(y)=\iota_y(x)\) varies dominantly, also for y on a surface line since the third-point map from a smooth centre is birational on its ordinary open. Consequently any common Galois subextension is unramified in codimension one. Purity and the trivial geometric étale fundamental group of a smooth projective rational surface give its triviality. This proves the disjointness. The remaining extensions after the finite separable parts are geometrically integral, so the generic fibre product is integral. All these computations concern the dense secant open. The image of the generic point in the first X-coordinate is generic there, and passage to the algebraic closure of the field of x does not add components supported on the discarded open complement.

The uniform finite-field consequence we use is the following. At all sufficiently large good residue characteristics, for any finite collection of these maps and conjugates of bounded cardinality, one can choose a rational target in X over the base residue field at which all required fibres have smooth rational points over their indicated residue extensions of degree at most three. Work on the smooth open with geometrically integral fibres of the maps. The excluded closed sets have uniformly bounded complexity by finite-type stratification, using the generic-fibre assertion for each P. The same is true for the dense smooth open and its fibres. Lang–Weil, uniformly in bounded dimension and degree, gives the target by avoiding the finite union of the excluded sets and gives points on each fibre. One can take conjugate choices on the conjugate factors. In a local field, lift the target using smoothness of X, then the fibre points by the submersion at these smooth points. This works even for ramified cubic extensions. A primitive local choice of coordinates of P in the tangent recipe realizes the indicated residue map. This argument only requires a uniform bound for a **fixed finite** number of maps at a time.

### 43.2. A cyclic point with good reductions

Choose an initial finite set S containing all small primes needed in §43.1 for the family size, all primes of bad reduction of X, the primes over two and three, and all exceptions in spreading out the finite set of geometric Eckardt points. Outside this set the geometric Eckardt points are precisely reductions of the old ones, by finite-type spreading. Enlarge S so that every residue field outside it has size larger than the number of these points. Choose a transverse axis whose cubic intersection has a local linear factor at each of the indicated places and whose reduction misses all Eckardt points elsewhere. At the specified places the local condition is open and attainable by taking a general line through a smooth local point.

For an elementary avoidance argument use the affine chart of lines written as graphs \(x=A y\) between two coordinate two-spaces. Choose the first row of A by weak approximation integral outside S and avoiding the first equality at each geometric Eckardt point with \(y\ne0\). Only finitely many additional primes can now admit such a point satisfying the first equation modulo that prime. At each choose the second row avoiding the finite union of proper affine conditions from the second equality. Points reducing to \(y=0\) are automatically missed. The residue size bound suffices even for conditions over an extension of the residue field. Weak approximation integral outside S, with these additional congruences, and ordinary genericity give the required line.

Unless an old point is already obtained, the cubic is irreducible. Adjoin its discriminant square root, of degree at most two, to make the label field \(L_0/k\) cyclic cubic, writing k again for the enlarged base. It is split at the designated places because the linear factor there remains and the discriminant is now square. Choose a Kummer representative \(d_0\) and \(P_0\in X(L_0)\) from the line. Its reductions outside S are non-Eckardt. These properties persist on further base change.

### 43.3. All the cubic fields in (108)

Let \(G=\mathbf f^s\). In the following finite quotient use a copy of \(\operatorname{Res}_{L_0/k}X\) for every \(a\in I\). Its geometric coordinates are indexed by j modulo three with the common initial Galois shift given by the character of \(d_0\). On their product let \(g\in G\) act in the a-th triple by shift \(a\cdot g\). The complement of the free locus has codimension at least two, since for a nonzero g at least one whole X-triple must be diagonal for a fixed point. The same codimension statement holds after excluding every coordinate on the finite set of Eckardt points. The product is projective and geometrically integral. Its free quotient has a rational point given by \(P_0\) and its two conjugates in each triple, with the G-torsor split there.

As in §38.2 take a smooth projective complete-intersection curve through this point in the free open of the projective quotient, avoiding all the exclusions. The pullback cover is geometrically connected by finite-cover Bertini. Spread out the proper curve, cover and coordinate maps away from a finite enlargement of S, retaining the avoidance of the Eckardt locus there. Choose a single closed point of large degree prime to three by Hilbert irreducibility with the full G-cover and the old constant field \(L_0\), close at all exceptional places to the divisor supported on the split rational point. The arithmetic G-torsor supplies the new s characters, independent also of \(d_0\) by the Hilbert condition. The coordinate shifts give points \(P_a\) of X over the respective cyclic cubics \(L_a=k(\sqrt[3]{d_a})\) of (108), after again renaming the enlarged ground field k. Use the common choice of generator or invert the new characters according to the shift convention.

At the original S all these cubics remain split. Away from S the \(P_a\) have non-Eckardt reduction. At the finitely many extra places used for spreading, this follows from the local branch of the split torsor near the original point and the originally chosen reductions. At other places it follows by properness and the exclusions on the spread cover. For \(s=0\) simply keep the original field and point. Thus all the uniform large-residue-field constructions of §43.1 are available wherever the cubic extension is not already split.



## 44. Simultaneous smoothing of cyclic triples with maps to X

Keep the fields and \(P_a\) of §43.3. For each conjugate of \(P_a\) use the corresponding parametrization \(\Phi\) of §43.1. On its projective source use an affine chart for interpolation, with the rational map to X defined by forms of the same degree after removal of the common polynomial factor. Its indeterminacy has codimension at least two. Shrink the smooth fibre open in §43.1 as needed to meet the chosen affine chart. In the tangent construction one can take the original dense affine parameter space, independently of the point. The maps are chosen conjugately.

### 44.1. A singular fibre and the conductor conditions

For each a form the incidence variety of a point of X and, in the three conjugate sources of \(\Phi\), a lift of that point by each of the three maps. Use the smooth opens with geometrically integral fibres. Equivalently take the fibre product of the Weil restriction of the parametrization with the diagonal X over \(\operatorname{Res}_{L_a/k} X\). The indicated open is geometrically integral by its map to X. Use the product of these incidences for all a, with independent X targets for the different a. Call it Y. Choose one closed point of Y with residue field M and a primitive element \(\theta\). The degree r may be taken arbitrarily large and we take \(r\ge2\). For example use a finite extension of a closed point field and treat all its embeddings as the data over the conjugates of a primitive element of this larger field. Write g for its monic separable polynomial of degree r.

Over \(\mathbf P^1\) use the finite flat cyclic curves
\[
                           y^3=d_a g(t)^3 .
\]
The generating variable is a fibre coordinate of \(\mathcal O(r)\). Geometrically the normalization consists of three projective lines, conjugate by \(L_a/k\). Above a root of g there is an ordinary triple point. At such a point functions on the three normalization branches equal to a common constant modulo \(g^2\) descend. More generally on an open where the three scalar roots of \(d_a\) have been fixed, the normalization algebra is three copies of the parameter ring and the original subalgebra is generated as a module by the constant diagonal, g times the first cyclic character vector, and \(g^2\) times the second cyclic character vector. This proves the conductor inclusion even for a multiple root. In particular maps to an affine target which agree to a common value with zero first derivatives on three simple branches descend. The assertion is local and can be checked over an affine neighborhood of the common point in X.

On each normalized line choose a morphism \(v:\mathbf P^1\to\mathbf P^b\) of large common degree n. At all the r parameters prescribe as value the corresponding lift given by Y and require vanishing first derivative. Over \(L_a[t]/g\) these are coherent data by the incidence construction. One may interpolate affine coordinates modulo \(g^2\) and take the initial projective coordinate equal to one modulo \(g^2\). Choose the remaining coefficients generally and conjugately. For \(n\ge2r\) the constraints leave full evaluation off the specified points. Thus the maps can avoid every indeterminacy of \(\Phi\) by the codimension-two incidence count, with no common zero of the coordinates. At the specified points the values lie where \(\Phi\) is smooth. The composites \(\Phi v\) on the conjugate components descend to a map to X over k by the preceding conductor calculation. The conjugate choices are made over infinite fields, so the finitely many genericity requirements here are compatible.

### 44.2. Smoothness of the simultaneous parameter and its branch image

For each descended map \(F_a^0\) we have
\[
                        H^1((F_a^0)^*T_X)=0 .                    \tag{109}
\]
Indeed on a normalization component the differential gives a generically surjective map from \(v^* T_{\mathbf P^b}\) to \((\Phi v)^*T_X\). Its cokernel is torsion. By the Euler sequence the source has vanishing first cohomology also after twisting by minus twice the degree r parameter divisor for sufficiently large n. The same holds for the target by right exactness of first cohomology on a curve and the torsion cokernel. On the whole curve the pushforward of the normalization bundles twisted by this negative divisor is contained in the desired bundle with quotient supported on a finite scheme, by the conductor inclusion. This proves (109). It works for multiple roots as well if the branch maps are constant to order \(g^2\) there and generically meet the smooth locus of \(\Phi\).

Let f vary through monic polynomials of degree \(3r\) and use the simultaneous relative Hom scheme of maps \(y^3=d_a f(t)\to X\), for all a. It is locally of finite type since the sources and target are projective and the source families are flat. The projection to the polynomial space is smooth at the constructed point by (109). Explicitly the obstruction to lifting each map over a square-zero base thickening is the Čech one-cocycle of differences of its local lifts with values in the pulled-back tangent bundle, tensored with the square-zero ideal. Local lifts exist by smoothness of X and the one-cocycle can be removed by (109). The same argument for the finite product uses the direct sum. Take the geometrically integral component through the constructed smooth rational point P, on a smooth open retaining P.

Over geometric constants this component also contains a smooth point above
\[
                                 f(t)=t^{3r} .                     \tag{110}
\]
Here is the connectedness argument. First vary the r distinct roots of g, independently varying the r sets of incidence data in Y. The affine interpolation spaces with prescribed coordinate jets form affine bundles over this geometrically integral parameter space. Their nonempty open where all maps are defined and (109) holds lies in the same smooth component as the original point. In particular it permits all r sets of values to come from the same geometric point of Y. Now take the polynomial coordinates on each component to have the form of a fixed affine lift vector plus \(g^2\) times polynomial vectors. Let g range over all monic degree r polynomials in this last family, including \(t^r\). Morphism and generic smooth-locus conditions are still nonempty open on these interpolation fibres by the same dimension count. The conductor calculation and (109) apply at every such g. The families give actual algebraic maps of the varying singular curves by the conductor inclusion, with the same polynomial formula locally when roots coincide. Their smooth points thus meet and remain in the same component. This proves (110).

The resulting geometric branch group on the generic separable locus is \(S_{3r}\), with independent cubic Kummer characters of all pair differences over the ordered roots. For the first assertion take the finite flat ordered-root cover of the monic coefficient space. The fibre over (110) has just one geometric point. Its pullback to the smooth Hom parameter is smooth at this point by base change from the smooth projection, since the ordered-root space is affine space. Every dominating component of the finite pullback must pass through this point. Thus the generic ordered-root cover is integral. For the second assertion, in the regular local ring of this point the pair differences give distinct height-one primes, since the ordered-root coordinates are part of a smooth system of parameters. The valuations at these primes exclude every nonzero relation modulo cubes. The same argument uses general binary forms with unit leading coefficient by dividing by that coefficient.

### 44.3. Preventing new uncontrolled local obstructions

We record the choice of a projective interpolation curve precisely. The locus of geometrically **cubic powers up to scalar** in the projective space of binary forms of degree \(3r\) has codimension \(2r\). A curve in a compactification of the Hom parameter could meet exceptional divisors over this locus. To avoid this problem, first take a general quasi-finite slice. On a quasi-projective smooth part containing P, cut to the dimension of the monic coefficient space by general high sections through P. Prescribe independence on the relative tangent kernel at P, so the resulting map is étale there. The slice is geometrically integral and can retain geometric integrality of the pullback of the finite ordered-root and difference-character cover. Use the normalization in this cover on making the cuts, and the finite-map Bertini argument of §12.2. Only a finite base set is imposed. After each general cut the pulled-back linear system away from the base set has image of dimension at least two before the last cut. Equivalently apply Bertini irreducibility on the base-free open to these generically finite maps. The initial connectedness required for this argument was proved using (110).

Take the normalization of the projective coefficient space in the function field of this slice. Before choosing the curve impose the additional cubic normalization and avoidance of the two-hyperplane intersection in §46.3 to keep the leading valuation divisible by three. The second linear form there is chosen with value one at P. It is finite and contains the slice locally around P by the quasi-finite form of Zariski's main theorem. Use a projective complete-intersection curve through P in this normalization, again retaining the connected finite cover. It can be chosen smooth and geometrically integral, avoiding the inverse image of the cube locus **except at P**, since that inverse image has codimension at least two. All these conditions are geometric open conditions on the cutting systems. Work on the open of the curve containing P and its generic point where the old maps are defined. The projection to binary forms extends everywhere on the proper curve.

Spread out this curve, its coefficient map, and the neighborhood of P with the maps of cyclic covers. Outside a finite enlargement of the bad list the inverse image of the cube locus on geometric fibres is supported at P. At a place of sufficiently large residue size, if the reduced binary form is not a cube up to scalar, the cyclic curve is geometrically integral. Indeed a rational-function cube would give all zero multiplicities divisible by three and hence a binary-form cube over the algebraic closure. The smooth locus then has a residue point for sufficiently large residue size, uniformly in the fixed degree, by the Weil bound on the normalization and removal of the bounded singular preimage. Include all ramified and nonunit places of the \(d_a\) in the finite list. At the remaining good places the local points therefore lift whenever the curve parameter does not reduce to P.

Choose a single Hilbert point on the projective curve by a large degree prime to three, preserving the joint branch and difference data and all the character fields, and close to the divisor supported on P at the whole finite list. Avoid the finitely many places of the parameter curve where the geometric maps are undefined or the polynomial is inseparable. Write k again for the resulting common number field and f for the specialized monic polynomial, and denote the smooth curves and maps by
\[
                C_a^0:\ y^3=d_a f(t),\qquad F_a:C_a^0\to X .
\]
We retain (109) on the smooth fibres and the property that each map meets the good target open for the parametrizations. The latter holds at the original component values and may be retained by open conditions. All the maps are nonconstant, for example by the positive degree of the restricted hyperplane bundles in the flat family.

At every place where one of these curves lacks a local point we have the following specific information.

* It lies outside the original small set S of §43.2. At those small places all \(d_a\) split and the original split curves have smooth local points off g, which persist by closeness.
* There is a common local parameter t with \(f(t)\) a nonzero cube and chosen cube root z. For each a, the values on the three branches \(y=\sqrt[3]{d_a}\,z\) of \(F_a\) admit smooth preimages in their corresponding conjugate \(\Phi\)-charts, over the local cubic algebras. One may require membership in the good target open of §43.1.

For the second assertion, at the finite list of exceptional places use a general rational t in the original split-branch computation over the \(L_a\). Its values at P are \(\Phi v(t)\). They have smooth preimages at general t by the choice of the maps, and \(g(t)\ne0\). These properties persist in a neighborhood of P by the local implicit function theorem, also over local extensions. At all other places with a failure the parameter must reduce to P by the preceding cube-locus avoidance. Choose a residue parameter away from the finitely many exceptional values in the split-branch computation. Their number is bounded in terms of the fixed data by spreading out, so include all small residue exceptions before imposing the Hilbert conditions. The value of f reduces to a nonzero cube \(g(t)^3\), and Hensel gives z. The branch images reduce to the old images with the supplied smooth preimages. Hensel on the smooth charts lifts them over each local factor. Thus the assertion covers **all** possible new failures. There are only finitely many of them by good reduction of the specialized curves. We have not yet imposed local solubility at these failures. The next step does so while retaining the maps to X.



## 45. Rational tails and local solubility at the remaining places

We use a second family with a noncube form on the old component. This is important for the **new** places arising in the second specialization. The additional tails will be triples of projective lines meeting at a common ordinary triple point. They are joined to the old smooth curve at the three points of one unramified fibre.

### 45.1. Choosing the attachment data

Keep the simultaneous curves and maps of §44.3. Let S' be the finite set of places with a missing local point on at least one \(C_a^0\). Consider the following incidence data over k.
 
* Choose a parameter \(\theta\) off the branch set and a value \(z^3=f(\theta)\).
* For each a and each embedding of \(L_a\), choose in the corresponding source of \(\Phi\) a smooth lift of \(F_a(\theta,\sqrt[3]{d_a}\,z)\).
* Independently for each a choose one common target in X with three smooth lifts in the conjugate \(\Phi\)-charts as in §44.1.

Use the open ensuring geometrically integral nonempty fibres of the parametrizations. The incidence is geometrically integral. Indeed \(z^3=f(\theta)\) is geometrically integral, the middle step is generically a product of geometrically integral smooth fibres, and the last step is the previous Y. The coefficient t on the first curve is nonconstant. These data have local points at every place of S'. The first two steps are §44.3. The last step follows from §43.1 because these places are outside the original small set and the old \(P_a\) have non-Eckardt reduction there. In a local product of fields choose lifts separately over the factors. Geometric characteristic-zero open conditions can be imposed as well, by perturbing smooth local points.

We may take **one** closed point of this incidence, with \(\theta\) generating its residue field M, and with a degree-one local branch at each place of S'. Here M is an auxiliary field of arbitrary degree. To see this, take a smooth affine open meeting all the indicated local opens and a general generically finite linear projection to affine space of the same dimension n. It can be required étale at points in those opens. The projection can also be required to have distinct \(\theta\) values on a general geometric fibre. The off-diagonal pair locus with equal \(\theta\) has dimension at most \(2n-1\), and equality of the n projected coordinates imposes n independent conditions on a varying linear projection at any distinct pair. The bad pairs in a general projection thus do not dominate the target. Hilbert irreducibility on the target with the local open conditions gives the asserted closed point. There is no requirement that the local fields at different places be related. If S' is empty the same construction works without approximation.

Write h for the monic polynomial of \(\theta\), of degree e. It is separable and coprime to f. All the data above are defined over the corresponding quotient \(k[t]/h\), using the cubic algebras there, and at each of the places of S' the polynomial h has a specified simple local root.

### 45.2. The flat family and its maps at the special point

Put \(D_0=3(r+e)\). Take variables \(f',h'\) monic of degrees \(3r,e\), a scalar u and a polynomial A of degree strictly less than \(D_0\). Near the point
\[
                         (f',h',u,A)=(f,h,0,0)
\]
use the base curve given by blowing up \(\mathbf P^1\) over the parameter space along \(h'=u=0\). Restrict initially to h' simple and disjoint from the zeros of \(f'\). Write E for the exceptional divisor. This is a flat family of projective curves, with the node charts given by \(xy=u\). The section
\[
                         f'(h')^3+u^3 A                            \tag{111}
\]
vanishes to order at least three along the centre of the blowup. It therefore defines a section of \(\mathcal L^3\) for \(\mathcal L=\mathcal O(r+e)(-E)\). Use the finite flat cyclic covers for \(d_a\) times that section. Over \(u\ne0\) the original binary form is (111). At \(u=0\) the main component has equation \(y^3=d_a f'\); in the coordinate \(w=h'/u\) on a tail over a root of h' the equation is
\[
                        y^3=d_a(f'(\theta)w^3+A(\theta)).
\]
The attachment to the main component is at infinity on the tail, with the three points specified by the old fibre. In particular at the chosen special point each tail is a split triple over the applicable cubic algebra, with coefficients at infinity \(\sqrt[3]{d_a}\,z\). The central curves have ordinary nodes at the attachments and an ordinary triple point at zero on each tail.

Use \(F_a\) on the main components. On each normalized tail line take a map to the same source of \(\Phi\) as in §45.1, of large fixed degree n'. Require its value at infinity to be the specified lift of the old image, and at zero to be the specified lift of the common target with vanishing first derivative. These are linear interpolation conditions in homogeneous coordinates after choosing lifts, and all conjugate data are respected. As before a general choice avoids the indeterminacy and gives a genuine map to X by composition. At infinity the maps have the right common value with the corresponding point of the main component. At zero the conductor calculation gives descent across the triple point. This makes simultaneous maps to X at the central fibre over k.

Their tangent pullbacks have zero \(H^1\). The main component has (109) by the previous specialization. On each normalized tail the vanishing holds even after twisting by minus twice zero and minus infinity by the same Euler sequence argument, taking \(n'\) sufficiently large. Normalize only the ordinary attachment nodes for a moment. The tail maps then allow arbitrary values at all attachment points, since their branch sections may be taken to vanish to second order at zero. This gives surjectivity of the node-difference map. The triple-point calculation and the main vanishing finish the proof. Thus the simultaneous relative Hom scheme is smooth over the new parameter space at the specified rational point, here called Q. We use its geometric component through Q.



### 45.3. Full monodromy on the new component

The branch and difference-character assertions of §44.2 hold with the new degree \(D_0\). We justify that the component in use actually reaches a full collision. An argument using only the small local deformations near the chosen simple attachment points would be insufficient.

First stay on \(u=A=0\) and let the main maps vary in the simultaneous component of §44.2, on its smooth open with (109). Geometrically order the e attachment parameters. The incidence with the e choices \(z_i^3=f'(\theta_i)\) is smooth over the main parameter, away from zeros of \(f'(\theta_i)\) and coincidences. Its geometric generic fibre is integral, being an open of the e-fold product of the smooth curve \(z^3=f'(t)\). The total open is therefore integral. This uses that every component of a smooth space over an integral smooth base dominates an open of the base. Over the original split form \(g^3\) this argument includes the choices \(z_i=g(\theta_i)\). The choices of the lifts of the old images and of the new common targets, using the smooth geometrically integral opens, preserve irreducibility. The tail interpolation conditions give open subsets of vector bundles after choosing local coordinates for the lift vectors. In particular all the resulting points of the smooth relative Hom scheme lie in its component through Q.

Specialize within this geometric family to the original split main form \(g^3\) and the maps \(\Phi v\) of §44.1. Take the new distinct attachment parameters general and away from the zeros of g. The lifts at the attachments can be the **actual** values of v there. They lie on the required open by the construction of §44.1 at the prescribed points and genericity away from them. Thus the maps on the main and tail lines fit together already on the projective source of \(\Phi\), with the same \(\Phi\) for each continued sheet. We can now smooth just the attachments, keeping \(f'=g^3\) and \(A=0\) with h' fixed.

Here is that smoothing on the blowup. The normalization by sheets in this split family consists of copies of the blown-up rational-curve family. The splitting scalar is \(g h'\) divided by the exceptional equation, which vanishes on the old marked sections and the sections meeting the tails at \(w=0\), and is nonzero at the attachment nodes. For each sheet use the line bundle
\[
                      \mathcal O(n+n'e)(-n'E)
\]
of degree n on the main line and \(n'\) on each tail at \(u=0\). The homogeneous-coordinate sections of the central maps to the projective source agree at the nodes after rescaling the tail tuples. They extend for varying u with the prescribed projective values and zero first derivatives at every old and new triple-point section. Indeed after imposing the double jets the degrees are \(n-2r\) on the main line and \(n'-2\) on each tail. The first cohomology vanishes and values at the nodes can be supplied from the tail components. Cohomology and base change give the extension of sections, using lifts of the initial homogeneous jets in local trivializations. The no-basepoint and defined-composite conditions are open by properness. The conductor calculation then gives the maps on the whole split cyclic family. At a node of the base the covering is étale, so no additional conductor condition occurs there.

For \(u\ne0\) this reaches the ordinary split model with the \(r+e\) distinct triple parameters of \(g h'\) and maps obtained by composing the sheet maps with the original parametrizations. At this stage the polynomial A is a free variable, and varying A alone varies the entire monic polynomial (111). Thus over \(u\ne0\) the family of base parameters is, locally on the base, just the monic polynomial family with extra independent parameters \(f',h',u\). The argument of §44.2 now moves all \(r+e\) triple points to one point. In that interpolation argument one may freely allow the homogeneous jet tuples to be arbitrary units times the fixed affine value modulo the double jets. The space of these units is an open of an affine space and connects the previous tuples to the normalized ones. The degree bound \(n+n'e\ge 2(r+e)\) holds. Consequently the smooth component through Q contains a point with \(u\ne0\) above a pure \(D_0\)-th power and smooth projection to the coefficients. The ordered-root and pair-difference independence proof of §44.2 applies at this point.



### 45.4. Avoiding the cube locus everywhere on the final projective curve

Use a quasi-finite slice as in §44.3, this time étale at Q over the **whole base of (111)**. Compactify that base by the product of the two polynomial projective spaces of \(f',h'\), the u-line and the projective completion of the affine space of A. The rational binary-form map has no divisorial indeterminacy or divisorial preimage of the cube locus. To verify this, on the affine base with \(u\ne0\) it is unrestricted by varying A. At the generic point of \(u=0\) the form \(f'(h')^3\) is nonzero and not a cube. In homogeneous coordinates write the map as
\[
                   u_0^3 A_0 f'(h')^3+
                         u_1^3 a_f a_h^3 A ,
\]
where \(a_f,a_h\) are the two leading coefficients, \(A_0\) the coordinate at infinity of the affine space of A, and \(u=u_1/u_0\). At the generic points of \(a_f=0\) and \(a_h=0\) the first term is nonzero and not a cube. At \(u_0=0\) and \(A_0=0\) the second term is a general form with one simple root at infinity. This checks every remaining divisor. In particular the bad set has codimension at least two. **Q itself lies outside it**, since \(f h^3\) is not a cube.

Normalize this compactified base in the field of the slice. Impose also the additional cubic normalization and intersection avoidance of §46.3 with second form of value one at Q. The intersection has no divisorial preimage since a general second hyperplane misses the generic image of each of the finitely many divisors over the first hyperplane. Its simple-pole test uses the open with u nonzero and A free. Take a general projective complete-intersection curve through Q in the normalization, retaining the geometric covers as in §44.3. It avoids the bad set completely. Require its local coordinate u to have a simple zero at Q and, along the curve, write \(A=u A_*+O(u^2)\), with \(A_*\) nonzero at the roots of h. These are open tangent conditions possible by étaleness of the slice to the indicated base. The finite-cover Bertini choices remain possible. Thus the binary-form map on the whole proper curve has image disjoint from the closed locus of cubes. After spreading out, this holds on all fibres outside a finite list, by properness. At these places, increasing the list for the degree bound and all ramification of the constants, the same smooth-point argument as in §44.3 gives local points for every smooth specialization over arbitrary local extensions.



### 45.5. The final local choices and Hilbert section

Enlarge the final finite list to contain S'. At its other places the main curves \(C_a^0\) have local points. They can be chosen away from all attachments and branch points, since the smooth local curves with a local point have infinitely many in every neighborhood. Their points persist under a sufficiently close parameter on the comparison curve. This holds uniformly over the bounded local extensions used below.

At a place in S' choose the distinguished simple local root \(\theta_v\) of h. The identity (111) on the comparison curve gives locally
\[
                    F(t)= f'(t) h'(t)^3 + u^4 \widetilde A(t,u),
                 \qquad \widetilde A(t,0)=A_*(t).
\]
The local analytic function \(-\widetilde A(t,u)/f'(t)\) near \((\theta_v,0)\) is its nonzero initial value c times a cube of a unit analytic function with initial value one. This follows from the local inverse function theorem for cubing at one. If u is sufficiently small and nonzero with \(c u^4\) a cube, the equation for a root of F near \(\theta_v\) becomes
\[
                        h'(t)=(c u^4)^{1/3}\cdot(\text{unit near one}).
\]
It has a solution over the local field of the parameter by the simple-root implicit function theorem. The unit and solution persist over finite local extensions. A root supplies the point with \(y=0\) on **every** curve simultaneously. We only need to prescribe the cube class of u, since \(4=1\bmod3\).

There is a single Hilbert specialization satisfying all these conditions, including the cube classes at **all branches**. On the proper comparison curve choose N sufficiently large, prime to three, and a section of \(\mathcal O(NQ)\) with divisor \(NQ\). Near Q let its coefficient in a local frame be \(u^N b(u)\) with \(b(0)\ne0\). At a place of S' perturb this section by subtracting \(\alpha\) times a section locally \(b_1(u)\) nonzero at Q. Choose \(\alpha\) sufficiently small and nonzero with the cube class making
\[
          [u]^N=[\alpha\, b_1(0)/b(0)]
\]
the required condition. This works since N is a unit modulo three. All local roots of the perturbed divisor are close to Q, and the quotient \(b_1(u)/b(u)\) has its initial cube class there. The equation and hence the class condition hold in each local root field. For an open approximation condition one can take the perturbed divisor separable by the characteristic-zero pencil with the nonvanishing section and shrink the neighborhood of its coefficients. At other places in the finite list approximate the divisor \(NQ\). All extension degrees at issue are at most N, so one may take the required neighborhoods uniformly. At all other places no approximation is necessary by §45.4.

Apply Hilbert irreducibility to the full linear system retaining the connected finite branch and pair-difference cover and the previous constant fields, including all the cubic characters. Avoid the finitely many exceptional parameters of the comparison curve where the original morphism data do not extend, \(u=0\), the binary leading coefficient vanishes, or the form is inseparable. The resulting **one** closed point has degree N prime to three. This proves simultaneous local solubility of the curves (108) with the new binary form of degree \(D_0\), and retains their morphisms to X over one common number field. In the next section we record exactly what is gained arithmetically.



## 46. Fixed branch degree and everywhere unramified affine twists

The affine dimension in (108) can in fact be made **arbitrarily large with one fixed branch degree**, and the new characters can be taken trivial locally except at good or single-double-root reductions. One first uses §§43–45 only with \(s=0\). This gives a single everywhere locally soluble smooth curve
\[
                           C:\quad y^3=d_0 F_*(t)
\]
with a map to X. Its degree \(D_0=3n\), with \(n=r+e\), is held fixed throughout this section. The coefficient polynomial F remains monic, as in §§44–45. We give the projective base explicitly, since a boundary with bad branches could otherwise introduce uncontrolled ramification.

### 46.1. A deck-stable component of arbitrarily many simultaneous maps

Use the **ordinary** relative Hom space \(\mathcal M\) of maps \(y^3=d_0 F(t)\to X\) with monic polynomial F varying. Use first the open with vanishing (109), smooth over coefficient space. It includes singular source curves with the indicated vanishing. The old smooth specialization from §45 is on the same geometric component as a split model with n distinct triple parameters, obtained by the split smoothing of §45.3. In fact on \(u\ne0\) the extra variables there are independent of F, so the image of that connected component belongs to the ordinary smooth Hom component in question, meeting the displayed split stratum. Write R for the point from the old smooth specialization.

There is one flexibility in the split stratum worth making explicit. The three parametrizations on the split normalization sheets can be varied independently over geometric constants by varying their starting points P in the tangent and secant formula of §43.1. At the outset take the original axis general enough that its three labels belong to a common nonempty open \(X^\circ\) on which this formula has constant degree after removal of common factors. Such an open exists by taking the rational formula at the geometric generic point and spreading its coprime homogeneous coordinates. One may require throughout that all the prescribed chart values lie in a relative smooth open with geometrically integral fibres of these parametrizations. This open exists after shrinking \(X^\circ\) in characteristic zero. These extra generic requirements on the prescribed values are compatible with the local choices of §45.1 by smoothness and local density on the corresponding characteristic-zero charts. For the large-prime existence argument there, the raw tangent formula, whose reduction is dominant whenever the centre remains non-Eckardt, suffices before perturbation.

At the fixed split form the incidence parameter for these choices is geometrically integral. Vary the three starting points in \((X^\circ)^3\), and for each triple parameter vary a common image on X and three smooth preimages under the three maps. This is a smooth family with geometrically integral generic fibre over the open of choices of starting points and images. Its nonempty interpolation open is geometrically integral by the linear jet construction of §§44.1–2. Thus the split maps of that construction and their cyclic sheet permutations lie in a single connected family of smooth Hom points **over the same split form**. This also applies to the split maps produced in §45.3, with their new interpolation degree, since they have exactly these point and jet prescriptions. In these geometric variations the starting points are not required to remain conjugate. Conjugacy was needed for the original arithmetic maps only.

For any \(s\ge1\) take the fibre product over the coefficient space of one copy of this smooth Hom open for each \(a\in I=\mathbf f^s\). Use the component through the diagonal tuple of R. It is geometrically integral and defined over the old field k. Indeed the fibre product is smooth over a smooth base, and the marked tuple is a rational smooth point. The diagonal of the previous connected geometric component reaches a split tuple. There one can deform each map independently over the fixed form to its cyclic permutation as just proved. It follows that the component is preserved by the action of \(G=\mathbf f^s\) precomposing the a-th map by the deck power \(a\cdot g\). The action is free at the diagonal tuple of R under the no-point hypothesis. A nonidentity g would fix one of these maps under a nontrivial third rotation. The map would then factor through the rational quotient line over k, giving a point of X. Shrink to the free open about this tuple. The full branch and pair-difference covers retain geometric connectedness on the component, since their pullbacks by the diagonal already do so by the collision argument. Equivalently use the diagonal on the ordinary smooth-coefficient locus and apply connectedness of the pulled-back finite étale covers there.



### 46.2. A compactification controlling both the torsor and branch divisor

Write U for this geometric component with its G-action. We require a normal projective model \(\overline U\) with an everywhere defined map to the projective binary forms of degree \(D_0\), and with no divisor mapping into the forms worse than one simple double root. Here is a construction. On the free open, the quotient \(U/G\) is smooth at the image of the rational tuple R and its coefficient map is smooth there. Choose rational functions on the quotient regular at the marked tuple completing this map to an étale map there to an open of
\[
                       \mathbf P^{D_0}\times\mathbf P^b
\]
for the required relative dimension b. One can take local parameters independent on the relative tangent space and regard them as affine coordinates. Normalize this product in the function field of U. The normalization is finite, has its G-action over the product, and agrees with U in a neighborhood of the finite free orbit by the quasi-finite form of Zariski's main theorem. The rational map data consequently survive on an open about the orbit and on the generic point. The locus of forms having a triple root or two distinct double roots has codimension at least two, by the root parameter count. Its inverse image on this finite model still has codimension at least two. The complementary forms are geometrically noncubic in the degree under consideration.

The action of G on \(\overline U\) may have fixed divisors. To avoid ramification there, take a large direct sum V of regular representations, with projective free open of complement codimension at least two. Use the projective quotient
\[
                  \overline Y=(\overline U\times\mathbf P(V))/G .
\]
Its open on which \(\overline U\) is smooth, the projective factor is free and the forms have at most one double root has complement of codimension at least two. This follows by normality, the finite coefficient construction and finiteness of the quotient. The G-cover on this open is étale, even where a frame on \(\overline U\) itself would have a nontrivial stabilizer. The old diagonal tuple and a rational free coordinate give a rational point \(R_0\) with split G-cover and with the original smooth form.

Take a general projective complete-intersection curve through \(R_0\), entirely in that open, retaining the geometric G-cover **jointly** with the finite ordered-root and pair-difference cover by finite-cover Bertini. For this last assertion the product over U with the ordered-root and difference cover is geometrically integral by §46.1. One can take its normalization over the projective base, so the cuts need not avoid the simple discriminant altogether. The original maps are required on an open containing \(R_0\) and the generic point, and the final parameter must avoid its finite complement on the curve. They need not extend to the exceptional points of the parameter curve.

### 46.3. Local behavior of the independent characters

Spread out this proper comparison curve, its finite étale G-cover and projective coefficient morphism outside a finite set T. The preimage of the worse-than-double locus is empty after enlarging T, by properness. Include the old bad places, all places over three, all small residue exceptions for the fixed degree and all ramification of the fixed scalar \(d_0\). At T take the final Hilbert divisor close to the divisor supported at \(R_0\), of large degree prime to three. Every local root then has **split** G-torsor by the split étale branch there. The old curve was everywhere locally soluble, and a smooth point of it persists on these nearby smooth curves. These assertions are uniform for the finitely many local extensions up to the chosen degree. At places outside T every root, over any local extension, extends to an integral point of the proper curve. The G-torsor is unramified there. The reduced projective binary form has at most one double root.

One additional issue is the scalar of the equation when evaluating a projective form. A common scalar of nonzero valuation modulo three could spoil the local control even when the projective divisor is smooth. In §§44–46 the generic equations are monic, but their coefficients may have poles. Use on each projective base the following finite normalization. Adjoin a cube root of the ratio of the leading coefficient to a general second linear form of the coefficients, with the second form normalized to take value one on the distinguished monic polynomial. This gives a split unramified fibre at that distinguished point. This preliminary cover can be included **before** the final cuts, choosing the second linear form to take value one on the initial monic form so the old point splits. It is enough to normalize the model of §46.2 in this additional field and keep the component through the chosen lift. The G action fixes the extra root. The ratio is a unit at the old point. Its cubic extension is independent of the previously retained geometric splitting data: choose a general second hyperplane through the normalization condition, transverse at a smooth general form and away from the finite branch divisors of the previous joint finite cover of \(\mathbf P^{D_0}\times\mathbf P^b\). The ratio has a simple pole above that hyperplane even on that joint cover, giving the independence by valuation. The projective coefficient map still has no divisorial preimage of the bad locus.

Exclude also the intersection of the two hyperplanes, of codimension two, on forming the projective curve. Spread out the extra cover and this avoidance with the preceding conditions. At a new place write the form in primitive integral coordinates. If its original leading coefficient is not a unit, the second linear form is a unit and the cube-root identity shows the leading valuation is divisible by three. If it is a unit there is nothing to check. Thus passing from these primitive coordinates to the monic form introduces only a unit times a cube. This establishes the required local control of the scalar in addition to that of the branch divisor.



### 46.4. Splitting the new characters at **every** place of bad reduction

One can strengthen §46.3. The following finite cover is taken **before** choosing the final Hilbert divisor and enlarging T for its spread. Let C be the projective comparison curve of §46.2 with its cube-root refinement. Its G-cover is finite étale and split at \(R_0\). Let Z be the finite set of closed points where the binary form is singular or its leading coefficient vanishes. In particular \(R_0\notin Z\). Include any further finite list of closed points disjoint from \(R_0\) if desired.

For each of the s cyclic coordinates of the G-cover take a rational function \(b_i\in k(C)^\times\) with the following data.
 
* At each \(z\in Z\) it is a unit whose residue represents the cubic character of the i-th coordinate of the G-torsor on \(k(z)\).
* At \(R_0\) it is a unit with value one.
* At a fresh closed point \(z_i\) away from the previous finite list and every branch of the joint finite cover used for the geometric Hilbert conditions, its valuation is one. At every other \(z_j\) in this new list the valuation is zero.

These are ordinary simultaneous local prescriptions on a smooth projective curve, by approximation or Riemann–Roch. Normalize C in the extensions \(b_i^{1/3}\). They are geometrically independent even above the earlier joint cover, by the separate simple valuations. The normalization is a smooth geometrically integral projective curve \(C'\) with a rational lift \(R'_0\) where the pulled-back G-torsor is still split. Over all points above Z that torsor is now split, by the residue prescriptions. The geometric finite-cover conditions are retained.

Spread out \(C'\), the coefficient morphism, the finite étale torsor and these splittings, enlarging T. Outside T the inverse image of the union of the discriminant and the leading-coefficient hyperplane is supported on the spread of the finite preimage of Z. Indeed on the proper model the additional vertical components have image in a finite set of primes. The splittings at the generic points of this finite locus extend after a further finite enlargement. Hence whenever a local point of \(C'\) over the integers of **any** local extension specializes into that locus, the G-torsor is split by the residue condition and étaleness.

Now take the Hilbert section through the neighborhoods of \(R'_0\) at every place of T, as in §46.3, retaining all the geometric and constant fields and avoiding the exceptional parameter points. The resulting G-torsor over the single residue field K gives s independent characters \(u_i\), independent also of \(d_0\). The quotient rule for the maps is exactly descent to (108), using one consistent choice of sign for the \(u_i\). This follows by trivializing the torsor, after which the maps differ under Galois descent by the prescribed deck powers \(a\cdot g\). All the descended maps are defined over K and target the original X. The total extension of the initial number field is still of degree prime to three, because the preliminary cubic extensions here were of **function fields of pointed curves**, not constant extensions. The Hilbert divisor degree about the new rational point is prime to three.

The characters \(u_i\) are unramified everywhere. They are locally zero above T. At any other place where some \(u_i\) is nonzero, the primitive binary form is smooth in reduction, its leading coefficient is a unit and \(d_0\) is a unit. In particular **every** branch curve has good reduction there, since all other scalars have valuations divisible by three and can be made units by cubing changes of the y-coordinate. This is stronger than allowing a single simple double root. At every other place the curves are locally isomorphic under the deck twists. At a place over T the initial smooth local point persists. At a remaining place the projective form has at most one double root and the monic scalar is a unit up to cubes, so the smooth-point argument in §44.3 applies uniformly. Thus all of (108) are locally soluble with the asserted control.

### 46.5. The common finite module and the meaning of genuineness

For the degree \(D_0\) binary form F let \(P_i\) be the branch points, and take \(\lambda=\rho-\rho^2\) for the rotation \(\rho\). Over the common final field containing \(\mu_3\), the Jacobians of (108) have their first modules identified by the branch differences as in (38):
\[
        V=\{(v_i)\in\mathbf f^{D_0}:\textstyle\sum_i v_i=0\}
                               /\mathbf f\mathbf1 .
\]
The genus is \(D_0-2\). Their Galois actions on this space agree, and at the isomorphic local places the isomorphism of curves induces this identification, since the deck transformations act trivially on V. At all remaining places the reduction is good away from three. Consequently the **entire first Selmer spaces coincide**, as subspaces of \(H^1(K,V)\).

The common marked class is
\[
                         \eta_C(g)=[gP_1-P_1].
\]
It is first Selmer by local solubility. It is genuine on the a-th Jacobian exactly when the degree-one Picard torsor of the a-th curve is trivial, by including the literal cocycle in the ordinary Picard group. An invariant degree-one class has zero Brauer obstruction. Restriction to a degree-three fibre on the base kills the obstruction by three, and determinant of cohomology kills it by \(2-g(C_a)=4-D_0\), prime to three. For the determinant assertion a scalar cocycle obstructing descent acts on the determinant by this Euler characteristic. Thus one obtains an actual line bundle of degree one and a divisor of degree one. Its pushforward by \(C_a\to X\) is a zero-cycle of degree one. Over any further extension of degree prime to three this gives, by trace, a zero-cycle of degree prime to three on the original surface. The zero-cycle-to-point implication used in §20.3 then applies. In particular under the negative hypothesis this single class is nongenuine on **every** member of the affine family, also after further extensions of degree prime to three.

The branch image is the full symmetric group. V is absolutely irreducible: any nonscalar coordinate vector in the augmentation space has a nonzero transposition difference, and all the root differences span. The same argument works over an algebraic closure of \(\mathbf f\). Thus there is no rational primary torsion. Moreover \(H^1(S_{D_0},V)\) is exactly the line of \(\eta_C\) and its cyclic kernel is zero. Indeed the permutation module has zero first cohomology by the point stabilizer and the trivial additive characters of symmetric groups. The constant module has zero second cohomology as well. For the latter, in a central extension by a three-group of order three take the unique involution lifts of adjacent transpositions. Their Coxeter relations hold, since each product power in a relation of length two or three is central and conjugation by either involution inverts it. The extension splits. The augmentation and diagonal short exact sequences now give the indicated line. On a full cycle of length \(D_0\) the mark is not a coboundary: otherwise a vector of coordinate sum one would have displacement a constant vector, which makes its successive entries an arithmetic progression, of total sum zero since \(3\mid D_0\). This also checks the cyclic assertion.

The independent difference characters of §45.3 give all self-adjoint first linear matrices on the residual kernel even with the constants fixed. This follows from the Kummer computation of §14.1 after fixing the scalar characters. The line projectors for the root differences span the symmetric space, since the vectors \(e_i-e_{D_0}\) span the augmentation quotient, and their squares and the squares of their pairwise differences give their symmetric cross terms. No multiplicity space or auxiliary endomorphism of the kind in §35 is present in the residual commutant.



## 47. Keeping the degree independent of all affine multiplicities

In §46 it suffices to use **one** old curve, chosen before s. Thus \(n=r+e\) in that section is independent of the number \(3^s\) of twists. No small optimal value is claimed here. The following gives more concrete control of the choices. In particular the arithmetic fields used for a larger affine dimension do not force a larger branch polynomial.

### 47.1. A uniform starting degree

In §43.1 one may apply the secant construction one further time to the parametrization just obtained. This preserves the geometrically integral generic fibre, either by the same proof or by the geometric integrality of the two generic fibres over X and the secant description. Denote the resulting parametrization again by \(\Phi_P\). Over a field with two skew rational lines on X this enlarged parametrization admits a rational section on a dense open of X for a general starting point P. We verify this property.

For any one of the two lines \(\ell\), first take a general tangent construction at P with result U off the lines. The tangent plane at U intersects \(\ell\) in a rational point Q, and this Q can be produced by the second tangent step through U. For a general P and a general first parameter, Q is general on \(\ell\). Indeed the incidence of pairs P,U with U on the tangent section of P dominates X in U, for instance by separability of the Gauss map and the polar equation in P with U fixed. More explicitly, for general U the polar \(U\cdot\nabla F(P)=0\) cuts a curve on X, and this curve cannot be supported on the finite union of surface lines and the point U. A fixed line would have to be contained in the polar for general U, contrary to smoothness. The map from a general U to the intersection of its tangent plane with \(\ell\) is nonconstant, since a fixed point through which all tangent planes pass would make X a cone. Thus one may arrange Q on \(\ell\) off the bad fibres of the conic pencil, with smooth residual conic through Q. The third tangent step now parametrizes that conic. Two points on this conic can be chosen rationally in a general point of \(\ell\) so their secant meets \(\ell\) at that point. Take one general fixed point of the conic and intersect its line through the variable point with the conic again. Thus the three tangent steps followed by one secant admit a rational lift of a general point of \(\ell\). This works for each line independently. A general point of X is the third point of the line joining a point of each of two skew lines, with the two points determined rationally by projection in their direct-sum coordinates. The final secant therefore gives the asserted section. The differential of a rational section splits the differential of the map at its generic point, so the lifts are in the smooth source locus after restriction to a dense open.

Make the generality of P for all finitely many line choices part of the initial axis conditions. Over a prime-to-three extension one may reduce the image on the surface lines to a three-group, by taking the fixed field of a Sylow subgroup in their splitting field. Over the field M of a single line the stabilizer then fixes a skew line, since there are sixteen such lines and its orbits have three-power sizes. Thus \([M:k]\) is a power of three at most 27. Over each factor of \(L_0\otimes M\) the rational section just proved exists. A common target in \(X(M)\) can be chosen in the finitely many required opens since two skew lines give a rational parametrization over M. This supplies the original interpolation data in §44.1 with
\[
                          3\le r\le 27
\]
under the no-point hypothesis. The degree of the auxiliary field M is the number of triple nodes, not an extension taken as the new ground field. Duplicate that orbit at translated primitive-element parameters if additional starting triple points are wanted. Choosing \(n_{\rm map}=2r+2\) for the degree of the source maps v suffices for the estimates of §44.1.

### 47.2. The remaining degree

For fixed r the incidence variety used to choose h in §45.1 has bounded complexity **independently of s**, since only the one original cyclic cover is used. One may take e to be the degree of a general generically finite affine linear projection in that paragraph. It depends on the explicit ordinary maps used there, and can be read off before the choice of affine dimension. The number of prescribed places does not enter that degree. Generality is imposed on the projection and the local requirements are then open requirements on its target, with one branch at each designated place.

There is also a uniform boundedness argument without estimating this degree sharply. Use the ambient-coordinate tangent recipe with the fixed finite number of steps in §47.1. Its source dimension and defining polynomial degrees are bounded by absolute constants. The composed maps on the normalized lines of §44 have bounded hyperplane degrees, since \(r\le27\) and one fixes \(n_{\rm map}=2r+2\). On a smooth specialization the degree of the pulled-back hyperplane line bundle is the sum of these degrees by constancy of Euler characteristic in the flat family. The maps of the resulting smooth curves to X consequently belong to finite-type graph parameter spaces of bounded Hilbert polynomials in a fixed projective embedding of the cyclic curves. For example use the finite map to the line and the complete linear system of a sufficiently large fixed power of its degree-three pullback. The curves have the fixed genus \(3r-2\) and the graph degree is the sum of the two fixed or bounded degrees. The incidence conditions of §45.1 use this bounded family and finitely many copies of the same parametrization. They are of finite type with uniformly bounded affine embedding dimensions and degrees after a finite stratification. General affine projection degrees are bounded on that family by projective degree. This yields some absolute bound on \(3(r+e)\) without optimizing it. The second interpolation degree \(n'\) for the maps on the tails does not change the branch degree.

If an odd or even parity of n is desired, one can add a disjoint second copy of the initial interpolation orbit before the first smoothing, or vary the attachment divisor. More precisely, in the attachment step one may append a disjoint auxiliary closed point of **odd** degree on the incidence whenever such a point is available, retaining all the designated local degree-one branches. Merely knowing a starting odd r and an arbitrary e does not by itself settle both final parities without such a further choice.


## 48. Numerical bounds and independent parity choices for the fixed degree

One can reduce the degree of the attachment divisor by separating its two tasks. The large arithmetic variation of its endpoints need not contribute to its degree. Here are explicit choices, continuing to use only \(s=0\) before §46.

### 48.1. An endpoint at infinity

At the first split map of §44, keep also the smooth lifts of all the images at infinity, using the actual values of v there. These can be in the good opens by general choice, since infinity is off g. Impose this as incidence data on the smooth relative Hom parameter. The fibre of this extra incidence over the Hom point is the Weil restriction of the appropriate fibres of the three conjugate parametrizations. Infinity has an unramified fibre of degree three constantly marked over the label field since all the polynomials are monic. On the indicated opens the extra incidence is smooth with geometrically integral nonempty fibres, and consequently preserves the geometric integrality of the component and its joint finite covers. In particular one may do the proof with the full collision first on the old component and pull back to this incidence on the nonempty open afterwards. Carry the extra incidence through the Hilbert choice of §44.3. Thus for the old smooth curve there is a global choice of smooth lifts of the three images
\[
                       F_0(\infty,\sqrt[3]{d_0})
\]
in the trivialization at infinity. This adds no condition at the finite local places beyond the original open choices.

Now take any finite étale k-algebra M of degree e with common-target data as in Y of §44.1 over M, and having a degree-one factor at each place of \(S'\). No parameter \(\theta\) or endpoint data are yet required. Form the incidence of just the **first two** steps of §45.1, including infinity on \(z^3=f(t)\) in its projective cyclic model. Its smooth geometrically integral open has a k-point over \(t=\infty,z=1\) by the extra data above. Take the Weil restriction from M of this incidence base changed to M. It is again smooth, geometrically integral and has a rational point. Its geometric factors have independent nonconstant t coordinates. In a nonempty open their values are finite, pairwise distinct and off the branch points. This open has a point over some further extension of degree prime to three. For clarity, cut a geometrically integral projective curve through the original smooth point, smooth there and meeting that open, normalize, and take one Hilbert divisor of large degree prime to three from a linear system supported at the rational point. We may keep disjointness from any fixed finite extensions by Hilbert irreducibility.

Over this last ground field, the distinct coordinates give a primitive element of the base-changed étale algebra M. Its monic polynomial h is squarefree, has the **same degree e**, and has all the data of §45.1. The prescribed local degree-one factors survive in every completion above the original places of \(S'\). No old locally soluble curve becomes insoluble on base change. In particular M may be a product of orbits. We can add one or more copies of the original degree-r common-target algebra of §47.1 to any successful M. Taking independent t coordinates as above ensures the resulting h has disjoint roots. This proves the parity flexibility mentioned at the end of §47, since the original r is odd.

### 48.2. A parametrization with a six-valued inverse after fixing the other parameters

Let \(\Psi_P\) be the enlarged parametrization of §47.1 which has a rational section in the presence of two skew lines. Instead of that parametrization in §§44–46 use
\[
          \Phi_P=\operatorname{sec}\bigl(\tau_2(\tau_1(\Psi_P)),\Psi'_P\bigr),
                                                               \tag{113}
\]
where the two copies are independent, and each \(\tau_i\) is a tangent step with independent parameters. All the open and bounded-complexity assertions needed for this replacement hold. The first secant input varies dominantly, since \(\Psi_P\) does, and a general pair of tangent steps is dominant from a general starting point. Given a general target x and a general choice of the parameters of the first input, the second input is prescribed by the birational involution at x. Its preimages under \(\Psi'_P\) are geometrically integral at the generic point. This proves the geometrically integral generic fibre assertion, on the same dense opens as in §43.1. If the two skew lines exist, one can fix a general first input and use the rational section of \(\Psi'_P\) for the varying second input. Hence §47.1 is unchanged. All reductions here concern sufficiently large good residue characteristics and non-Eckardt starting points as before.

Retain as nuisance parameters all parameters of both copies of \(\Psi_P\) and all redundant coordinates of the two tangent directions, leaving one ordinary \(\mathbf P^1\) direction free per tangent step. These are birational coordinates: at each step a general vector in the tangent plane can be written in a rational varying basis consisting of the current point and two complementary directions. In the formula \(l(v)w-l(w)v\) keep v and the component of w normal to the plane, and in the tangent vector keep the point component and the common scalar. The remaining ratio is the free direction. This coordinate change is made successively in the two steps. We use it just for field degrees and on dense smooth opens.

Put \(Q=\Psi_P\), \(B=\Psi'_P\) and \(x'=\iota_B(x)\). With the nuisance parameters fixed, the inverse problem consists of finding U on the tangent cubic \(C_Q=T_QX\cap X\) such that
\[
                             x'\cdot\nabla F_X(U)=0 ,                \tag{114}
\]
where \(F_X\) is the surface equation. The two tangent directions are then determined by QU and \(Ux'\). For general Q the irreducible tangent plane cubic is parametrized birationally by its directions. The polar quadric cuts six distinct ordinary points of that cubic for general \(x'\in X\). Indeed the incidence on the smooth open of \(C_Q\) with \(x'\) on the varying tangent section is integral generically and generically finite over X by the dominance and dimension count in §43.1. In characteristic zero the map is separable. The node or exceptional finitely many points of the cubic are avoided for general \(x'\), and the restriction is reduced at a general incidence point since the tangent section at general U is a reduced cubic, smooth at general \(x'\). Bézout now gives degree six. Sequentially restoring the free parameters proves that the projection on the nuisance parameters and target has generic degree six.

For the common-target incidence Y, use an ordinary degree-three linear projection of X to a plane from a point outside X, and the nuisance parameters on all three conjugate charts, considered by Weil restriction. This gives a generically finite projection to a rational space of the same dimension as Y of degree
\[
                                     3\cdot 6^3=648 .
\]
The degree follows over geometric constants by the three independent sets of parameters over the same general target. The projection is étale on a dense open, and the local points on Y at every place of \(S'\) can be moved into this open by smoothness. Hilbert irreducibility with approximation on the projected target thus supplies one common-target field of degree 648 with a local degree-one branch at every required place. Using §48.1 gives \(n=r+648\le675\), odd. Appending a copy of the old common-target orbit gives \(n=2r+648\le702\), even. These first numerical bounds do not require any assertion about the monodromy of the six polar choices besides their generic separability.


### 48.3. Full monodromy of the six polar choices on a fixed smooth cubic

The geometric monodromy of (114), with both \(Q,x'\) varying in X, is \(S_6\). The proof below uses only a triangle of lines on X. We work over the complex numbers for the geometric assertion in characteristic zero, and suppress the prime on x.

Choose a tritangent plane \(\Lambda\) cutting a triangle \(\ell_1+\ell_2+\ell_3\), with vertices \(U_{ij}\) distinct. Such a plane exists. Each of the five tritangent planes through a fixed line corresponds to a pair of residual lines, and a concurrent triple would give a branch value of the degree-two Gauss map on that fixed line to its pencil of planes. This map is given by two independent, basepoint-free quadratics on the line by smoothness of X. Concurrency gives a double fibre since there is a unique surface singularity of the plane section in that case. There are only two branch values.

At \(Q_0=U_{12}\), for general x the six points form three pairs, one on each line. The monodromy on this slice contains the three independent swaps. Indeed each quadratic is pulled back from the degree-two Gauss map just mentioned by the plane \(\langle x,\ell_i\rangle\). The branch planes are different from \(\Lambda\), which has two distinct vertices on the line. The corresponding residual conics on X are reduced, since a multiple line would give a positive-dimensional fibre of the Gauss map. No such conics for two different lines can share a component. Such a component would be the line of intersection of the two branch planes and would meet both original lines. Either it lies in \(\Lambda\) already or it passes through their vertex, in which case the tangent plane at the vertex again puts it in \(\Lambda\). The intersections of the two branch planes with \(\Lambda\) are different original lines, a contradiction. Thus divisorial valuations on X separate the three quadratic characters. The polar incidence is finite étale near these six distinct ordinary points for general x, so this slice monodromy is contained in the full monodromy.

We show that there is also a transposition between pairs 2 and 3. Take \(x_0\) general on \(\ell_1\) and an analytic arc \(x(w)\in X\) transverse to \(\Lambda\) there. This is possible since \(T_{x_0}X\ne\Lambda\). Let \(Q(t)\) be a general analytic arc on X through \(Q_0\). The first derivative of the equation of \(T_{Q(t)}X\) at \(U_{23}\) is nonzero. In fact the quadratic term of the tangent section at \(Q_0\) is nondegenerate because its two branches are transverse. The differential of the Gauss map therefore gives all first-order plane variations through \(Q_0\), and \(U_{23}\ne Q_0\). We take \(t=cw^2\) with c varying on a bounded complex path.

In analytic coordinates u,v on X at \(U_{23}\) the section \(\Lambda\) is \(uv=0\), after absorbing a unit in its equation. Its deformation by \(Q(t)\) has first-order smoothing coefficient nonzero. In the polar equation for \(x(w)\) the constant w coefficient is nonzero by transversality, and the two linear coefficients in u,v are both nonzero. Indeed the Gauss map on each of the two lines is unramified at the vertex, and \(x_0\) is on neither of these lines. With \(u=wU,v=wV\), divide the equations by \(w^2,w\) respectively. Their limits as w tends to zero are
\[
                           UV=\gamma c,\qquad 1+aU+bV=0
\]
with \(\gamma ab\ne0\). The two simple solutions over \(c=0\) correspond to the two different lines. They are interchanged along a loop from zero about \(1/(4ab\gamma)\) avoiding that value, by the discriminant of the quadratic.

The four other solutions remain simple and single-valued along this loop for sufficiently small nonzero w. At either vertex on \(\ell_1\) the same rescaling gives \(UV=\gamma' c\) and \(1+b'V=0\), with \(b'\ne0\), allowing \(\gamma'=0\). The coefficient in the \(\ell_1\) direction vanishes since \(x_0\) lies on that line. These give one simple solution each. On the ordinary part of \(\ell_1\), solve the deformed plane condition first, which moves a point off the line by \(O(w^2)\). Dividing the polar by w leaves the condition that the tangent plane contain the transverse tangent direction \(x'(0)\) through \(x_0\). This is the fibre of the Gauss map on the line over \(T_{x_0}X\), two distinct ordinary points off the vertices for general \(x_0\). These last two solutions are also simple. By the analytic implicit function theorem on the compact path, the permutation for small fixed nonzero w is precisely the interchange of the two solutions at \(U_{23}\). These account for all six roots by their degree. The loop starts and ends on \(Q=Q_0\), so the labels agree with the original three pairs up to swaps within pairs. The open of general x on this slice is connected. Repeating with \(x_0\) on \(\ell_2\) and the smoothing at \(U_{13}\) gives a transposition between pairs 1 and 3. These swaps and the three internal swaps generate \(S_6\).

In particular the open of **ordered** six-tuples of the inverse problems in (113) is geometrically integral over the nuisance parameter space and the target. For fixed general target x in (113), the nuisance parameters map to \((Q,x')=(\Psi_P,\iota_x\Psi'_P)\) dominantly with geometrically integral generic fibre by §43.1 and the birational involution. Hence the ordered cover remains geometrically integral for that target as well. For a fixed characteristic-zero X this proof spreads to all but finitely many residue characteristics. More explicitly, the ordinary finite étale locus and ordered incidence for \(Q,x'\) are defined by fixed equations over the field of X, and geometric integrality of the ordered incidence persists after throwing out finitely many primes. Over these large finite fields one still has the uniform smooth and integral generic-fibre statements of §43.1 for the two copies of \(\Psi_P\) for all non-Eckardt P. Thus after the same finite-type stratification and large-prime exclusions as in that section, one can require **all six** smooth inverse choices to exist over each of the indicated residue fields. This can be done simultaneously for a common residue target. Choose the target in the common good open, then choose a residue point on each geometrically integral ordered incidence over that target by uniform Lang–Weil. Only three conjugate requirements are used. All the exclusions here can be imposed in the original S before choosing the initial cyclic field, since the polar monodromy concerns X alone and the parametrizations form a bounded family.


### 48.4. A degree 81 attachment algebra with all the required local factors

Assume as throughout that no point has already been obtained over an extension of degree prime to three. At every place of \(S'\) the last paragraph of §48.3 and Hensel give a common target \(A_v\in X(k_v)\) and choices of nuisance parameters such that the six inverse solutions all split over the corresponding local factors of \(L_0\). The choices are on the finite étale open for the inverse problem and can be perturbed there. In particular we can require the smooth chart and good-open conditions of §45.1, also those imposed geometrically in §46.1.

Choose a general axis by weak approximation whose cubic intersection has one local factor near \(A_v\) at each of these places. An axis through a nearby transverse target furnishes the nonempty open local condition. Under the no-point assumption its cubic field N is irreducible. Denote the chosen point on X over N by A. By weak approximation on the nuisance coordinates over \(L_0\otimes N\) choose them so that for each specified local branch of N all six inverse solutions for A are split over the corresponding local factors of \(L_0\). This is an open condition since the roots are distinct. Retain all ordinary open conditions at the generic choices. We have a finite étale six-set over each factor of \(L_0\otimes N\).

Take a further prime-to-three ground extension reducing the image on N, the three labels of \(L_0\), and all these finite sets and their conjugates to a three-group. Take the fixed field of a Sylow subgroup of the finite Galois closure. N remains a cubic field after this extension. For each N-embedding fix its three conjugate six-sets, indexed by the three labels of \(L_0\). Over N we can choose equivariantly a **three-element subset of each**. Indeed for each orbit of labels the stabilizer of one label acts on its six-set in orbits of size one or three. Take any stable subset of size three and transport it. The product of the three selected subsets is now an N-set of size 27 with its natural Galois action. Keep the **entire** finite étale N-algebra attached to this set, viewed over the ground field. It has degree 81 and gives the required common target A together with one lift for each label on every geometric constituent, by the defining product and descent.

This algebra still has a local degree-one factor above every required place. Over every completion above v choose the indicated local branch of N, which persists by base change. The local stabilizer of each label of \(L_0\) fixes its whole six-set by the prescribed splitting over the corresponding factor. Consequently on each orbit of labels choose a root in the selected three-subset and transport it locally. This gives a fixed tuple in the product. It is important here that restriction of scalars from a nonsplit cubic need not split the whole product, and taking a single arbitrary global orbit in the product is unnecessary.

Apply §48.1 to this degree 81 algebra. Thus one may take \(n=r+81\le108\), even, or \(n=2r+81\le135\), odd. If a single degree independent of X is wanted, the original r is a divisor of 27 by §47.1, so it can be raised to 27 by using disjoint translates of the original orbit. This gives the absolute choices
\[
                n=108\quad\text{or}\quad n=135,
              \qquad D_0=324\quad\text{or}\quad D_0=405.
\]
Both choices are independent of s. Extra copies of the original common-target algebra are allowed, as is any of the resulting even or odd choices before padding. This is an upper bound only. The prime-to-three field degrees in the construction are not asserted to be bounded independently of s.


## 49. One fixed curve and one fixed Jacobian before **all** twist choices

The coefficient variation in §46 can be dispensed with. In particular the abelian variety, its initial field k, and the map of its marked cyclic curve to X can all be fixed **once**, before s or any finite list of places at which the new characters must vanish is chosen. The field over which the twists themselves are obtained is still allowed to increase by degree prime to three.

### 49.1. A section of the geometric Hom component

Use the ordinary smooth relative Hom component of §46.1, before removing deck-fixed points. Over geometric constants it contains a section over the whole monic coefficient space. In the split interpolation family of §46.1, take the same starting point P on all three sheets, the same lifts on all three sheets and the very same polynomial tuple v on all three sheets. These choices belong to the indicated open by taking the common choices general under the interpolation conditions. They give a map
\[
                        \ell=\Phi_P v:\mathbf P^1\longrightarrow X
\]
on the rational line. Write \(N_v\) for the polynomial degree of v. We had \(N_v\ge 2n\) in §45.3, and the Euler sequence and generic differential give
\[
                     H^1(\mathbf P^1,\ell^*T_X(-j))=0
                       \qquad (j=0,n,2n).
\]
For **every** monic F, let \(\pi_F:C_F\to\mathbf P^1\) be the corresponding cyclic triple with scalar \(d_0\). We have
\[
             (\pi_F)_*\mathcal O_{C_F}
                =\mathcal O\oplus\mathcal O(-n)\oplus\mathcal O(-2n).
\]
Consequently \(\ell\pi_F\) has vanishing (109) for every F, also at multiple roots. This is a deck-fixed section of the smooth Hom space over geometric constants. It meets our component by the equal-sheet choice above, so all of it belongs to that component. One may use a single finite-type Hom space by fixing the degree of the graph, which is constant in these deformations.

The geometric generic fibre of the component over coefficient space is integral. Indeed after extending constants to \(\bar k\) the component is integral, so its generic fibre over \(\bar k(F)\) is integral. It is smooth and has a \(\bar k(F)\)-point by the section. A smooth integral variety over this field with such a point is geometrically integral, since the geometric components are disjoint and transitively permuted, and the component containing the point is fixed. Thus on a nonempty open of coefficient space the fibres are geometrically integral, by constructibility of geometric integrality in a finite-type smooth family. The component is stable under the deck action, since it contains the deck-fixed section. These assertions descend to the original field on a nonempty open.

Impose this last open condition when making the final specialization in §45. The component there dominates monic coefficient space on \(u\ne0\), by the free variable A and the smooth projection. The ordinary Hom component in use is determined already by the split interpolation stratum, independently of this last specialization. A general slice and comparison curve through Q therefore meet the desired open. Only the generic point of the curve and the eventual Hilbert divisor need lie in it. Thus one may fix the locally soluble smooth curve
\[
                C:y^3=d_0 F(t),\quad R:C\longrightarrow X
\]
of §45 with a **smooth geometrically integral deck-stable** open \(\mathcal H\) of \(\operatorname{Hom}(C,X)\) containing R. This statement holds over its fixed arithmetic field k. The deck-fixed section used in the proof was geometric, not an assertion that X has a k-point.

### 49.2. Independent unramified twists on that fixed curve

Take \(\mathcal H^{\mathbf f^s}\) with the deck action of §46.1. It is geometrically integral. Normalize a projective equivariant closure if necessary, then multiply by a sufficiently large projectivized regular representation as in §46.2 and take the quotient by G. For example embed the quasi-projective variety by the graph of all its translates into a product of projective spaces and take the closure there. The smooth free open supplied by the projective factor has complement of codimension at least two on the normal product. The diagonal tuple of R and a rational free projective coordinate give a rational point with split torsor.

Take a projective smooth curve through that point in the free open retaining the geometric G-cover. This is the finite-cover Bertini argument of §46.2. There is now **no varying binary form** and no exceptional branch valuation to control. Spread out the finite étale G-cover of this proper curve and enlarge the finite exceptional list to include all bad places of the fixed C, all places above three, all small residue places needed for good-reduction twists, and any further prescribed finite set T. Choose the Hilbert point of prime-to-three degree near the split point at the whole list. Require disjointness and full geometric image also over any previously specified finite extension of k. The specialization gives a field K and independent cubic characters \(u_1,\dots,u_s\) on K. They are everywhere unramified, locally zero over the entire list, and independent over the compositum with the previously specified extension. Every curve
\[
                        C^{\prod_i u_i^{a_i}},\qquad
                                  a\in\mathbf f^s
\]
has a morphism to X over K by descent of the corresponding map. Each is locally soluble, and the first Selmer groups and marked classes coincide as in §46.5. We have retained the **original fixed C and its fixed Jacobian over k** without any change of coefficient polynomial. The geometric branch data of §46.5 may be kept by taking the previous extension to include all the indicated finite torsion and character fields.

One can repeat this with an increasing sequence of prime-to-three fields and arrange an infinite compatible affine system. At a finite stage use the product of the smooth Hom components for the already obtained twisted maps, replicated for the new affine coordinates, with each component twisted by the corresponding old character. These smooth geometrically integral components are defined by descent from \(\mathcal H\), since the deck action preserves it. They have the rational maps from the previous specialization as their marked points. The same construction with the new group gives all enlarged affine combinations simultaneously, retaining independence of the old character fields. This yields compatible characters and maps on an increasing union of fields, every finite stage of total degree prime to three. It does **not** give arbitrarily many unramified characters on a single fixed number field, and no finiteness assertion for a Tate–Shafarevich group over that infinite union follows from the fixed-object BSD input.


## 50. Corestriction and a single ramified prime for the fixed geometric curve

The unramified construction of §49 alone has a restriction. With a Hilbert divisor in the linear system of N times the split point, every resulting character has **zero corestriction** to the old field. In fact represent the coordinate of the étale cyclic cover on the comparison curve D by \(t\in k(D)^\times\), regular and nonzero at the split point P and the Hilbert divisor E. All valuations of t are divisible by three. For \((s)=E-NP\), Weil reciprocity gives
\[
                 \frac{N_{k(E)/k}t(E)}{t(P)^N}
                         =\prod_z N_{k(z)/k}s(z)^{\operatorname{ord}_z t}.
                                                               \tag{115}
\]
Both the denominator and right side are cubes. Thus a variation depending on the transfer of the character cannot be prescribed freely by that construction.

There is a different choice which gives one ramified slot of local degree one, a nonzero transfer and the same geometric conclusion. Its input is the fixed curve and Hom component of §49. We give the argument for one coordinate. All the fields in the ramification calculation contain \(\mu_3\).

### 50.1. A branching point with prescribed residue field

Let \(M/k\) be a finite field over which X has a sufficiently general point. We may take \(M=L_0\), since the initial label point gives a dominant parametrization and thus a dense set over \(L_0\). Over M there is a deck-fixed point of \(\mathcal H\) of the form \(\ell\pi\), with \(\ell\) chosen as in §49.1. The geometric component contains these choices since their interpolation family is connected. In constructing the section one may use a fixed split form with its parameters defined over k, taking, for example, n distinct k-rational parameters and choosing polynomial tuples over M. The point obtained on the fixed C belongs to the component by the section argument.

Use the product of the three copies of \(\mathcal H\) for exponents \(0,1,2\), with the cyclic action by the corresponding deck powers. Multiply it by an affine representation containing a weight-one coordinate x and a trivial coordinate. Here and below the convention on deck powers is chosen so that the Kummer coordinate of the quotient torsor gives the multiplier of \(d_0\). There is a fixed closed point over M, by using deck-fixed maps, setting the moving coordinates to zero, and giving the trivial coordinate a primitive value for M. There is a split free k-point by using the diagonal tuple of R and taking \(x=1\).

Here is a local modification making a simple branch at that closed point. Take an invariant affine open containing both finite orbits, possible by quasi-projectivity and finite intersections of affine opens in a separated variety. In addition to x choose functions \(y_i\), vanishing at the closed fixed point and eigenvectors of weights \(w_i=0,1,2\), completing x to étale coordinates there. Choose lifts of a cotangent basis over the residue field, using the Chinese remainder property for the first neighborhood and the three weight projections. This is possible over k since the fixed point has separable residue field with trivial action. Pull back the coordinate map by
\[
                            y_i=x^{w_i}v_i .
\]
The new coordinate space has weight one on x and trivial action on every \(v_i\). Over \(x\ne0\) this is the original variety. Near the lift of the chosen point with all \(v_i=0\) the new space is étale over the new coordinate space. This lift lies on the same integral component as the \(x\ne0\) open by étaleness and density. The quotient is smooth there with local parameter \(t=x^3\) and the other parameters \(v_i\). This also follows in the completed local ring, by taking invariants in the power series ring over M with just one nontrivial tangent coordinate.

Cut an integral curve in the quotient through the split k-point P and the closed point z of residue M, smooth at both and transverse to \(t=0\) at z, and take its smooth projective model D. The functions and maps are required only in the indicated neighborhoods and at the generic point. Ordinary high-degree Bertini with the indicated finite base set and jets suffices. On D we have \(t(P)=1,\ \operatorname{ord}_z(t)=1\), and the cyclic cover is given by \(x^3=t\). It is geometrically integral by that simple valuation. The generic descent from §49 still applies to all three exponents.

### 50.2. Hilbert specialization with prescribed values on the branch divisor

Take the finite support Z of the zeros and poles of t on D and a large N prime to three. Regard sections of \(\mathcal O(NP)\) as rational functions s with poles bounded by NP. Prescribe
\[
                          s(z)=b\in M^\times,\qquad
                     s(z')=1\quad (z'\in Z,\ z'\ne z).           \tag{116}
\]
Use N large enough for arbitrary values on Z, with a further two free jets at any one other point or one extra derivative at z. These conditions are supplied by the usual degree bound for first-cohomology vanishing on a curve. Fix a linear splitting of the value interpolation at Z, independently of b. Spread out D, t, the points, the interpolation and the free section lattice outside a finite set T, including all old exceptional and prescribed local places. Enlarge T so the points of Z are finite étale, disjoint from one another and P on the model, t has no vertical zero or pole, and all the indicated interpolations and jet surjections persist. Take b congruent to 1 sufficiently closely over all places of T.

Suppose b is a unit outside T except at one prime \(\mathfrak q\) of M over a prime q of k outside T, with \(M_{\mathfrak q}=k_q\) and
\[
                      \operatorname{ord}_{\mathfrak q}(b)=m>0,
                                            \quad 3\nmid m .
\]
Take an integral section outside T satisfying (116), close to 1 at T. At q require unit derivative with respect to the parameter t at the chosen branch of z. It can have any prescribed nonzero residue there. All these choices are compatible. At T use the interpolant of the differences from 1 and small free coefficients. At q use the jet surjection. Elsewhere the interpolation is integral since b is integral there.

One can require in addition that the zero divisor E as a section of \(\mathcal O(NP)\) be a single Hilbert point with the full cyclic cover and disjointness from any previously prescribed finite extension. Indeed over the affine free section space the incidence of a zero at a point off Z and P is an affine bundle over this open of D, since the free coefficients surject under evaluation. Its cyclic pullback remains geometrically integral. It is generically finite of the required degree over the section space, with the ordinary distinct-root and open restrictions possible by the jet freedom. Hilbert irreducibility can be used with integral free coefficients outside T and the stated congruences. Equivalently, take the finite Galois closure over the affine parameter space on a finite étale open, including the desired constant field. At additional distinct large primes impose Frobenius classes meeting every conjugacy class of this finite group. These residue conditions exist by Chebotarev on the constants and the finite-field Frobenius count on the geometric cover. The latter follows by applying Lang–Weil to a geometric component with descent twisted by the chosen Frobenius lift. The prescribed class on constants makes this component stable under the twisted descent. A subgroup meeting every conjugacy class is the full group, by the existence of a derangement on the cosets of any proper subgroup. Thus ordinary simultaneous approximation of the free coefficients in the ring of T-integers suffices as well. Avoid P and every exceptional point of D when making this choice.

Set \(K=k(E)\) and take \(u=t(E)\) modulo cubes. At T every local branch is close to P and u is split, by the split fibre there. Outside T a root can reduce into Z only above \(\mathfrak q\), by (116) and integrality. In that branch the unit derivative gives exactly one simple local root by Hensel, defined over \(k_q\), and
\[
                   t(E)=-b/s'(z)+O(b^2)
\]
at that root. Thus there is **one** ramified place of K, with completion \(k_q\), valuation m of u and a freely chosen angular unit class. At all other new places u is an unramified character. Formula (115) gives exactly
\[
                         \operatorname{Cor}_{K/k}u=[N_{M/k} b] .
                                                               \tag{117}
\]
This is nonzero by its valuation at q. The other local roots over q need not be split, but are unramified and cause no extra ramification row. Every twist with exponent \(0,1,2\) still has a map to X over K.


### 50.3. A choice preserving every first local condition

Use \(M=L_0\) and the full symmetric branch image independent of M. Take a ray modulus of M above T sufficiently deep for the closeness in §50.2, invariant under \(\operatorname{Gal}(M/k)\), and its ray class field B. One can choose arbitrarily large q split in M whose Frobenius in the branch field is of cycle type
\[
                              (1,D_0-1)
\]
and whose Frobenius over M in B has order prime to three. In fact the intersection of B with the compositum of the branch field and M is abelian over M, hence has degree at most two there by the abelianization of the symmetric group. Lift the required action on that intersection to the two-primary part of the finite abelian ray group. The joint automorphism exists over M and is realized over k by Chebotarev, choosing a prime above q with this representative. If m is the order of that ray class, then \(\mathfrak q^m=(b)\) with b in the prescribed ray congruence. Multiplying m by a further positive factor prime to three permits either nonzero inertia residue. Thus §50.2 applies.

At q there is a simple \(k_q\)-rational branch point by the fixed label, so all the twists are locally soluble even at the ramified slot. For the module V of §46.5 and the indicated permutation g one has \(V^g=0\). An invariant vector modulo constants has displacement a constant; the fixed coordinate makes that displacement zero. A vector constant on the two cycles has sum zero only when the two values coincide, as \(D_0=0\bmod3\). Both invariants and coinvariants of g thus vanish on V. The unramified local module at this place has \(H^1(k_q,V)=0\), by the unramified and tame-inertia sequence and \(\mu_3\subset k_q\). The new ramified local condition is therefore the old one. At every other place the previous split or good-unramified proof of §46.5 applies, after including the small residue exceptions in T. This gives identical **entire** first Selmer groups for the three twists over K and identical marked classes, now with the nonzero transfer (117).

If the fixed character u is instead required to ramify at a prime with additional first invariant directions, the same geometry works with any specified branch permutation having a fixed label. The full original Selmer condition at that prime is then no longer automatic. The construction controls new ramification and the transfer, not the size of the additional Selmer space that may arise from increasing the field from k to K.


## 51. Arbitrary first pairing variation on the entire old Selmer space

For the fixed C of §49 the ramified specialization of §50 can be chosen to produce an arbitrary alternating variation of the first lifting pairing on restrictions of the old Selmer space. This refers to the **whole old** space, not the whole new space over K. Here is a cochain proof including the image calculation needed for the prime.

### 51.1. Conventions and the first pairing

Put \(J=J(C)\), \(S=\operatorname{Sel}_\lambda(J/k)\), and \(V=J[\lambda]\) over \(\mathbf f=\mathbf F_3\). The principal polarization identifies the first dual Selmer space with S since \(\lambda^\dagger=-\lambda\). The first isogeny pairing is a nondegenerate symmetric Galois-invariant pairing \(\beta:V\times V\to\mathbf f\), fixing an identification of \(\mu_3\) with \(\mathbf f\). For example use the Weil pairing on \(J[3]\) on a lift of the first argument under \(\lambda\) and on the second argument itself, up to a fixed unit. Symmetry follows from skew adjunction and alternation of the Weil pairing. The first local conditions are self-orthogonal by local isogeny duality.

Every \(a\in S\) has an unrestricted global second cocycle lift in \(J[\lambda^2]\). Indeed its obstruction in \(H^2(k,V)\) is locally zero by the local point conditions. The kernel of localization here is dual by Poitou–Tate to the locally trivial first cohomology of the dual V. Such a locally trivial class vanishes upon restriction to the residual splitting field by Chebotarev, so is inflated from the residual group and restricts trivially to every cyclic subgroup. The computation of §46.5 proves vanishing. This proof applies over any of the Hilbert fields retaining the full residual group, including for the twists.

Choose a global lift r of the literal cocycle a, and local second point lifts \(r_v\) of that same literal cocycle. The first lifting pairing on \(a,b\in S\) is
\[
               B_k(a,b)=\sum_v\operatorname{inv}_v
                              \beta((r-r_v)\cup b).                 \tag{118}
\]
Here the differences take values in the bottom copy of V. Changes of global lift contribute zero by reciprocity. Changes of local second point lifts with the same first projection contribute zero by local self-orthogonality: the difference of the underlying points is divisible locally by \(\lambda\), and the possible ambiguity of bottom lifts is itself first Kummer. At good places away from three use unramified local lifts. This is the first Cassels–Tate lifting obstruction up to the pairing convention. In particular a second Selmer lift of a forces (118) to vanish on every b. The analogous expression on restrictions over an extension of degree N with the old action is N times (118).

### 51.2. Prime freedom including the inflated mark

Take a basis \(a_0=\eta,a_1,\ldots,a_h\) of S with the branch cocycle of §46.5 as \(a_0\). Choose a permutation g of cycle type \((1,D_0-1)\). Change the representative of \(\eta\) by a single coboundary so that \(\eta(g)=0\), possible since \(g-1\) is invertible on V. For \(i<j\) choose continuous cochains \(U_{ij}\) satisfying
\[
                           dU_{ij}=\beta(a_i\cup a_j).              \tag{119}
\]
They exist by local orthogonality and the global Brauer injection. Such cochains may be taken through a finite quotient and all their ramification is included in T. Extend by bilinearity on pairs if needed. For reversal the sum of the two cup products is the differential of \(-\beta(a_i(\cdot),a_j(\cdot))\), and for a repeated index use half this last expression. Thus at an element where all the cocycles are zero the U readings can be taken alternating.

In the choice of Frobenius in §50.3 we may prescribe simultaneously
\[
             a_i(F_q)=0\ \ (0\le i\le h),\qquad
             U_{ij}(F_q)=d_{ij}\ \ (i<j)                            \tag{120}
\]
for arbitrary \(d_{ij}\in\mathbf f\). We prove this even with the ray class condition. Work in \(H=G_M\), \(M=L_0\), whose residual image is the full symmetric group. Restriction of first classes from k to M is injective since M is Galois and V has no M-invariants. Put \(H_0=\ker(H\to S_{D_0})\). The restrictions \(a_1,\ldots,a_h\) to \(H_0\) give all translations in \(V^h\). Indeed by absolute irreducibility with scalar commutant, failure would give a nonzero linear combination vanishing on \(H_0\). This would inflate from the residual group, hence be a multiple of the mark by §46.5, contradicting injectivity and independence.

On \(H_0\) the coordinates \((a_i,U_{0i})_{i>0}\) are additive. For \(\sigma\in H,\tau\in H_0\) the conjugation formula on the i-th pair is
\[
               (v,w)\longmapsto
               (\sigma v,\ w-\beta(\eta(\sigma),\sigma v)).
\]
It follows directly from (119) since \(\eta\) vanishes on \(H_0\). Hence the commutators \([H,H_0]\) give **all** translations in the pairs \((a_i,U_{0i})\). For any one coordinate they contain the subgroup generated by
\[
                      ((\sigma-1)v,-\beta(\eta(\sigma),\sigma v))
\]
with v arbitrary and the other coordinates zero. If a nonzero functional annihilated this span, a functional with zero last coefficient would give a fixed vector of the dual V. A nonzero last coefficient would express \(\eta\) as a coboundary by invariance and perfection of \(\beta\). Both are impossible. This proves the assertion. On \([H_0,H_0]\) the readings for \(i,j>0\) can now be adjusted arbitrarily without changing the preceding coordinates. In fact the commutator of two motions with disjoint single supports i and j has just their mutual pairing, up to sign, in that entry by (119).

All these corrections are in the commutator of H and so preserve **every abelian prescription over M**, including the ray action. Start with the joint residual and ray lift of §50.3. Use the first commutators to correct the values \(a_i\) and \(U_{0i}\), since the residual action is fixed and \(\eta(g)=0\). Use the second commutators to correct the remaining entries. Chebotarev in the resulting finite quotient gives (120), fixing a decomposition embedding with the stated representative. In particular one can fix the order m of the ray action before the U readings are chosen.

### 51.3. Variation after specialization

Let \(K,u\) be as in §50 for this q, with \(N=[K:k]\). Write the first-order change of the two-digit action on \(J[\lambda^2]\) as \(1+\kappa u\lambda\) with a fixed \(\kappa\in\mathbf f^\times\); this follows from \(\rho-1\) being a unit times \(\lambda\). Use the additive Kummer notation for u here. For a pair \(a=a_i,b=a_j\) on k use restriction to K without altering letters. Choose global second cocycle lifts r and \(r'\) of a for the old and twisted actions respectively. Their difference C in the old bottom module satisfies
\[
                           dC=-\kappa\,u\cup a .
\]
Consequently
\[
                  \beta(C\cup b)-\kappa\,u\cup U_{ij}             \tag{121}
\]
is a global two-cocycle. For local second point lifts take their difference \(D_v\) in the same way. The difference of the two instances of (118) over K equals the sum of invariants of \(\beta((C-D_v)\cup b)\). By reciprocity on (121) it is therefore the sum of the invariants of
\[
                  \kappa\,u\cup U_{ij}-\beta(D_v\cup b).
\]
At the controls u is split and one can use identical local lifts. Away from the controls and the unique ramified slot all the displayed local data can be taken unramified, giving invariant zero. At the ramified slot the literal cocycles a and b vanish by (120) and unramifiedness. The cochain \(U_{ij}\) there is an unramified character. Its pairing with u gives the tame valuation m times its Frobenius value, up to the common orientation. Hence, for a fixed unit \(\kappa'\),
\[
             B_{J^u/K}(\operatorname{res}a_i,\operatorname{res}a_j)
                  = N B_k(a_i,a_j)+\kappa' m\,d_{ij}.              \tag{122}
\]
The sign for the inverse twist is the opposite. Consequently arbitrary alternating first pairing **increments on S** are available, including all the entries against the inflated \(\eta\), while the three twists over K have identical full first Selmer conditions and maps of the curves to X. This argument makes no assertion that (122) determines pairings of the mark against first classes over K that do not come from k.


## 52. Replacing the changing number field by a second fixed curve

There is another use of the geometric component of §49. It gives two cyclic covers over the same **fixed** field. If their degree-one classes are genuine simultaneously for a single scalar twist, they imply a point on X. One cover is C. The base of the other need not have genus zero, but we can make its branch group independently full symmetric, with one uniform local character at every geometric branch point.

### 52.1. Signed ground field

Use a ground field \(k^+\) not containing \(\mu_3\) and \(k=k^+(\mu_3)\), with involution c. In §43.2 choose an axis with full \(S_3\) cubic and discriminant \(\Delta\). This can be imposed by two auxiliary large good Frobenius conditions before the integral row choices, with reduction avoiding all the Eckardt points there. The generic line cover has geometric group \(S_3\) since the incidence of two distinct ordered points on their line is integral on the transverse open. This gives two-transitivity. The desired large residue specializations follow from the finite-field Frobenius count as in §50.2. Adjoin \(\sqrt{-3\Delta}\) instead of \(\sqrt{\Delta}\). This matches the discriminant character with the cyclotomic one without adjoining \(\mu_3\). The resulting cubic algebra is \(k^+[x]/(x^3-d_0)\) for some \(d_0\). Indeed over k, conjugation acts on the cubic group by inversion and on \(\mu_3\) by inversion. The Kummer character read with values in \(\mu_3\) is invariant and descends by restriction-corestriction.

In the construction of the single C in §§44–45 only this three-element algebra and its distinct geometric labels are used. At the initial small places one root suffices. The extra scalar normalization of §46.3 works with a rational cube root at the designated point. The ordered roots and difference covers are tested over geometric constants, with the corresponding constant extensions retained. All the prime-to-three Hilbert choices can preserve disjointness from the quadratic field of roots of unity. For this variant use the general degree construction of §§44–45 without the optional three-group reduction of §47.1. Consequently C, R and the smooth component \(\mathcal H\) of §49 descend to \(k^+\). They retain the full residual branch group over k independent of the label field, and \(\mathcal H\) carries the action of the finite group scheme \(\mu_3\).

### 52.2. Finite equivariant affine coordinates with exact tangent weights

Over geometric constants choose a deck-fixed map \(\ell\pi\) in \(\mathcal H\) as in §49.1. Write d for the hyperplane degree of \(\ell\). The tangent-space dimensions of the three weights at such a point are, in some order of the two nontrivial weights,
\[
              f=d+2,\qquad a=d+2-2n,\qquad b=d+2-4n .
\]
Indeed the calculation of §49.1 gives the individual vanishing and \(c_1(T_X)\) is the hyperplane class. We take the interpolation degrees large enough that a and b exceed two. The fixed locus is smooth. There is a geometrically integral component F of it defined over \(k^+\) containing these maps. They are connected by varying the one starting point and the one common polynomial tuple in the geometric interpolation family. To see stability under constants explicitly, take n distinct rational triple parameters, vary the starting point, and impose the double jets on the one polynomial tuple, with the images of these jets free in the good open. This is an open in an affine bundle with scalar jet units over geometrically integral data defined over \(k^+\). The section construction puts the equal-sheet maps in \(\mathcal H\). Hence their fixed component is Galois-stable.

Take an invariant smooth affine open U containing the free orbit of R and meeting F, with no other fixed components. This is possible by first removing the other closed fixed components, taking an affine open around the indicated finite points in a quasi-projective scheme, and intersecting its translates. In the nonsplit notation the orbit intersections can be made over k and descended. We give a finite equivariant map to an affine representation with exactly \(f,a,b\) coordinates of weights \(0,1,2\), étale on an open of F. The finiteness, including along directions escaping to infinity, is useful here.

Use homogeneous generators for the \(\mathbf Z/3\)-graded coordinate ring of U. Choose f weight-zero functions t giving a finite map on the fixed locus to affine f-space, by ordinary Noether normalization and lifting. Every remaining weight-zero generator z satisfies a monic equation over the t on the fixed locus. On U the value of its monic polynomial belongs to the ideal of moving generators. Write it as a sum of products of moving generators with coefficients of the opposite weight, by taking the weight-zero part. Adjoin these finitely many moving coefficients to the list of moving generators. Thus z is integral over the ring generated by t and the enlarged moving list. Replace every weight-two member of that list by its square. The resulting list s has weight one only, and U is still finite over its affine image with coordinates t and s.

Use the ordinary projective closure of this last affine image. Its infinity has dimension at most \(f+a+b-1\). Choose \(f+a+b\) leading polynomials in t and s, homogeneous of large degrees congruent to their intended weights \(0,1,2\) respectively, with the indicated weight for the action on the variables. At every point of infinity with some s nonzero, each linear system is basepoint-free by a pure power of that s. At the points with only t nonzero the f weight-zero systems are basepoint-free and that locus has dimension at most \(f-1\). The elementary incidence bound gives leading polynomials with no common zero at infinity.

One can add any fixed lower-order functions of the corresponding weights on U, if the leading degrees are sufficiently large, and retain finiteness of the resulting map. For a valuation proof, along a discrete valuation escaping the affine image let L be the largest pole order among t and s, positive. Every one of a fixed finite list of functions on U has pole order at most a constant times L by a monic integral equation over t and s. For the leading polynomial nonzero at the limiting projective direction its pole order is its degree times L, so the lower terms cannot cancel it. If t and s are integral, U already has a centre by the finite map. Equivalently apply this argument to any curve reaching the boundary of a projective graph compactification to conclude properness. The map is affine and proper, hence finite. Take as lower terms general linear combinations of the original homogeneous generators in each weight. Their differentials span the three required cotangent spaces separately at any one fixed smooth geometric point. Thus we can arrange étaleness on a dense open of F. These choices are over the infinite field \(k^+\), using the nonempty geometric open conditions.

Normalize the **ordinary** projective representation space with these \(f+a+b\) affine coordinates and one extra homogeneous coordinate of weight zero in the field of U. The normal projective variety Z so obtained is finite equivariantly over that projective space and agrees with U over its affine chart by finiteness and normality. The infinity fixed locus has dimension at most
\[
                         \max(f-1,a-1,b-1)=f-1,
\]
since its image lies in the three projective weight spaces at infinity. Thus the only fixed component of dimension f is the closure of F. The use of the affine finite map, rather than just a rational map étale at one point, ensures this control.


### 52.3. A curve with one independent full symmetric branch orbit

Take a high multiple of a linearized ample bundle on Z, with exponent divisible by three so its fibre weight is zero at every fixed point. First cut with f invariant sections through the free orbit of R. On the free smooth open these systems separate independent jets at distinct orbits away from the imposed finite base set, and give free first jets at the base orbit. At a fixed point restriction gives all invariant jets. This follows by ordinary interpolation on finite subschemes of bounded length and projection to the given weight. At the fixed locus these sections can therefore meet F transversely in a finite set, avoiding the rest of the fixed locus and every given proper closed subset of F. Indeed on the fixed locus they have no base points, and the unwanted locus has dimension at most \(f-1\). The same choices avoid nonordinary points of the finite projection of §52.2 along F.

One may take this finite set to be a **single orbit of r points with group \(S_r\)** independent over the desired constant fields, with r arbitrarily large along a sequence of degrees. To check the generic group, cut F first to a geometrically integral curve by the first \(f-1\) invariant sections. These systems have generically finite image on F and are free there, so ordinary Bertini irreducibility and smoothness work on the open. For the last section the incidence of two different zeros in this smooth open is an open projective bundle over the ordered pairs of different points. This gives two-transitivity. There is also a simple tangency with all other zeros simple, by the independent double and triple jet conditions and the same incidence argument away from the designated point. The inertia there is a transposition, giving the full geometric group. Hilbert irreducibility gives the required arithmetic choice, preserving any indicated finite constant data. The number of zeros is the intersection degree on the fixed closure, which grows unboundedly with the powers of the ample bundle. The boundary is avoided by all f equations together.

Now take \(a-1\) sections of weight one and b of weight two, still in sufficiently high powers divisible by three, still vanishing along the free orbit of R. On the fixed locus these sections vanish automatically. At each of the finitely many fixed points just chosen, their first derivatives can be arbitrary forms of the specified weights by equivariant interpolation. Require full rank, leaving a tangent line corresponding to one and the same moving coordinate weight at all these points. On the free open the same jet interpolation gives ordinary smoothness, including at the free orbit imposed as base points. The singular locus of the normal Z has codimension at least two and can be avoided by all cuts together, since the fixed bad locus was already avoided. The final curve is geometrically integral. On the open off the fixed locus and the finite base orbit the successive systems have generically finite images by the independent-orbit interpolation, so Bertini irreducibility applies down to dimension one. No extra curve component remains on the omitted finite set after the invariant cuts. The required subsequent open conditions may be included when choosing the invariant cuts and using Hilbert irreducibility there.

Denote this smooth projective curve by \(D'\) and its quotient by D. At the chosen fixed points the action on a local parameter of \(D'\) has the same nontrivial weight throughout. These are all its fixed points. Thus
\[
                    \pi:D'\longrightarrow D
\]
is a cyclic triple cover over k, with its \(\mu_3\)-action already over \(k^+\), ramified exactly at a uniform orbit of r points with group \(S_r\) independent of the branch group of C. The integer r is a multiple of three. For example a rational eigenfunction of the cover has invariant cube whose valuations modulo three are uniform and nonzero on that orbit, and zero elsewhere. Use the degree of its divisor. We may and do take \(r\ge6\). Both \(D'\) and D have rational points \(P,p=\pi(P)\) from the split free orbit. The curve \(D'\) maps equivariantly on an open to \(\mathcal H\) since its generic point and the designated free orbit are in U.

### 52.4. The simultaneous geometric implication

Use opposite actions for descent as follows. A deck element \(\rho\) acts on C by the rotation and on \(\mathcal H\) by precomposition by \(\rho^{-1}\). Evaluation is invariant on the product. Use this same induced action on \(D'\). For any \(u\in k^{+\times}\) twist both factors by the same \(\mu_3\)-torsor in these conventions. Then
\[
                             C^u\times (D')^u\dashrightarrow X
\]
is a rational map over \(k^+\), regular on the product with the indicated nonempty open of the second curve. Indeed evaluation descends by invariance. If both curves have a degree-one divisor over k, move the second away from the finite exceptional set by weak approximation for rational functions on a smooth curve. The exterior product pushes forward to a degree-one zero-cycle on X over k. Trace to the original field and the prime-to-three implication of §20.3 finish the point argument.

For \(D'\) the genus may differ modulo three from that of C. One must in general justify any use of a rational degree-one Picard class in lieu of a divisor. It suffices that the relevant twist be everywhere locally soluble, by the local Brauer injection on the ground field and the existence of local points. The criterion below will use local lifts of p in the degree-one norm fibre, together with local solubility. No assumption that the second base D has genus zero is made.


## 53. A sufficient criterion on the two fixed Jacobians

Work over k with the signed descent of §52. In this section assume the finiteness of the three-primary Tate–Shafarevich groups of the individual varieties being used. Write \(Y=(D')^u\), \(J=J(Y)\), \(J_0=J(D)\). Keep the notation \(\pi:Y\to D\). The old \(J_0\) and p are independent of u. Use the following two isogenies:
\[
 B=\ker(\pi_*:J\to J_0),\qquad A=J/\pi^*J_0,\qquad
        \psi:B\longrightarrow A,\quad\varphi:A\longrightarrow B .
\]
Here \(\psi\) is inclusion followed by quotient, and \(\varphi\) is induced by \(\lambda=\rho-\rho^{-1}\) on J. The map \(\pi^*\) is injective, since a nontrivial kernel would be killed by three and would give an étale cubic cover of D factoring the ramified degree-three map. Thus B is connected by duality. Under the principal polarizations \(A=B^\vee\), \(\psi\) is the restricted polarization, and \(\varphi\) is skew-adjoint, with
\[
            \varphi\psi=\lambda_B,\qquad \psi\varphi=\lambda_A,
           \qquad \ker\psi=\pi^*J_0[3]=:U .
\]
The two \(\lambda\)'s have square \(-3\). The involution c preserves \(\psi\) and negates \(\varphi\). These identities remain true on twists by elements of \(k^{+\times}\).

### 53.1. The other first module

Let \(P_1,\ldots,P_r\) be the ramification points and \(Q_i=\pi(P_i)\). Then
\[
                  T=\ker\varphi
              =\{\textstyle\sum a_i=0\text{ in }\mathbf F_3\}
                                  /\mathbf F_3\mathbf1
\]
as a permutation quotient, via the classes of degree-zero combinations of the \(P_i\) modulo \(\pi^*J_0\). To see the relations, choose integer coefficients summing to zero. If the combination is linearly equivalent to a pullback, the rational function realizing it is an eigenfunction under the deck action because its divisor is invariant. Its valuations at the \(P_i\) are congruent modulo three by their common local parameter weight. Conversely this constant residue relation is realized by the eigenfunction and pullback divisors. Multiples of three give pullbacks. This gives an injection into T with the displayed rank. Riemann–Hurwitz gives \(\dim B=2g(D)+r-2\). Since \(\deg\lambda_B=3^{\dim B}\) and \(\deg\psi=3^{2g(D)}\), the ranks agree. The permutation description and the literal cocycle
\[
                            \eta_Y(g)=[gP_1-P_1]\in T
\]
are independent of u. The analogous module and cocycle for C are those of §46.5. In both cases the signed action fixes the class of the mark and the symmetric-group computation proves its nonvanishing.

The old module U occurs in
\[
                     0\longrightarrow U\longrightarrow B[\lambda_B]
                           \xrightarrow{\psi}T\longrightarrow0.     \tag{123}
\]
It is important that T is the kernel of the isogeny on **A**, not all of \(B[\lambda_B]\). In particular \(\eta_Y\) need not have the displayed literal representative in B. On the other hand the torsor of degree-one Picard classes on Y with norm p is a torsor under B. Denote its class by \(\xi_p\). Its image in \(H^1(k,A)\) is the inclusion of \(\eta_Y\). Indeed one may start at \(P_1\) and subtract \(\pi^*\) of a geometric degree-zero class whose triple is \(Q_1-p\). This gives a geometric degree-one class of norm p and the correction disappears in A.

### 53.2. A signed cyclic-module observation

Let H be a finite three-primary group with perfect alternating pairing into \(\mathbf Q_3/\mathbf Z_3\), an involution c preserving the pairing, and a skew-adjoint endomorphism l with \(l^2=-3,\ cl=-lc\). If \(\dim_{\mathbf F_3}H[l]\le1\) then H is zero. Indeed H is a finite module over the discrete valuation ring \(\mathbf Z_3[\sqrt{-3}]\) with uniformizer l. If nonzero it would be cyclic of length h by the kernel bound. Its order must be a square by the perfect alternating pairing, so h is even. Lift a nonzero generator modulo l to a generator x of one c-sign by averaging under c. The nonzero \(l^{h-1}x\) has opposite sign, and pairs trivially with x. It pairs trivially also with lH by skew adjunction. Thus the bottom element would be orthogonal to all of H, a contradiction.

### 53.3. The criterion

The following conditions at a single \(u\in k^{+\times}\) suffice.

1. Both \(C^u\) and Y are everywhere locally soluble over k, and p is a local norm from \(\operatorname{Pic}^1 Y\) at every place.
2. \(\dim\operatorname{Sel}_\lambda(J(C^u)/k)=1\).
3. \(\operatorname{Sel}_\psi(B/k)\) consists of global point classes, for example it is zero.
4. \(\dim\operatorname{Sel}_\varphi(A/k)=1\).

Indeed the first and second conditions give genuineness of the C mark by §53.2 applied to the principal Cassels–Tate pairing, using finiteness. For the second curve the third gives \(\Sha(B)[\psi]=0\). The map on three-primary Tate–Shafarevich groups induced by \(\psi\) is therefore an isomorphism, because A and B are dual and their finite groups have the same order. On \(\Sha(B)[3^\infty]\) use the perfect alternating pairing
\[
                      (x,y)\longmapsto
                        \langle x,\psi y\rangle_{\rm CT}.
\]
It is alternating at the odd prime by symmetry of the polarization and duality. It is c-invariant and \(\lambda_B\) is skew-adjoint. Its \(\lambda_B\)-kernel has dimension at most one by the isomorphism and the fourth condition. Section 53.2 proves vanishing. Thus \(\xi_p=0\), since it is locally zero and is killed by three: the pullback of p itself supplies a rational degree-three class of norm \(3p\). Both degree-one Picard classes now give actual degree-one divisors, and §52.4 applies.

This is a fixed-field sufficient criterion. It makes no assertion that the three displayed Selmer requirements can all be attained. In particular a method for the moving first modules alone would still have to handle U and the local norm condition on p.


## 54. Exact local changes and the norm of p

We give local details for the criterion of §53. These also identify two distinct global issues in using it. Write \(W=B[\lambda_B]\), \(W'=A[\lambda_A]\) for the untwisted cover. The actions on these modules are unchanged by scalar twisting. Besides (123) there is
\[
                    0\longrightarrow T\longrightarrow W'
                          \xrightarrow{\varphi}U\longrightarrow0.  \tag{124}
\]
Fix a large good place of k away from three, unramified in all these data, with Frobenius F. Write \(d=\dim U^F,\ t=\dim T^F\) and let
\[
             D_F:T^F\longrightarrow U_F,\qquad
             E_F:U^F\longrightarrow T_F
\]
be the connecting maps for (123) and (124). The subscript denotes coinvariants. The ranks agree, say e. For example W and \(W'\) are dual for the isogeny pairing with the base roots of unity fixed, so \(\dim W^F=\dim (W')^F\). The two exact sequences give the equality. The connecting map \(D_F\) can be computed by 3-dividing degree-zero branch differences on the base as in §53.1.

### 54.1. The transverse ranks

At such a place let u be a ramified scalar of order three. The local three-primary points of the twisted B and A are exactly \(W^F\) and \((W')^F\), respectively. Indeed the old action on prime-to-residue-characteristic torsion is unramified and the new inertia invariants are exactly the kernels of the deck difference. Frobenius on them is unchanged. The local isogeny cokernels are obtained from these point groups, since multiplication by three is an isomorphism on a sufficiently small open pro-residue-characteristic subgroup.

For \(\psi\) the new local Kummer subspace has dimension d. Its inertia image in U is \(\ker E_F\), of dimension \(d-e\). For \(\varphi\) the new local Kummer subspace has dimension t and its inertia image in T is \(\ker D_F\), of dimension \(t-e\). In particular the ranks transverse to the old unramified subspaces are \(d-e,t-e\), respectively. To check the first assertion take \(x\in (W')^F\) and a lift y with \(\psi y=x\). The new inertia on y differs by a unit times \(\lambda_B y=\varphi x\). This lies in U, so the unit on the bottom is just a nonzero scalar. Here y is killed by three. Interchange \(\psi,\varphi\) for the second assertion. The dimensions follow from the images of \(W^F,(W')^F\) in (123) and (124). The intersections with the old unramified local subspaces are the images of \(D_F,E_F\) respectively. Indeed the unramified representatives are the Kummers of the points in \(T^F\subset(W')^F\) or \(U^F\subset W^F\), with division already in W or \(W'\).

The same computation for the first curve C has no U. At a good ramified scalar place its full new first condition is transverse to the old one, with dimension the fixed dimension of its branch module. When a permutation has a fixed label that dimension is the number of cycles minus two. An invariant vector modulo constants then has zero displacement, and the augmentation condition on cycle values has rank one.

### 54.2. The local degree-one condition

Suppose a ramified place has a fixed branch point \(P_i\). This immediately gives a rational point of Y. To ensure that p is a local norm of degree-one classes it suffices that \(Q_i-p\) be divisible by three on \(J_0\) locally. In fact a slightly sharper condition is available. Regard the unramified Kummer of \(Q_i-p\) as a vector in \(U_F\). If it lies in the image of \(D_F\) then p is a local norm.

For the last assertion the obstruction to \(Q_i-p\) being a norm of a Jacobian point lies in \(H^1(B)\). A lift under norm is obtained by taking \(\pi^*\) of a geometric third of \(Q_i-p\). Its obstruction is consequently the image of the Kummer class in \(H^1(U)\to H^1(B)\). The kernel is exactly the local \(\psi\)-Kummer subspace, whose unramified part was computed above. This proves the criterion and its necessity when using the given local branch point. At unramified good twists the norm on local Jacobians is surjective by good reduction with connected smooth kernel, the finite-field Lang theorem and smooth lifting. The curves themselves have points for sufficiently large residue sizes, and one can alternatively lift a local degree-one norm class by the same connected-fibre argument. At the finitely many old places use u locally split and the old point P above p.

### 54.3. The two kinds of first conditions

The \(\psi\)-kernel has its alternating Weil pairing, since \(\psi\) is a polarization. This gives a symmetric local cup pairing on \(H^1(U)\) for which the local condition is maximal isotropic. Indeed the dual polarization is itself, and the Kummer and Tate pairing descriptions identify the image with its orthogonal complement. For the \(\varphi\)-kernel the isogeny pairing is symmetric since the dual is \(-\varphi\); the local cup pairing on \(H^1(T)\) over k is alternating. The same applies to the first C kernel. Thus in a transverse rank-one change for \(\psi\) the two isotropic lines in the residual hyperbolic plane exhaust the possibilities. For a rank-one change in T or the C module one must allow several possible transverse lines in a symplectic plane.

In particular a place with \(t=0,d=1\) changes only the old-module condition of the two in §54.1, and a place with \(t=1,d=0\) changes only the branch-module condition. These are local assertions. The global existence of suitable Frobenius elements on \(J_0[3]\), including their action on all the old first classes and the divisions of \(Q_i-p\), does not follow from the two symmetric branch groups in §52. This is one of the remaining issues.


## 55. Parities without adjoining the roots of unity to the signed ground field

### 55.1. An odd interpolation algebra over the signed field

The first secant parametrization \(\Phi_P\) of §43.1, before the additional secant in §47.1, admits smooth rational lifts along any one surface line \(\ell\) over its field of definition for general P. In particular **a second skew line is unnecessary** if the common target itself is allowed to be general on a line. The construction is the first half of §47.1. We check the extra smoothness point because geometric generic fibres over X alone do not imply smoothness on a specified line.

Vary the first tangent value U on the tangent section at P. The map \(U\mapsto Q=\ell\cap T_UX\) is nonconstant for general P. In fact a constant value would mean the corresponding polar quadric in U contains the irreducible plane cubic \(T_PX\cap X\), hence contains its plane. The quadrics in the pencil of polars of the points of \(\ell\) have in total at most a one-dimensional family of plane components, because a nonzero quadric has at most two plane components and no polar in this pencil is zero. The tangent planes at general P form a two-dimensional family. Thus Q varies separably in characteristic zero. For general Q, the third tangent step parametrizes the smooth residual conic in \(T_QX\); the latter plane varies separably in the pencil through \(\ell\). Consequently the third-step output varies submersively on X at a general conic point, already with the variation of Q just described and the final tangent direction. Two such conic points give the lift of a general target on \(\ell\) by §47.1. The secant map is submersive there: holding one conic point fixed off the lines, the third point involution is locally an isomorphism on the ordinary open avoiding its contracted tangent section. The three intersections can be chosen distinct and transverse. These choices give rational lifts over the field containing the line and the starting point.

For the original interpolation take the étale algebra of **all 27 lines**. In each factor take a general target on the indicated line and the simultaneous lifts over the three starting-point labels by this construction. The required open here is the smooth locus of the parametrizations. For clarity, in §§44–46 the open of smooth fibres over the generic good target open can be enlarged to the full smooth-source locus. Its fibres need only be geometrically integral **at the geometric generic target** to deduce irreducibility of the total incidence. Every component of a smooth scheme over an integral smooth base dominates an open, and the nonempty geometric generic fibre in these incidences is integral. This applies also with the three starting points varying. Thus the prescribed values along the line are valid smooth points of that same component. At all the finitely many point choices use affine charts meeting those lifts. A common generic chart can be chosen after the data if needed. Use a primitive element of the étale algebra for the polynomial g, giving \(r_{\rm initial}=27\). This argument makes no extension of the signed ground field.

The auxiliary incidence of §48.1 can now append a copy of the same odd algebra of 27 lines, whenever a parity change is wanted. Its endpoint interpolation through infinity works over \(k^+\), and its Hilbert choices can retain disjointness from k. The main maps needed to choose h meet the good target open away from the designated initial nodes by generality of v there. This proves either parity for the fixed C degree \(D_0\) in §52.

### 55.2. Parity for the second branch degree

The degree r of the branch orbit in §52.3 can also have either parity. Even degree follows by taking an even ample exponent. For odd degree it suffices first to make the intersection number of an ample linearized bundle on the fixed closure odd. We can use a closed smooth point of degree three on the equal-sheet component F supplied over the original cubic field by §49. The point cannot have degree one under the no-point assumption since its map factors through a line. Include it in the affine open U at the start of §52.2. Blow up its orbit of three geometric points on Z before the curve cuts. The new fixed components other than the strict transform of the original F are contained in the projective weight spaces in those exceptional divisors and have dimensions at most \(\max(f-1,a-1,b-1)\). The fixed closure has changed by its ordinary blowup at these three smooth points. A high even multiple of the old ample bundle pulled back and diminished by the exceptional divisor is ample and linearized. Its top self-intersection on this strict transform is the old even multiple to the f-th power times the previous intersection number minus three, hence odd. Taking large odd multiples divisible by three in §52.3 now gives odd r.

### 55.3. The signed dimension shifts at an inert place

At a fresh good place inert in \(k/k^+\), let F denote lower Frobenius and now use the \(F^2\)-fixed spaces for §54. Write
\[
   v_\pm=\dim V^{F^2,F=\pm1},\quad t_\pm=\dim T^{F^2,F=\pm1},
              \quad d_\pm=\dim U^{F^2,F=\pm1}.
\]
Here V is the first C module. Since F has multiplier minus one on the symplectic U, \(d_+=d_-=d\). The two ranks of \(D_{F^2}\) on \(T^{F^2}\) are denoted \(e_+,e_-\), using the actual branch signs. The map \(E_{F^2}\) reverses signs because of the anti-equivariance of \(\varphi\). Its rank on the U sign plus is \(e_-\), and that on U sign minus is \(e_+\). Indeed (124) is the dual filtration of (123) under the isogeny pairings, with the sign change from \(\lambda\). Equivalently apply the perfect pairings on the finite spaces and their invariants versus coinvariants. The pairings on T and U have respective lower Frobenius multipliers plus and minus.

The transverse ranks of the \(\psi\)-local conditions on signs plus and minus are therefore
\[
                               d-e_+,\qquad d-e_- .
\]
To check the signs directly, an unramified reading keeps the sign of its value and a tame inertia reading reverses it, since lower Frobenius inverts cubic inertia. In sign plus the new inertia for \(\psi\) is the minus part of \(\ker E_{F^2}\), and in sign minus it is the plus part. In particular the total local dimensions in each sign remain d.

For V and T let \(\Delta\) denote the change of **global plus Selmer dimension minus minus Selmer dimension** from the local change at this place, with all other local conditions unchanged. For the first C and \(\varphi\)-conditions respectively the changes are
\[
                         \Delta_C=v_--v_+,\qquad
                \Delta_\varphi=t_--t_++e_+-e_- .                  \tag{125}
\]
Indeed the plus and minus local conditions are dual complements by the symmetric coefficient pairing, with the sign change coming from the cyclotomic pairing. Poitou–Tate comparison gives the change of the global difference as the change in the plus local dimension. The new plus local dimension on T is \(e_++t_--e_-\), by the intersection and inertia formulas in §54. The local change of the \(\psi\)-Selmer dimension in each sign is congruent modulo two to its indicated transverse rank, by the symmetric local metabolic comparison, or by counting the two maximal isotropic subspaces in the relative localization quotient.

For either permutation module of branch degree N, if F has a fixed label and its permutation has o odd-length cycles and h even-length cycles, the plus fixed dimension is \(o+h-2\) and the minus fixed dimension h. In the plus case use constant values on cycles modulo the augmentation and diagonal. In the minus case the alternating values on even cycles give exactly the minus eigenspace, since the diagonal and the augmentation quotient carry the plus sign. Thus the uncorrected difference of the two local dimensions in (125) is \(2-o\), congruent to N modulo two. In particular the parity of the combined change for all three conditions is \(D_0+r\bmod2\) at an inert prime. Choosing opposite branch parities removes the corresponding even-degree restriction. This calculation does not by itself arrange the needed joint Frobenius actions.


## 56. A compulsory comparison with Picard classes of the surface

The new curve in §52 carries information missed by treating U as an independent arbitrary symplectic module. This can be seen without a monodromy calculation on U.

### 56.1. An étale cover of D

Take a line bundle L on X defined over \(k^+\). We first take \(L=\mathcal O_X(1)\). Its pullback by the family of maps parameterized by \(D'\) has constant degree \(3d\) on C, with d as in §52.2. This follows by evaluating on a fixed map \(\ell\pi_C\). On the open where the maps are defined use
\[
        f_L:D'\longrightarrow J(C),\qquad
                     h\longmapsto h^*L\otimes\pi_C^*\mathcal O(-d).
\]
This extends to a morphism on the whole smooth curve by properness of the Jacobian. It intertwines the rotation on \(D'\) with that on the Jacobian, taking the convention on the latter induced by pushforward on divisor classes. Every ramification point of \(D'\) maps to zero. In fact all are genuine morphisms in the fixed locus of U of §52.2, so factor through the line. In this section the symbol U without reference to that affine chart means \(J_0[3]\).

Pull back the étale \(\lambda\)-isogeny of \(J(C)\) along \(f_L\). Work first over k. The deck action on its fibres above ramification points is trivial, since those fibres are the kernel V. Thus its quotient descends to a finite étale V-torsor \(\mathcal E_L\) on D. Locally at a geometric fixed point this follows by splitting the étale cover on the strict henselian disk and using the trivial action on its finite fibre. Away from the fixed points the statement is ordinary étale descent. The torsor is canonically split at every \(Q_i\), by the zero lift, over its residue field. At p it has class
\[
                     b_L=\kappa_\lambda(R^*L-\pi_C^*\mathcal O(d))
                               \in H^1(k,V).                        \tag{126}
\]
Here the subtraction denotes the degree-zero tensor quotient. In the signed notation the expression has minus sign since the point is rational over \(k^+\) and \(\lambda\) is anti-equivariant.

The geometric class of \(\mathcal E_L\) gives a Galois homomorphism
\[
                              \gamma_L: U\longrightarrow V .
\]
Indeed on subtracting the constant fibre at p an étale torsor of exponent three on a pointed smooth curve is the pullback under \(D\to J_0,\ Q\mapsto Q-p\) of the corresponding pushout of multiplication by three. This follows from the Abel–Jacobi identification on first étale cohomology, with the constant ambiguity fixed at p. In particular, with a consistent choice of signs,
\[
             \gamma_L\kappa_3(Q_i-p)=-b_L|_{k(Q_i)}.               \tag{127}
\]
The signed homomorphism \(\gamma_L\) reverses c-sign. For this assertion, the division equation \(\lambda z=f_L\) has signed conjugate lift \(-c z\), and the action on translations is the ordinary action on V times the minus sign. It follows also from (127) that the projected Kummer differences of the \(Q_i\) vanish. More precisely the pushout by \(\gamma_L\) of (123) is split over k. One can see the splitting by linearly combining the distinguished zero lifts of the branch points, or by the homomorphisms in §56.2 below.

At a new local place with a rational branch \(Q_i\) for which the norm condition of §54.2 holds, (127) forces \(b_L\) to vanish locally. The same conclusion follows at the level of all rational norm classes from the split pushout in the next paragraph. Thus (126) gives a genuine old class which the proposed tame scalar choices cannot freely remove while requiring p to remain a local norm. For the first C Jacobian, at otherwise unramified good places its old Kummer condition remains valid and at the old controls one may keep the scalar split.

### 56.2. The actual homomorphisms of Jacobians

The morphism \(f_L\) induces a homomorphism \(f:J(D')\to J(C)\) intertwining rotations. It kills \(\pi^*J_0\), since its image would be connected and fixed by the rotation. The induced homomorphism on A kills T, by the zero values above all the \(Q_i\). Thus
\[
                       f=\widetilde f\,\varphi\,\mathrm{pr}_A
                  \quad\text{for}\quad \widetilde f:B\to J(C).    \tag{128}
\]
The map \(\widetilde f\) has minus sign. On U it equals \(\gamma_L\) up to the common sign choice. To check this by points, for y on \(D'\) choose \(z\in J_0\) with \(3z=\pi(y)-p\). Then
\[
                 b=[y-P]-\pi^*z\in B,\qquad
                   \lambda_C\widetilde f(b)=f_L(y)-f_L(P)
\]
by (128). Changing z by U translates this division by \(-\widetilde f|_U\). This computes the geometric torsor on pulling back to \(D'\). Pullback on geometric first cohomology from D is injective here, since the degree-three cover is ramified and therefore cannot factor a nontrivial étale connected cubic cover. This proves the identification. Since \(\widetilde f\) maps W into V and extends the restriction on U, the asserted pushout splitting of (123) follows by extending \(\gamma_L\) over W. In particular it kills \(D_F\) on coinvariants at every good prime.

Dualizing, let \(g=f^\vee:J(C)\to J(D')\) under the principal polarizations. Its image lies in B and
\[
                          \psi g=-\widetilde f^\vee\lambda_C .
\]
In particular \(g(V)\subset U\). All of these homomorphisms intertwine the actions and so persist under simultaneous twists. They induce
\[
        g_*\operatorname{Sel}_\lambda(J(C^u)/k)
                            \ \subset\ \operatorname{Sel}_\psi(B^u/k).
                                                                    \tag{129}
\]
This follows by applying the commutative square to local point divisions, and the inclusion holds also for the subspaces of global point classes. The restriction to V is dual to \(\gamma_L\) under the two isogeny pairings up to sign. Equivalently this is the functoriality of the dual isogeny square of \(\lambda_C,\psi\) with vertical maps \(\widetilde f,\ f|_B\) obtained above. The exact sign is immaterial to the inclusion.

For all geometric L the same construction is equivariant in L, using the degree of its restriction on the chosen fixed maps. This degree is constant since the component is integral. In the signed case one includes the conjugate bundles simultaneously. Thus the old-module contribution in (129) can involve the whole surface Picard lattice. Even for the hyperplane alone, a nonzero \(b_L\) in (126) forces \(\gamma_L\ne0\) provided restriction to one branch field of D retains that nonzero class. This last restriction is not automatic from the degree of the field, which is divisible by three, but can be imposed for any fixed finite list by the independent Hilbert choice of §52.3. These facts explain why a proof using a full symplectic group on all of U would need additional justification.


## 57. Eliminating the initial hyperplane Kummer by a cube-root incidence

There is additional freedom at the construction of C and R. We give details for the one class \(b_{\mathcal O(1)}\) of §56. This does not assert that all the geometric Picard classes have the analogous simultaneous freedom.

### 57.1. A scalar refinement of the secant parametrization

Take \(\Phi=\operatorname{sec}(\Phi_0,\Phi_0')\) of §43.1, using independent parameters. On an affine chart use coprime polynomial coordinates for the two inputs and the ordinary cubic third-point formula on their vectors. The output also has no common factor there. Outside the codimension-two indeterminacy sets of the inputs, the new indeterminacy consists of pairs with equal value or both on one surface line. A divisor in the product dominating both sources would have to impose equality of two independent general surface points, of codimension two on the generic smooth opens. A divisor not dominating one source projects densely onto the other, with general value there independent of the first parameter on that divisor. It cannot be one of the indicated exceptional pairs. This proves the assertion, and one can homogenize to the maximum degree without a common hyperplane factor.

For a general **vector** x on the nonzero cone of X, the incidence
\[
                              \Phi(v)=c^3 x,\qquad c\ne0            \tag{130}
\]
on the ordinary smooth opens has geometrically integral generic fibre, with x considered as the target parameter. Equivalently over a general projective target, after choosing its vector representative, the cubic root of the affine scalar still leaves one geometric component. We give the proof to account for local lifting of this extra condition.

Work first in characteristic zero over geometric constants. Write the cubic form as G and set
\[
          s=\nabla G(x)\cdot y,\qquad r=\nabla G(y)\cdot x,\qquad
                         T_x(y)=(s y-r x)/s^3 .
\]
This is a birational map of the nonzero cone for general x. It lies over the secant involution on X and acts with scalar degree minus one on the general scalar fibre, which proves birationality. Use the two dominant cone maps
\[
                         (v_i,w_i)\longmapsto
                              w_i^3\Phi_{0,i}(v_i),\qquad w_i\ne0 .
\]
Their finite separable Galois closures have branch divisors invariant under homotheties, since a homothety on the target is lifted over geometric constants by rescaling the extra variable. Thus these divisors are preimages of fixed curves on X. The closures of the first map and of the second translated by \(T_x\) have no common branch divisor for generic x. On the ordinary birational open this is exactly the fixed-curve argument of §43.1. The missing base curves of the birational transformation on the cone lie over the varying tangent or polar sections, which contain no fixed curve for general x. More explicitly the tangent equation in y is \(\nabla G(x)\cdot y=0\), not identically zero at any fixed nonzero y for general x; the polar equation \(\nabla G(y)\cdot x=0\) has the same property by smoothness. On the complement of these sections the secant involution at x is an isomorphism on its usual open and the scalar factor is invertible.

The smooth punctured cone has trivial geometric étale fundamental group in characteristic zero. Over the complex numbers it is the punctured line bundle of the hyperplane class over the simply connected rational surface. The fibre circle is killed by a surface line, on which the line bundle has degree minus one, by the homotopy sequence. This gives the assertion by complex comparison. Hence purity gives disjointness of the Galois closures, and the remaining geometric generic fibres after the finite parts are integral. The fibre product of the two cone maps over \(T_x\) is therefore integral on the dominant ordinary open.

To pass to (130) write \(y=\Phi_0(v_1), z=\Phi'_0(v_2)\). For a pair with third projective point x write \(z=\alpha(sy-rx)\). In the formula
\[
             (\nabla G(y)\cdot z)z-(\nabla G(z)\cdot y)y
\]
the coefficient of x is \(\alpha^2 r^3\). Consequently specifying its cube root is equivalent to specifying a cube root of \(\alpha\). The cone fibre product above makes \(\alpha=(w_1w_2s)^{-3}\). Conversely the two extra variables with prescribed nonzero product recover every such cube root. Thus its integral open maps dominantly to the entire generic incidence (130), as required. As in §43.1 this is an argument about the generic open, and smooth loci can be used when prescribing special lifts. The conclusion in sufficiently large residue characteristic, uniformly for the fixed bounded recipe and non-Eckardt starting points, follows by constructibility from characteristic zero as in §43.1. In applying this argument at special reductions one may stratify by the degrees of the coprime coordinates. Alternatively exclude at the initial axis the finite exceptional starting points of the tangent recipes and use the corresponding fibrewise raw coordinates on their ordinary opens. Uniform local applications only need the coprime coordinates for the middle third-point formula **in the actual chosen formula on that reduction**. We record a way to avoid any comparison of scalar normalizations across bad reductions in §57.3 below.

### 57.2. Keeping an actual cube root throughout the smoothings

Increase the interpolation degrees \(n_{\rm map},n'\) to sufficiently large multiples of three, without altering the branch degree. At every prescribed triple node on the initial split model, take a common lift x to the affine cone of X and input vector lifts with output \(c_i^3 x\). Such data exist simultaneously over an auxiliary finite étale algebra. For example starting with the lifts of §55.1, enlarge each auxiliary field by successive pure cubic adjunctions until every required scalar has a cube root over its label factors. One can instead use a closed point on the geometrically integral enhanced incidence supplied by (130). When the old labels are not individually rational it is the corresponding Weil restriction that supplies the data.

If the starting algebra is required to have odd degree, no even enlargement is necessary for these scalar adjunctions. Over any one factor choose one root in each label and transport equivariantly by a Sylow two-subgroup of the finite splitting group. On each orbit of labels its stabilizer fixes a choice in the three-element root set. The resulting tuple is defined over an extension of odd degree, namely the fixed field of that Sylow subgroup. The auxiliary field here is only used for the triple parameters and becomes a finite étale algebra over the signed ground field. This preserves the option of changing parity with an extra odd interpolation orbit.

Let E denote the homogeneous degree of the parametrization \(\Phi\). On a normalization sheet of the split curve the hyperplane bundle pulled back from X is canonically identified by its coordinate tuple with \(\mathcal O(E n_{\rm map})\). Use \(\mathcal O(E n_{\rm map}/3)\) as its root. With the affine interpolating vector tuples constant to order two at every specified triple parameter, the cube-root scalars \(c_i\) just chosen glue the roots across the conductor to a line bundle \(\mathcal N\) on the whole split curve with an isomorphism
\[
                        \mathcal N^{\otimes3}\simeq R^*\mathcal O_X(1).
                                                                    \tag{131}
\]
Indeed trivialize the hyperplane line at a common nonzero target coordinate and on each sheet use the root of the indicated change of trivialization modulo the double parameter. Such roots exist since the constant value was prescribed and three is invertible. The modules can be glued along the conductor by these units. Concretely the local subsheaf of the three trivialized branch lines obtained by identifying their frames with the prescribed units is a free rank-one module over the singular curve ring. The cube of this frame identifies with a frame of the pulled-back hyperplane because the identifications agree modulo the conductor. The same construction works at a higher collision with congruences modulo the square of the full collision polynomial.

Add the bundle, isomorphism and a rigidifying frame along the finite étale fibre at infinity to the relative Hom parameter. We use the actual triple (131), with frame arbitrary, not just a Picard class. The resulting parameter is smooth over the old parameter near every point in use. One verification is by lifting over a square-zero ideal. The bundle lifts because \(H^2(\mathcal O)=0\) on a curve, and on the torsor of lifts the cube map acts by multiplication by three on \(H^1(\mathcal O)\). Thus the prescribed cube can be matched. Units and the frame lift as well, correcting any infinitesimal discrepancy by the same invertible scalar. The usual rigidified relative Picard construction or its local charts gives a finite-type neighbourhood. To avoid a Brauer ambiguity one may specify the bundle by a sufficiently positive twist with a basis of its sections in a relative Quot chart. Such bases add a smooth parameter, and the universal bundle then exists literally. The framed scalar equations (131) may equally be imposed there.

The component through the original enhanced split map reaches a point with all triple parameters coincident. Indeed the incidence with the cube-root scalars at one simple node is geometrically integral on the smooth open by (130), now using common target vectors. The independent choices at the distinct nodes and the polynomial interpolation are connected as in §44.2. Hence the choices can first be made identical at every node and then continued to a multiple root by the constant double-jet formula there. Frames, if used, can be varied in their connected spaces. Thus the full collision argument still gives all branch permutations and all independent pair-difference characters on this enhanced component.


### 57.3. The attachment lifts, including all ramified places

Here are scale details needed to apply (130) without a hidden bad-reduction assumption. Fix once for all the affine tuple \(\Phi\) obtained by the raw secant of two coprime input tuples over the original cubic label field. At each prime outside the initial S of §43.2 one can scale the two input tuples by constants so that they are primitive integral there. Their reductions are generically the indicated tangent maps. Indeed make the original starting-point coordinates primitive locally, so the raw tangent recipe reduces to a dominant rational map with a nonzero tuple at its generic point by §43.1. Factoring its characteristic-zero common factor and making both factors primitive preserves this property by the Gauss lemma over a discrete valuation ring. The reduced coprime-in-characteristic-zero tuple may now have a common factor, but on its ordinary open it is a dominant input. The last, unaltered secant formula reduces to the secant of those inputs. The proof of (130) with this last formula is valid also when the input tuples have scalar factors on the ordinary open. In particular geometric generic integrality and the uniform smooth-target assertion in large characteristic can be imposed for the entire bounded family of such affine input tuples. In characteristic zero the proof uses only their dominance and the ordinary open. The bad residual characteristics for the bounded family are finite by constructibility, exactly as in §43.1. Include them in S before choosing the original axis.

Write \(\Phi=a_v\Phi_v\) for the scalar after the local normalizations in a label field. Before doing §57.2 choose a single global scalar \(\sigma\) in the label field with
\[
                    \operatorname{ord}_v(\sigma/a_v)=0
\]
at every ramified place of the original label extension outside S, by approximation. Use the isomorphism in (131) on each sheet scaled so that the root-matching condition for the **vector** of the map in the given root frame is
\[
                         \Phi(v)=\sigma c^3 x.                     \tag{132}
\]
Here x denotes the target vector in the frame of the dual hyperplane line coming from the root. The same scalar is used on all continued tails of that sheet. This is only a change of the initial prescribed scalars of §57.2. The auxiliary-field argument for the roots applies to these data as stated. The scalar and normalizations compare in the same way after any base extension. There is no need to arrange a global tuple primitive at every place.

At the first specialization carry the bundle and isomorphism (131) with the map. Carry also a lift in (132) for the fibre over infinity as in §48.1, using its specified root frame. These additional data are smooth at the initial choices because the original projective lift is smooth and the root equation is étale at a nonzero value. They can be imposed on the split interpolation family as well, using the actual value of v there and the frame of the normalization bundle. The total extra incidence on the smooth-target open has geometrically integral generic fibres by (130). At the full collision one can also use the actual values. Thus the component and branch conclusions are retained.

In §45.1 use the stronger endpoint incidence. Choose a nonzero frame of the old root at each endpoint and require (132) for its old image vector. At the new common target choose a vector x over the attachment field and require (132) in each label factor. The resulting incidence on the open is geometrically integral. This is the proof of §45.1 using the cone fibre calculation (130) and the free frames. The old image meets the good target open at its generic point by the generic interpolating tuples and the Hilbert choices. At the local failures \(S'\) the endpoint part of (132) is available by the initial roots and actual values of the original sheet maps, exactly as in §44.3. Namely at exceptional places use closeness to the chosen smooth parameter, and outside that list reduce to its spread and apply smooth lifting, now also to the root equality. All exceptional places for that spread can be put into the first Hilbert list.

For the common target at such a failure the local label algebra is a **field**: otherwise the pure cubic has a root already and the fibre at infinity gives a local point. The valuation of \(\sigma/a_v\) can be cancelled in (132) by the scale of x in the base field. For an unramified field this follows from ramification index one, and for a ramified field that valuation is zero by the preceding choice, also after base change where ramification can only persist over old ramified places. Having normalized to a unit, choose a base residue target and a lift for the required unit scalar in the label residue field by the uniform result for (130). The good open on projective targets can be taken invariant under changing the scalar after geometric extension, since different scalars differ geometrically by cubes. Lang–Weil and smooth lifting apply also for the prescribed unit coset. This proves the enhanced local existence at **all** failures.

One may now apply the original Hilbert projection of §45.1 to this enhanced incidence, or the separated endpoint construction of §48.1 with the given infinity data. The optional odd attachment orbit of §55.1 is available by the same odd scalar extensions as in §57.2. At the central tail use \(\mathcal O(E n'/3)\) with (132) on each normalization line. The ordinary endpoint gluing is provided by the endpoint scalar and the triple conductor gluing by the common-target scalar. The smoothness of the enhanced parameter again follows as in §57.2. To check the collision path of §45.3, vary all the lift choices in the enhanced incidences, then use the actual values at the split form. There the continued sheet root on the blown-up rational curve is
\[
                \mathcal O(E(n_{\rm map}+n'e)/3)(-E n' E_{\rm exc}/3)
\]
where \(E_{\rm exc}\) denotes the sum of the exceptional divisors. Its cube is the hyperplane bundle of the smoothed projective source map composed with \(\Phi\), using the same sheet scalar. At the nodes take the scalar identifications induced by the actual values and at the old and new triple sections keep the prescribed double jets. These are choices in the preceding geometrically integral interpolation family. The split smoothing, continued interpolation to the full collision, and the monodromy argument thus all preserve (131). The comparison curve and final Hilbert conditions of §45 are unchanged.

For the resulting fixed C one has
\[
                         b_{\mathcal O(1)}=0 .                     \tag{133}
\]
Indeed \(R^*\mathcal O_X(1)=3\mathcal N\) in additive notation. The integer d of §56 is divisible by three by the choices of interpolation degrees, so the degree-zero class there is three times \(\mathcal N-\pi_C^*\mathcal O(d/3)\). It is therefore a \(\lambda\)-multiple. We only need retain the special map R and its root in this construction. The later \(\mathcal H\) and its fixed locus in §52 can still be taken in the **ordinary** Hom component. In particular (133) is a statement about the chosen rational point R. It does not imply that \(\gamma_{\mathcal O(1)}\) on the whole second family is zero.


## 58. A finite-coefficient condition which treats all surface Picard classes at once

The following replaces the separate hyperplane construction of §57. It is useful to state the input as a condition necessary for a positive surface, without assuming a conjecture that a Brauer condition suffices.

Put \(\Lambda=\operatorname{Pic}(\overline X)\), a free lattice of rank seven, and
\[
                           M=\operatorname{Hom}(\Lambda,\mu_3).
\]
Use these constant-by-descent finite coefficients over the initial number field F, before choosing the label axis. Over geometric constants the Kummer description and rationality of X give \(H^1(\overline X,M)=0\) and
\[
                  H^2(\overline X,M)
                         =\operatorname{End}(\Lambda/3).
\]
Here the tensor of the Kummer classes of line bundles with the dual coordinate functionals gives the identity \(e_X\).

### 58.1. A necessary test

Consider the existence of
\[
                \alpha\in H^2(X,M),\qquad \alpha_{\overline X}=e_X,
                                                                    \tag{134}
\]
with the following properties.
* At every place v there is a point of \(X(F_v)\) where \(\alpha\) evaluates to zero.
* The evaluation with corestriction of \(\alpha\) on a line section of degree three, denoted \(H^2\) in the Chow group, is zero in \(H^2(F,M)\).

If X has a rational point then (134) with these properties exists. Indeed the rational point splits pullback from the field on cohomology. The only possible nonzero outgoing differential from the geometric invariant identity in Hochschild–Serre is the one to third cohomology of the field, and that is killed by the splitting. Subtract the value at the rational point to normalize it to zero. One may choose this point general off the lines by the tangent parametrization after starting at an ordinary point. If all that is initially given is an Eckardt point, the corresponding assertion about line sections follows directly by using a general line in its tangent plane, with cycle three times the point. For the general argument it is enough to know that for any rational P, the degree-three line cycle is congruent to \(3P\) modulo three in the Chow group. At an ordinary point off the lines, a general tangent line gives \(2P+Q\), where the tangent cubic is rational and its normalization over the ground field has a rational point over Q. Over an extension of degree at most two there is a branch through P, so \(2(Q-P)=0\) after trace if needed. At a point on a single line the residual conic contains P and gives the same rational equivalence for the third point. At the intersection of two lines one may move along either rational line if available, or do so over the quadratic extension splitting the two lines and trace. These arguments also suffice if one simply normalizes \(\alpha\) at the starting rational point and evaluates on its tangent section. Evaluation of an unramified finite-coefficient class on zero-cycles with transfer respects rational equivalence, by the residue sequence on curves. Thus the second condition is necessary.

The possible lifts of \(e_X\), when nonempty, differ by classes from \(H^2(F,M)\) by \(H^1(\overline X,M)=0\). After one lift is fixed, the local zero-evaluation requirements constrain the differences to a finite set. Indeed outside a finite list of places of bad reduction, bad coefficients or bad spread of that lift, every integral point has zero evaluation because the second cohomology of the finite residue field is zero. Properness supplies integrality. Differences must then be locally zero there. Finiteness follows from the finite local second groups and the finite kernel of global localization for the finite module M. This is a finiteness statement about the required choices. An effective implementation would still need a way to present the initial lift or its obstruction and compute the local evaluation sets.

### 58.2. Forcing zero evaluation at all three old labels globally

Assume (134) and its two conditions. Include in the initial S of §43.2 all primes of bad spread for X, M and \(\alpha\), all primes ramified in their constant splitting data, and the old small exceptions. At each original place of S we can choose a transverse axis with **three local rational labels of zero evaluation** before the signed quadratic base adjustment. In fact start with a local point of zero evaluation. Local constancy and smoothness permit it to be general. Choose two nearby distinct rational points on the surface with zero evaluation and a transverse secant. Its third point is rational and also has zero evaluation, by the trace condition on the degree-three line. These are open conditions. Retain the independent cubic Hilbert conditions by auxiliary primes outside S. The latter auxiliary primes need not have three local labels. The original avoidance of the Eckardt points at every new place is compatible with the choices as in §§43.2 and 52.1.

After matching the discriminant with the cyclotomic character as in §52.1, use K for the new signed ground field and L for its cubic label field. The cubic field is disjoint from the splitting field of M over K by the initial full joint Hilbert choice. The places of K with noncyclic decomposition groups in that splitting field are split in L. Indeed they lie over the original ramified places in S, whereas the additional Frobenius conditions are at unramified places. Let \(P_L\in X(L)\) denote the axis label. Its \(\alpha\)-value is locally zero, at the old S by construction and elsewhere by good spread. Its corestriction is zero by (134). It follows that
\[
                                 \alpha(P_L)=0.                    \tag{135}
\]
To verify the last inference, restriction is an isomorphism on the everywhere locally trivial first groups of \(M^\vee(1)=\Lambda/3\) from K to L. Both such groups inflate from the same finite splitting group. This follows by Chebotarev after passing to the splitting field. Both require trivial restriction to every cyclic subgroup by the same argument, and the remaining decomposition subgroups for K are retained at split places of L. The claim follows by inflation-restriction, including injectivity. Poitou–Tate duality now gives injectivity of corestriction on the locally trivial second groups of M. This proves (135) without a vanishing assumption on either locally trivial group.

### 58.3. Trivialization on each parametrization

For the affine or projective source of §43.1 remove the codimension-two indeterminacy set. On projective source the class \(\Phi_{P_L}^*\alpha\) is a geometric hyperplane class with the corresponding cocharacter coefficient plus a constant class. This follows by purity and the ordinary projective-bundle formula. The constant part is its evaluation on an ordinary rational parameter. It vanishes. Each tangent step preserves the evaluation of \(\alpha\) at a point of value zero by the line-section relation in (134). So does the last secant of two such values. Use (135) and ordinary rational points of the parameter open to conclude.

Equivalently, on the affine parameter chart there is a trivialization of the pulled-back M-gerbe of \(\alpha\). Here a gerbe may be understood as a representative of a degree-two étale cohomology class banded by the finite group M. A trivialization is an object of it, two choices differ by an M-torsor, and the sheaf of their identifications is an M-torsor. On the projective chart the same assertion holds after accounting for the hyperplane class. Consequently on each normalized sheet of interpolation degree a multiple of three an object exists, and its comparison on the affine part can be chosen using the prescribed affine trivialization. More explicitly write the projective class as that of taking a cube root of \(\mathcal O(1)\), pushed out by the indicated map \(\mu_3\to M\). Use the isomorphism of gerbes given by this equality of classes. Pulling back along the homogeneous polynomial tuple uses the actual root \(\mathcal O(n_{\rm map}/3)\). On an affine parameter chart with first homogeneous coordinate one the usual frame gives the corresponding local object. The same holds for the tails. Any constant adjustment by an M-torsor may be made simultaneously on the projective and affine comparisons.


## 59. The geometric incidence for all seven classes

Here is the analogue of (130) for the simultaneous trivialization in §58. Over a geometric field write
\[
                     \mathbb T=\operatorname{Hom}(\Lambda,\mathbf G_m),
\]
and use the \(\mathbb T\)-torsor \(\mathcal T\) on X with type the identity. Explicitly choose a basis of the Picard lattice and take the product over X of the corresponding line bundles with their zero sections removed, with a consistent frame convention. The gerbe in (134) over geometric constants is the gerbe of cube roots of \(\mathcal T\). No global universal torsor over the number field is assumed.

For a general geometric target x, a chosen object of the gerbe at x, and the chosen object on the vector parameter chart of §58.3, consider the incidence of a smooth parameter over x **with an isomorphism of the two objects**. This is finite étale over the ordinary smooth parameter fibre. Its geometric generic fibre over X is integral. We prove this with the two independent inputs of the last secant in §43.1.

### 59.1. Torus lifts and the product identity

On affine parameter charts the desired incidence can be written, in suitable frames, as
\[
                    \widehat\Phi(v)=w^3\widehat x,
                           \qquad w\in\mathbb T ,                  \tag{136}
\]
where \(\widehat x\) lies over x and \(\widehat\Phi\) is a lift of the ordinary parametrization to \(\mathcal T\). Indeed every such torsor is trivial on an open in affine space over geometric constants, since its Picard group vanishes. A choice of an object of the gerbe is represented after trivializing the root torsor by the frame comparison. A change of frame contributes a cube. In using homogeneous vectors one can first restrict to an affine chart and hold their common nonzero scaling fixed. The same assertion for every scaling follows by translating the target object, and the extra scalar parameter is itself integral.

Put \(H=-K_X\) and on \(\Lambda\) let
\[
                    S(L)=(L\cdot H)H-L,\qquad S(S-1)=2.
\]
Use the same letter for the dual torus endomorphism. On the ordinary secant open of \(X\times X\), the pullback of L by the third-point map has the two components \(S(L),S(L)\). Indeed this open has complement of codimension at least two, and the geometric Picard group of the product is the sum of the two Picard groups by rationality. Restrict to a general slice. On blowing up a general centre the Geiser involution sends a divisor D to \((D\cdot(-K))(-K)-D\). This follows directly from the double covering of the plane by adding a divisor and its conjugate as pullback of the pushforward. Projecting away the exceptional class gives the asserted S. Choosing line-bundle identifications on the ordinary open now gives a lift of the secant operation to the torsors satisfying
\[
            \widehat{\operatorname{sec}}(a\widehat y,b\widehat z)
                     = S(a)S(b)\widehat{\operatorname{sec}}(\widehat y,\widehat z).
                                                                    \tag{137}
\]
Here torus endomorphisms are written multiplicatively on elements.

We can take the lift in (136) to be this formula applied to corresponding lifts of the two independent inputs, up to a cube. To see this even on reductions with extra scalar factors, first remove the indeterminacies of each input on its own affine parameter space. The further discarded secant indeterminacy has codimension at least two on the product by the argument of §57.1. In the raw polynomial formula a nonzero ordinary secant is nonzero on that product open. Two choices of (136) differ by a torus of units on this open, each a constant times a product of units of the two separate inputs. This follows from factorization in the affine polynomial ring because all removed divisors are vertical or horizontal. Any such factor a can be absorbed on the corresponding input modulo cubes using \(S(1-S)=-2\), since \(S((1-S)a)\) in additive endomorphism notation corresponds to \(a^{-2}\). This proves the assertion. Shrinking further to smooth opens does not change the function field used here.

### 59.2. A birational normalization on the torsor

Fix the general x and \(\widehat x\). The involution \(\iota_x\) on X lifts rationally on \(\mathcal T\) with scalar action S, by the same line bundle calculation over the complement of the centre and tangent section. Modify the lift by the tangent equation \(s=\nabla G(x)\cdot y\), evaluated in the hyperplane frame of \(\widehat y\). In each L-coordinate divide by \(s^{(L,H)}\), choosing the sign of the frame convention so s has weight H. The new lift \(T_x^0\) acts by inversion on the torus fibres since \(S(L)-(L,H)H=-L\). Thus it is birational, with no new exceptional divisors away from the varying tangent section. By (137) the quantity
\[
                       a(y)=
         \widehat{\operatorname{sec}}(\widehat y,T_x^0\widehat y)/\widehat x
\]
is independent of the torus coordinate over y. It is a rational torus element on X regular and invertible on the ordinary triple open. Replace \(T_x^0\) by its product with \((S-1)(a(y))\). The new lift \(T_x\) is still birational with inversion on the fibres, and
\[
                  \widehat{\operatorname{sec}}(\widehat y,T_x\widehat y)
                                =a(y)^3\widehat x .                \tag{138}
\]
The complement of this ordinary triple open consists up to codimension two of the tangent and polar curves through the varying centre as in §57.1. No fixed branch divisor is introduced by this correction.

### 59.3. Geometric connectedness

The torsor \(\mathcal T\) is geometrically simply connected in characteristic zero. Over the complex numbers the boundary map from the second homotopy group of the rational surface to the fundamental group of the fibre \((\mathbf C^\times)^7\) is given by the degrees against the seven line bundles. The surface is simply connected and its intersection lattice is unimodular, so this map is surjective. The assertion follows by the homotopy sequence and complex comparison.

For each input take the map \((v_i,w_i)\mapsto w_i^3\widehat\Phi_{0,i}(v_i)\). Their finite Galois closures have torus-invariant branch divisors since torus translations lift over geometric constants. As in §57.1 the first closure and the translate by \(T_x\) of the second have disjoint branch divisors for generic x. These divisors descend to fixed curves on X before translation. The ordinary open of §59.2 does not exclude any fixed curve, and a fixed curve is not taken to any other fixed curve of the finite list by the generic secant involution. Purity and simple connectedness give disjointness of the finite closures. The corresponding geometric generic fibre product on the dominant open is integral.

It dominates the entire ordinary generic incidence (136). Indeed for given inputs \(\widehat y,\widehat z\) whose secant lies above x, write \(\widehat z=b\,T_x(\widehat y)\). By (138) specifying the cube root in (136) is equivalent to specifying a cube root of \(S(b)\). This is equivalent in turn to specifying a cube root of b since S is invertible on the three-torsion of the torus. Explicitly in additive notation if \(3c=S(b)\), then \(b-(S-1)c\) triples to b and maps to c by S. The product of the two independent scaling variables in the fibre product supplies exactly the inverse of this root of b by the inversion law. Remaining choices of their ratio give a torus parameter. This proves geometric integrality.

These statements are uniform in the large residue fields needed here. With X fixed, the possible dominant input tuples and their affine factor degrees are bounded. The required smooth open of the raw affine recipe and the geometric isomorphism torsor over it are of bounded type. One precise justification for the latter is that over geometric constants the differing units in §59.1 may be reduced to powers zero, one or two of the factors of the raw denominators, up to cubes. Alternatively the finite étale M-torsors on an open of affine space with these bounded removed divisors have the Kummer presentation by those same units, since the Picard group of that open is zero. The torsor \(\mathcal T\), the line bundle identifications and the secant operation are fixed and can be spread after choosing a splitting field. The geometric objects and frames may be expressed in those fixed charts by bounded functions, using the bounded degrees of the input tuples. For example pull back a fixed rational nonzero section of each line bundle and cancel the resulting bounded affine divisors by polynomial factorization on the factorial chart. This gives finite-type families after stratification. Thus constructibility of geometric generic integrality on these families permits exclusion of finitely many residue characteristics as in §43.1. For a fixed reduction the different constant choices of objects have geometrically isomorphic fibres. Uniform Lang–Weil on the resulting bounded smooth opens over the indicated finite fields gives rational lifts with the prescribed isomorphisms, also for the nonsplit forms. One can use a bounded residue extension splitting the lattice and the finite translation data and take Weil restriction with the descent equalities, to express these forms in bounded affine systems.


## 60. Carrying the finite-coefficient trivialization through the comparison curves

Here the extra datum is an actual object of the gerbe of \(\alpha\) on the curve, pulled back by the map to X. We give details of the arithmetic normalizations, the parameter spaces and the collision path. They address three separate issues with using just the geometric class (134).

### 60.1. Integral choices at future local failures

Use K and L as in §58.2. Use homogeneous vectors in the affine cone of the projective source of \(\Phi\). Retain the open where the raw secant tuple is defined and nonzero. On the generic vector parameter open take an object from §58.3. Outside a finite list its spread is an object on the corresponding integral parameter chart. We can adjust it by a single class of \(H^1(L,M)\) so that it extends at every place outside the old S with **no local degree-one factor for L over K**. Here we allow arbitrary further field extensions in the later Hilbert choices.

Indeed at an exceptional prime v of L outside S with no such factor take the ordinary affine parameter chart over the local discrete valuation ring. Use primitive normalized input tuples as in §57.3. Their reductions on the ordinary open are the raw nonzero dominant inputs. The ordinary chart is an open of affine space, smooth over the ring with geometrically integral nonempty special fibre. The class \(\alpha\) spreads over X there. The obstruction for the chosen generic trivialization to extend across the vertical fibre belongs to
\[
                   H^0(\text{special fibre},M(-1))
                             = M(-1)^{\operatorname{Frob}_v}.
\]
This follows from the localization sequence with support and purity for a smooth divisor, applied to the relative degree-two class consisting of the gerbe and its trivialization off the divisor. Altering the object by an M-torsor changes the obstruction by its ordinary inertia residue. Shrinking to the ordinary comparison chart does not alter the constant obstruction. On the full vector chart the generic object from the projective calculation is defined using the tautological vector frame. Its restriction at any specified nonzero vector therefore gives the actual comparison needed for interpolating homogeneous tuples.

Each of these finitely many residues can be corrected without introducing any further obstruction at a prime with no local degree-one factor. For an individual v let E be a splitting extension of \(M(-1)\) over L, Galois and unramified there, and let N be the fixed field of its decomposition group at a chosen prime over v. One has a prime w of N of local degree one over v, and the desired residue defines a map \(\mu_3\to M\) over N. Choose a prime \(w'\) of N of degree one over the **ground K** in the inverse ideal class of w, avoiding the whole previous finite list. This follows by Chebotarev in a Galois closure containing the class field of N, taking an element fixing N and inducing the specified class there. A generator of \(ww'\) gives a Kummer class on N. Push out by the indicated map and corestrict to L. The residue at v is the prescribed one, by the degree-one factor, and the only potential extra prime outside S lies over the degree-one prime \(w'\). There the original cubic already has a rational factor. Repeat additively for every exceptional v. The adjustment is made also in the projective identification of §58.3. Any prime where the original cubic has a local root continues to have one after extension, and a place with that root can never be a failure in §45 since the equation is monic.

### 60.2. Actual objects and smooth parameters

For precision we describe how to use scheme parameters despite the finite automorphisms of the objects. Over a finite extension of the constants splitting the lattice and a chosen geometric identification of (134) with the gerbe of cube roots of the geometric universal torus torsor, the seven universal root lines on that gerbe give a faithful vector bundle. The geometric identification is defined over some finite extension, by finite presentation or descent of the isomorphism of the finite gerbes. Push the bundle down from this finite extension to obtain a vector bundle \(\mathcal V\) on the original gerbe on which inertia acts faithfully. Its frame space is an affine scheme of finite type over X. Étale locally on X it is a quotient of a general linear group by a finite subgroup acting freely and affineness descends. The gerbe is the stack quotient of that frame space by the general linear group.

A map from a curve to the gerbe can therefore be described by a vector bundle on the curve and an equivariant map of its frames to that frame space, or equivalently a section of the associated affine scheme. Use a sufficiently positive fixed twist of the bundle with vanishing first cohomology and generation by sections, and include a basis of those sections. The usual open of the relative Quot scheme then presents the bundle with its basis. The section parameter can be taken on a relative Hom scheme, for example by the graph in a projective compactification of the affine scheme and the open condition of landing in it. This gives scheme charts of finite type near the data in use and supplies **actual** objects over their residue fields. To see the indicated compactification one can choose a finite-dimensional invariant generating bundle for the affine algebra of the frame space, after a sufficiently ample twist on X; the general linear group acts on its finite-dimensional space of generators, and the associated vector bundle supplies an affine embedding. One may also work locally on the bundle-parameter base. No finite choice of a root at an extra unrelated point is imposed by the basis.

These charts are smooth over the ordinary map parameter at every lifted point. A relative map to X lifting a given map over a nilpotent thickening pulls back the finite étale gerbe. Its old object extends up to unique isomorphism with the old restriction fixed, by invariance of the small étale site under a nilpotent thickening and the finite étale band. The auxiliary basis lifts by the cohomology vanishing for its positive twist. This gives the infinitesimal lifting criterion. The basis choices form connected geometric families, with rational choices for any actual object over a field. All the interpolation families used below are bounded, so the positive twist can be chosen uniformly on the required finite-type families.

### 60.3. The two smoothings with objects

At every initial triple parameter require a common object at the chosen target of X and isomorphisms to the branch objects of §58.3. Such data exist over an auxiliary finite extension. For an odd initial algebra as in §55.1 there is an odd extension with the same property. An obstruction to a common object is a class in \(H^2(M_0,M)\) over the corresponding factor \(M_0\) of the auxiliary algebra. Pass to a finite splitting extension and then to the fixed field of a Sylow two-subgroup. The obstruction is zero there because it dies after a two-power extension and is killed by three. For each isomorphism the corresponding finite set is a torsor under the three-group M. A Sylow two-subgroup of a common finite splitting group fixes a choice in that set on each orbit of labels, and the choices can be transported along their orbits. This proves the odd-degree assertion. All auxiliary algebra extensions here are used for the point parameters, without enlarging the signed ground field.

The double jets at the nodes put the target maps equal to their constant values through the conductor. The object identifications extend uniquely over the indicated nilpotent jets by étale invariance. They glue the branch objects and the common objects to an object on the singular curve. For example in the presentation of §60.2 glue the vector bundles by the conductor fibre product of the rings, then the maps to the associated affine scheme by equality on that fibre product. At a multiple collision the same reasoning works modulo the square of the whole collision polynomial, using agreement with one constant vector there.

The enhanced geometric incidence at one triple parameter is integral on its smooth open. Over a general common target the choices compared to one object form the product of the geometrically integral incidences of §59. One may frame the common object by the faithful bundle as above, with connected frame choices. Equivalently over geometric constants the quotient by the simultaneous finite group of changes of the common object is an image of an integral product. Every smooth component dominates an open of the target. Hence the original choices connect to identical choices at all triple parameters and then to the total collision, just as in §57.2. This proves the retention of all the ordinary geometric branch data on the enhanced parameter. The ordinary fibre component used in §52 is still taken after forgetting the object.

In the second smoothing require compatible endpoint objects and new common-target objects. At the endpoints use the actual old object on the old smooth curve. The local endpoint comparison at every old failure is available by closeness or reduction to the original interpolating branch, with its actual homogeneous vectors and their object identifications. This is the argument of §44.3 on the enhanced parameter. For the new common target at such a failure, use the integral chart of §60.1. Over the base residue field the gerbe at a rational target has an object because the second cohomology of a finite field is zero. Use any such object and apply the uniform result of §59 to the label factors, requiring comparison with this object. The target can first be chosen on the common good open by the bounded avoidance as in §43.1. Smooth lifting gives the local data, including lifting of the target object over the henselian ring. Thus the Hilbert projection for h in §45.1 works with all these choices. The optional infinity comparison of §48.1 is obtained from the actual vector at infinity on the initial split maps, exactly as for the endpoints.

On the central tails use interpolation degrees divisible by three, continuing the chosen projective-source objects. At the geometric split smoothing of the attachment nodes of §45.3 the source bundle on the blown-up sheet has degrees divisible by three and its displayed exceptional coefficient is divisible by three. Use its literal one-third bundle in the projective comparison of §58.3. At the special split data the endpoint identifications can be taken to be the actual ones from the homogeneous coordinate sections. This choice belongs to the same component by the geometrically integral endpoint incidences of §59. At the remaining triple sections retain the prescribed object identifications, extending along the constant prescribed jets. In homogeneous coordinates a jet unit may be chosen a cube with its specified root, a connected parameter over geometric constants. This is the ordinary interpolation path with the additional root frames. Thus the attachment smoothing and continuation to a total collision take place on the same smooth component through the enhanced Q. The finite-cover Bertini and local comparisons of §§44–45 now give a fixed C and an actual R with
\[
                                R^*\alpha=0\quad\text{in }H^2(C,M).
                                                                    \tag{139}
\]

### 60.4. Consequence on the ordinary first Jacobian

Over any finite extension where a specified geometric line bundle L is defined, evaluation of (134) on L differs from the Kummer class of L by a class from \(H^2(\text{field},\mu_3)\). This is again the geometric first-cohomology vanishing. By (139) the Kummer class of \(R^*L\) is therefore constant. Its image in the Brauer group of the curve vanishes by the Kummer sequence. A constant Brauer class vanishing there is zero since C has a point at every completion and the global Brauer map is injective. It follows that \(R^*L\) is three-divisible in the Picard group over that field. All invariant geometric L are actual line bundles there by the same local argument on X. The degree d for L, defined by restriction to one fixed \(\ell\) as in §56, is divisible by three because the sheet interpolation degree is a multiple of three. Hence
\[
                   \kappa_\lambda(R^*L-d\pi_C^*\mathcal O(1))=0 .
\]
The same conclusion holds for the simultaneous Kummer with coefficients \(\operatorname{Hom}(\Lambda,V)\). After splitting the lattice this is the assertion on a basis. Restriction to the splitting field is injective since the joint Hilbert choice keeps the full symmetric group on V there and therefore there are no invariants for inflation. In particular the old obstruction (126) is zero simultaneously for all the geometric surface classes. This does not remove the homomorphisms (128)–(129) in the second family.


## 61. A stronger construction with a fixed pullback of the universal torsor

A further approach is to fix the actual Picard pullback on the whole family of maps. This addresses the origin of the homomorphisms in §56. We state the arithmetic input separately from the finite-coefficient test. Put \(T_X^{\rm NS}=\operatorname{Hom}(\Lambda,\mathbf G_m)\), denoted \(\mathbb T\) below, keeping \(T_X\) for the tangent bundle.

### 61.1. The input on the surface

Suppose there is a \(\mathbb T\)-torsor \(\mathcal T\to X\) of type the identity on the geometric Picard lattice such that
* it has a point over each completion, and
* its evaluation on the degree-three line cycle \(H^2\) is zero in \(H^1(F,\mathbb T)\).

This condition is necessary if X has a rational point. With a rational point a torsor of type the identity exists by the type exact sequence, since \(H^2(F,\mathbb T)\to H^2(X,\mathbb T)\) is injective by that point. Equivalently take the Hochschild–Serre edge from torsors to geometric types. One can normalize its fibre at any rational point by subtracting the corresponding constant class.

To arrange the second condition, one can first take a rational point P off all the lines if available. As in §58.1 the rational third point Q on a general tangent through P satisfies \(H^2=2P+Q\) and \(2(Q-P)=0\) in the Chow group. Consequently \(H^2=3Q\). Normalize the torsor at Q. If the starting point is on a single line, that line is rational and the residual conic through an ordinary point of the line gives the same equality for a rational point. At a two-line intersection which is not an Eckardt point, the remaining line in the tangent plane is rational and one can use that line. At an Eckardt point the tangent section already gives \(H^2=3P\). The evaluation of the torsor on cycles respects rational equivalence. For the tangent computations one can also use directly that the evaluations at the rational points of a projective line agree, by the projective-bundle formula for the torsor type and its constant part, and trace after the indicated quadratic extension. The line-section evaluation is independent of the transverse line, for instance by varying in the open of lines with finite intersection and using corestriction over the resulting degree-three flat incidence, or by the cycle pairing.

As in §58.2 choose the axis with all three local labels lifting to \(\mathcal T\) at the required old places, using two nearby points and the trace condition. All other label evaluations are locally zero by good spread, the finite-field Lang theorem on the residue torus and smooth lifting. At the global label \(P_L\) the evaluation is then zero in \(H^1(L,\mathbb T)\). Indeed its corestriction is zero and corestriction is injective on the locally trivial first group. For this assertion use duality with the locally trivial \(H^2(\Lambda)\) and the same disjointness and split-place argument as in §58.2. Over the splitting field the everywhere locally trivial part of \(H^2(\Lambda)\) is zero since that group there is the continuous character group with values in \(\Lambda\otimes\mathbf Q/\mathbf Z\). The inflation in degree two is injective globally and locally by the vanishing of first cohomology with trivial free integral coefficients. Thus the two locally trivial second groups identify as kernels in the cohomology of the same finite group with the same cyclic and remaining decomposition tests.

Each ordinary rational tangent or secant operation used in §43.1 consequently gives zero torsor evaluation when its inputs have zero evaluation. For a tangent relation use \(2P+Q=H^2\). On a projective parametrization over the label field with the codimension-two indeterminacy removed, the pulled-back torsor is therefore the pushout of the projective hyperplane frame by its geometric cocharacter \(\beta\in\operatorname{Hom}(\Lambda,\mathbf Z)\), with zero constant part. This is the same type and constant calculation as above, using an ordinary rational parameter for the constant. The cocharacter is common to all general starting points and is invariant over the ground field. Indeed the geometric formula is one algebraic family over the geometrically integral open of starting points and the degrees against the finitely many Picard basis classes are constant after shrinking that open.

### 61.2. Dominance on the torsor without extra torus variables

For this stronger argument a lift to the actual torsor is needed. We may use the homogeneous **vector** parameters of the projective source, with their canonical hyperplane frame, but cannot insert unrelated variable torus factors. We show that a bounded additional number of independent secant operations makes the resulting map to \(\mathcal T\) dominant.

Work first over geometric constants. Let Z be the irreducible closure of the image of a lift of an ordinary parametrization on its vector source to \(\mathcal T\). It dominates X. Replace Z by the closure of \(\widehat{\operatorname{sec}}(Z,Z)\) using two independent inputs and (137). This operation can be implemented by actual projective-source formulas with their natural lifts. For example use the affine parameters of the two sources as two independent blocks and homogenize all outputs on a common projective space. On the affine blocks the lifts agree up to constants with (137), since the discarded loci have codimension at least two after using coprime input tuples. One can use full independent vector blocks as well; the common projective homogenization on those blocks leaves the original affine vector inputs independent on the vector space. In that version the possible zero blocks have codimension at least two. The secant tuple has no new common factor by §57.1. The projective lift on the vector space restricted to the two blocks consequently agrees with (137) up to a constant torus element. Such a translation does not affect the argument.

Let m be the geometric generic fibre dimension of \(Z\to X\). If \(m<7\) it increases strictly under this operation. Indeed the product of two m-dimensional fibre components over two independent general points, translated to the output torus by (137), has dimension at least m since S is an isogeny. In case of equality, their images in the torus are dense in cosets of one common connected subtorus of dimension m. For this elementary fact the translates of one closed irreducible factor by the other all have the full dimension of the irreducible product closure, hence are equal to that closure. The differences of the translating factor therefore lie in the stabilizer, which has dimension exactly m. This argument also treats m zero. If the geometric fibres have several components, apply the equality argument to all pairs. Independence of the two base points gives the same connected subtorus throughout, as subtori are defined by integral characters. Thus if the output fibre dimension were still m, for some nonzero character L annihilating its fibre subtorus the output would give a finite multisection of the corresponding punctured line bundle over X. The input would likewise give a finite multisection for \(S(L)\).

This is impossible. Write the general output L-values as a finite set of nonzero vectors in the L-line. For general independent y,z, every product of one value from each input is an output value, by (137). To handle a possible proper subset of the output values, vary the pair over the general fixed third point x. This base of pairs is geometrically integral, birational to X by the secant involution. The product multiset of the input values gives a Galois-invariant multiplicity function on the finite output values over this regular extension of the field of x. The finite multisection of distinct output values is integral since Z after the operation is integral. Its generic Galois action is transitive and stays transitive after this regular extension. Hence **each** output value occurs with the same positive multiplicity. Multiplying all these values gives a nonzero rational section of a positive power of L on X whose pullback by the secant map is a product of sections from the two factors. Its divisor would be vertical plus horizontal on \(X\times X\). Any curve in the support of a nonzero divisor on X pulls back with an ordinary component dominating both factors, by the birational involution at a general centre and the independence of the two projections. The section must therefore have zero divisor. This contradicts that the Picard lattice is torsion-free and L is nonzero.

Consequently at most seven extra secant levels give dominance on the full torsor. One can always take the full seven. A dominant input stays dominant by (137). This argument requires only ordinary projective dominance at the start and the natural homogeneous lifts, not an assumed unirationality theorem about universal torsors.


### 61.3. One more secant gives geometrically integral generic fibres

We give the function-field argument, since the kernel of S has order two and cannot be discarded. Keep two independent augmented dominant inputs from §61.2. For a general vector \(\widehat x\) on the torsor consider the ordinary pair variety of \(\widehat y,\widehat z\) with
\[
                 \widehat{\operatorname{sec}}(\widehat y,\widehat z)
                                   =\widehat x .
\]
Its projection onto the first torsor has degree two generically, by (137). In fact it is birational to the pullback to \(\mathcal T\) of the double cover \(S_x\) of X branched along the polar
\[
                              \nabla G(y)\cdot x=0.                \tag{140}
\]
For the verification, the H-coordinate detects the entire kernel of S. Indeed \(\Lambda/S\Lambda\) has order two generated by H, since S acts by minus one on the primitive plane of classes perpendicular to H and by two on H, and \(S^{-1}H=H/2\) is not integral. In this coordinate the lifted secant law is the ordinary cubic-vector third-point formula up to a nonzero constant, by the codimension-two calculation of §59.1. For fixed x and y, writing \(z=\alpha(sy-rx)\) as in §57.1, the required equation is \(\alpha^2r^3=\mathrm{constant}\). Over the algebraic closure of the field of \(\widehat x\) it gives exactly the square root of r. Here the H-coordinate y is a vector in the cone, so r has the weight of a section of \(2H\). This proves the assertion.

For general x on X the polar divisor on X has an ordinary double point at x in general, so one must take some care with the common assertion that (140) gives a smooth double cover. On the blowup \(X_x\) at x let E be the exceptional curve. The strict polar has class \(2H-2E\). We verify smoothness and the required fundamental-group statement below.


The blowup \(X_x\) is a degree-two del Pezzo surface since x is off the lines, with finite double projection to the plane. Its branch quartic is smooth in characteristic zero, since the source of the flat double cover is smooth. Its ramification curve is the strict polar: away from x the condition for the projection to be ramified is precisely (140). At x the tangent section has two distinct tangent directions for general x, by generic separability of the Gauss map, and the strict polar is the closure of that ramification curve. Thus the double cover of \(X_x\) branched in the ramification curve is the smooth cyclic quartic surface in projective three-space
\[
                                 w^4=G_4
\]
where \(G_4\) cuts out the branch quartic in the plane. Indeed \(X_x\) is the intermediate double cover \(w^2=\sqrt{G_4}\) in this notation, and the square-root bundle for the ramification curve is \(-K_{X_x}\). The two descriptions agree on function fields since any even exceptional multiplicity contributes only a square. Denote the smooth quartic by \(\widetilde S_x\).

The pullback of the lattice \(\Lambda\) to \(H^2(\widetilde S_x,\mathbf Z)\) over the complex numbers is primitive. First the pullback of \(\operatorname{Pic}(X_x)\) equals the integral invariants of the involution of \(\widetilde S_x\) over \(X_x\). Over the rationals this holds by transfer since \(X_x\) is rational. Any invariant integral class is of type \((1,1)\) by that rational equality, hence is a line bundle. The line bundle is unique in its cohomology class since the smooth quartic has irregularity zero. It is invariant and can be linearized by rescaling a lifting isomorphism of the involution over geometric constants. Its stabilizer character on the connected ramification curve is constant. Choose the sign of the linearization to make it trivial, after which the bundle descends by the local double-cover description. This proves the integral equality. The invariants form a primitive sublattice, and the old Picard lattice on X is a direct summand on the blowup. Thus the asserted primitivity holds for \(\Lambda\).

By the Lefschetz hyperplane theorem the smooth quartic is simply connected. Its integral homology pairing in degree two is unimodular and its second homotopy maps onto the second homology. Primitivity now shows that the boundary to the fibre lattice in the pullback of \(\mathcal T\) to \(\widetilde S_x\) is surjective. The smooth total space of this pullback is therefore simply connected, also étale simply connected by comparison. It is a smooth model for the pair variety above.

Apply the disjoint-branch argument to the finite separable Galois closures of the two augmented inputs over \(\mathcal T\). Each remains connected after the degree-two pullback to the pair variety. Indeed the first extension cannot contain the varying quadratic cover ramified along the polar, which is not one of its fixed divisors. The same argument works symmetrically for the second input. The two pulled-back closures have no common ramification divisor on the smooth torsor model just described. For a divisor of the first closure the only candidates lie over fixed branch divisors of \(\mathcal T\) under the first projection. The exceptional divisors over x are unramified for that projection at their generic points, since the original branch locus misses the general fibre over x generically. The ordinary relation defining the second coordinate holds over the generic points of all the candidates: the varying tangent and polar curves and the centre do not contain the image in X of the general point of a fixed divisor for general x. For fixed general \(\widehat y\) there, the second input \(\widehat z\) varies dominantly as \(\widehat x\) varies, since the secant with that \(\widehat y\) is birational on the base and an isogeny on the torus fibre. This holds also over a point of a surface line on the ordinary secant open. It excludes any fixed branch divisor of the second extension at these generic points. These arguments can be checked on each component over a fixed divisor by allowing \(\widehat x\) to vary: for each ordinary \(\widehat y\) the set of \(\widehat z\) in a fixed proper closed subset has nondense image in \(\widehat x\), by generic finiteness. No invariance of the input branch divisors under the full torus is required here.

Any common Galois subextension is thus étale by purity and is trivial by the simple connectedness just proved. The remaining parts of the two input function fields are geometrically integral over their finite parts. This proves geometric integrality of the generic fibre of the final augmented secant map to \(\mathcal T\). Its projected generic fibre over X is also geometrically integral, since the full torus fibres are integral and the map to the base is dominant through them.

### 61.4. Uniform integral charts for this stronger parametrization

For the local applications it is the repeated **actual** formula (137) which matters. Arbitrary varying scalar factors at each stage could interfere with the growth argument of §61.2. Here is how to keep that formula. On the original affine vector open of the first tangent construction, choose a lift to the arithmetic torsor using §61.1. At any sufficiently large good prime of the label field the lift can be normalized by a torus constant so that on the ordinary local raw chart it is integral with generically nonempty image over the reduced projective parametrization. Indeed, after a finite unramified splitting of the torus, compare with local frames at the generic point of the special fibre. The valuations are an invariant cocharacter. Multiplying by its value on a uniformizer with the opposite sign makes all valuations zero. The normalized isomorphism extends on the ordinary chart by the absence of horizontal poles and the absence of any remaining vertical divisor, using regularity there. On reduction the ordinary projective input is still dominant by §43.1.

Choose the line-bundle comparisons of (137) over a fixed finite splitting field and spread them, enlarging the original finite exceptional set before the initial axis choices. At every subsequent step the homogeneous lifted formula is the previous two independent lifts combined by (137), up to a single constant. This follows over geometric constants from the absence of any horizontal divisor of indeterminacy on the vector input where the two coprime tuples are defined, and the fact that units on that affine open are constants. The equality holds for the ordinary arithmetic formula after splitting the lattice. Normalize the final map at each local prime by its valuation cocharacter as above. On reduction it is the repeated secant of the reduced initial input lifts up to constant torus translations at each stage. Translations do not affect the dimension-growth argument or the final disjointness argument. This comparison avoids any need to factor the new scalar divisors of a special reduction as units on its larger chart.

The bounded-recipe uniformity is as in §§43.1 and 59.3. The initial lift on the normalized vector chart over geometric constants can be taken with bounded degree using fixed rational sections of the seven bundles and cancellation of their affine divisors. The lift on the whole ordinary vector chart over geometric constants differs only by constants, since its generic indeterminacy has codimension at least two. Its local reductions have bounded formulas on the ordinary open. The number of secant levels is fixed. The proofs of §§61.2–3 in characteristic zero apply to all these bounded initial inputs with dominant projective maps and the indicated lifted secant iterations. Constructibility after bounded stratification permits one initial exclusion of finitely many residual characteristics. Thus for every large good residue field, the final augmented map supplies smooth points above general targets of the actual torsor by uniform Lang–Weil.

If the final lift above is initially scaled only over L, there are finitely many exceptional primes where it differs from the locally normalized one by a torus element of nonzero valuation. One can correct all of them at which the label field has no degree-one local factor, by a single torus element in \(\mathbb T(L)\). Use exactly the construction of §60.1 with an invariant integral cocharacter instead of its reduction modulo three. Take the valuation-one element in the decomposition field and apply the cocharacter, followed by the torus norm. The extra prime introduced can always be taken over a degree-one place of the cubic algebra, so can never be a place where an attachment is needed. This specifies one global lift whose required local reductions are the normalized ones up to integral units.


## 62. Smoothing with the actual Picard pullback fixed

Continue under §61.1. Use the amplified homogeneous parametrization of §§61.2–4, with cocharacter \(\beta\). For a line bundle \(\mathcal B\) on a curve, write \(\mathcal B^\beta\) for the \(\mathbb T\)-torsor induced from its frame bundle by \(\beta\). Replacing the convention by its negative throughout just dualizes these frames. A map to X **with an identification**
\[
                           R^*\mathcal T\simeq\mathcal B^\beta      \tag{141}
\]
is a section over the curve of the bundle with fibre the geometric universal torsor twisted by \(\mathcal B^\beta\). This is a smooth quasi-projective target over the source curve. One may realize it as the scheme of isomorphisms of the two torsors over the product of the source with X. Its relative tangent along a map is a rank-nine bundle \(\mathcal E_R\) in
\[
                0\longrightarrow\mathcal O\otimes\operatorname{Lie}\mathbb T
                   \longrightarrow\mathcal E_R
                   \longrightarrow R^*T_X\longrightarrow0.         \tag{142}
\]
This follows from the tangent sequence for a torsor. In this construction replace the ordinary Hom parameters and (109) by the section parameters for (141) and \(H^1(\mathcal E_R)=0\).

### 62.1. Interpolation and the first smoothing

Use \(\mathcal B=\pi_C^*\mathcal O(n_{\rm map})\) on the first cyclic curves. At a triple node choose a **common point of the actual torsor**, with one smooth augmented preimage in each conjugate vector source. The incidence is geometrically integral by §61.3 and the same generic smooth-open argument as in §44. Take a closed point of this incidence as the initial interpolation algebra and choose its distinct primitive-element parameters. Here no odd-degree assertion on this particular incidence is needed. A tuple of degree \(n_{\rm map}\) homogeneous polynomials on a normalization line defines the section (141) by the homogeneous lifted formula, since changing the polynomial frame acts by \(\beta\). Prescribe the vector values just chosen and zero first derivatives in the fixed line-bundle frames at the triple parameters. For \(n_{\rm map}\) sufficiently large the general tuples avoid all indeterminacies and common zeros away from the nodes, by the same codimension-two argument. They give actual sections on each line. The local conductor calculation for the maps now takes place in the twisted torsor target. The values match there and are constant modulo the double jets, so the sections descend.

The differential of the vector formula gives a generically surjective map from a direct sum of copies of \(\mathcal O(n_{\rm map})\) to (142) on each normalization line, by augmented dominance and separability, with the prescribed values on the smooth open. The cokernel is torsion. Therefore \(H^1(\mathcal E_R)\) vanishes on the entire singular curve by the conductor argument of §44.2, also at a total collision with prescribed congruences modulo the squared polynomial. The infinitesimal lifting criterion for sections of a smooth target is exactly the same as for (109), using this relative tangent. The incidence and linear interpolation are geometrically integral with the augmented target, so one can first make all the prescribed torsor values and their lifts identical and then collide the parameters. Thus the full branch and difference assertions of §44.2 hold. The projective comparison and local argument of §44.3 use only this smooth parameter and the ordinary cyclic equation, so they carry over. At a local failure the needed endpoint lifts are now for the augmented map, in an ordinary trivialization of \(\mathcal B\). They hold by the actual initial tuples and smoothness, either by closeness over the finite spread list or by reduction to the spread of the initial parameter outside it.

### 62.2. The attachment step

For the new source in §45 use the line bundle
\[
                \mathcal B=\pi^*\bigl(\mathcal O(n_{\rm map}+n'e)
                                         (-n'E_{\rm exc})\bigr)
\]
on the blown-up family, with the indicated projection to its rational base. On the old main line the bundle inside this pullback is naturally identified with \(\mathcal O(n_{\rm map})\) by the polynomial h. On the tails its degrees are \(n'\). These identifications supply the frame comparisons at the unramified attachment points. In particular the frame at infinity on a tail is related to the old one by a known nonzero scalar. Multiplying a vector lift by that scalar or its inverse gives the required comparison by homogeneity, so the choices do not require taking any roots of attachment scalars.

In §45.1 take the old main image with its actual identification (141) and require the endpoint vector lift in that frame. At the new triple point take a common target in the actual torsor. The augmented geometric incidence is integral and the endpoint requirements at all failures were just checked. At each failure a common local torsor target with all its lifts exists by §61.4 and uniform Lang–Weil. Namely take a residue target on the common good open of the geometrically integral torsor, with residue lifts in each indicated label field. The integral normalization in §61.4 ensures that a unit change of torus presentation at the label field is harmless in the smooth-target selection. Lift first the target, then its smooth preimages. A local label factor of degree one would have precluded the failure. This proves the local hypotheses for the Hilbert projection of §45.1, so we can choose h as there.

Tail interpolation is the same vector interpolation with a value at infinity and a double jet at zero, now with target a section of the twisted torsor. The relative tangent vanishing on the full central curve follows from the old main vanishing and the tail vanishing after subtracting twice zero and infinity, by the differential from \(\mathcal O(n')\) just as in §62.1. At the attachment smoothing of §45.3 use the displayed line bundle inside the pullback of \(\mathcal B\) for the coordinate sections themselves. The endpoint incidences allow specialization to their actual values on the split main lines. Specify tail tuples at infinity with the prescribed frame equality. The extension of these coordinate sections with their fixed vector double jets follows from the same cohomology calculation on the blown-up base. After smoothing, the section condition is precisely the condition induced by the continued polynomial tuple on a sheet of degree
\[
                                 N=n_{\rm map}+n'e .
\]
There are no extra scalar choices to glue. The connection to the ordinary split model and then to the total collision therefore holds also for (141). Sections 45.4–5 give the fixed smooth locally soluble C and a map R with the actual identification (141) for \(\mathcal B=\pi_C^*\mathcal O(N)\).

### 62.3. The resulting fixed component and second curve

For the split-stratum variations of §46.1, over geometric constants the augmented lifts can be varied with the starting points on a dense open of X, allowing arbitrary constant torus translations as additional parameters. To see this, choose line bundle frames at the geometric generic starting point and spread them on an open. On the entire ordinary vector parameter the lifts differ only by constants, as in §61.2. The torus of choices is geometrically connected. Thus the equal-sheet construction of §49.1 works for (141) as well, giving a deck-fixed geometric section over the whole monic coefficient space. The cohomology check on this section uses \(\mathcal E_\ell\) in place of \(\ell^*T_X\). The same generically surjective differential from copies of \(\mathcal O(N)\) gives the vanishing also with twists by \(-n,-2n\), where the fixed branch degree is \(3n\) and \(N\ge2n\). The smooth integral component therefore has geometrically integral generic fibre by exactly the argument of §49.1. Impose this fibre open at the final Hilbert choice.

Take \(\mathcal H\) now to be this smooth geometrically integral component of maps **with** (141) on the fixed C. It contains R with its rational identification, and the geometric equal-sheet fixed component F as in §52.2. Its tangent-weight counts there are
\[
                      f=d+9,\qquad a=d+9-9n,\qquad b=d+9-18n
\]
in an ordering of the two moving weights. Indeed (142) has rank nine and degree d on the line, and the three first cohomologies vanish. We can and do take the interpolation degrees large enough. Fixed objects have underlying map through the line, so the free point argument under the no-point hypothesis persists. Apply §§52.2–4 unchanged with these dimensions. The parity adjustment on the second branch degree is also available: a fixed point with the required lift over the original cubic label field comes from identical polynomial tuples on a split form using the arithmetic augmented formula, and the section construction applies.

For this version of the second curve all the geometric maps \(f_L\) in §56 are **identically zero**, since (141) fixes the pullback of every line bundle from the geometric Picard lattice to the corresponding pullback from the rational line. In particular no homomorphism (128)–(129) from those seven classes is forced on U. This conclusion is stronger than (139) for this purpose. It does not yet establish a full arithmetic monodromy assertion for U. The parity choices of §55.1 for the first curve were proved for the ordinary or finite-object incidences. They have not been used here for the actual torsor incidence, for which the initial and attachment degrees may be taken as the general Hilbert degrees.


## 63. A conditional fixed-field arithmetic theorem

We isolate an arithmetic conclusion in which only one monodromy hypothesis beyond the two symmetric branch groups is made. There is a serious geometric issue in that hypothesis, discussed later. The statement does not assume control of a growing Selmer group under field changes.

Let \(k^+\subset k=k^+(\mu_3)\) be the two fields of §52. Assume the construction of §§52–53 with the following choices.
* The first degree \(D_0\) is even and at least six. The second branch degree r is odd and at least seven. Keep the joint full symmetric branch groups over k.
* Write \(S_C,S_T,S_U\) for the three first Selmer groups for \(\lambda,\varphi,\psi\), respectively, on their domains in §53. These are over k with both c-signs. Suppose initially
\[
                  \dim S_C^+-\dim S_C^-\equiv1\pmod2 .             \tag{143}
\]
* Suppose that over k the action on the first two branch sets, on \(U=J_0[3]\), and on the third divisions of the points \(Q_i-p\) has the full image specified below. Take \(\dim U\ge4\).

In detail, fix thirds \(q_i\in J_0(\overline k)\) of \(Q_i-p\), with sum the rational class obtained by subtracting \((r/3)p\) from the cube-root line of the branch divisor. Such a line exists from the cyclic cover with uniform character, choosing the eigenbundle or the inverse character convention as necessary. The sum can be prescribed by adjusting one third by U. Use the affine action
\[
                      gq_i=q_{gi}+b_{gi}(g),\qquad
                                    \sum_i b_i(g)=0 .
\]
The hypothesis is the full group
\[
  \operatorname{Hom}\bigl(\mathbf F_3^r/\mathbf F_3\mathbf1,U\bigr)
       \rtimes\bigl(S_{D_0}\times S_r\times\operatorname{Sp}(U)\bigr)
                                                                  \tag{144}
\]
over k in this description. Over the lower field include the full multiplier-minus coset. The latter follows from (144), the cyclotomic character, and the signed definition of the data. The \(q_i\) are ordinary third divisions on \(J_0\), so their translation coefficients do not require a sign correction. Reorienting the uniform cover if needed, the branch divisor is the third power of a rational line bundle on D over \(k^+\).

**Conditional conclusion.** Under (143), (144), the local solubility of C and the original point P of \(D'\) above p, and the fixed-object finiteness assumption of §53, there exists one \(u\in k^{+\times}\) satisfying all four conditions of §53.3. In particular these hypotheses imply the desired point conclusion for X.

### 63.1. The needed prime choices

We give the group calculation. Let \(G\) denote (144). The three modules V,T,U are pairwise inequivalent absolutely irreducible over k with scalar commutants. The translation group in (144) has no equivariant maps to any of them. For V and T this follows from the central minus in the symplectic factor, and for U it reduces to the absence of invariants in \(\mathbf F_3^r/\mathbf F_3\mathbf1\) for \(S_r\). Indeed a vector invariant modulo constants has zero displacement under each transposition by the untouched coordinates. The product linear group has first cohomology on V and T given exactly by the two branch lines of §46.5, using the vanishing of invariants for the corresponding symmetric factor. On U its first cohomology vanishes by the central minus. Inflation-restriction therefore gives
\[
                     H^1(G,V)=\langle\eta_C\rangle,\quad
                     H^1(G,T)=\langle\eta_Y\rangle,\quad H^1(G,U)=0 .
\]
This statement is about (144) itself. Any classes of the three current Selmer spaces independent modulo these displayed lines give **all their translations simultaneously** over the kernel of (144). Otherwise the image in the direct sum of these simple modules would be proper, giving a nonzero equivariant quotient onto one of its constituents and hence a forbidden inflation relation. This argument applies anew at each step.

Over the lower field choose sign bases of the current Selmer spaces. Representatives of plus sign extend as classes for the same module, and of minus sign as classes for the module twisted by the quadratic character. This is restriction-inflation with invertible degree two. In this convention one can choose lower Frobenius F in the stated linear and affine coset **and** prescribe the first evaluations of every unmarked basis class independently. At a split place the readings over k are its usual values modulo \(F-1\). At an inert place they are values at \(F^2\), given for each class by applying \(1+F\) or \(1-F\) to its prescribed value at F and then passing to coinvariants for \(F^2\). This realizes arbitrary values of the indicated signs, since two is invertible. The marked cocycles always have zero local class at the places used below, where the corresponding permutations squared in the inert case have a fixed label.

For completeness the same prescriptions are possible at a prime generating a scalar ramified nowhere else outside any previously determined finite list, and split as a scalar at every place of that list. Choose a ray modulus of the lower field sufficiently deep on the list. The combined group just used has no additive quotient of order three over the lower field. The translation parts have zero coinvariants by the symplectic minus or the irreducible nontrivial linear images. The symmetric factors have abelianization of order two and the symplectic group in dimension at least four is perfect. For this last point the symplectic group is generated by its transvections; in the abelianization transvections with the same scalar are conjugate. On a totally isotropic independent pair x,y the product for \(x+y,x-y\) equals the product of the squares for x,y, showing that twice the common class equals four times that class. Each transvection has order three, so the class is zero. Passing through the index-two enlargement cannot add a three-quotient. Thus the intersection with the ray class field has degree prime to three. Choose the desired lift with ray action of order m prime to three and use Chebotarev. A generator of the m-th power of the prime ideal in the chosen ray congruence gives the desired scalar. We may always avoid a further finite set of primes. At every unlisted prime where this scalar is unramified, the old and new first local conditions agree by good reduction. All places of previous scalar ramification go into the list before the next choice.

### 63.2. Local linear algebra used for a decrease

For a self-dual set of local conditions for a symmetric global cup comparison, the image of the relaxed global group at the changing place is its own orthogonal complement. This is the ordinary Poitou–Tate exact sequence with the chosen conditions elsewhere. The same holds after reduction by the common intersection of the two local subspaces: intersect the relaxed image with the orthogonal of the common intersection and then project modulo it. If the old local rank transverse to the intersection is one and the old global group has a nonzero image in that line, the rank-one local change to the other line drops the global dimension by one. Indeed the relaxed image in the two-dimensional nondegenerate space is then the old line. In the U case the two signs are separately self-dual. At an inert place a change on just one sign with transverse rank one can therefore kill a chosen nonzero old evaluation on that sign. The unchanged sign is unaffected.

For V or T the local pairing between plus and minus is perfect. At a split prime with a one-dimensional unramified condition at each of the two upper places, a switch transverse on both places drops both signed global dimensions by one if both old signs have nonzero evaluation at one chosen upper place. Their two local signed vectors together span the full old condition on the pair of places. Hence the self-annihilating relaxed global image is exactly that old condition, and the new line on each place is transverse. This argument does not require prescribing any angular unit of the ray generator.


### 63.3. Removing the U group without changing the other two

Use inert primes and take F on the first branch labels of type \((1,D_0-1)\). Both lengths are odd, so \(v_+=v_-=0\). On U take multiplier minus one, acting by \((1,-1)\) on a symplectic pair and without either eigenvalue on the complementary hyperbolic planes. For example the two-dimensional characteristic polynomial \(x^2+x-1\) has determinant minus one and neither eigenvalue over \(\mathbf F_3\). Thus \(d=1\) on each sign for \(F^2\) as in §55.3.

To kill a plus class of U, take F on the second labels of type \((1,r-1)\). Then \(t_+=0,t_-=1\). Set the translation at the first, fixed label equal to zero and choose the other translations so that \(e_-=1\). Explicitly on the even cycle use an alternating tuple with a nonzero vector in the minus eigenspace of U, or prescribe a difference on two entries of opposite parity. The latter prescription works even if the remaining length is divisible by three. Its pairing with the alternating sign vector of the branch module is nonzero, and the passage from F to \(F^2\) doubles that reading in the matching sign. To kill a minus class use type \((1,1,r-2)\), with \(t_+=1,t_-=0\), and take \(e_+=1\). Again keep the first fixed translation zero and take opposite values on two other entries where a plus invariant vector has different values. Such a vector has this property: otherwise modulo constants it is supported on only the first coordinate, which is impossible for a nonzero augmentation class. In both cases these prescriptions are available from (144). The connecting maps for (123) are exactly the contraction of these chosen third-division translations on the branch differences, up to a common sign, as is seen by subtracting the corresponding \(\pi^*q_i\) in a lift.

Here \(\varphi\) has transverse rank zero and the \(\psi\) transverse ranks are respectively \((1,0)\) or \((0,1)\) by §55.3. The old U class chosen for removal can be given nonzero evaluation there by §63.1. The global dimension drops as in §63.2. The first label in each case supplies p as a local norm, since its third-division translation was set to zero. The fixed label on the first curve supplies its local point. Repeating gives \(S_U=0\).

### 63.4. Choosing the two differences

Next make both signed dimension differences equal to one. At every inert place used here let F on U have multiplier minus one and no eigenvalue \(1,-1\), using the same two-dimensional blocks. This gives \(U^{F^2}=0\), so the U condition stays zero and the local norm requirement on p is automatic as soon as there is a branch point over the upper completion. Use zero translations if desired. On the first permutation the following three choices give the indicated contributions to \(\Delta_C\):
\[
   (2,D_0-2)\ :\ +2,\qquad
   (1,D_0-1)\ :\ 0,\qquad
   (1,1,1,D_0-3)\ :\ -2 .
\]
In the first case there is a label fixed by \(F^2\), which is the required upper Frobenius. The proof of the cycle counts still works for F itself since a displacement constant must be zero on the length-two cycle. On the second permutation take
\[
            (1,r-1)\ :\ +1,\qquad (1,1,r-2)\ :\ -1
\]
for \(\Delta_\varphi\). These changes follow from (125), independently of all current global dimensions. Every combination of the two chosen permutations is allowed. Starting with (143), take sufficiently many inert primes to get the required net even change in the first difference and the required net integral change in the second. Choose the number of primes of the parity needed for the second change and sufficiently large for both, using zero first changes as necessary. Everywhere keep the old controls split and the new rational branches. The two marks remain in the first groups by local solubility and the norm condition.

### 63.5. The final removals

At split primes take one branch permutation of type \((1,1,N-2)\) and the other of type \((1,N'-1)\), with \(N,N'\) the corresponding degrees. Take minus identity on U and zero translations in (144). One branch module has an unramified local line, the other has no local condition to change. Both have rational branches. If the former group has more than its mark, its plus dimension exceeds one and its minus dimension is positive because its difference is now one. Give a class independent of the mark on the plus side and a nonzero class on the minus side nonzero readings at the chosen prime, by §63.1. The mark is locally zero and the two classes are independent modulo it. The split-prime comparison of §63.2 removes one of each sign. Repeat on each of the two modules until the only classes are their marks. None of these changes affects the U group.

This produces the three first groups required in §53 over the original fixed k. The scalar is the product of the finitely many chosen ray generators. The places of possible old bad reduction, places over three and small residue fields were included in the initial list. At all other unramified places the curves have good reduction and local points by the bound in §44.3, and the norm condition follows from §54.2. Thus the conditional conclusion follows.


## 64. A single controlled cusp supplies (143)

There is no need for an a priori parity theorem for the Mordell–Weil rank. We give a way to arrange (143) by a quadratic change of the signed field. It can be carried out independently of the size of the old Selmer groups and preserves any prescribed joint finite image including (144) if available.

### 64.1. Choosing a place with a simple branch collision

In the construction of the first C use an even \(D_0\). In §62 this is available just by repeating both the initial and attachment interpolation orbits if necessary, using disjoint primitive parameters and the same data on their copies. One can fix an initial even r and a final even e in that notation. Increasing an attachment divisor by a disjoint duplicate preserves the finite local root conditions and changes no prior main curve.

At the final smoothing of C impose a further lower place v, large and inert in the quadratic field adjoining the cube roots of unity, with the scalar \(d_0\) a unit. The scalar is then a local cube over the lower completion since the residue size is minus one modulo three. Require one local degree-one branch of the final Hilbert field over v at which the monic polynomial has a single pair of roots colliding, with quadratic discriminant of valuation one. More explicitly it has local factors
\[
                         ((t-b)^2-a\varpi)\,G(t),
\]
where \(\varpi\) is a local uniformizer, a is a unit, and G is monic, separable modulo v and nonzero at b modulo v. This is a nonempty open requirement. The other branches over v already have points at infinity by the scalar splitting.

Here are details of imposing the condition on the particular component of §45 or §62. The equal-sheet construction of §49.1 or §62.3 gives a local point over this desired polynomial on the coefficient-dominating component. In the torsor version take the starting point on X in the required open with a local torsor lift, which exists by local smoothness and §61.1; choose the augmented parametrization and generic polynomial tuple there. In the ordinary version a local ordinary starting point suffices. Use the same construction over a local split model first and then the section through all monic polynomials. The common starting point need not be a Galois label in this geometric deformation. Over \(u\ne0\) of (111) the extra variables are independent; use ordinary values with nonzero u and solve for A. Thus this is a smooth local point in the open of the indicated component.

In the high-degree Bertini slice through Q one can preserve a local point in this open by approximating local cuts through the chosen point with independent differentials on the relative tangent kernel there. The implicit function theorem retains a nearby point. Use the same procedure with the projective comparison curve after normalization. In the additional scalar normalization of §46.3 one may arrange the second linear form locally close to the leading coefficient here, with the prescribed normalization at Q. The ratio then has a local cube root. These are compatible finite open conditions on the cutting systems, including their imposed tangent conditions at Q. The final large linear system \(|NQ|\) on the comparison curve admits a local section with a simple zero in this local neighborhood by jet interpolation. Impose it by Hilbert approximation. This yields the requested degree-one local branch. These choices only use local openness and do not change the geometric covers retained earlier.

### 64.2. The local signed index after ramified quadratic extension

Let E be this lower completion, and \(E'=E(\sqrt{a\varpi})\). Over \(E'\) the two roots are rational, separated by a uniformizer times a unit. The extension by \(\mu_3\) is still unramified quadratic. Denote the completed first module by V as before. At this place the contribution to the plus-minus Selmer dimension difference for the base-changed C is
\[
                 \dim L^+_{\rm loc}-\dim V^{G_{E'}}=-1,             \tag{145}
\]
where \(L^+_{\rm loc}\) is the plus part of the first local Kummer condition over \(E'(\mu_3)\).

For the calculation write \(r=\sqrt{a\varpi}\) and separate the colliding roots by the blowup with tail coordinate \(x=(t-b)/r\). After adjoining a cube root of r over the upper completion the cyclic curve has compact-type reduction with a main normalization and an elliptic tail. The elliptic equation is the reduction of
\[
                    (y/r^{2/3})^3=d_0(x^2-1)G(b+rx).
\]
On the main line the equation has exponent two at b, so its normalized cover has genus one less than C. The joining point is totally ramified and there is a single node. In a base node chart \(xy=r=s^3\) one can remove the local unit from the cyclic equation étale locally, and the normalized covering chart has \(x=X^3,y=Y^3,XY=s\), with the generator taken in exponent one or two according to orientation. This verifies the ordinary node and compact-type assertion. The other branches are ordinary and separate. Consequently the Jacobian has good reduction there with special fibre the product of the two component Jacobians. Prime-to-residue-characteristic torsion identifies with that of the special fibre, compatibly with descent, so the two summands can be used integrally at three. The descent inertia is trivial on the main component and a generator of the order-three rotation on the elliptic tail. These assertions follow directly from the coordinate \(y/r^{2/3}\) and the unchanged old coordinates on the main component.

The first local condition on the unramified summand contributes zero to (145). Indeed the local point quotient away from the residue characteristic is computed by the primary torsion, and on the unramified Tate summand the Kummer image is the unramified condition, including the signed computation. On the elliptic summand the first kernel line is fixed by lower Frobenius: it is the branch difference of the two separated rational roots, equivalently the difference of the two branch points on the tail. The only upper local three-primary points on this summand are that line, by nontrivial rotational inertia. Their first Kummers have minus sign since \(\lambda\) is anti-equivariant and the points have plus sign. The plus contribution is therefore \(0-1\), proving (145).

### 64.3. Global parity

Choose a quadratic extension of the lower field with completion \(E'\) at this prime and split at all other old exceptional places for C, all places over three and the infinite places. It can be made disjoint from any already fixed finite extension by imposing ramification at a further prime outside its ramification. Such choices follow by approximation of a square class. The remaining nonsplit places have good reduction for C and residue characteristic away from three, and contribute zero by the unramified calculation. The two global invariant spaces for the plus and minus problems vanish by the full branch image. The Poitou–Tate dimension formula therefore expresses the difference in (143) as the sum of the local terms just computed. Split old places occur twice, and (145) gives the single odd contribution. This proves (143). The relevant arithmetic image and all earlier geometric maps survive this last disjoint base change. In particular the outstanding hypothesis for §63 is (144), rather than that parity.


## 65. Producing (144) from one geometric cohomology condition on a surface

We can reduce the remaining monodromy problem to a question about the quotient of a single auxiliary surface, before choosing the second curve. The following condition is sufficient:
\[
                 H^1_{\rm et}(\overline\Sigma,\mathbf F_3)=0 .      \tag{146}
\]
The surface \(\Sigma\) is defined below. We prove the monodromy assertion under (146), with no assumption on the Mordell–Weil groups of the second base Jacobian.

### 65.1. The surface with isolated fixed points

Use the projective model Z of §52.2, with the optional parity modification in §55.2. Cut by the f invariant sections of §52.3 first, retaining the full symmetric branch orbit of odd degree r and the split free point. The result W has dimension \(a+b\), is geometrically integral and smooth around all the fixed points and the marked free orbit. These are the only fixed points, and their moving tangent weights have dimensions a,b. The smoothness here follows by the independent invariant first derivatives as in §52.3. If needed take an equivariant resolution of W, projective and unchanged on the indicated smooth open, in characteristic zero. No new fixed points arise since the unresolved locus has none and the morphism is equivariant.

Now use a sufficiently high multiple divisible by three of a linearized ample bundle on that smooth model. Cut successively by \(a-2\) sections of weight one and b of weight two, all through the free orbit, to get a smooth projective geometrically integral surface \(\Sigma'\) with exactly the r fixed points, and the same scalar tangent action on the two tangent coordinates at each. The base sets and smoothness are as in §52.3. This time one stops at dimension two. There is an equivariant map on an open containing the marked and fixed points to \(\mathcal H\). Blow up the r fixed points on \(\Sigma'\) and take the quotient by the order-three rotation. The result is the smooth projective surface \(\Sigma\). Locally on the blowup the only nontrivial action is on a parameter normal to the exceptional line, so the quotient is smooth. Write \(E_i\subset\overline\Sigma\) for the exceptional curves downstairs. They are disjoint rational curves of self-intersection \(-3\), since their pullbacks are three times exceptional curves on the blowup. There is a rational free-image point p from the original R orbit and a rational line bundle L on \(\Sigma\) with
\[
                              3L=\sum_i E_i.
\]
For the last assertion use the character line bundle of the cyclic cover, in the convention in which its local equation is a cube root of one common simple branch equation. It exists over the signed field by the grading.

Condition (146) is a statement about this particular smooth surface. A stronger sufficient condition is that the resolution of W used above have vanishing geometric first cohomology with these coefficients. Indeed the ordinary weak Lefschetz theorem applies to each smooth ample cut down to the surface, regardless of the eigensystem used to select the cut. Blowing up points leaves first cohomology unchanged. Finally a connected étale cyclic three-cover of \(\Sigma\) would remain connected on pullback along the branched cubic, since an étale cubic field extension cannot be the same as this ramified one. This proves the stated sufficiency. No assertion of that stronger vanishing is made.

### 65.2. A Lefschetz family on the quotient

Let H be the pullback of a sufficiently ample line bundle on the singular quotient of the unblown \(\Sigma'\), so H contracts just the \(E_i\). Use the linear system of
\[
                              mH-L
\]
through p for a sufficiently large integer m. Its restriction to each \(E_i\) has degree one. Sections separate arbitrary bounded jets away from the \(E_i\), and can also prescribe the degree-one restriction on each \(E_i\). For this last assertion the contraction is locally the resolution of the scalar quotient singularity \(1/3(1,1)\). A bundle of degree one on its exceptional line has unrestricted sections there from a neighborhood of the contracted point, as follows from the vanishing of \(H^1(\mathbf P^1,\mathcal O(1+3j))\) on the successive infinitesimal neighborhoods and the theorem on formal functions. Push forward to the contracted surface and use high ample twisting to prescribe the resulting finite conditions. The same argument gives jet separation off the contractions, also after imposing the fixed point p. Alternatively on the blowup of p include its exceptional line in the list of contractions, using degree one there and \(1+j\) in the vanishing. In particular the moving system after resolving p is basepoint-free.

A general pencil has only irreducible one-node singular fibres away from its base points. Here are details. Containing any \(E_i\) imposes two conditions on the system, so a general pencil avoids this. A member not containing \(E_i\) meets it in a single transverse smooth point by degree one. The same applies at the exceptional of p. Away from these loci the discriminant of members singular at one varying point is irreducible, by the incidence with the freely moving point, and its generic member has a single ordinary node by independent jets at one or two points. The worse singularities have codimension at least two and a general pencil avoids them. The one-node member is integral: for a fixed ordinary double point the linear system with that base jet still has two-dimensional image off the base points, so its general member is integral by Bertini irreducibility. This verifies the irreducible generic discriminant assertion as well. The ordinary base points of the pencil may be taken distinct, in the good open, with p one of them and at least one further base point. After blowing them up this is a Lefschetz pencil with a section through p and fibres representing the required curves D.

Pull back any smooth D in this open by the branched triple on the surface. It gives a smooth \(D'\) as in §52.3 with branch labels \(Q_i=D\cap E_i\), all of uniform type and still permuted as the \(E_i\), and a rational point P above p. Its open maps equivariantly to \(\mathcal H\) by construction. The branch points are identified with the fixed labels of the surface blowup. In particular the two symmetric groups are retained. The projected curve is no longer required to be a complete-intersection curve directly on the original Z.

### 65.3. The linear symplectic group

Over geometric constants the homological monodromy of this family on \(J(D)[3]\) is the full symplectic group under (146). We give the transvection details. Work over the complex numbers. Vanishing cycles of the pencil span \(H_1(D,\mathbf F_3)\) because the quotient by them is \(H_1(\Sigma,\mathbf F_3)\). This follows by the ordinary handle description of a Lefschetz pencil with a section, or van Kampen over a disk containing the critical values and the section killing the remaining base loop. Blowing up its base points does not change this latter homology. The full linear system over its smooth open has monodromy generated by conjugates of simple nodal meridians, since the ambient projective system is simply connected and the remaining exclusions have codimension at least two. The discriminant is irreducible. Thus all these vanishing-cycle transvection lines form a single orbit spanning the symplectic space. Their graph under nonzero pairing is connected. Otherwise transvections within one component fix the other components and preserve their own span, so cannot move a line to a different component.

For clarity, a connected spanning transvection set over \(\mathbf F_3\) gives the whole symplectic group in this situation. Close its lines under conjugation by their transvections, so that for two nonorthogonal vectors x,y in the set the lines of \(x\pm y\) are present. A nonorthogonal pair gives all the lines of a nondegenerate plane. Suppose all lines of a nondegenerate subspace A are already present. If A is proper, connectedness gives a line \(a+b\) with nonzero components in A and \(A^\perp\). The symplectic group of A is now available. By spanning choose \(a'+b'\) with \(\langle b,b'\rangle\ne0\). If \(a'=0\), the transvection of \(b'\) first gives a line with nonzero A-component and a second perpendicular component pairing nontrivially with b. Thus assume \(a'\ne0\). Independently conjugate to get lines \(a+b\) and \(-a+b'\) and likewise \(-a-b'\). These yield \(b+b'\) and \(b-b'\), a nondegenerate plane in \(A^\perp\). Its symplectic group and that of A acting on the mixed line give every line in the enlarged orthogonal sum. Induction proves the claim. Picard–Lefschetz gives the stated transvections, so the geometric linear image is full.

### 65.4. All the third-division translations

On the same geometric pencil the sections \(Q_i-p\) of the relative Jacobian have exactly one relation modulo three in the generic Jacobian, namely the sum relation. Suppose a combination with integer representatives \(a_i\) is a triple. The generic Jacobian point giving the third is an actual divisor class on the generic curve since the pencil has a section. Its divisor extends by closure on the smooth blown-up surface. The divisor
\[
                        \sum_i a_i E_i-(\textstyle\sum_i a_i)E_p
\]
is therefore divisible by three in the Picard group up to a multiple of the fibre class, since all fibres are irreducible and reduced. Here \(E_p\) is the exceptional over p and the \(E_i\) also denote their strict transforms. Intersect with another base exceptional to see that the fibre coefficient is divisible by three. Intersect with \(E_p\) to see \(\sum_i a_i=0\bmod3\). Thus \(\sum_i a_i E_i\) is divisible by three on the original surface. The space of such relations is stable under the arithmetic full symmetric group on the \(E_i\). It contains the constant vector by \(3L=\sum E_i\). A nonconstant vector would give a transposition difference and hence a relation \(E_i-E_j\) modulo three. This is impossible by its square \(-6\), which is not divisible by nine. This proves the exact assertion. A relation over the universal geometric family would restrict to a general such pencil, so the same independence holds there.

The geometric Kummer cocycles for the third divisions are consequently independent modulo their one relation. Their restrictions over the full symplectic field are independent as well by the central minus and \(H^1(\operatorname{Sp}(U),U)=0\). Absolute irreducibility and scalar commutant give every translation simultaneously. The full geometric image over the branch constants is therefore the translation group in (144) extended by the entire symplectic group. All indicated finite data may be retained by Hilbert irreducibility on the rational linear system over the signed ground field. With the already retained independent permutation actions this gives exactly (144) over k. The choice of one more disjoint quadratic extension in §64 is harmless.

This proves the reduction from (146) to the fixed-field criterion. The key remaining geometric point is **whether one can arrange (146)** for the signed surface carrying the evaluation map. Vanishing of the seven Picard pullbacks as in §62 removes a particular source of inherited first cohomology but does not itself establish (146).


## 66. Procyclic three-subgroups and a finite collection of point fields

There is an independent way to cover the Frobenius possibilities occurring near a split degeneration. We give the field argument including the exceptional valuation case.

**Claim.** Let X be a smooth cubic surface over a number field F with points at all completions. For any closed procyclic pro-three subgroup P of \(G_F\), the surface has a point over \(K=\overline F^P\).

If P is trivial the assertion is immediate. Otherwise P is isomorphic to \(\mathbf Z_3\); here we use that an absolute Galois group has no elements of finite odd order. In particular every finite extension of K has degree a power of three, K contains \(\mu_3\), all elements are squares, and \(K^\times/K^{\times3}\) has order three by Kummer theory. Fix a generator d of this last quotient.

### 66.1. A plane cubic with j zero

Over any infinite characteristic-zero field with all finite extension degrees powers of three, a smooth cubic surface admits a smooth plane section of j-invariant zero. The invariant of a ternary cubic giving the vanishing of \(c_4\) is homogeneous of degree four and transforms under a change of the three variables by the fourth power of the determinant. Hence on restricting a fixed cubic surface to its varying planes it defines a degree-four equation on the dual projective space. For example in the tautological three-space bundle the determinant of the dual is \(\mathcal O(1)\), which gives this degree immediately. If this equation is identically zero, any smooth section will do. Otherwise its zero set cannot have any divisorial component in the singular-section locus. The latter is the irreducible dual surface of degree twelve for a smooth cubic in characteristic zero. This degree follows by intersecting two general polar quadrics on X and using the generically one-to-one Gauss map, equivalently biduality. A general line in the dual space therefore avoids the common zero set, and on that line the equation has degree four. Its zero divisor has at least one rational point, since the other possible residue degrees are all multiples of three. This proves the assertion.

### 66.2. If the diagonal test is soluble

Suppose
\[
                            x^3+d y^3+d^2z^3=0                     \tag{147}
\]
has a K-point. We show that every smooth plane cubic with j zero then has a K-point. Its Jacobian has an equation \(E_b:\ y^2=x^3+b\). Let \(\rho(x,y)=(\zeta x,y)\) and \(\lambda=\rho-\rho^{-1}\). The kernel is rational of order three since b is a square. If \(-4b\) is not a cube, the nonzero kernel point has no rational division by \(\lambda\). Indeed such a division is in \(E_b[3]\) outside the kernel, whose x-coordinate satisfies \(x^3=-4b\), by the ordinary flex or tangent calculation. This supplies a nonzero Kummer class in the one-dimensional \(H^1(K,E_b[\lambda])\).

If \(-4b\) is a cube, \(E_b\) is isomorphic to the Fermat cubic with a rational origin. Its ordinary Weierstrass coefficient is \(-432\), for which \(-4b=12^3\), and any ratio that is a cube is here a sixth power. The diagonal test (147) is a twist of that Fermat cubic by a nonzero kernel translation. Indeed over \(K(\sqrt[3]d)\) use the change of variables \((x,y,z)\mapsto(x,\sqrt[3]d\,y,\sqrt[3]{d^2}\,z)\). Its descent is the order-three automorphism with diagonal entries \(1,\zeta,\zeta^2\), up to inversion. This has no fixed point on the Fermat cubic, so is a translation. It commutes with a rotation of one coordinate, an origin-preserving order-three automorphism after choosing an appropriate rational flex as origin. Thus its nonzero translation point lies in the first kernel. The Kummer class defining this twist is nonzero in \(H^1(K,E_b[\lambda])\), and its image in \(H^1(K,E_b)\) vanishes by the assumed point on (147). Once again the Kummer map is onto the first group.

In both cases \(H^1(K,E_b)[\lambda]=0\), and hence \(H^1(K,E_b)[3]=0\) by \(\lambda^2=-3\). The plane cubic torsor is killed by three using its hyperplane class. It is trivial. Section 66.1 now supplies a point of X in this case.

### 66.3. If the diagonal test fails

Put \(T=K^{\times3}\), containing minus one. Failure of (147) implies
\[
                   1+x\in T\ \text{or}\ xT
                               \qquad (x\in K^\times\setminus T).   \tag{148}
\]
In fact if the two different summand classes \(1,x\) gave the third class, taking minus the sum gives a relation among three representatives of the three distinct classes, exactly (147). The following elementary valuation argument records the consequence of (148).


Set
\[
      A=\{x\notin T:x\ne0,\ 1+x\in T\},\qquad
                           B=\{b\in T:bA\subset A\}.
\]
For \(x\notin T\) nonzero exactly one of \(x,x^{-1}\) is in A. Moreover \(A=-A\). Indeed if \(x\in A\) and \(1-x\in xT\), then \(1-x^2\in xT\), contrary to (148) for \(-x^2\), since the three cosets are distinct.

For \(x,y\in A\) we have \(1\pm xy\in T\). For the plus sign write \(1+xy=(1+x)-x(1-y)\), which belongs to T or \(xT\) since the two summands have distinct classes. Interchanging x and y gives the result if their classes differ; if they agree use (148) for xy, of the third class. The minus sign follows by replacing y by \(-y\). If \(xy\notin T\), this shows \(xy\in A\). If \(xy\in T\), then \(xy\in B\): for \(z\in A\) write
\[
                      1+xyz=(1+x)-x(1-yz)
\]
and likewise with x and y interchanged. As x and y have different classes, the result is in T and \(xyz\in A\).

An element \(b\in T\) outside B has \(b^{-1}=xy\) with \(x,y\in A\), by applying the inverse alternative to some \(bx\notin A\) with \(x\in A\). In particular \(b^{-1}\in B\). For \(x\in A\) both \(1+x\) and its inverse belong to B. Otherwise one of them would be a product yz of two elements of A, but subtracting it from one gives a noncube, whereas \(1-yz\in T\). It follows that for any \(x,y\in A\) we have
\[
                    1+x+y=(1+x)\bigl(1+y/(1+x)\bigr)\in T .
\]
Now take \(b\in B,\ 1+b\ne0\). If \(1+b\) is not a cube, its inverse cannot be in A since \(1-(1+b)^{-1}=b/(1+b)\) is not a cube. Thus \(1+b\in A\). If \(1+b\) is a cube then \((1+b)x=x+bx\in A\) for every \(x\in A\) by the preceding identity, so \(1+b\in B\).

Consequently \(\mathcal O=A\cup B\cup\{0\}\) is multiplicatively closed, contains minus one and is stable under addition of one. Each nonzero element or its inverse lies in \(\mathcal O\), so it is closed under all addition by factoring out one of the summands. It is a valuation ring. Every unit is a cube by the inverse alternative on A. In particular the value of d is not in three times the value group: otherwise division by a suitable cube would give a unit representative. This is a nontrivial valuation.

Since K is algebraic over a number field, this nontrivial valuation lies above a finite place. Its decomposition subgroup in \(G_K=\mathbf Z_3\) surjects onto the quotient of order three given by \(\sqrt[3]d\). In fact the valuation of d forces total ramification of that degree-three extension. A closed subgroup surjecting onto this quotient is the whole \(\mathbf Z_3\). Thus K is henselian for this valuation and contains the henselization of F at the place in question in the chosen algebraic closure. A smooth local point on X gives a point over that henselization by approximation in an étale chart and Hensel's lemma. This finishes the proof of the claim.

### 66.4. Consequences and scope

For such K every torus over K has zero first cohomology. This follows from cohomological dimension at most one, which makes multiplication by every integer on the first group surjective by the finite-kernel sequence, and from the bounded exponent given by a finite splitting extension. Thus if the torsor of §61.1 is being used, it too has a K-point. Smooth ordinary targets and non-Eckardt points can be obtained over K: a non-Eckardt rational point gives a dominant tangent parametrization as in §43.1, and at a rational Eckardt point the three lines either include a rational one or are conjugate. In the latter case one can use a quadratic construction over an infinite field to obtain ordinary points when available; here a simpler observation is that a general line through the rational point has two other points over a quadratic algebra, which splits over K. This yields ordinary points directly.

As a consequence there exists a finite collection of closed point fields \(M_i/F\) of X such that every element \(\sigma\in G_F\) has an orbit of length prime to three on at least one of their embedding sets. Indeed take the pro-three part of the closure of the cyclic group generated by \(\sigma\). A point fixed by that subgroup is defined over a finite field with an orbit under \(\sigma\) of prime-to-three size. The same property for this finite field holds on an open neighborhood of \(\sigma\). Use compactness of \(G_F\). The analogous statement holds for the actual torsor of §61.1. These fields give a useful finite Frobenius cover. This by itself supplies points on the target, **not yet** all the simultaneous lifts on a prescribed interpolation chart.


## 67. Symmetric powers and the Albanese fibre

Here is a way of changing the map parameter for §65. Individual maps on C are replaced by **unordered families of N maps**, for some \(N\equiv1\bmod3\). Over the open of distinct entries, evaluation now gives a degree-N correspondence from the product with C to X. The point consequence of §52.4 is unchanged: move the degree-one divisor on the parameter curve into that open, evaluate using the finite étale scheme of entries, and push its exterior product with the divisor on C to X. The resulting cycle has degree N, which is sufficient. This permits considerably more freedom in removing inherited first cohomology.

Let H be a smooth projective equivariant model of the smooth map component, unchanged on the open used for honest maps, and \(A=\operatorname{Alb}(H)\). Use geometric constants for now. The fixed component of §52.2 contains a connected rationally parameterized equal-sheet locus; its parameters are the starting point on the rational surface, the lifts and the free polynomial tuples. Take as origin of the Albanese morphism
\[
                                a:H\longrightarrow A
\]
its common value on this rationally parameterized locus. This gives a well-defined morphism over the arithmetic field when the locus is Galois-stable. Indeed morphisms to an abelian variety are constant on rational varieties, and the common value gives a rational point of the Albanese torsor. The action of the rotation on A is now linear. One can replace H by its product with a projective space with trivial action if necessary to ensure dimension at least three.

### 67.1. Ordered sums

We recall the topological argument for the large-sum construction. Work over the complex numbers and put \(g=\dim A,\ d=\dim H\). Write
\[
                    a_m:H^m\to A,\qquad (h_j)\mapsto\sum a(h_j).
\]
For sufficiently large m its fibres have singular sets of codimension as large as desired and are normal complete intersections locally. Indeed the nonsubmersive locus lies in the union over \([\omega]\in\mathbf P(H^0(A,\Omega^1))\) of the m-fold products of the zero loci of \(a^*\omega\). These zero loci have dimension at most \(d-1\), since pullback of one-forms is injective. Thus the critical locus in the source has codimension at least \(m-g+1\). Every component of a fibre has dimension at least \(md-g\), and consequently meets the smooth locus when m is large. Flatness, the local complete-intersection assertion and normality follow by the expected dimension and the singular codimension estimate. The same argument works with any quotient abelian variety of A. If the target is zero the assertions are immediate.

The following cohomological observation avoids any fundamental-group fibration assertion for singular fibres. Let \(Z\) be a connected finite étale cover of \(H^m\) such that the composite \(f:Z\to A\) induces a surjection of fundamental groups. This includes the identity cover. All fibres of f are connected. Indeed the normal finite factor in its Stein factorization is étale: ramification at a generic divisor would pull back to critical points in codimension one on the smooth total space, impossible by the critical-locus bound. Purity gives étaleness, and the surjectivity on fundamental groups excludes a nontrivial such factor. For the identity cover the same conclusion applies when A is replaced by a quotient by a connected abelian subvariety.

For sufficiently large m, \(R^1 f_*\mathbf F_3\) is locally constant over **all** A. Here are the details using standard perverse-sheaf facts over the complex numbers. Put \(n=md-g\) and take m so large that the singular subset in each fibre has dimension at most \(n-3\). Pull back to any analytic disk in the base. The resulting space is a pure \((n+1)\)-dimensional local complete intersection by flatness and the expected codimension of the equations. The constant sheaf shifted by \(n+1\) is perverse on it. The vanishing cycles for the disk parameter, shifted by minus one, preserve perversity. Thus the vanishing-cycle complex of the unshifted constant sheaf, shifted by n, is perverse and supported on a subset of the singular locus of the central fibre. A perverse sheaf supported in dimension at most \(n-3\) has ordinary cohomology in degrees at least \(-(n-3)\). The unshifted vanishing cycles therefore have zero cohomology below degree three. By the nearby-cycle triangle and proper base change the specialization map to nearby cohomology on this disk is an isomorphism in degrees zero and one, with trivial local monodromy there. This implies the asserted local constancy. Explicitly, extend a basis of the stalk of the constructible direct image to sections in a small neighborhood. The resulting map from a constant sheaf is an isomorphism at the centre. If the failure locus accumulated there, constructibility and curve selection on the strata would give a test disk contradicting the specialization isomorphism. One may also use algebraic traits and the constructible-sheaf specialization criterion.

Let \(\widetilde A\) be the contractible universal cover of A. By Leray on \(\widetilde A\), with proper base change, restriction induces an isomorphism
\[
 H^1(Z\times_A\widetilde A,\mathbf F_3)
                \ \xrightarrow{\ \sim\ }\ H^1(f^{-1}(0),\mathbf F_3).
                                                                    \tag{148a}
\]
This statement is equivariant for automorphisms over A. Furthermore deletion of a closed subset of dimension at most \(n-3\) from this fibre preserves first cohomology. Indeed the constant sheaf shifted by n is again perverse by the local complete-intersection property. For inclusion i of the closed subset, extraordinary restriction \(i^!\) of that perverse sheaf lies in perverse degrees at least zero, hence ordinary degrees at least \(-(n-3)\). Thus the unshifted constant sheaf has cohomology with supports zero below degree three. The localization sequence gives the assertion. These applications use only the standard local complete-intersection perversity theorem, exactness of shifted vanishing cycles and the ordinary support bounds for the middle perverse t-structure over a field.

### 67.2. The symmetric sum

Choose a geometric point \(h_0\) of the pointed equal-sheet family. Let \(G=\pi_1(H,h_0)\), let \(D_3\) be the 3-primary torsion subgroup of \(G_{\rm ab}\), and choose \(a_0\) such that \(3^{a_0}D_3=0\). The pointed cover of H with group \(G_{\rm ab}/3^a\), \(a\ge a_0\), pushes out via the Albanese map to division by \(3^a\) on A. Its geometric pointing can equally well be given along the rationally parameterized locus chosen at the start of §67. Indeed the pullback of any finite étale cover of a proper smooth H along a rational map from projective space is trivial geometrically on the domain of definition, by properness at codimension one, purity and simple connectedness of projective space. This also applies to a geometrically rational parameter variety. A lift along a geometrically connected such parameter with the origin specified determines the pointed cover uniquely. If the parameter, its map and the action on these data are defined over the ground field, descent and equivariance therefore hold, with the natural actions on the group. Here and below an equivariant pointing means the identity lift is carried into the identity lift. For a rotation fixing the equal-sheet maps this follows from uniqueness. The same argument works in an algebraic family over a sufficiently small nonempty open of its base, using the locally constant finite groups furnished by smooth proper base change.

For \(N\) sufficiently large, take the fibre \(a_N^{-1}(0)\) and its quotient \(Y_N\) by permutations. Form the sum of the pointed torsors by contracted product, i.e. push out the product of N covers by addition of their groups. This is symmetric and descends to an étale cover over the symmetric power. Indeed each stabilizer acts trivially on the contracted fibre, including along diagonals, as one sees using a common local trivialization for equal entries. Restrict to \(Y_N\) and select the subcover on which the corresponding Albanese division has value 0. It is a torsor for \(D_3\) by the exact sequence
\[
              0\longrightarrow D_3\longrightarrow G_{\rm ab}/3^a
               \longrightarrow \pi_1(A)/3^a\longrightarrow0 .
\]
Write \(Y'_N\) for it. These constructions and the selected subcover descend over the ground field.

To compute geometrically, choose a splitting of the finitely generated abelian group \(G_{\rm ab}\) into \(\pi_1(A)\), its 3-primary torsion \(D_3\), and its prime-to-three torsion. Let \(Z\to H^N\) be the contracted étale torsor given by the sum of the \(D_3\)-coordinates in this splitting. It is connected and its composite map to A induces a surjection on fundamental groups, since the free summand can be prescribed independently. Its fibre over zero for this composite map is exactly the ordered pullback of \(Y'_N\), by splitting the pointed level-\(3^a\) cover over geometric constants into the \(D_3\)-cover and the Albanese division cover. These identifications are equivariant for permutations. In particular §67.1 proves geometric connectedness of the ordered fibre and of \(Y'_N\).

Remove the singular set of the ordered fibre and all its diagonals. Each diagonal has codimension at least three by the high-sum dimension estimate applied to the other \(N-2\) entries and \(d\ge3\). The deleted open has the same first cohomology as the fibre, by §67.1. By (148a) this cohomology is
\[
                     \operatorname{Hom}(K',\mathbf F_3),\qquad
 K'=\{(g_i)\in G^N:\textstyle\sum_i[g_i]\text{ in }G_{\rm ab}
                         \text{ is torsion of order prime to three}\}.
\]
Indeed \(Z\times_A\widetilde A\) is the connected covering of \(H^N\) with that fundamental group. Permutations act by permuting the coordinates, using the fixed lifted basepoint at \(h_0^N\). On the distinct smooth open the ordered cover of \(Y'_N\) is free under \(S_N\). The low-degree sequence for this cover injects the first cohomology of the quotient into the invariant part of the displayed Hom group, since \(S_N\) has no character to \(\mathbf F_3\).

An invariant character of \(K'\) kills \(D_{ij}(v)\), the tuple with entries \(v,v^{-1}\) in positions i and j, since a transposition inverts it. The commutator of \(D_{ij}(v)\) and \(D_{ik}(w)\) for distinct indices has only \([v,w]\) in position i. Thus single-coordinate commutators are killed. Using the \(D_{ij}\) one can move any tuple in \(K'\) to one having only a single entry, whose abelianization has order prime to three and hence is also killed. In particular
\[
                       H^1_{\rm et}(Y'_{N,\mathrm{dist,sm}},\mathbb F_3)=0
                                                               \tag{148b}
\]
geometrically. Every smooth projective compactification of this open has the same vanishing by restriction. The use of the 3-primary **torsion** in the first integral homology, rather than just its quotient by 3, prevents a new character appearing after passage to the cover.

### 67.3. The fixed component on the symmetric sum

Suppose \(N=3m+1\) is sufficiently large. Let \(F_0\subset H^\rho\) be the smooth connected fixed component through the equal-sheet locus, and \(B=(A^\rho)^0\). The Albanese image of \(F_0\) lies in B. Factor \(1+\rho+\rho^2\) on A as \(A\xrightarrow{q} A_0\xrightarrow{v}B\) with q a quotient with connected kernel and v an isogeny. Make the finite étale base change of \(F_0\) by \(v(b)=-a(h)\), taking the geometric component through the pointed equal-sheet locus with \(b=0\). This component is defined over the ground field since the indicated locus is stable and geometrically connected. Over it take the ordered tuples with
\[
              q\sum_{j=1}^m a(h_j)=b .
\]
The result is geometrically integral and normal by the flatness, connectedness and singular codimension estimates of §67.1. It maps to \(Y_N\) by taking h and the m triples \(h_j,\rho h_j,\rho^2h_j\). Pull back \(Y'_N\) and choose the component through the pointed lift of the entirely equal tuple with \(h=h_j\) in the equal-sheet family. It too is defined over the ground field. Rotation fixes the lift on this entire component, since it fixes the underlying unordered tuples and agrees on the lifted equal tuple. The pullback is finite étale, so agreement of two lifts is open and closed.

We verify that the image meets the smooth distinct locus at a point of odd degree. Work over the odd-degree field of an equal-sheet point \(h_0\), which can be the original cubic label field. Choose a smooth projective geometrically integral curve \(\Gamma\) through \(h_0\) in H by sufficiently ample complete intersections. It can be chosen not invariant under rotation, meeting the original map open, and with the images of the differentials of a at points of \(\Gamma\), acting on the whole H tangent spaces, spanning \(T_0A\). For the last condition include finitely many additional closed points chosen from the dense open of sufficiently many tuples satisfying this condition, then use Bertini with the finite base set. For m large a general divisor in \(|m h_0|\) consists of distinct points disjoint from \(h_0\), the rotated copies and the unwanted closed subset of \(\Gamma\). Its entries also give spanning differentials: one can first prescribe the finitely many spanning points and use Riemann–Roch for the residual divisor to see that the open condition is nonempty. Choose a divisor over the indicated field, which is infinite. Its Albanese sum is zero. The tuple formed using h equal to \(h_0\) and this divisor therefore has distinct entries and lies in the smooth part. The lift from the pointed diagonal along the projective space \(|m h_0|\) exists and is rational over this same field, since finite étale covers of projective space are geometrically split. It belongs to the indicated component. Indeed the ordered divisors form a finite surjective pullback of the ordering map, a component dominating the linear system contains the entirely equal divisor because that is the only ordered tuple above it, and the pulled-back lift agrees there.

At such a tuple the image is locally a whole fixed component: a distinct rotation-stable tuple near it consists of one fixed point and m free triples, with the sum equation as above. Its preimage is étale locally the same. Thus there is a geometrically integral fixed component defined over the ground field, meeting the original open and containing an odd-degree point there. Both moving tangent weights are arbitrarily large with m, because every free triple contributes d to each weight before imposing the g sum equations. These statements persist on any smooth equivariant projective compactification unchanged on the smooth distinct open. Existence follows by projective closure and equivariant resolution in characteristic zero.

### 67.4. An arithmetic point on the correct connected cover

Here is a sufficient arithmetic input involving only a bounded level of the abelian cover of H. There is a positive integer M such that
\[
      M A(k^+)\subseteq a_*\mathrm{CH}_0^0(H).
\]
For example choose a smooth geometrically integral high complete-intersection curve over \(k^+\) on H. Its Jacobian surjects onto A by weak Lefschetz, and a complementary abelian subvariety or a polarization gives a homomorphism back whose composite is multiplication by a nonzero integer. Multiplication further by the degree of a closed point on the curve makes all rational degree-zero Picard classes represented by divisors, by restriction and trace. The same integer can be used on a nonempty open of an algebraic family: perform this construction on the generic fibre, then spread out the curve, the closed point as a finite flat cycle, and the maps and identities. Likewise the exponent used in §67.2 is bounded on such an open by smooth proper topological local triviality over complex numbers.

Choose \(a\ge a_0\), and \(b\ge a+\operatorname{ord}_3 M\). Suppose an arithmetic point \(R\in H(k^+)\) lifts to the pointed abelian cover of level \(3^b\). Its lift gives \(y\in A(k^+)\) with \(3^b y=a(R)\). Choose \(N_0\equiv1\bmod3\) divisible by the prime-to-three part of M. There is a degree-zero cycle z on H with
\[
                        a_*(z)=-N_0\,3^{b-a} y .
\]
The cycle \(N_0[R]+3^a z\) has zero Albanese sum and a rational lift to the contracted torsor of level \(3^a\) with Albanese division **zero**. For a signed cycle the contracted torsor is understood by adding and subtracting in torsors. The lift on the first term is induced from the given lift of R. On \(3^a z\) use \(3^a\) times any geometric lifts term by term. These are independent of the choices, hence Galois equivariant, and their Albanese divisions add to \(a_*(z)\). The displayed equality gives the specified value zero.

Add as many copies as desired of the degree-three trace of an equal-sheet point over the label field. This adds zero to both sums and has a pointed lift, by construction. To pass to an effective cycle take a smooth geometrically integral complete-intersection curve through all supports and finitely many auxiliary points ensuring the differential spanning condition of §67.3. Take the curve noninvariant, meeting the original map open. On it the divided Albanese value and contracted torsor lift are preserved under linear equivalence, in the following precise sense. For two effective linearly equivalent divisors the torsors identify by triviality over their projective linear system, and the divided values agree by discreteness. For a signed cycle add a fixed effective divisor absorbing the negative part, compare the two effective sums, and cancel this common divisor by the contracted-product operation. This also works arithmetically because the identifications along a projective space are canonical and commute with Galois. For N large the full linear system gives a rational effective cycle of degree N with distinct entries in the desired open, disjoint from their rotated copies, and with differentials spanning. It gives the required rational **free** point on \(Y'_N\) on the component selected in §67.2. One may choose N arbitrarily large in this progression and impose the simultaneous lower bounds in §§67.1–67.3.

### 67.5. Separating one fixed component without a singular compactification

The following device makes (148b) usable for (146). Let W be any smooth geometrically integral projective variety with \(\mu_3\)-action in characteristic zero. Let F be a geometrically connected component of its fixed locus defined over the ground field. There is a projective bundle over W with an equivariant structure such that the weight-zero projective subbundle over F is the **unique** fixed component of largest dimension. Its dimension can also be made larger than either moving tangent dimension along it. No new geometric first cohomology is introduced.

To see this, resolve \(i_*\mathcal O_F\) for \(i:F\hookrightarrow W\) by a finite equivariant locally free resolution. A linearized ample bundle and all three character twists supply equivariant surjections at each step, and regularity makes the last syzygy locally free. Evaluate the alternating sum of fibre characters at a primitive third root \(\zeta\). At a fixed point off F the answer is zero. On F it is
\[
                  c=(1-\zeta)^{r_1}(1-\zeta^2)^{r_2}\ne0
\]
where the two numbers are the conormal weight ranks, by the Koszul computation of derived restriction. This calculation is valid over geometric constants and all bundles and twists are defined over the ground field, since characters of \(\mu_3\) are defined there. Tensor the virtual bundle with its dual, obtaining character \(|c|^2\) on F and zero on all other fixed components. Replace each negative summand \(-V\) by the direct sum of the two nontrivial character twists of V. This produces an actual equivariant vector bundle with the same evaluated characters. As its total rank is constant, the three multiplicities agree at the other fixed components, and on F the weight-zero multiplicity exceeds the other two equal multiplicities by \(|c|^2\). The weight-zero multiplicity on F exceeds that on every other component by \(2|c|^2/3\) when other components occur.

Take sufficiently many copies of this bundle. In the bundle of projective lines the weight-zero subbundle over F now has dimension strictly exceeding that of all other fixed components. If necessary add a large trivial bundle of weight zero. This preserves the strict inequalities and makes the fixed dimension larger than both moving tangent dimensions there, since those do not change under this last addition. A rational point on a free orbit lifts to a rational point, and an odd-degree fixed point on F lifts to an odd-degree point of the selected fixed component. Projective bundles preserve geometric first cohomology by the projective bundle formula.

Apply this construction to the smooth projective compactification in §67.3. Blow up the chosen odd-degree point on the largest fixed component. The other new fixed components have dimension strictly less than the new strict transform, as in §55.2, and the ample intersection parity can be made odd by the same argument, subtracting the odd degree in place of three. This is now a **smooth projective** ambient variety with vanishing geometric first cohomology mod 3. Use the invariant cuts of §52.3 followed by the moving cuts of §65.1. All cuts can be made smooth at each stage: on the free locus use ordinary independent-orbit jet interpolation, and at all fixed components use invariant jets transversely down to their expected intersection dimension or emptiness. For moving cuts only the finite surviving orbit remains. Ordinary weak Lefschetz therefore gives zero first cohomology all the way to the smooth surface. Consequently (146) holds, including odd r and independent full symmetric branch monodromy.

In §52.4 the evaluation is now a degree-N correspondence. Over the smooth distinct open the universal tuple gives an étale degree-N scheme with its evaluation map after taking the product with C. The correspondence is invariant in the stated conventions, so it descends simultaneously on every twist. Move the second divisor away from the excluded finite set. The pushed-forward zero-cycle has degree N, prime to three, as required.

**Scope of the argument.** Sections 67.1–67.5 reduce the geometric cohomology requirement to the bounded arithmetic lift of §67.4. Existence of this lift does not follow from a rational point on H alone.

## 68. Acyclic interpolation spaces and the missing parameter divisors

We treat the finite covers required for §67.4. The coefficients in this section may be any constant \(\mathbb Z/3^a\) over geometric constants. All statements about first cohomology apply as well to finite abelian 3-groups. In addition to the amplifications of §§61–62, use at least two final independent secant levels after dominance on the torsor has been reached. Increasing the bounded number of levels preserves the arithmetic argument there. We use homogeneous independent vector blocks throughout.

### 68.1. Varying the starting point

Work first over geometric constants. In the first tangent operation at P use the line spanned by P and \(l_P(v)w-l_P(w)v\) as in §43.1. Its Plücker coordinates have degree three in P. On \(X\times\mathbf A^{\text{parameters}}\) the line is defined and meets X properly away from codimension at least two. Indeed dependent direction or two zero tangent evaluations cost two conditions. A line on X through P costs one condition on P and one on the direction away from finitely many P. The cycle on the moving line is twice P plus the residual tangent point. The incidence formula for intersecting with a divisor D on X therefore gives the following pullback operator on the starting-point Picard group:
\[
                          D\longmapsto 3(D\cdot H)H-2D.            \tag{149}
\]
Here the incidence divisor of lines meeting a curve representing D has Plücker degree \(D\cdot H\), by testing on a pencil in a plane, and the formula extends by differences. This argument also works on a tangent intersection of multiplicity three by flat incidence. There are no omitted divisor contributions.

On this ordinary open the tangent output has all fibres of codimension two or empty when P and the vectors vary. Indeed for an output Q different from P the starting P lies on the proper polar \(Q\in T_P X\), and the direction is prescribed. For \(P=Q\) there are already two conditions. Thus the iterated tangent constructions also have indeterminacy of codimension at least two, by flatness on this open or the fibre dimension bound. In subsequent secants the two vector blocks for a fixed P are independent. For a general P the diagonal and the condition of two points on one surface line cost at least two conditions, even allowing divisorial exceptional fibres of the inputs. For a general point of a divisor in the P-space, the two inputs still give dominant maps on their ordinary opens by §43.1 and the secant operation. Thus the same codimension assertion holds on the total space. At each such secant the starting-point operator is obtained by composition on the right with \(2S\), where \(S(D)=(D\cdot H)H-D\), by the ordinary two-input incidence formula of §57. In particular the final starting-point operator \(\gamma\) is invertible modulo three, by (149) and \(S(S-1)=2\).

Consequently the choices of lift of the recipe as P varies are parameterized by a torus torsor \(\mathcal P\to X\) of type \(\gamma\) up to a simultaneous sign convention. To see this concretely, pull back the seven line bundles over the product with the vector parameters on the ordinary domain. They extend as line bundles by regularity and codimension two and come from X by homotopy invariance of Picard groups. Frames of these pulled-back starting-point bundles give all lifts, differing by torus translations. The lifts have the vector homogeneity of §61 by the same calculation after projectivization or by the fact that all units on the affine vector domain in codimension one are constant. These constructions have a ground-field version by the intrinsic torsor of identifications and descent. In particular an already chosen arithmetic identification on a general starting fibre gives a point of this parameter torsor over its field of definition. Alternatively all the uses of this parameter for cohomology can be over geometric constants.

The total space \(\mathcal P\) has zero first cohomology with the stated coefficients. In the homotopy sequence over the complex numbers the map from the second homotopy of X into the torus lattice is dual to \(\gamma\) under the unimodular intersection pairing, and \(\pi_1(X)=0\). The cokernel has order prime to three. For the actual torsor \(\mathcal T\) the map is an integral isomorphism, so that
\[
                      H^1(\mathcal T)=H^2(\mathcal T)=0           \tag{150}
\]
by the same homotopy sequence, Hurewicz and comparison. The same vanishing holds on any finite power of \(\mathcal T\).

### 68.2. Smooth vector evaluations

Use the open of the final vector recipe \(v\mapsto\widehat\Phi_P(v)\) where all ordinary operations are defined and the differential in v is onto the nine-dimensional tangent of \(\mathcal T\). Over \(\mathcal P\) its complement in the vector bundle has codimension at least two. Here are the details of the differential assertion. In a final secant at distinct inputs on a line not contained in X, holding one input fixed gives the ordinary third-point involution on the other base coordinate and an isogeny on the torus. The involution is an isomorphism near a point for which the line is not tangent at the fixed centre: it is its own rational inverse, regular at both points there. The line cannot be tangent at both distinct inputs. Thus with two submersive inputs the final differential is onto. With one input in a divisorial failure locus the other is general and independent and the involution about the first input is generically an isomorphism, even with that centre on a surface line. Two independent failures cost two conditions. On a general starting point of any divisor the ordinary input lifts are still dominant by the growth argument of §61.2 applied to the initial lifted formulas on their ordinary open. The formulas there are successive lifted secants up to constants, also after specialization of P, since the lift choices can be made locally in P before taking secants and the ordinary comparisons agree on the whole common domain. This proves the assertion.

For fixed admissible P and lift the smooth open is surjective onto \(\mathcal T\) over geometric constants. For a prescribed output \(\widehat x\), take a general first input \(\widehat y\) and use the secant relation for the second input \(\widehat z\). Its base is obtained by the involution about x. The torus equation has solutions by the isogeny, and these solutions vary dominantly as \(\widehat y\) varies since both torus input maps are the same isogeny. Hence both inputs can be taken in the general smooth images of the preceding step, with ordinary transverse secant. The generic fibre of the final evaluation is geometrically integral by §61.3.

Write \(V_j\) for the variety of a starting lift and j independent vector values in that open with the same starting lift. The smooth evaluation
\[
                           V_j\longrightarrow\mathcal T^j
\]
is surjective with geometrically integral generic fibre. The latter follows first over a general starting lift and independent targets by the product assertion, and then by transitivity of regular field extensions. The starting set may exclude a codimension-two subset so that all the ordinary dominance statements hold. Its first cohomology, and hence that of \(V_j\), vanishes by §68.1 and purity. Here \(V_j\) is an open in a vector bundle with complement of codimension at least two. The same conclusions apply to repeated evaluations of several independent polynomials, with assigned values and first jets, provided all required vector values can be prescribed independently. The free coefficients just form affine bundles. The condition that the whole polynomial avoid indeterminacy **away** from these assigned points has not yet been imposed.

### 68.3. Fibre products of evaluations

Let \(B\) be a smooth geometrically integral base in characteristic zero and \(f_i:V_i\to B\) smooth surjections with geometrically integral generic fibres, all spaces smooth and integral. For the projection f of their fibre product one has
\[
                       R^1 f_* M=\bigoplus_i R^1(f_i)_* M          \tag{151}
\]
for our constant finite coefficient M. This low-degree statement does not require properness. Indeed over a strict henselian local base at a geometric point choose sections of the \(f_i\) by smoothness and surjectivity. Restrict a class to each factor using the other sections and subtract the pullbacks. Over the geometric generic fibre this difference is zero by Künneth for first cohomology. Over the generic fibre it therefore comes from the generic base field by the low-degree Galois sequence, and vanishes there by the simultaneous section. The total space over the strict localization is normal integral, by smoothness, openness and generic geometric integrality. Thus restriction to its generic point is injective in degree one, proving surjectivity in (151). Injectivity follows by restricting in the same way, as the strict local base has zero first cohomology. This is a stalk computation since finite étale torsors and their isomorphisms descend through the filtered limit. Also \(f_*M=M\), by the same connectedness argument.

It follows by Leray that when \(H^2(B,M)=0\), first cohomology of the product is generated by the factor pullbacks. This applies in particular to products of \(\mathcal T\) by (150). For a split old curve with distinct triple parameters the space of the three starting lifts and all node values matching in the torsor is
\[
                        V_r\times_{\mathcal T^r}V_r
                                      \times_{\mathcal T^r}V_r .
\]
Its first cohomology vanishes. The same holds with the coefficient affine bundles for polynomial interpolation and zero derivative jets adjoined. More generally take independent starting lifts on a collection of source components and prescribe matching values on the same targets at junctions. Each component uses independent values for its distinct incident targets. Use as base the product of all the target torsors, and augment each component's \(V_j\) by the unused target factors. Then (151) applies unchanged. In particular this covers an old smooth cyclic curve with a single polynomial vector of sections of \(\pi^*\mathcal O(n_{\rm map})\) matched to all the independent tail vectors at the \(3e\) endpoints, each triple of tails also matched at its common node. For this application no two endpoints of that old vector coincide, and the evaluation surjectivity is the ordinary Riemann–Roch bound when \(n_{\rm map}\) is large compared with the old genus and e. Geometric integrality and connectedness here concern the whole indicated domains of smooth evaluation, before deleting the divisors of possible extra base points.

### 68.4. The divisors missed by polynomial interpolation

We give the extension argument for these divisors. It is needed because the pullback to the polynomial interpolation space is known initially only where all the actual maps exist. Denote by J one of the smooth matching parameter spaces of §68.3 with free polynomial coefficients. Take the interpolation degrees sufficiently large for independent jets at the prescribed points and at any two further points. This includes the old smooth source variant when its degree is sufficiently large relative to e. On the open where the vector tuples stay in the ordinary domain they give the required maps with (141). Their differentials in the vector coordinates are generically surjective on each component, and at the assigned points they can be required submersive as in §68.2. The vanishing of (142) follows from the degree and the conductor argument. If there are no assigned points on a component, one can use a further moving point with free evaluation to see that failure of generic surjectivity is of codimension greater than one by the two-point jet bound.

At a generic point of any missing divisor in J there are just the following possibilities for failure of the ordinary formula.

* On one source component a starting point specializes to a general point of a divisor on X along which the frozen vector formulas may drop degree.
* With all starting points general for this purpose, a single vector tuple hits a codimension-two indeterminacy locus at one point away from the assigned points. The transverse parameter and the source parameter jointly give ordinary transverse coordinates there at the general smooth point of that locus.

Indeed the projection to all starting lifts and all assigned targets is smooth on the domain of §68.2. The remaining free vector coefficients give surjective evaluation at each unassigned point and independent jets and evaluations at a pair of different such points. Incidence with a codimension-c locus at a moving point costs at least \(c-1\) conditions. At a general codimension-two locus the vanishing of the normal derivative of the arc costs further conditions. For transversality in the two parameters, the local incidence is the vanishing of two independent evaluation coordinates, and projection forgetting the moving point gives a smooth divisor at a general simple hit, by the implicit function theorem. Coincident independent hits would impose at least four conditions on a single value. Restricting to any starting-point divisor, a general tuple avoids all loci of codimension at least two in the frozen vector space. After canceling common factors in the homogeneous base map on that frozen vector space the residual indeterminacy has at least this codimension. When earlier input blocks drop degree, their possible bad source points are distinct between the two independent final input blocks. This follows by the same free evaluation at an unassigned point. The final secant on the two **reduced** input blocks still has indeterminacy of codimension at least two, by dominance and independence. The ordinary assigned points are unaffected by definition.

At a hit with both final input blocks ordinary, the only possible codimension-two failures of the last secant are the two base points coinciding or their lying on the same surface line. In the first case their common value is general in X, in the second they are general distinct points of that line. We record the verification to rule out exceptional components. The preceding input, itself a secant of two independent dominant blocks, has no divisor contracted to a point of X. On a divisor where both blocks are submersive this follows since holding the output fixed in the ordinary pair locus costs two conditions: one input determines the other generically by the involution, and the exceptional case of an input equal to the output leaves at most the tangent section for the other. A divisor where one block fails to be submersive leaves the other general and the output dominant. These are all possibilities since simultaneous failures cost at least two conditions. Thus in the inverse diagonal of the two final inputs a nongeneric common value on a curve would impose at least three conditions, and a constant common value at least four. For the common-line locus each input lies over a divisor and maps dominantly to the line. The preceding input is submersive at the general point of such a divisor by §68.2 applied to that input; this is the reason for the extra independent levels. The transverse description in the preceding paragraph therefore applies on the actual pair of surface coordinates.

### 68.5. Resolving a transverse family of maps

Over geometric constants take a transversal formal disk with parameter s at a general missing divisor from §68.4, with the specialization described there. It suffices to work with a completed strict local discrete valuation ring, extending the residue field to an algebraic closure. On each component of the source the maps to X of the punctured family extend after finitely many point blowups of the surface of the family at the affected smooth source points and infinitely near points. This is ordinary elimination of indeterminacy on a regular surface. At a failure of an earlier block first resolve that input alone. The other final input has general value over the affected source point. It avoids all surface lines and the image of the exceptional tree of the first input, since this tree is independent of that other value and its image is at most one-dimensional. Hence the final secant is regular there without further modification. The same argument works at each of the distinct affected points in a starting-point degeneration, using generality of the other independent block. The generic values of that block at each of the finitely many affected points avoid all required proper closed conditions by ordinary free evaluation; independence between the different values within that block is unnecessary.

In the two final-input cases a single point blowup suffices. At the diagonal the direction in the blown-up normal two-space maps to the third tangent point at a general point of X. The tangent plane cubic is irreducible nodal there by generic separability of the finite Gauss map and avoidance of the lines. Every line direction has proper intersection, so the secant extends to the blowup and maps its exceptional line by the normalization of this nodal cubic. In the common-line case the two mixed cubic coefficients on the line through the inputs give independent normal coordinates. Indeed their simultaneous infinitesimal vanishing means that the line deforms in X, and the surface line has normal bundle \(\mathcal O(-1)\) and no infinitesimal deformations. The only kernel is movement of the two points along that line. The residual point on the moving secant is determined by the ratio of the mixed coefficients, so the blowup extends the map and the exceptional line maps isomorphically to the surface line.

For (141) use on the blown-up family the original twisting torsor modified by exceptional divisors with individual integral multiplicities in each geometric Picard coordinate. The required multiplicities exist simply by taking the divisors of the rational identifications on the regular surface. Off the affected points the original formulas with lifts were regular, so no other corrections are needed. They glue to the unchanged identification near each original singular point. One may equivalently use separate modifications for the earlier input and then the lifted secant isomorphism, since it is regular on the ordinary pair locus. These corrections are only a device for extending a punctured family. They disappear for \(s\ne0\).

Here is the deformation check, including possible nonreduced exceptional fibres. Along every map the relative tangent (142) is canonically the pullback of the invariant tangent bundle of the torsor on X (the quotient of its tangent by the torus action, with the vertical tangent retained). It depends only on the map to X. Thus on the main component of a starting-point specialization we can use the **reduced** frozen vector recipe to estimate it. That recipe has a natural homogeneous lift over geometric constants, with its own cocharacter after removing the factors. It is augmented dominant by exactly the independent secant argument of §61.2, starting with the dominant reduced tangent recipe. The differential gives the same generically surjective map from copies of the high-degree polynomial bundle as in §62. In a single transverse hit at an ordinary starting point the differential may have a pole of bounded order at the one affected point on the main component. After subtracting this many copies of that point from the polynomial bundle we again get a generically surjective bundle map. The bound may be taken before choosing the high degree: at a generic transverse hit the order of any of the finitely many rational matrix entries in fixed coordinate charts is determined by the generic normal direction on the blowup of the smooth codimension-two centre, hence is bounded by the orders of the fixed rational formulas there. The arc has this general direction by free first jets. A chart in the target containing the generic limiting image suffices. There are finitely many such centres. Consequently the main-component vanishing holds even after subtracting the original conductor, all original simple attachments if necessary, and one additional point in the single-hit case. Here degrees on the old component have been taken sufficiently large relative to the old genus and the bounded number of original attachments.

For an earlier-input resolution write T for the effective exceptional part of the special fibre near one affected point, including its actual multiplicities, and D for its scheme intersection with the strict transform of the main component. On this local modification \(H^1(\mathcal O_T)=0\) and \(H^0(\mathcal O_T)\to H^0(\mathcal O_D)\) is onto. To see this, make the same blowups on a family of projective lines with the identical local coordinates. The full special fibre has zero first structure-sheaf cohomology by the blowup pushforward, or by induction using the total transform of the special Cartier divisor at each blowup. Restriction gives vanishing on T. The exact sequence for the union of the strict transform and T gives the surjectivity since constants from the strict transform are also restrictions from T. This argument permits blowups at nodes of the exceptional configuration.

The tangent bundle on T admits global sections generically spanning on each reduced component and spanning at the support of D. Use the final secant with the first resolved input held fixed and vary the other input in a local tangent frame, which is defined on the full infinitesimal exceptional scheme since that input is regular in a neighborhood of the original point. The differential in this input is onto at a general point of each component and at the attachment point, by generality of its value and generic invertibility of the involution about each first input. The same holds for lifted torus tangents by the isogeny. Thus the cokernel of a sum of structure sheaves mapping to the tangent bundle is supported at finitely many points, also on the nonreduced T by Nakayama. Its first cohomology vanishes and the global sections supply all data on D by the preceding surjectivity and generation there.

For a final-input blowup the tangent bundle on the single exceptional line has zero first cohomology. In the nodal cubic case the normalization is immersed and the surface tangent pulls back as an extension of \(\mathcal O(1)\) by \(\mathcal O(2)\). For the surface line use the extension of \(\mathcal O(-1)\) by \(\mathcal O(2)\), then (142) in both cases. The main component can supply the matching value at this one extra point. Combining all the union sequences with the original conductor calculation proves vanishing of the first cohomology of the relative tangent on the entire modified special curve.

### 68.6. Consequence for nearby finite covers

We spell out what the preceding check implies for specialization. Let one or several additional formal parameters deform the actual cyclic source and its twisting bundle. Assume the family is smooth near the affected source points, and away from the degeneration parameters the maps with (141) belong generically to a component with a proper smooth compactification carrying a finite étale cover. Allow the proper family and cover to be given only on a dense open of the coefficient space. Suppose that after pullback the excluded coefficient locus is contained in coordinate hyperplanes in the additional parameters, independent of s. This last condition concerns the coefficients of the source, not the maps.

Extend the successive blowup centres over these additional parameters by the local product coordinates in the relative smooth locus. The same argument works for infinitely near centres by using the product coordinates on the blowups. The result is flat, locally the previous surface modification times the remaining parameters, and the corrected twisting bundle extends by the very same vertical divisors. The relative section space is smooth at the modified central map by §68.5, by the infinitesimal criterion for sections on a proper one-dimensional source. Thus the given s-family extends over the full formal base, agreeing with the prescribed s-axis. One can use successive formal lifting through powers of the ideal of the additional parameters and proper formal existence, or local coordinates for the smooth relative section space. Where \(s\ne0\) it is an ordinary family of the unmodified maps. Its generic point lies in the indicated component whenever the smooth deformation chart of the original interpolations lies there. This is tested already at the generic point of the s-axis using the smooth unmodified family.

After adjoining sufficiently divisible roots of the degeneration parameters, the finite cover pulls back unramified at every height-one prime of this regular formal base. Away from the coordinate hyperplanes this uses the valuative criterion for the **proper compactification** in map space, including at the generic point of \(s=0\). At coordinate hyperplanes use tame ramification in characteristic zero and Abhyankar's lemma, with a multiple of the factorial of the cover degree if necessary. Purity therefore extends the cover étale over the whole formal base. In particular its specialized pullback to the interpolations at the central parameters is unramified at \(s=0\). The conclusion is unchanged for abelian pushouts or projections to any constant finite characters after the coefficient monodromy has been killed. The specialized cover is the same one obtained on the ordinary interpolation chart by tame base change and normalization, by uniqueness of finite normal extension. A transverse disk at a geometric generic point tests unramifiedness in exactly the required discrete valuation ring.

It follows that any such specialized torsor on the open of the matching parameter J extends to J: all missing divisors were checked above, and the remainder follows by purity on the smooth J. By §68.3 it is geometrically trivial. This conclusion is for these proper-family specializations, not a claim about arbitrary covers of the open of polynomials with no base point.

## 69. Carrying the pointed cover through both smoothings

The following argument uses §68 to obtain the bounded arithmetic lift of §67.4. We give the specialization and descent details because a geometric section of the map parameter alone would not produce a rational point in the desired abelian cover.

### 69.1. Étale sheets at a singular coefficient

Here is a useful local observation. Let \(\mathscr M\to B\) be smooth in characteristic zero, with B smooth, and let \(E\) be finite étale on \(\mathscr M\) over a dense open \(B^*\) of B. Normalize \(\mathscr M\) in this cover. At a geometric point \(b\in B\) the **étale part** of the normalization over \(\mathscr M_b\) is a finite étale cover of that fibre, possibly empty on some components. To verify this over the complex numbers, use analytic product coordinates for the submersion over a small ball in B times a polydisk. On the complement of the bad coefficient locus the cover is pulled back from the ball minus that locus, since the polydisk contracts. Its normal extension is the product of the normal extension on a transverse section and the polydisk. For this last assertion the finite normal extension on the section is obtained by normalization of the restricted finite map, and taking a product with a smooth polydisk preserves normality. Uniqueness of normalization gives the indicated product. Thus the étale part over the fibre is both open and closed in the finite fibre cover, and étale over the fibre. This proves the algebraic assertion by comparison and faithfully flat descent. The construction is invariant under the arithmetic action.

Take a smooth trait through b with generic point in \(B^*\). After a sufficiently divisible root of the local parameter the induced cover on the smooth total space over the trait extends étale by tame ramification and purity. The étale sheets just described inject into its special fibre: this is immediate for local étale sheets and follows globally by uniqueness of normalization. In particular if the trait specialization is geometrically trivial on a connected interpolation space J mapping into \(\mathscr M_b\), then the étale part on J is also geometrically trivial. It is enough to check one such geometric trait. If a distinguished lift along a connected subfamily of J extends in all coefficient directions, its value therefore extends uniquely as a sheet along J. If the subfamily and lift are Galois stable, the resulting sheet is defined over the ground field. To check the hypothesis about the distinguished lift it suffices to deform its maps by a section over the entire coefficient neighborhood with that lift over \(B^*\). In the product description this gives a fixed sheet for the entire local coefficient monodromy. These facts allow use of the original full-dimensional quasi-finite slice of §44.3.

### 69.2. The coefficient and degree choices

Keep the first split parameters, the common-target interpolation algebra and the original arithmetic labels of §§61–62. The number e of later tail triples can be fixed **before** the old polynomial degree \(n_{\rm map}\). Indeed use §48.1 with the augmented incidence and a generically finite separable projection of its common-target incidence alone to affine space of the same dimension. This incidence, involving just one common torsor target and its three label-field preimages, is geometrically integral by §61.3. Its projection degree is fixed at this stage. At each later local failure there is a smooth local point by §61.4. One can move it into the étale projection open by local smoothness, then use weak approximation and Hilbert irreducibility for this one projection to get a finite étale algebra of the fixed degree with a degree-one factor at every failure. Duplicate the algebra if needed for parity. Endpoint data and distinct primitive coordinates are chosen later by the Weil restriction with its rational point over the old infinite fibre, as in §48.1. Dominance in the independent endpoint coordinates permits any additional nonempty open requirement on the resulting h. In particular e has the asserted bound. The extra old endpoint incidence at infinity is smooth with geometrically integral generic fibre and is carried along the old pointed cover once that cover has been constructed. Its arithmetic lift at the original split point is the actual vector value at infinity.

Take \(n_{\rm map}\) and then \(n'\) sufficiently large for all the interpolation, deformation and vanishing assertions above. Use the two-stage family with
\[
                     F=f' (h')^3+u^4 A_*,                         \tag{152}
\]
where \(A_*\) is an arbitrary polynomial of degree strictly below the total monic degree. Thus in (111) one has replaced A by \(u A_*\). At \(u=0\) the actual blown-up source, its twisting bundle and its interpolated maps are unchanged. In the open \(u\ne0\) the auxiliary parameters still leave the monic F unrestricted and the extra coordinates independent. The change to (152) is useful because the local fourth-power term now has a freely varying coefficient already on the boundary chart.

Over the generic final monic F take the geometrically integral component of the smooth section space of (141) through the equal-sheet maps (§62.3), and a smooth equivariant projective compactification H. Use as pointing parameter the common starting lift of §68.1 and an ordinary vector of polynomials on the base line with general coefficients. This is geometrically rational: the starting torus is split over geometric constants, its torsor is generically trivial there over the rational surface, and the remaining choices are affine opens. The maps of this parameter are fixed by rotation and form a geometrically connected family over the ground field. The entire pointed abelian cover E at any fixed level \(3^b\) of §67.2 exists on H and spreads over a nonempty coefficient open, with the cover group a finite locally constant abelian group. Choose b using the generic bounds of §67.4 on this H. No degrees of the curves or interpolation vectors are chosen in terms of this level. Resolve and spread the compactification retaining the smooth map component as an open, after shrinking the coefficient open if necessary. The arithmetic specialization of the smooth proper family carries the asserted full geometric abelian cover by smooth proper base change.

For the old smooth f let \(\mathscr M_f\) denote the smooth map component with (141) and vanishing (142) through its equal-sheet maps. At first use the geometric generic f. In the boundary of (152) keep h separable, with roots off the branch locus, and \(A_*\) general and nonvanishing at the roots of h. Write \(\theta=(h,A_*)\) for these auxiliary coefficients. Over a nonempty open in \(f,\theta\), a neighborhood of \(u=0\) has no excluded coefficient locus except \(u=0\) for the final compactification and cover. Indeed pull back any defining nonzero polynomial of a principal good open in F, divide by its maximal power of u and require the resulting constant coefficient nonzero. This is possible since (152) is dominant for \(u\ne0\). The group of E and E itself therefore extend over the smooth relative section chart near the central maps after \(u=w^l\) for a sufficiently divisible l, by tame ramification and purity. Use the exponent for the group cover too. Denote the specialized torsor and its coefficient group by \(E_0,G_0\). They retain the natural inertia action \(w\mapsto\zeta_l w\). On fixed geometric \(f,\theta\) the group is constant, since it came from the coefficient base.

### 69.3. Descent from the tail boundary to the old map space

For fixed geometric general \(f,\theta\) let I be the smooth interpolation space over \(\mathscr M_f\) with independent starting lifts for all tail lines. It matches their endpoint images to the old values in the torsor, and their central triple values to each other, with the usual jet choices. Allow only ordinary polynomial maps on the tails for the moment. The projection \(p:I\to\mathscr M_f\) is smooth surjective with geometrically integral generic fibre. More precisely, over geometric constants and using frames at the \(3e\) endpoints it is the base change of a smooth morphism from the tail matching space to \(\mathcal T^{3e}\). The latter is obtained from the independent smooth vector evaluations at the endpoints and triple targets, adjoining the free coefficients and deleting extra base points. Surjectivity follows by §68.2 and high-degree interpolation. Its generic fibre is geometrically integral by §68.2 applied to the independent endpoint and triple values and the product over the free common targets. The old evaluation to \(\mathcal T^{3e}\) is dominant. Indeed the subfamily obtained from the single old vector of sections of \(\pi^*\mathcal O(n_{\rm map})\) with varying starting lift already dominates it by independent interpolation. This subfamily is in the correct component since it contains the equal-sheet choices, is geometrically integral on the ordinary open and has the asserted vanishing by the vector differential. All the interpolated maps are in the deformation component through the equal-sheet family by the same connectedness and smoothness. These observations apply to relative families as well after restricting to the indicated opens.

The class of \(E_0\) on I comes from \(\mathscr M_f\). Here and in the next two paragraphs this is a geometric statement. Pull it back first to the old vector subfamily with its tails. This is exactly the matching interpolation of the last paragraph of §68.3, with its ordinary polynomial open imposed. Its first cohomology need not vanish on that open, but this particular pullback is zero by §§68.4–6, applied with the single additional parameter u and the proper final cover. For a degeneration of an old vector the tail endpoints are among the assigned points, so no bubble there is needed. The same verification applies to a tail vector.

To deduce the assertion on I, shrink the endpoint target to a dense open over which its tail matching projection is topologically locally trivial over complex numbers. This is the ordinary generic stratified local triviality of an algebraic map, obtained also by compactifying the map and stratifying the boundary. Thus restrictions of a finite constant-coefficient class to the fibres vary as a locally constant section there. The inverse image of this open in \(\mathscr M_f\) is connected and meets the old vector subfamily by dominance. Since the pullback was zero, the restrictions to all these fibres vanish. Equivalently the geometric generic fibre class vanishes. One can deduce the same conclusion by generic base change for the first direct image and the dominant evaluation of the old vector subfamily. It follows that the class descends across the whole base. Indeed over every strict local base choose a section by smooth surjectivity and repeat the argument of (151): after restriction to the geometric generic fibre the class comes from the generic base, and that class is zero by the section. Normality gives vanishing over the strict local total space. Leray then gives descent and uniqueness, since \(p_*G_0=G_0\).

The descended classes are trivial on the old equal-sheet parameter. For example the pullback to the single old vector family vanishes because its further pullback to the tail matching family there is zero and the latter smooth map has geometrically integral generic fibre. Restrict to its equal-sheet subfamily. At the level of pointed torsors one has the following geometric normalization. Use the same starting lift on all components, the old equal-sheet vector on the main component, and identical vectors on the three tails at each attachment, with the prescribed endpoint and a zero first jet at the triple point. This connected family of data is defined over the coefficient field and is geometrically integral; the remaining vector choices are open affine bundles after the ordinary conditions. It has a distinguished lift to \(E_0\), invariant under inertia. Indeed these vectors are sections on the rational blown-up **base** of the old line and its e tails. They extend to nearby sections since the line bundle of §62.2 has nonnegative component degrees and zero first cohomology on that rational tree. On the smooth fibres they give the final equal-sheet parameter with its distinguished lift. The lift extends at \(w=0\). It is independent of the chosen extension by connectedness of the local section space of the vectors, or by using that whole smooth space and normality to extend the same section there. It is fixed by inertia since the vector family and the lift away from zero were defined before the root change.

### 69.4. One bounded old cover independent of the attachment choices

Take the field of the generic old coefficients f. On the geometric \(\mathscr M_f\) take the finite maximal abelian fundamental group quotient of exponent \(3^b\), denoted P here. Finiteness follows from comparison with a finite complex of cells. The preceding descent gives a homomorphism \(P\to G_0\) over geometric generic \(\theta\), after forgetting the choice of point in the coefficient torsor. Its kernel is invariant under the old arithmetic Galois action. Indeed over the field with the independent parameters \(\theta\) it is invariant by functoriality, and its action on P comes via the old coefficient field, whose absolute Galois group is a quotient because the auxiliary coefficient field is purely transcendental. Equivalently the kernel is constant as \(\theta\) varies in a connected sufficiently small geometric open. Let \(P_1\) be the quotient by this kernel. There is an injection
\[
                              \iota:P_1\hookrightarrow G_0          \tag{153}
\]
over the auxiliary generic field. Its image is pointwise fixed by geometric inertia at \(u=0\), since \(E_0\) is equivariant for that action, the central map space is fixed and the fibre homomorphism is functorial.

There is an arithmetic \(P_1\)-torsor \(E_1\) on \(\mathscr M_f\) pointed along the old equal-sheet parameter. Here one does not need a rational individual equal-sheet map. In the arithmetic fundamental group take the quotient by the geometric kernel just found. The image of the fundamental group of the connected equal-sheet parameter maps onto the arithmetic Galois group and meets \(P_1\) trivially, by triviality of the geometric restriction proved above. It thus gives the splitting defining the pointed cover. This also proves uniqueness of the construction. Its geometric total space is connected by the definition of \(P_1\).

On the tail interpolation I one has an arithmetic isomorphism
\[
                          E_0|_I \simeq \iota_*p^* E_1 .            \tag{154}
\]
Indeed geometrically the two torsors agree by the descent and the definition of their geometric homomorphisms. An isomorphism can be uniquely normalized by identifying the two distinguished lifts on the connected equal-sheet and equal-tail subfamily. The resulting isomorphism is Galois equivariant and inertia equivariant by uniqueness. This normalization matters: geometric equality of classes alone would leave a possible constant arithmetic torsor. All the finite group schemes, pointed covers, injections and isomorphisms just constructed spread out over nonempty coefficient opens in f and in \(f,\theta\). In doing so one may retain the entire indicated smooth fibre charts after shrinking coefficient opens, by finite presentation and by removing the constructible images of any remaining exceptional loci missing the generic fibres. The old cover is required only over the **smooth map open**, not on its proper compactification.

It follows in particular that an old arithmetic map R lifting to \(E_1\) makes the boundary cover at **every** admissible tail interpolation over R in these opens have an arithmetic point fixed by inertia. By the étale sheet description of §69.1, or directly by the single normal-crossing parameter u in this chart, this gives a rational point of the normalization étale over that boundary map. The statement is independent of the fields of definition of the individual tail nodes or lifts, provided the aggregate interpolation descends.

### 69.5. Specializing \(E_1\) at the first split map

Let \(f_0=g^3\) be the first split coefficient and \(J_{\rm old}\) the corresponding matching parameter of §68.3, with **varying** starting lifts. Its ordinary interpolation open is geometrically connected, contains the original arithmetic interpolation and meets the connected equal-sheet family. Take a geometric trait \(f=f_z\) through \(f_0\), general enough that the generic point lies in the required old open. It can be given by a general line in the monic coefficients. Independently choose geometric generic \(\theta=(h,A_*)\) with h avoiding the zeros of g. Work over an algebraically closed extension of the constants containing these choices. For \(z\ne0\) at the generic point all the comparisons of §69.4 apply.

The restriction of \(E_1\) to the smooth old deformation chart extends étale after a sufficiently divisible root of z by tameness and purity. Its coefficient group extends also. Call the specialized cover \(E_{1,0}\), with geometrically constant group. We claim that its pullback to the ordinary interpolation open of \(J_{\rm old}\) is geometrically trivial. The proper-family argument of §68.6 cannot be applied to \(E_1\) directly. Instead use (153)–(154) and the actual proper final family as follows.

For the two coefficient parameters make the substitution
\[
                              u=z^M v                              \tag{155}
\]
with M sufficiently large and divisible by l. A principal good coefficient open for the proper final family and cover pulls back on the two-dimensional formal disk to the complement of a subset of \(zv=0\). In fact a nonzero polynomial defining such an open becomes, before this substitution, a series \(\sum_{j\ge j_0}c_j(z)u^j\), \(c_{j_0}\ne0\), by generic choice of \(\theta\). Taking \(M>\operatorname{ord}_z c_{j_0}\) makes the first term after extracting the powers of z and v a unit. The analogous one-variable condition for the old cover holds by choice of the trait. Enlarge the root orders of z and v if needed, so that \(u^{1/l}=z^{M/l}v^{1/l}\) and all tame extensions under consideration are unramified on the resulting smooth parameter charts. Along \(v=0,\ z\ne0\) these extensions restrict to the earlier \(E_0\) and (154), by uniqueness of normalization. The coefficient groups and (153) extend across the central point after the root changes: they are finite étale groups on the corresponding strict local coefficient disks, and a generic inclusion of such groups extends as an inclusion.

Test any missing divisor of \(J_{\rm old}\) by the transverse s-family of §§68.4–5. The chosen h avoids all the affected old source points, since its independent general roots avoid the assigned points and the generic bad points in these divisorial tests. The old map at each of these endpoints is regular, with its original lift. Choose smooth endpoint lifts for the tails and general common targets with the indicated lifts at their triple nodes. This is possible over geometric constants by §68.2. Extend the old modified family first in z, using the vanishing of §68.5 on the modified old curve. Extend the tail choices over this \(s,z\)-base by the smooth vector evaluations, the unchanged old endpoint frames, and the free tail coefficients. Thus at \(v=0\), for \(s,z\ne0\), the family lies in the interpolation I of (154). Extend it next in v on the source (152), (155) with precisely the same modified old blowups. This is possible by the full tangent vanishing of §68.5 including the ordinary tails. The family agrees on the prescribed \(v=0\) chart. These extensions can all be made over the complete local rings in question; the endpoint lifts and coefficient choices are made before extending in v.

By §68.6 the pullback of the final cover after the root changes extends étale across this entire formal base, including \(s=0\), using the proper final compactification at the generic vertical s-divisor. Restrict at \(v=0\), first where \(s,z\ne0\). There (154) identifies it with the pushout of the old cover along an injection of groups. Where s is invertible this relation extends across \(z=0\) by normality and uniqueness, since both sides are already étale there after the root changes. On specializing at \(z=v=0\), the old torsor on the punctured s-disk has unramified pushout along an injection of constant groups. Hence it is unramified itself, by testing its inertia homomorphism. This proves the needed assertion at every missing divisor. Purity extends the pullback of \(E_{1,0}\) to \(J_{\rm old}\), and §68.3 proves geometric triviality as claimed. The choices of general constants in this verification introduce no arithmetic field extension: triviality of the geometric finite torsor descends through extensions of algebraically closed fields by invariance of connected components.

Now apply §69.1 to the **full** smooth old section chart over the monic coefficient space at \(f_0\). The pointed old equal-sheet family extends in all coefficient directions by the same polynomial vector on the base line, giving a distinguished étale sheet on that subfamily. The étale part over the connected ordinary interpolations is geometrically trivial by the preceding trait computation. The distinguished sheet therefore extends along that whole family, and is Galois stable since the equal-sheet pointing is. In particular the normalization in \(E_1\) has a rational point étale over the original split map. This argument uses the trait only to test triviality. Restriction of the entire subsequent coefficient construction to one coefficient line would not give the needed control of the other preimages of the cube locus.

### 69.6. The arithmetic specializations with the extra cover

At the first step use the étale chart of the normalization in \(E_1\) just obtained, with the additional old endpoint incidence at infinity of §69.2. It is geometrically integral over the generic coefficient point: the ordinary old smooth map component has this property by §62.3, the geometric cover is connected by construction of \(P_1\), and the extra incidence has geometrically integral generic fibre. Thus it preserves all finite covers pulled back from the coefficient space, in particular the ordered roots and difference characters on the geometric generic open. Near the actual split point it is smooth over that space. The original quasi-finite slice, finite projective normalization and comparison curve of §44.3 may therefore be used unchanged, with the scalar normalization of §46.3 when needed. The arithmetic Hilbert specialization of prime-to-three degree now yields an old smooth map R with a rational lift to \(E_1\), in the required coefficient open and with the endpoint incidence at infinity. All the local-failure statements of §§44.3 and 62.1 concern the old maps themselves, so they still hold.

Choose h by §69.2 on the admissible open for (154), and then \(A_*\) general there. This is possible by the independent dominant endpoint coordinates and the nonempty open in the auxiliary coefficients after shrinking the old coefficient open. The ordinary arithmetic tail interpolation Q has a rational lift fixed by inertia by (154). In the normalization in the final E one thus has a rational point étale over Q in the full coefficient chart (152). Here the only local excluded coefficient divisor is \(u=0\), as arranged in §69.2; the fixed sheet criterion is just the tame local monodromy criterion of §69.1. The generic cover is geometrically integral over the unrestricted F by the full pointed abelian construction and the geometric integrality of the final map component. The extra coefficient parameters for \(u\ne0\) constitute a purely transcendental extension. In particular the coefficient covers used for Hilbert irreducibility again remain connected.

Take the final slice and curve of §45.4 in this normalization. The same compactified coefficient argument works for (152), replacing the two powers of 3 on the homogeneous u-coordinates by 4 in the two summands of the binary-form map. No boundary divisor maps to indeterminacy or to the cube locus. At \(u=0\) the form at Q is still noncube. The required ordinary nonvanishing of \(A_*\) at the roots of h and simple variation of u hold at Q. Section 45.5 applies verbatim, now with \(A_*\) the varying coefficient, so all the old failures are repaired and no new failure occurs after the final comparisons. The extra inert place of §64.1 can be imposed on this cover: use the local equal-sheet parameter with its **pointed** lift over the requested local polynomial, choosing the polynomial in the good coefficient open by local density and the auxiliary coordinates with \(u\ne0\). The local approximation of the two successive cuts is exactly as there. The local starting lift exists since one takes an ordinary local point lifting to the original torsor, as in §61.1.

We obtain, over a signed ground field of degree prime to three over the original field, the smooth locally soluble C and the arithmetic R on its actual identified map component, with the rational lift to the prescribed finite abelian cover of its proper smooth compactification. This is the bounded lift of §67.4. The disjointness conditions on the Hilbert choices keep the quadratic field of roots of unity nontrivial, and the optional parity adjustment of §64 preserves the lift by base change. Combining §§67–69 therefore supplies the geometric input (146), subject to the detailed hypotheses on the surface in §61.1 and the arithmetic signed constructions of §§63–65.

## 70. A finite test for the original input of §61.1

The input on the original surface can be decided without an effective bound on any of the subsequent auxiliary curves, Hilbert choices or ranks. We give the algorithm over \(\mathbb Q\); its number-field variant is the same. Here \(M/F\) is a finite Galois splitting field of all the lines, \(G=\mathrm{Gal}(M/F)\), and \(N=\operatorname{Hom}(\Lambda,\mathbb Z)\). One computes the lines by their finite incidence equations and the geometric Picard lattice and action by the standard six-skew-line basis of a cubic surface and its intersection matrix. Every basis class has a divisor over M given as an integral combination of lines.

### 70.1. A split valuation sequence

Choose a finite set S of places of F including the archimedean places, all ramification in M, and further finite lists as needed below. Enlarge it so that **every intermediate field** \(M^D\) has trivial ideal class group away from S. This is effective by the usual finite class group computations and there are only finitely many subgroups. Then as G-modules the valuation sequence splits:
\[
 \mathbb T(M)=
     \bigl(N\otimes\mathcal O_{M,S}^{\times}\bigr)
       \ \oplus\!
        \bigoplus_{v\notin S}\operatorname{Ind}_{D_w}^G N ,
               \qquad w\mid v.                                  \tag{156}
\]
Indeed in \(M^{D_w}\) choose an S-generator for the prime below w. In the extension from this field to M it has just w over it with multiplicity one, since the full subgroup \(D_w\) is the decomposition group there and v is unramified. Its generator is fixed by \(D_w\). Its G-translates split the orbit of the valuation basis, and tensoring gives (156). One need never construct infinitely many generators. In particular the unit-summand cohomology injects in all degrees, and enlarging S preserves this assertion. All cohomology of the unit summand in positive degrees is finite and computable from the finite group and the finitely generated abelian unit module, by ordinary integral linear algebra with the torsion relations included.

### 70.2. Existence and the finite list of torsors

On \(X_M\) form the split torus torsor of frames of the chosen basis divisors with the type-identity convention. For every g in G choose an identification of its transport with itself using the lattice action. Such identifications exist: the relevant divisor differences are principal over M since their geometric classes vanish, by descent or Hilbert 90. They are computable by finding the rational functions for these differences, for example by enumeration with exact divisor tests and the guaranteed existence. The failure of the identifications to be a descent datum is a two-cocycle in \(\mathbb T(M)\), because the only global units of the projective geometrically integral surface are constants. A type-identity torsor over F exists exactly when this cocycle is a coboundary. Indeed every such torsor over M is already isomorphic to the chosen one, and effective finite Galois descent applies. Put all denominator and numerator places of these finitely many torus constants into S. By (156) the coboundary test takes place entirely in the unit summand, including a cochain trivializing the cocycle if possible. Thus either return a negative answer at this stage or construct a reference torsor \(\mathcal U\).

All other possibilities are its constant twists by \(H^1(G,\mathbb T(M))=H^1(F,\mathbb T)\), by the same descent and Hilbert 90. Enlarge S to spread out the smooth proper X, torus, reference torsor and their structure maps, with good reduction. At a place outside S every local point of X lifts to \(\mathcal U\) by properness, Lang's theorem for the residue torus and smooth lifting. The surface has a local point there by Chevalley–Warning applied to a cubic in four variables and smooth lifting. Thus any twist locally soluble at all places must have zero local twisting class outside S. In (156) the component of its first cohomology at v, under Shapiro, is precisely restriction to the decomposition group followed by valuation at w. A zero local twisting class makes this component zero. Hence it suffices to test just
\[
                       H^1(G,N\otimes\mathcal O_{M,S}^{\times}),
\]
a finite list. Each twist represented by these unit cochains has good integral descent outside S and therefore points there. Alternatively its local class outside S is zero by unramified descent and Lang. At the remaining finite list of places, local solubility of the explicit finite-type torsor is decidable by the real closed or p-adic field decision procedures, using equations for a finite set of affine charts. One can use finite Galois descent equations directly on a Weil restriction, so the test does not require a projective compactification of the torsor.

### 70.3. The trace condition and termination

For each surviving torsor take a rational transverse line avoiding the supports of the chosen frame divisors and all conjugate divisor data on the three intersection points. This is a nonempty open requirement on lines. Over the degree-three étale intersection algebra base changed to M, use the indicated frames to trivialize the torsor, compare their G-transports and take the componentwise norm over M of the resulting cocycle. This produces a cocycle in \(\mathbb T(M)\) for the evaluation on \(H^2\). Indeed for a split torus the norm of frames is the tensor product over the three geometric points, and this operation commutes with the transported lattice action. The calculation is just multiplication in finite étale algebras. A constant twist changes the answer by three times its twisting class. Include the support of the computed constants in an enlarged S when testing this class. Vanishing in the full first group is equivalent by (156) to vanishing in the finite computed unit cohomology. Thus the two requirements of §61.1 constitute a terminating finite test.

If the test fails then a rational point is impossible by §61.1. For the normalization argument there, the equality \(2P=2Q\) on the tangent cubic follows from the degree-two preimage of its singular point on the rational normalization, whether the two tangent directions are rational separately or not. On a rational line one can also first choose a general point on the line and use its smooth residual conic to find a rational point off the lines. At an Eckardt point a general tangent direction gives the triple-point intersection directly.

If the test passes, the proposed implication to a point uses the constructions of §§61–65 and 67–69. Once this implication is established, there is no need to make those constructions effective to decide the input. In particular one may simply enumerate rational points after a positive test, with termination following from that implication. The only new BSD statement used is finiteness of the three-primary Tate–Shafarevich groups of the individual abelian varieties over the fixed number field in §53. This is included in the theorem stated in the supplied source 7, lines 155–159, citing FullSha. The passage from a prime-to-three degree zero-cycle to a rational point uses the separate cubic-surface theorem identified in e8_lattice_audit §4. Neither input is reproved here.

## 71. Global normalization of the vector lifts before interpolation

There is a necessary qualification in applying §61.4 at the new failures in §62.2. A different local torus multiplier on each conjugate chart cannot be silently absorbed by a **common** target in the torsor. The following global normalization resolves this issue. Perform it before making the first interpolation choices, including g, the projection degree e and all endpoint constraints.

Let K be the initial signed lower field, \(L/K\) its cubic label field, and \(\mathbb T\) the torus. Keep the initial list S so that outside it the torus is unramified, the surface and torsor have good models, and the chosen starting points have non-Eckardt reduction as in §§43 and 61. For any one initial arithmetic lift of the final augmented vector recipe over L, at each \(w\notin S_L\) there is a valuation cocharacter \(n_w\) of \(\mathbb T\) defined over \(L_w\) giving the scalar normalization in §61.4. Namely compare with the integral frames at the generic point of the vector chart in the special fibre after unramified splitting. Its torus valuation is invariant under the local decomposition group. Only finitely many are nonzero, by spreading the fixed lift over the number field.

One can multiply this **single global lift** by a constant \(t\in\mathbb T(L)\) having the required correcting valuations simultaneously at every w over every v at which L has **no** degree-one factor. To see this, take a finite Galois splitting field \(M/L\) of the torus unramified away from the indicated S, for example by base change from the original line field. For one such w take W over w and \(D=D_W\). The fixed cocharacter \(n_w\), with the correcting sign, is defined over \(E=M^D\). The prime \(\mathfrak q=W\cap E\) has local degree one over w by the decomposition-field property. Choose another prime \(\mathfrak q'\) of E in the same ideal class, outside all designated places, with residue degree one over K and unramified there. This is possible by the prime ideal theorem in ideal classes, or Chebotarev in the Hilbert class field: primes of E of residue degree greater than one over K have density zero by the norm bound. For a generator x of \(\mathfrak q/\mathfrak q'\) use
\[
                         N_{E/L}\big(n_w(x)\big)\in\mathbb T(L).
\]
Its valuation at w is the requested \(n_w\), since the sole nonzero local factor above w has degree one. At every other place outside the prime under \(\mathfrak q'\) its valuation is zero. The base prime under \(\mathfrak q'\) admits a degree-one L-factor. Multiply these corrections for the finite set of nonzero requested valuations. This proves the assertion, regardless of whether \(L/K\) itself is ramified or Galois.

Take the conjugate lifts from this globally corrected recipe. At **every** candidate failure outside S the actual lifts now have integral normalizations differing from the good local lifts of §61.4 only by units of the local integral torus. Their common-target residue opens therefore concern the same integral model of \(\mathcal T\). Uniform Lang–Weil and smooth lifting apply as claimed in §62.2. At all compensating primes there is a local point at the old infinite fibre \(y^3=d_0\), so no tail root is required there. This property and the integral normalizations persist after all subsequent ground-field extensions. The initial S has local labels by its original construction. All endpoint incidences use the corrected global lifts from the outset, so no later change of identification or of an already prescribed endpoint is being made. The global correction has no effect on the geometric arguments, which permit constant translations of each recipe.

## 72. Consolidated statement and dependency order of the proposed argument

Here is the current form of the argument, specifying which variants of the earlier constructions are needed. The earlier alternative prime-power and procyclic-field arguments are independent. In particular §§46.1–2, 46.4, 47, 48.2–4, 50–51, 55.1, 56 and 66 are not needed. In §67.1 the proof uses first cohomology and perverse specialization, without a homotopy exactness assumption for a singular proper map.

**Claim with two external inputs.** Assume finiteness of the three-primary Tate–Shafarevich groups for abelian varieties over number fields, as stated in the supplied source 7, and the prime-to-three degree point theorem for smooth cubic surfaces identified in §70.3. For a smooth cubic surface X over the rationals the finite test of §70 is necessary and, by the following construction, sufficient for a rational point.

1. Use the actual type-identity torsor \(\mathcal T\) satisfying §61.1. Choose a transverse axis with all labels locally lifting at the initial exceptional places as there. Prescribe independent Frobenius types giving a 3-cycle and a transposition at two further primes split in the line field. The full symmetric cubic splitting field is disjoint from that field: any nontrivial normal intersection would contain its quadratic discriminant field, excluded by the transposition at a split prime. The integral two-row choice of §43.2 avoids nonordinary Eckardt reductions outside the initial list. The duality argument of §61.1 gives the global lift at the cubic label. Use the **signed** quadratic change of §52.1, retaining a nontrivial quadratic cyclotomic character. All such choices can begin by assuming no previous prime-to-three point, since such a point already suffices.

2. Use the three tangent steps of §43.1 and the full independent vector secants of §§61.2–3, increasing the number by at least two levels beyond dominance as in §68. Apply the global normalization of **§71** before any interpolation. The finite bad list for the uniform residual argument is needed only for the fixed number of input formulas at a single common target, and can be fixed before choosing the axis. Take the old common-target algebra and distinct triple parameters as in §62.1. Duplicate the old algebra to make its degree even. Determine an even e in advance by the common-target projection and doubling of §69.2. Choose \(n_{\rm map}\) large compared with this bound, the old genus and all bounded vector incidence and jet requirements, and then \(n'\) large for the tails. Thus the final first curve has even branch degree. These data can be chosen before the levels of any map-space covers.

3. In both the old and the final coefficient spaces use the smooth section components with the actual identifications (141). Over geometric constants the equal-sheet maps give sections of these components over the monic coefficients. An integral dominant component containing such a section through smooth points has geometrically integral generic fibre: the generic fibre is integral with a rational smooth point over the coefficient function field, and otherwise the transitively permuted geometric components would all contain that point. One can restrict to the smooth locus of the projection with vanishing (142). For the first split family the connected interpolation with varying starting lifts of §68.3 contains both the original arithmetic data and the equal-sheet subfamily. For the final tail family the same is true using I of §69.3 over a general old smooth coefficient. This family contains the equal-sheet and equal-tail vectors, which themselves deform in all parameters by the base-line bundle calculation there. Hence the smooth relative component through these central interpolations is the one through the equal-sheet maps. On \(u\ne0\) of (152) the auxiliary coordinates are independent of the unrestricted monic F. This proves geometric generic integrality on the needed component directly. In this version it is unnecessary to infer connectedness of the coefficient covers after adding a pointed cover by lifting a total collision.

4. On a proper smooth equivariant compactification of the generic final map component choose the pointed finite abelian level \(3^b\) of §§67.2 and 67.4. The integer b exists uniformly on a nonempty open. Section 69.3 pulls this torsor on the tail boundary back from the old map space using the vanishing for the interpolations of §§68.1–3 and the proper-family extension at the omitted divisors of §§68.4–6. The pointed normalization of §69.4 gives one connected bounded old cover independent of the eventual h and endpoint data. Section 69.5 verifies the étale arithmetic sheet at the first split map by the second use of the divisor argument with (155). In particular this step does not assume the old cover extends étale over a compactification of the old map space.

5. Make the two arithmetic specializations in this order as in §69.6. The local solubility repair is the one of §§44.3, 45.4–5, 48.1, 62.1–2 and 71, with the leading scalar normalization of §46.3 on both projective bases. The two auxiliary abelian covers are geometrically connected over the corresponding generic coefficient fibres, so the coefficient splitting covers stay connected before the usual Bertini slices. All ground-field Hilbert specializations required in this step have degree prime to three and retain disjointness from the cyclotomic quadratic field. Impose also the local collision of §64.1 using its pointed equal-sheet lift. This gives a smooth everywhere locally soluble first C with the full symmetric branch image over the signed upper field, a rational map parameter R with the required lift, and the option of §64.3 for (143).

6. Use §§67.1–4 on this fixed compactified map parameter. The symmetric sum with \(N\equiv1\bmod3\) gives (148b), a rational free point and a geometrically connected fixed component defined over the lower field with an odd-degree point. The equivariant vector-bundle construction of §67.5, the odd-degree blowup and the cuts of §§52.3 and 65.1 give a smooth surface with the isolated full symmetric fixed orbit of odd cardinality. Here one uses a smooth projective compactification throughout, **replacing** the finite affine normalization of §52.2. Weak Lefschetz gives (146). The evaluation now used is a degree-N correspondence on the distinct open.

7. The pencil and linear system in §§65.2–4 give the second cyclic cover and the full image (144) over the signed upper field. The optional quadratic parity extension of §64 can be chosen disjoint from all needed finite images. The simultaneous scalar argument of §§53–54, 55.3 and 63 first removes the old U group by the signed inert changes, then arranges both differences to be one, then removes the remaining pairs on the two branch modules. It yields one scalar over the lower field on which the two degree-one classes are genuine, with local conditions for actual divisors. The only use of the finiteness input is the signed Cassels–Tate argument of §53.3 on the fixed twists. Neither a uniform annihilator nor an inference from a large-prime result to the prime three is needed.

8. The two divisors and the descended evaluation correspondence of §67.5 give a zero-cycle of degree N over the upper field, so trace gives a zero-cycle of degree prime to three over \(\mathbb Q\). A closed point of degree prime to three occurs in its support. Apply the external cubic-surface theorem. The finite test and point enumeration of §70 now suffice for termination. No step here presupposes an effective BSD rank algorithm.

This is a proposed proof assembled in working notes. Its most substantial geometric inputs for independent checking are the secant growth and geometric fibre argument of §§61.2–3, the interpolation divisor extension of §§68.4–6, the two-parameter comparison and pointed arithmetic descent of §§69.3–5, and the first-cohomology calculation of §67.1. The global correction in §71 is needed even if local lifts individually admit integral normalization.

## 73. Verification details for the assembled argument

### 73.1. Evaluation on special line cycles

The particular cycle evaluations in §61.1 admit a direct check without invoking a general cycle-pairing theorem. On the Grassmannian of lines remove the finite set of lines contained in X. The universal intersection with X is now finite flat of degree three. Take the norm of the restriction of \(\mathcal T\) to this intersection, as a torsor on the open Grassmannian. After a splitting of the torus this is just the norm of line bundles, defined by determinants with the norm of the trivial bundle canceled, and the construction descends. At a nonreduced intersection the value is the same product with the geometric intersection multiplicities, by the filtration of the finite local algebras. The open Grassmannian has geometric Picard group \(\mathbb Z\) generated by its rational Plücker line bundle and has only constant geometric units, by codimension at least two of the omitted set. Thus any torus torsor there is a constant twist of a power of the Plücker frame by a Galois-fixed cocharacter: remove its type and descend the geometrically trivial remainder using the constant units. Its evaluation is identical at every rational point. This proves the required identity of the transverse, tangent and triple line evaluations. The same frame argument on the rational normalization of a nodal or cuspidal tangent cubic gives equality of evaluation on a rational degree-two divisor there and twice the evaluation at a rational point, including a conjugate pair of tangent directions.

### 73.2. Choice of the initial list and labels

The exceptional list for the axis construction includes the ramified primes of the original line field and all finitely many spread and small-residue exceptions needed for the fixed augmented recipe. It does not need to contain every future denominator of a chosen lift. At its places choose two general points in the nonempty local open lifting to the torsor. Their transverse secant has a third rational point lifting by §73.1 and the trace condition. The disjointness and splitting tests on the cubic labels thus coexist with all noncyclic decomposition tests on the torus lattice. For the remaining cyclic decomposition tests in §61.1 use Chebotarev in both splitting extensions. The global adjustment of §71 may be performed even after the signed quadratic change; an originally good unramified torus stays unramified upon further base change. All compensating places have a label locally and retain it after extension.

### 73.3. Independence at the exceptional curves of §68

When resolving an earlier vector block it is relevant that the other final block's value can be chosen general independently of the first block's exceptional images, including at a starting-point specialization. Locally on the matching parameter one may first choose the starting lifts, assigned targets and all vector values and jets at the assigned points. These choices use just the smooth evaluation spaces. The remaining coefficients of the two final blocks are independent affine variables. A transversal at a starting divisor can be lifted in the starting and assigned data first, before choosing either free coefficient list. With that transversal fixed the entire first block family and its finitely many exceptional images are independent of the second **free** list. At each bad source point of the first block the second free list evaluates surjectively, since the point is not an assigned point. For finitely many such points simultaneous generality follows by intersecting finitely many dense opens, even without simultaneous interpolation at all of them. Apply the same argument interchanging the two blocks. At a single earlier-block hit with the starting point general one can make the transverse deformation using that block's free coefficients alone. This justifies the independent tangent-frame variations used on the full exceptional schemes of §68.5.

### 73.4. Scalar normalization and simultaneous local conditions

The extra scalar normalization of §46.3 is made after the quasi-finite slices by adjoining a cube root of the ratio with the second hyperplane. In both coefficient constructions its independence from the previously retained finite covers follows by choosing a simple general pole on the coefficient open, away from their finitely many branch divisors. At the marked point the ratio equals one. At the optional inert auxiliary place the second linear form may also be chosen sufficiently close to the leading coefficient for the local ratio to be a cube. At every other place in the final Hilbert list one perturbs a section supported at the distinguished point, with the cube-class prescription of §45.5 only at the old failures. Outside that list the proper comparison gives a primitive reduction with noncube geometric divisor and leading valuation divisible by three. A noncube geometric binary form gives a geometrically integral reduced cyclic curve away from its finitely many roots, even if some multiplicities exceed one. Normalization and the fixed degree bound give a smooth residue point off those roots at all sufficiently large residue sizes, hence a local point by lifting. This is the only smooth-point assertion needed there. At the first specialization this reasoning holds outside the exceptional cube preimage; that preimage reduces to the original split parameter and supplies the separately treated endpoint lifts of §44.3.
