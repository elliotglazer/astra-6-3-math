> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 4641–4725*

## 63. A canonical degree-five Picard torsor on the ordinary flex curve

Return to the ordinary pencil notation of §57. This addendum is independent of the proposed arithmetic route of family-proof and does not change the audit in §§59–62. Use \(Z\) for the flex curve of genus 16, \(z:Z\to S_X\) for the map to the blowup, \(F=r^*\mathcal O_{\mathbf P^1}(1)\) also for the base pullback on \(Z\), and \(R\) for the reduced divisor of the 24 flex ramification points.

There is an intrinsic identity on \(Z\) for every geometric surface line \(l\):
\[
              K_Z=z^*H+3z^*l,\qquad
            R-z^*H-F=z^*(H-3l).                                    \tag{195a}
\]
The two equalities are equalities of divisor classes. The three-torsion on the right in the second identity is the distinguished nonzero element of (187). Here is a verification.

The plane Hessian of the cubic cuts on the incidence surface a flex divisor of class \(3H+2F\). More explicitly the planes are the projectivization of a rank-three subbundle of \(\mathcal O^4\) with determinant \(\mathcal O(-1)\). The Hessian determinant is a cubic in the vector with values in the square of the dual determinant of this bundle. No nodal fibre is a component since the smooth flexes there form a finite set. At each node use coordinates with cubic \(u v w+A u^3+B v^3+C u^2 v+D u v^2+tG_3\) and \(G_3(0,0,1)=1\) after scaling the local parameter. In the affine chart \(w=1\) one has \(t=-uv+\) higher terms. The Hessian determinant has leading terms \(-6t+2uv\) there before substitution, so its tangent cone on the surface is a nonzero multiple of \(uv\). Thus the flex divisor has ordinary nodes there. The smooth flexes remain étale over the base locally by the formal smooth group and invertibility of three. The normalization of this divisor is \(Z\), the two branches over each node being the ramified points of §57. Adjunction, followed by comparison with Riemann–Hurwitz, gives
\[
       K_Z=3z^*H+F-R=-2F+2R,\qquad
                      3R=3z^*H+3F .
\]
In particular the claimed equality for \(R\) is between two global sections of relative three-torsion on the connected good ordinary parameter space. For the right side use §57.1, which also gives independence of \(l\). It is enough to check a good rank-two member. Such members exist geometrically by taking \(g\) general with separable leading binary part, general independent linear and quadratic terms and finite critical points of distinct values, and choosing \(a,c\) to avoid those four values at the two finite branch values. For instance the four ordinary critical points with distinct values occur already for the sum of two general univariate cubics, and separable disjoint \(p,b_0\) hold on a nonempty open by the displayed normal form for \(b_0\) in conductor_three §7.

In the rank-two notation of §56, the ramification divisor for the cubic \(f:Z\to Y\) is the two finite critical fibres of t plus \(2D_\infty\). Hence
\[
          K_Z=f^*\Lambda+2F+2D_\infty
               =3z^*l+z^*H
\]
by (186)–(187). This is exactly the required equality since \(K_Z=3z^*H+F-R\). This proves (195a) everywhere.

The class
\[
             \eta_Z(g)=z^*(gl-l)\in U
\]
maps to the degree-five Picard torsor of \(Z\), and is the difference cocycle of thirds of the actual degree-fifteen class \(K_Z-z^*H\). Its image in \(H^1(k,J(Z))\) vanishes only if \(X\) has a zero-cycle of degree prime to three. In fact any invariant geometric class of degree five has descent obstruction killed by its Euler characteristic \(5+1-16=-10\). Choose isomorphisms with its Galois translates. Their constant scalar discrepancy acts on the determinant of cohomology by that scalar to the power \(-10\), so the latter power is a coboundary. The tenth tensor power is thus an actual rational line bundle of degree 50. Its divisor pushes to the required cycle on X. No local solubility of \(Z\) is needed for the implication.

The same degree-five torsor is obtained in \(H^1(k,J(Z))\) from the degree-two class \(z^*E_i\), since \(K_Z-3F\) is a rational class of degree three. At the level of \(H^1(k,U)\) the two cocycles can differ by the boundary from \(M/U\), where \(M=E_8/3\) and the isomorphism of (188) is used. In particular one should distinguish the equality after passage to the Jacobian from equality before this passage.


## 64. An integral comparison with the ordinary two-digit Prym

Here is the relation of §63 to the three-torsion of the original eightfold. Work over a number field containing \(\mu_3\), with the rank-one ordinary meridians used in §§5 and 45. Let \(D\) be the nonzero three-label curve and \(D_+\) its quotient by negation. The Hesse-side curve \(\mathcal H\) of §57 has an étale non-Galois cubic map to \(D_+\). Its Galois closure \(\widetilde{\mathcal H}\) has a cyclic étale cubic map \(q\) to \(D\) and an étale double map \(h\) to \(\mathcal H\). Indeed a direction and a side, together with a nonzero oriented label in the direction, order the parallel sides by their affine differences. The cyclic cover of \(D\) is the paired flex character \(j(d)\) as in §34.1. In these formulas write \(d\) also for that element of \(M=A[\lambda]\), and \(A=J(D)^-\) for the ordinary eightfold. Let \(\sigma,\tau\) be the cyclic rotation and the involution fixing the chosen side. Set
\[
 \begin{gathered}
   C=\ker(J(\mathcal H)\to J(D_+)),\qquad
     \Psi:C\to C^\vee\ \text{its induced polarization},\\
   P=(\ker q_*)^0,\quad C'=P^-,\quad \nu=\sigma-\sigma^2,\qquad
                 K=d^{\perp_{e_3}}\big/\langle d\rangle
                       \quad\text{in } A[3]/\langle d\rangle .
 \end{gathered}
\]
The sign on P is for \(\tau\). Passage through eigenspaces is integral at three. Use \(\Phi:J(Z)\to C\) for the incidence isogeny of (185) and \(\Phi^\vee:C^\vee\to J(Z)\) for its dual with the principal polarization on the target. Then there is an isomorphism of finite Galois modules
\[
   K\simeq\ker(\Phi\Phi^\vee),\qquad
   \begin{array}{ccccccccc}
    0&\to&M/\langle d\rangle&\to&K&\xrightarrow{\lambda}&
                            d^{\perp_b}\subset M&\to&0\\
     &&\downarrow&&\downarrow&&\downarrow\\
    0&\to&U^\vee&\to&\ker(\Phi\Phi^\vee)&\xrightarrow{\Phi^\vee}&
                                              U&\to&0 .
   \end{array}                                                     \tag{196}
\]
Here \(U=\ker\Phi\), \(U^\vee\) its Cartier dual, \(b\) the nondegenerate symmetric pairing on M, and the right vertical arrow is (188) up to a universal nonzero scalar. We give the check since identifying two spaces only up to isogeny would not imply this diagram.

### 64.1. The middle isomorphism

The two complementary Jacobian subvarieties \(q^*J(D)\) and P have common intersection and induced polarization kernel
\[
      q^*(d^{\perp_{e_3}}\subset J(D)[3])\simeq
                      (d^{\perp_{e_3}}\subset J(D)[3])/\langle d\rangle .
\]
Indeed the kernel of pullback is the line of \(d\), and the pulled-back polarization is three times the principal polarization as in (96). This group is all of \(P[\nu]\), since the genera of \(\widetilde{\mathcal H},D\) are \(49,17\) and \(\nu^2=-3\) on P. Its positive part is \(q^*J(D_+)[3]\) in the notation suppressing the pullback \(D\to D_+\). Its negative part is exactly K. The pairing on the negative part is the original Weil pairing on K up to sign and the factor two from the polarization of the eightfold. This follows by descent of the polarization along \(\langle d\rangle\) on \(J(D)\) and the inverse commutators on the two complementary subvarieties in a principal polarization. In particular \(M/\langle d\rangle\) is Lagrangian there.

Pullback by h identifies C with \(P^+\) up to two-primary kernels. This can be seen by the norm identity on the incidence square and the dimensions, since the positive invariants come from \(J(\mathcal H)\) and their norms go onto the pullback from \(J(D_+)\). Thus \(\nu h^*:C\to C'\) has three-primary kernel \(\ker\Psi\), the positive part of \(P[\nu]\) just computed. The full kernel of \(\Psi\) has order \(3^{18}\). Consequently \(\nu h^*\) factors through \(\Psi\) via a morphism \(i:C^\vee\to C'\) of degree prime to three. If \(\Psi'\) denotes the polarization induced on \(C'\) from \(J(\widetilde{\mathcal H})\), then
\[
                i^\vee\Psi'i=6\Psi^{-1}=2\Phi\Phi^\vee .
\]
Indeed the pullback by \(\nu h^*\) gives \(6\Psi\) and \(\Phi^\vee\Psi\Phi=3\) by (184). The three-primary kernel of \(\Psi'\) is K by the sign decomposition and the preceding intersection calculation. Hence \(i\) identifies \(\ker(\Phi\Phi^\vee)\) with K, including the commutator pairings up to a unit. The lower sequence of (196) is the evident isogeny sequence. Its kernel \(U^\vee=\ker\Phi^\vee\) is Lagrangian by descent along that isogeny. This proves the middle isomorphism, before matching the two distinguished filtrations.

### 64.2. Matching the two filtrations

All these constructions are relative over the connected ordinary pencil space, after making the fixed orientation choice. On the finite module K each meridian for a basepoint i meeting a line l acts as a transvection with vector the image of \(l-E_i\) in \(M/\langle d\rangle\). This is the ordinary rank-one formula of §§5, 45, since for \(x\in d^{\perp_{e_3}}\) its reading is a nonzero universal multiple of \(b(\lambda x,l-E_i)\). All these vectors span \(M/\langle d\rangle\): their differences give the line differences and basepoint differences spanning \(d^{\perp_b}\), and any one of them pairs nontrivially with \(d\) under \(b\). Every one occurs by the ordered axis calculation.

An invariant isotropic subspace in K must be perpendicular to each such vector. Otherwise subtracting a meridian translate puts that vector in the subspace, contradicting isotropy. Hence the only invariant Lagrangian over the full family is \(M/\langle d\rangle\). This proves the matching of the left-hand terms and yields an isomorphism \(d^{\perp_b}\to U\). To determine it up to scalar, compare with (188). The centralizer of the full line and basepoint group on \(d^{\perp_b}\) consists of scalars. Each surface root reflection and each basepoint transposition has a single negative line, hence is respected there. The two orbits of these lines span N and the basepoint sum-zero space respectively. The scalars on them agree on their common nonzero line of \(d\). This proves (196) over the family and therefore at every ordinary specialization.

### 64.3. Consequence for a marked lift

Suppose \(x\in H^1(k,A[3])\) lifts the ordinary mark with literal projection \(j(gl-l)\), achievable by correcting a coboundary. Its cocycle values are in \(d^{\perp_{e_3}}\), since the indicated projection is perpendicular to \(d\) under \(b\). Thus the lower sequence of (196) gives a class in \(H^1(k,C^\vee)\) mapping under \(\Phi^\vee\) to the degree-five Picard torsor of \(Z\) up to sign. This class is nonzero on any input with index divisible by three by §63. This is a cohomological transfer. The map in the middle of (196) is on a finite subquotient, so a Selmer or rational-point assertion on \(C^\vee\) does not follow from the diagram alone.
