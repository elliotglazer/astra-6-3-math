# Third divisions and the inert prime in §11.2

Reviewed SHA256 `b6e97998924b554ed69f6d3f9883384ed989e177dad0d63dea098a87bff3241f`

## Finding and scope

I found no obstruction to removing one dimension of either nonzero sign of \(S_U\) at one inert prime. The same Frobenius can fix a branch and an actual third above it, give the required nonzero connecting map, and detect the chosen old Selmer class. The new local conditions for \(V,T\) and the opposite sign of \(U\) are unchanged.

This checks the interface from §9.4 through §11.2, particularly (29), (31)–(34) and the \(U\) part of (38). I use the geometric pencil and linear monodromy from §§9.1–9.3, the given starting local data, and standard local duality, Poitou–Tate, Hilbert irreducibility, ray class reciprocity and Chebotarev. I checked preservation of (29) in the disjoint quadratic extension of §10.4. The exceptional reduction and parity argument there, the later changes of \(S_C,S_T\), and the global passage to divisors are outside this check. The relevant longer computations are MN-13–14, SL-03–08, SL-10–13 and RY-05–07.

Write \(F\) for lower arithmetic Frobenius and \(G=F^2\) for upper arithmetic Frobenius throughout this report. Thus the maps called \(D_F,E_F\) in §10.2 become \(D_G,E_G\) here. All signs refer to \(F\) on upper invariants, coinvariants or cohomology. Write \(A_F\) for its matrix on \(U\), and \(\sigma\) for its permutation on the second branch set.

## Actual translations and the connecting map

The coefficient space for the translations is
\[
 N=\{(b_i)\in U^s\mid\sum b_i=0\}
   =\operatorname{Hom}(\mathbf F_3^s/\mathbf F_3\mathbf1,U).
\]
For completeness the pencil test in §9.4 uses the full system through \(p\). A third over the pencil field has a divisor representative because \(p\) is a section. Closure leaves a vertical error \(n\) times the fibre class since all fibres are integral and reduced. Intersecting with a second base exceptional gives \(3\mid n\), then intersecting with \(E_p\) gives \(3\mid\sum c_i\). Thus \(\sum c_i E_i\) is divisible on the original geometric surface. This relation space is stable under the arithmetic \(S_s\). A nonconstant relation gives a transposition difference of square \(-6\), impossible for a triple. The diagonal relation comes from (27). Any further relation over \(\bar K(\mathcal L)\) would restrict to a good pencil meeting its open of definition.

The central minus kills \(H^1(\operatorname{Sp}(U),U)\), so restricting the corresponding Kummer classes to the kernel of the geometric linear action introduces no relation. Forgetting the last coordinate identifies \(N\) with \(U^{s-1}\) for that linear group. A proper translation image would admit a nonzero map to \(U\) killing it, by taking a simple quotient of the cokernel. The scalar commutant makes this a forbidden relation with last coefficient zero. This proves full translations. The normalized sum
\(\sum q_i=L|_D-(s/3)p\) is rational, so the arithmetic upper bound is exactly \(N\) in the translation coordinates. Independent branch fields, full geometric symplectic image and one negative multiplier supply both entire arithmetic cosets. Specializing their single combined Galois field with full degree retains them. Disjointness in §10.4 retains the same image after base change. Scalar twists leave the base Jacobian and the thirds unchanged.

For an integral sum-zero lift of \(a\in T\), use
\[
 r(a)=\left[\sum a_iP_i\right]-\pi^*\sum a_iq_i.
\]
Its norm is zero and it is deck invariant. It kills \(3(e_i-e_j)\) by \(3P_i=\pi^*Q_i\). For the diagonal use \(\mathbf1-se_j\). Both terms then equal \(\pi^*(L|_D-(s/3)Q_j)\) by the ramification sum and the normalization of the thirds. Hence \(r\) splits the first row of (33) geometrically, including when \(3\mid s\).

With \(Fq_i=q_{\sigma i}+b_{\sigma i}(F)\) the coordinate formula is
\[
 b_j(G)=b_j(F)+A_F b_{\sigma^{-1}j}(F),\qquad
 F r(a)-r(\sigma a)=-\pi^*\sum_j(\sigma a)_j b_j(F).
\]
If \(Fa=\eta a\) in \(T\) with \(\eta=\pm1\), the upper connecting class is therefore
\[
 D_G(a)=-\left[(1+\eta A_F)\sum_j a_jb_j(F)\right]\in U_G.
\]
The inverse permutation on \(a\) has the same eigenvalue, and a constant error in a representative contracts to zero. The minus sign comes from subtracting the correction in \(r\).

## Two compatible choices

Let \(\tau\) be the sign to remove and \(\eta=-\tau\). On one symplectic pair take \(A_F u_\pm=\pm u_\pm\), and on each complementary plane take a companion matrix of \(x^2+x-1\). Every block has determinant and multiplier \(-1\). On the complementary blocks \(A_F^2-1\) is invertible. Hence the two displayed eigenvectors give bases of their respective signs in both \(U^G\) and \(U_G\). Use type \((1,d-1)\) on the first labels. Since \(d\) is even, \(V^G=0\).

The following rows use cycle notation with labels written in order. In both rows take \(b_2(F)=u_\eta,\ b_3(F)=-u_\eta\), all other entries zero.

| Sign removed \(\tau\) | Second permutation \(\sigma\) | Generator \(a\) of \(T^G\) | \(\eta\) | \(\sum a_i b_i(F)\) | \(D_G(a)\) |
|---|---|---|---|---|---|
| \(+\) | \((1)(2\,3\,\ldots\,s)\) | \((0,1,-1,1,-1,\ldots,-1)\) | \(-\) | \(2u_-\) | \(-u_-\) |
| \(-\) | \((1)(2)(3\,4\,\ldots\,s)\) | \(e_2-e_1\) | \(+\) | \(u_+\) | \(u_+\) |

Indeed \(s\) is odd and divisible by three. A fixed label forces any constant displacement of a plus representative to vanish. On the cycle constants, augmentation and the diagonal quotient remove two dimensions. For minus one can adjust by a constant to use literal alternating vectors on the even cycles. Thus \(T^G\) has exactly the one sign displayed. The two contractions survive in coinvariants. The first is \(-4u_-\) and the second is \(-2u_+\) before reducing coefficients modulo three.

These columns have sum zero and \(b_1(F)=0\). At a prime unramified in the combined finite data, \(q_1\) is consequently a local third even over the lower completion. The ramification point \(P_1\) is fixed by twisting and the unique point over \(Q_1\). On the new twist the degree-one class \(P_1-\pi^*q_1\) has norm \(Q_1-3q_1=p\). There is a fixed branch on \(C\) as well. This checks local points and the norm with the very same translations.

## Independent sign check for the ramified Kummer spaces

It suffices here to use duality of \(W,W'\) over the **upper** field. They have equal \(G\)-invariant dimensions by the isogeny pairing, since the upper field contains \(\mu_3\). The two rows of (33) give
\[
 \dim W^G=2+1-\operatorname{rank}D_G,\qquad
 \dim(W')^G=1+2-\operatorname{rank}E_G .
\]
Thus \(E_G\) also has rank one. The map \(D_G\) commutes with \(F\), while \(E_G\) reverses signs for the ordinary \(U\) action because \(F\varphi F^{-1}=-\varphi\). Explicitly a lift of \(Fu\) through \(\varphi\) is the negative of the \(F\)-translate of a lift of \(u\). Applying \(G-1\) gives the asserted reversal. The only sign in \(T_G\) is \(\eta\), by rank-nullity for \(F\mp1\). Consequently \(E_G\) is onto from \(U^G_{-\eta}\) and its kernel is \(U^G_\eta\). This avoids any assumption of semisimplicity on the extensions \(W,W'\).

Choose the place good and away from three. Local isogeny cokernels are computed on rational three-primary torsion since after removing this torsion the point groups are uniquely three-divisible and the isogenies have complementary maps composing to three. A scalar of valuation prime to three makes inertia act by a deck generator on the previously unramified torsion. Its fixed groups are \(W,W'\) because \(\lambda=\rho(1-\rho)\), with unchanged Frobenius there. For \(x\in(W')^G\) lift by \(\psi y=x\). Then \(\lambda_B y=\varphi x\in U\), so \(3y=0\). A tame generator changes \(y\) by \(\pm\varphi x\). Thus the new \(U\) condition maps on inertia onto \(\ker E_G\). Its intersection with the old unramified condition comes from \(x\in T^G\) with division in \(W\), precisely \(\operatorname{im}D_G\). Interchanging the maps gives inertia image \(\ker D_G=0\) and unramified intersection \(\operatorname{im}E_G=T_G\) for \(T\). For \(V\) both conditions vanish.

The unramified \(U\) intersection has sign \(\eta\). The inertia values also lie in the coefficient sign \(\eta\), but conjugation by lower Frobenius inverts cubic tame inertia since the lower residue cardinality is \(-1\bmod3\). Thus the inertia **cohomology** sign is \(-\eta=\tau\). Each sign has ambient dimension two by the unramified and tame exact sequence. The new line is the old line in sign \(\eta\) and is transverse in sign \(\tau\), precisely (34). No choice of angular factor is needed. In fact every lower unit at this inert place is a cube by the residue cardinality and Hensel lifting.

## Detecting a given class and realizing one prime

For a single \(U\) change one needs just one nonzero class \(z\in S_U^\tau\). A possible obstruction would be inflation from the field already prescribing \(b(F)\). In (29), restriction of any \(U\)-cocycle to \(N\) gives an equivariant homomorphism. The space of \(\operatorname{Sp}(U)\)-equivariant maps \(N\to U\) is \(\mathbf F_3^s/\mathbf F_3\mathbf1\) by the scalar commutant. Its \(S_s\)-invariants vanish because a transposition fixes an untouched coordinate, forcing any constant displacement to be zero. The linear quotient has zero first cohomology on \(U\) by the central minus. Thus \(H^1(\mathcal G,U)=0\), including the full translation layer.

The restriction of \(z\) to the kernel of (29) is therefore a nonzero homomorphism, onto \(U\) by irreducibility. Extend \(z\) to the lower field on \(U\) for plus or its quadratic twist for minus by the invertible degree-two restriction argument. Left multiplication of a chosen lower lift by a kernel element now sets \(z(F)=u_\tau\) while preserving all the prescribed labels, matrix and thirds. The upper unramified value is
\[
 [z(G)]=[(1+\tau A_F)z(F)]=[2u_\tau]\ne0.
\]
This independence concerns the actual joint field of the thirds and both branch sets.

The enlarged finite Galois image including this cocycle has no quotient of order three. Its new kernel is a copy of \(U\) with zero coinvariants. The old translation group also has zero coinvariants by the symplectic minus. The symmetric factors have no such quotient, the symplectic factor is perfect in dimension at least four, and the lower index two adds none. Hence the intersection with the ray field of the old exceptional list has degree prime to three. Lift the chosen action there to the prime-to-three part of the ray group. Chebotarev on the compositum gives one prime with both actions, choosing a place upstairs for the indicated representative. For the order \(m\) of the ray element, the \(m\)-th power of the prime has a generator congruent to one to the prescribed depths. These depths can exceed twice the valuation of three. The generator is then a cube at the old places and has valuation \(m\) prime to three at the new place. At all other good places unit twists preserve unramified conditions and the stated good-place solubility and norm properties.

Finally the relaxed localization image over \(k\) is self-annihilating by Poitou–Tate and local self-duality elsewhere. The \(\psi\) pairing is preserved by the lower action, so its signs are orthogonal and separately nondegenerate. In sign \(\tau\) the relaxed image is a line and contains the nonzero old reading above. It equals the old line and intersects the new line trivially. The strict kernel is common, giving a drop of exactly one dimension. All other conditions agree. If initially \(\dim S_U=n\), repeating with a fresh class and protecting each earlier prime gives \(S_U=0\) after exactly \(n\) changes.
