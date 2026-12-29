> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 2203–2285*

## 31. The exponent in a mixed horizontal and vertical height

This section records the first two obstruction cochains, on a single orientation. It explains why a nonzero mixed height alone would not suffice. Let \(L=n/d\), \(Y=X^L\) and H act by \(\sigma\) in a true semilinear frame, with integral generator \(t^a\). Use normal form \(X^xY^yH^h\) and \(dy=-h\cup x\) after reduction. For a horizontal residual lift
\[
              W=w+t w_1+\cdots,\qquad d w_1=-x\cup w ,
\]
the action differs from \(X^x\rho\) first at \(t^{L-1}\). The two initial terms of the difference, prior to the common \(X^x\rho\) factor, are
\[
            a h\,w+
            t\big((y+a h)w+(a+1)h\,w_1\big).
\]
This follows directly from \(\sigma(t)=t+(1+t)t^L\) and expansion of the generator. Pair this obstruction against \(W(t^*)\) in the inverse twist, \(t^*=(1+t)^{-1}-1\). Let
\[
 B_0=\beta(w\cup w),\quad b_0(g)=-\tfrac12\beta(w(g),w(g)),\quad
 D^+=\beta(w_1\cup w),\quad D^-=\beta(w\cup w_1),\quad
 B_1=D^+-D^- -x(g) B_0(g,g').
\]
Here the last formula is pointwise in the two arguments \(g,g'\), using the actual opposite coefficient action when expanding the cup. Then \(d b_0=B_0\) and, writing \(b_1(g)=\beta(w_1(g),w(g))\),

\[
             B_1=2(D^+-x\cup b_0)+d b_1.
\]
Indeed \(w_1(gg')=w_1(g)+g w_1(g')+x(g)g w(g')\). Expanding \(d b_1\) gives \(-D^+-D^- -x(g)B_0(g,g')+2x\cup b_0\).

The degree-zero pairing is \(a h\cup B_0\), with its indicated elementary primitive. The next term is
\[
   (y+a h)\cup B_0+a h\cup B_1+h\cup D^+
   =(2a+1)h\cup(D^+-x\cup b_0)
           - d(y\cup b_0 + a h\cup b_0 + a h\cup b_1).              \tag{D93}
\]
This identity is global at the cochain level. When \(D^+-x\cup b_0\) has a global primitive E, the residual mixed term is measured by \(h\cup E\) with coefficient \(2a+1\). Local divided conditions still have to be included in any use of this pairing. In particular the delayed term in (D88) may cost d t-digits. If \(P_i\) has order m and the inverse test inertia has the same order, then the product with \(Q_i\) has order at least \(L-1-d+2m\) when the old Frobenius is trivial through the relevant depth. It therefore contributes nothing at order L when \(2m>d+1\). Even in the absence of any other local terms, a nonzero mixed height would force \(a=1\bmod3\), leaving an exceptional residue.


## 32. A smaller horizontal Frobenius at a separate H-inertia pair

This is a conditional refinement of the calculation for two relative orientations in quartic_centralizer §173. Keep one horizontal sign, and use the two relative values \(Y=X^{N},X^{-N}\), with \(X^{3N}=1,\ H^3=1\). Write \(c_0=t^{-n}(b_+-b_-)\) and \(j=N-n\) as there, and use the **input** convention \(\eta_g(P)T=g s_0(P)-s_0(gP)\). The \(b_\pm\) are true generators of the separate saturated lattices. Assume an X-equivariant section, \(3\mid J\), \(N\gg J\), and the original pair of slots \(I=Y^{a_q},F=X^{J u_q}\), with \(a_q,u_q\) units and \(J\) a power of three. At a separate split pair put
\[
                    I=H,\qquad F=X^K,\qquad
                    3\mid K,\qquad K+6<J,
\]
where K is also a power of three. Transport the inertia sign at the mate. The two letters commute. Take the old good Frobenius trivial through \(\lambda^2\). Write r for the reduction on the actual section at this new place.

### 32.1. Both errors vanish

At the new place \(r(t^K B)=0\) just as in quartic_centralizer §172.1. Indeed 3 kills the reductions on this fixed horizontal sign. To see this one can use the X-equivariant section, the action of \(X^N\) as a primitive cube root on the free lattice and as the identity on T, and the relation \(X^K=\rho(F)\) on reduction. Then \(1+X^N+X^{2N}\) kills the actual lattice while acting as three times a unit on the primary reductions. With \(3r=0\) the Frobenius is trivial and \(X^K-1=t^K\) on reduction.

On each single line \(H-1\) raises t-order by \(N-1\) or more in a fractional-ideal frame. On the full pair
\[
                     (H-1)t^i B\subset t^{j-1+i}B
\]
for nonnegative i provided \(j\ge1\), by expressing the two projected fractional coordinates in the respective saturated frames. Hence for \(j\ge J-1\)
\[
                  \eta_H(B)=0,\qquad \eta_Y(B)=0 .
\]
In fact H is inertia, so \(T\eta_H(P)=-r((H-1)P)\) up to the reduction sign. The estimate annihilates the right hand side. The X,H-equivariant section is Y-equivariant by the group relation. In particular (N211), which would require nonzero \(\eta_Y(c_0)\), cannot occur with this extra place.

The analogous estimate holds on a single line. For the Kummer tests on \(\lambda b/t\) and \(\lambda b/t^2\), where b is a generator of the full pair, the H inertia reading is zero. Indeed \((H-1)(\lambda b/t^a)/\lambda\in t^{j-1-a}B\) for \(a=1,2\) by the same two separate projections. Its reduction vanishes. Thus the appropriate comparison at this pair is **unramified**, and the scalar \(hT\) is excluded. The hypothesis \(j\ge J-1\) can first be obtained at the original Y pair from its unequal relative eigenvalues and its nonzero \(r_q(t^{J-1} b_+)\), as in (N210).

### 32.2. The resulting parity and head costs

Removing \(hT\) alone from (N202) gives signed difference \(-1\), hence even primitive parity after subtracting the one torsion dimension under the usual comparison, if all other signed charges are unchanged. One possible repair in an abstract comparison is
\[
               W^+=\langle u,w\rangle,\qquad
               W^-=\langle xT,m\rangle,\qquad m=\chi T,
\]

with u an additional mobile and \(C_x(u,w)\ne0\). Assume the remaining local hypotheses giving genuine heads and their two-digit horizontal comparisons, including at any tilted positions. On either separate line both u and w then disappear by the horizontal first derivative, leaving m as the sole visible upper class modulo inflations. Retain the nonzero q evaluation (N202), \(\chi(F_q)\ne0\), and the sign conventions of §173. For \(j=J\) the q inertia of the joint head is a nonzero common multiple of \(a_qT\) by (N210), with no section correction. Reciprocity against w excludes this case. For \(j>J+1\) both horizontal digits are unramified at the original q as well as at the new pair. Thus the primary obstruction excludes u,w on each head, impossible by upper injection.

At \(j=J+1\) the **second** horizontal digit at q can have nonzero inertia. Its contribution against a positive test z is proportional to \(\sum_q a_q\beta(T,z(F_q))\). Inverting the two-dimensional alternating form on \(u,w\) therefore allows a nonzero positive component on the joint head. Neither §32.1 nor this signed calculation excludes it. The original scalar test involving \(\Omega(H)=\psi\) also has a new Frobenius term against \(\psi\) at the H-inertia pair. Thus this insertion cannot be used as if (N202) and its original scalar test held unchanged.


## 33. Closing status for the tower investigation

None of §§27–32 proves termination. The genuine mixed-height coefficient has the exceptional residue of (D93). The two-character comparison §30 has the remaining length (D92). The insertion in §32 removes the error on earlier heads, but changes the signed dimension and allows a new derivative response at \(j=J+1\). In larger rank one would need detection of all the earlier saturated heads by several independent arrays of reduction values. The ordinary first-space hypothesis only controls the heads satisfying the ordinary local conditions. It does not supply such detection on the enlarged spaces with nonpure Frobenius.

A last variant considered four labels with \(X^N=\zeta^{\pm1}\), \(Y=X^{\pm N}\), old H positions as in quartic_centralizer §174 and extra horizontal slots \(I=X^{D'},F=1,\rho(F)=1+\lambda A\), \(D'\gg D\). In the notation there suppose \(vu=t^{D+1}b,\ N_hu=t^Db,\ \lambda w=t^{D'+1}b\), with the other off-diagonal initial actions on the three columns zero. For a fourth column one hopes to have \(v d\in t^D,\ N_h d\in t^D,\ \lambda d\in t^{D'}\). The relations \(v^2=\lambda^2=0\) to short precision and commutation then restrict the positive fourth head to readings of the form \((\alpha E_1 b-\delta Ew,\ell A E_X b)\). Making \(E_1 b\) proportional to \(Ew\) would help to exclude this by two independent reciprocal pairings. However that very proportionality allows the earlier negative fourth column
\[
 v d=\alpha t^{D-1}b+\gamma t^D w+\cdots,\qquad
 N_h d=-\alpha t^{D-2}b+\gamma t^{D-1}w+\cdots,\qquad
 \lambda d=\gamma t^{D'}u+\cdots
\]
with \(\gamma Ew=\alpha E_1b\) in the first reduction test. Thus the hoped-for filtration bounds cannot be inferred from that test. Considering all six labels by including \(Y=1\) adds further interpolation conditions, but I have no exclusion of all the resulting heads. No arithmetic realization of these formal profiles is asserted.
