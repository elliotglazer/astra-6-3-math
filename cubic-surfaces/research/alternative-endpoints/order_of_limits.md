> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 3136–3294*

## 36. The determinant on the horizontal quotient if the observed H-orbit is infinite

There is still a useful signed bound without resolving finiteness. It is weaker than simply reusing e8-parity (331). In particular the relation \(N(yT)=xT\) cannot be used to claim a rank drop inside a pure space **which no longer contains \(yT\)**.

Use (166), with all actions and readings on a v-regular D. Write \(C=D/vD,\ S=C[t]\), and \(L=C/S\). Then L is free of rank \(2m+1\) over \(\mathcal O=k[[t]]\) by multiplication by t. Its head is \(G/J\) with the unshifted signs. Assume \(N^2=0\) on L and N has rank m over F. Put \(P=\operatorname{sat}_L N L,\ Q=L/\ker N\), and give t odd sign by choosing the parameter \((X-X^{-1})/2\) when counting valuations. The semilinear sign inverts X,Y and commutes with H. Suppose there is a list of m signed marker columns in L, forming an F-basis of \(P_F\), lifted by actual readings \(I\) in D with \(NI=v J_1\) for some tuple \(J_1\in D^m\). In this section J denotes the subspace of the head, distinct from \(J_1\).

### 36.1. The possible simple poles

On the completed generic module of §33.2 there is no v-torsion under (166) and its rank hypothesis: its reduction has dimension \(2m+1\), precisely the rank. Define the F-linear map
\[
 D_1:P_F\to Q_F,\qquad
      p\mapsto \text{class of }N\tilde p/v\bmod v
\]
using lifts there. A change of lift contributes a vector in \(N L_F\), which vanishes in Q. The scalar derivative for multiplication by any Laurent series lies in the span of p and thus vanishes as well. The map reverses signs. Write \(U:Q\to P\) for N. On the F-space \(P_F\), \(U D_1\) is \(N^2/v\) on lifts followed by reduction, and the determinant of this operator is the one tested in (331). In the notation of decision-product §89 it is the determinant of \(EB\) up to transpose conventions.

One has
\[
                     tD_1(P)\subset Q,\qquad
                     D_1(I)\subset Q .                         \tag{179}
\]
Indeed lift \(p\in P\) to D; its N-image modulo v belongs to S, since \(N P=0\) in L. Hence \(N(t\tilde p)\in v D\) by the shear relation. Reducing after division gives the first inclusion. The second follows from the actual marker division. Moreover the class of \(tD_1 p\) modulo t in Q is obtained by applying \(B_1\) to \(N\tilde p\bmod v\), then projecting \(G\to L/tL\to Q/tQ\). The extra shear term is in \(\ker N\) after passage to L and hence disappears. A different lift of p inside D changes the socle term by \(N S\); its \(B_1\)-image projects to zero in \(Q/tQ\) by the commutation of the two maps and \(U\) only if the resulting class is in the reduction of \(\ker N\). Here this holds directly: for \(x\in S\), its \(B_1\)-image in \(L/tL\) comes from a lift \(t\tilde x/v\) in C, and the projected N derivative comes from N of its class in L, which lies in \(\ker N\).

Write \(p_s,q_s\) for the sign dimensions of \(P/tP,Q/tQ\), \(r_s\) for the rank of U on sign s modulo t, and \(j_s\) for the rank of the marker columns on that sign in \(L/tL\). Define
\[
                       l_s=\operatorname{rank}
                        ((t D_1\bmod t)|_{(P/tP)^s}).
\]
Since the inclusion \(P\subset L\) splits over the DVR, (179) gives \(l_s\le p_s-j_s\). The term \(t D_1\bmod t\) preserves signs.

### 36.2. Counting the two factors

For either sign s,
\[
       \boxed{\quad\operatorname{ord}_t\det(U D_1)
                 \ \ge\ m-2r_s-2l_{-s}.\quad}                 \tag{180}
\]
Also one has the unsigned estimate
\[
            \operatorname{ord}_t\det(U D_1)
                        \ge m-r_+-r_- -l_+-l_- .
\]
To verify the first estimate, the constant rank bound on U gives order at least \(p_s+q_s-2r_s\), exactly as in e8-parity §125.3. For the other matrix arrange each same-sign pole block to have just \(l_\pm\) possible pole entries at order \(-1\), by independent constant changes of basis. In a permutation term write \(k_s\) for the number of same-sign entries of type s. Then
\[
 k_s-k_{-s}=p_s+q_s-m,\quad
 \operatorname{ord}(\text{term})\ \ge\
       k_s+k_{-s}-2\min(k_s,l_s)-2\min(k_{-s},l_{-s}) .
\]
Indeed a same-sign entry of the reversing map has odd order, and all other entries have nonnegative order. Adding the estimate for U proves (180). The unsigned estimate follows by the closed rank of U and the rank of the possible simple pole of \(D_1\).

For instance if \(\sum j_s\ge m-u\), then \(l_++l_-\le u\). For \(n_--n_+=1,\ m=n_-+n_+,\ u=1\) with positive torsion, an upper bound \(r_+\le n_+-2\) gives a lower bound **three** on the order, even allowing the possible pole. A bound of only \(r_+\le n_+-1\) gives just one in the worst case. In this latter situation a putative determinant of order one requires \(l_-=1\), so the lost sign at the missing marker vector is prescribed. This estimate is conditional on the marker ranks and the generic determinant comparison. Removing the \(yT\) column from the pure space can remove the usual argument for the stronger rank bound.


## 37. The neutral Frobenius space in the relative-line chart

This concerns [quartic_centralizer §§169–170](quartic_centralizer.md) with the b additional neutral places of [e8-parity §172.2](../antecedents/e8-parity.md). There is a small but relevant restriction on the short-block alternative. **Each place can supply at most one dimension, killed by both z and \(H-1\), even with gluing.** For the stated odd-rank application this alone is not strict.

Use \(3N\) as horizontal order, \(d_i>6b\) distinct powers of three, \(e_i=3N/d_i\), \(Y_i=X^{e_i a_i}\) for units \(a_i\). Take exactly one rational relative line per i on the fixed X orientation, as in §169 there. Let \(\mathcal L\) be the integral dual lattice, free over the horizontal coefficient DVR with uniformizer t and \(\lambda\) of valuation N. Write \(\mathcal L_i^{\rm pr}\) and \(\mathcal L_i^{\rm int}\) for its projection to and intersection with rational line i, respectively. Both are free of rank one over this DVR.

### 37.1. Localization of the actual rows

For each of the physical neutral Frobenius readings \(F_i\), suppose the residual equation in the finite simultaneous lattice is
\[
               (Y-Y_i) F_i=0\bmod\lambda\mathcal L .
\]
This is the raw tame equation on the trivial old summand with normalized Frobenius one, the geometric norm correction zero, and the \(X,Y\)-equivariant section of §169. Squaring an inertia generator changes the factor by a unit. Require the indicated equality through the full residual horizontal precision.

Take any integral lift. Its projection on line \(k\ne i\) has valuation at least \(N-\min(e_i,e_k)\) relative to \(\mathcal L_k^{\rm pr}\). The loss from that projection to the intersection is at most \((b-1)e_k\), by applying \(\prod_{j\ne k}(Y-Y_j)\) to the whole lattice. Hence one can subtract *all* the other components as elements of \(t^{\lfloor N/2\rfloor}\mathcal L\). What remains belongs to \(\mathcal L_i^{\rm int}\). This subtraction is legitimate on the actual sum lattice.

Pass to the horizontal limit and first chart \(R=M^\#/tM^\#\) of that note. All rows from slot i have images in the k-span of a single vector, by the rank-one statement for the intersection. H preserves this intersection and acts by one modulo t since its order is a power of three. Thus its image is H-fixed. Also \(v=Y_i-1\) on this intersection, divisible by \(t^{e_i}\); in particular its image in R is killed by z. These conclusions can equivalently be taken by stabilizing one intersection generator from each line at all the relevant jets.

Let \(S_F\) be the span of all the neutral Frobenius components in R. It is killed by z and by \(H-1\). If the hypotheses of §170 hold on the quotient by \(S_F\), then
\[
          b-3m(\dim A-2)\ \le\ \dim S_F
                    \ \le\ \#\{\text{nonzero slots}\}\ \le b. \tag{181}
\]
Here m is the Gaussian bound (N179). On this quotient the original \(x+z y\) correction has zero Frobenius at every neutral place, as does the raw cocycle, so imposing the pure condition there costs no further slots. In the scalar cup test at a neutral place the second Frobenius is zero since the deck Frobenius is one. The term involving its inertia is contracted against the raw Frobenius via a head functional annihilating \(S_F\). To make that argument one can apply the original two-digit construction to a functional on \(R/zR\) pulled back from the quotient, before imposing the pure condition. No two-digit lift on an arbitrary quotient lattice is thereby assumed.

Thus any obstruction to the short-block proof in this setup needs **almost every slot** to supply a primitive intersection row, and \(zR\) has dimension at most \(3m(\dim A-2)\). The estimate does not imply that the projections of those rows are primitive in \(\mathcal L_i^{\rm pr}\).

### 37.2. What a single projected line tests

On a single projected relative line the error \(B=t\widehat e_H/\lambda\) of (N180) can survive. Write \(T=k T_0\) and let B now denote its scalar value on that one-dimensional head. Require that the physical readings meet the same old conditions and first comparison on this projection, and write \(E_i:W\to M_i\) for the **neutral** inertia map on the ordinary pure first space. Let \(f_i\in M_i\) be the Frobenius there on the projected head.

The upper cochain on this head has ordinary restrictions elsewhere and differential given by B times the first h obstruction on \(xT_0\). Indeed \(z=0\) on the single-line head, and the action of H there is trivial. At every other neutral slot the Frobenius vanishes by the valuation estimate above. At slot i the inertia is zero on the unramified seven-space: the deck word is the identity on the line, and this uses the actual unramified primitive local condition. For this last assertion on a projected lattice retain the same \(X,Y\)-section on the primitive sublattice. Its free points are fixed by the kernel inertia, and the section is equivariant under that inertia, so the Kummer restriction at good unramified summands is unramified. Pairing the obstruction against each \(w\in W\) gives, up to a common orientation sign,
\[
                \beta_i(f_i,E_i w)=B\, C_h(xT_0,w).             \tag{182}
\]
This is a useful distinction between a projected line and the glued limit.

If \(C_h(xT_0,-)\) is nonzero on \(\ker E_i\), then \(B=0\). If also \(E_i\) is surjective, then \(f_i=0\), and the projected head class is in \(\ker E_i\) and must survive modulo \(xT_0,hT_0\) by upper generation. These three statements do not contradict one another when this kernel is large. At the tempting extreme \(\ker E_i=\langle xT_0,hT_0\rangle\) with \(E_i\) onto, the first condition fails by alternation and the h radical. In fact then \(B\ne0\) is necessary, since otherwise the projected class is killed on the upper group. Under the perfect h-primary assumption \(f_i\ne0\) follows. If this happens at every slot, choose one component per slot with nonzero projection modulo t. The projection matrix of these b rows onto the product of the projected lattices is diagonal with unit diagonal modulo t. Nakayama gives \(\mathcal L=\bigoplus_i\mathcal L_i^{\rm pr}\) at sufficiently large finite stages. Thus a proof that treats B as zero on that dimension count would miss precisely a direct-sum alternative.

Finally even \(f_i=0\) on every individual head does not force an improvement of order b in (181) by the two lattice actions alone. In the direct product of the standard projected DVR lattices, take the sublattice of tuples with equal residues modulo t. It is generated by the all-ones vector and each \(t\mathbf e_i\) for the coordinate vectors \(\mathbf e_i\). It is stable under Y and the componentwise \(\sigma_i\). All \(t\mathbf e_i\) are allowed eigenvectors of the neutral equations, with zero projection on every individual head. In the horizontal limit \(v/t\) acts trivially here, since \(e_i\to\infty\) and the conductor cost is one. The vectors nevertheless span a space of dimension \(b-1\) on the head. This is an algebraic illustration only and does not realize the Kummer data.

## 38. A mixed place which kills the section on a single relative line

Let the deck group have X order \(3N\), H and Y order d, with N arbitrarily divisible for each fixed d. Consider **one relative line** of §169 on actual points, with \(Y=X^{e a}\) on its free part and \(e-1>d\). In particular \(d\mid e\). All dimension-one statements refer to this rational line over the horizontal cyclotomic field. Its integral free lattice B is free of rank one over the DVR in QC §165. Suppose \(X^N=\zeta^\epsilon\) on the actual points including torsion, and take an X-equivariant section. As before this scalar condition can be provided by a shallow X-only anchor separately. Write T for the full primary torsion, killed by \(\lambda\) and deck-fixed. Assume also a unit active retraction or another argument giving \(e_Y=0\). In fact on one line the X- and Y-equivariant retraction of QC §165 for \(q=1\) gives \(e_Y=0\) for every X-equivariant section: their difference is killed by t, hence by \(v=Y-1\) on that line.

Add a good place with trivial residual Frobenius, with deck data
\[
             I=X^{a'}H,\qquad F=X^d,                          \tag{183}
\]
where we take \(a'=3d\). The two elements commute since \(Y^d=1\). Require \(N\) divisible by \(3d^2\) and the corresponding tame and norm data. The following argument uses just the displayed action and reduction, with no assertion of the arithmetic supply of this place.


The reduction of every actual point at this place is killed by \(\lambda\), since \(I^{N/a'}=X^N\) and inertia is trivial on the good reduction. As the old Frobenius is trivial on that reduction, both I and F fix the reduction. Extend the linear coordinates of T to its ambient residual space, giving a simultaneous I,F-invariant retraction \(\rho\) on the actual points. Put \(\phi=\rho s\) where s denotes the section. The errors then satisfy
\[
             t^d \phi=0,\qquad (I-1)\phi=e_I=X^{a'}e_H .
\]
On the dual line the action of \(H-1\) raises the t-valuation by at least \(e-1\), including when the rational eigenframe gives a fractional projected ideal. This follows by expanding \((XY-1)^\alpha\) for all integral \(\alpha\), as in §169.1. The first equation puts \(\phi\) in \(t^{N-d}\), and \(I-1=t^{a'}+X^{a'}(H-1)\) kills this entire space modulo \(\lambda\). Thus \(e_H=0\) on the selected single line. This argument does not directly apply to the sum lattice.

For the genuine residual cocycle, assuming the norm term vanishes, tame commutation gives
\[
                 t^d p(I)=(X^{a'}H-1)p(F).
\]
Consequently \(p(I)=0\) on the projected head, imposing ordinary **unramified** at (183), rather than ordinary pure. The norm term is zero, for instance for cardinality one modulo \(3N\), by the norm on the cyclic group generated by I, using \(I^{N/a'}=X^N\).

This condition costs \(hT\). In the cyclic h-field E the relative inertia is \(I^d=X^{a'd}\), with valuation \(a'd\), strictly larger than the Frobenius valuation d, so the residual primitive comparison there is unramified as well. At the archimedean-conjugate pair there is no change of signed index. Thus even replacing the ordinary comparison by one with only \(xT\) admissible would fail to supply odd primitive parity on its own. A new parity source, a count of additional lines on each switched place, or another obstruction to the remaining row is required. In particular the projected calculation may be used to eliminate B in (182) only after rechecking the changed ordinary local condition.


## 39. Two growing abelian characters and a mixed tame relation

A partial alternative for [scalar_h3 §96](scalar_h3.md). Use the same notation X, U, V, but make both U and V have a high primitive order r, taking both primitive characters independently, with both X-relative orientations for U and V. Use one fixed X orientation. Take \(b=\varphi(r)\). Assume the requisite rational lines actually occur for all \(b^2\) pairs. Work with the first head S of dimension \(b^2\) after the full X comparison. Write \(a=U-1,\ b'=V-1\), hereafter using \(c'=b'\) only as a coordinate, not as an involution. The following calculations use one-dimensional torsion \(T=kT_0\).

Use good active places \(I=X,\ F=U\) and \(I=X,\ F=V\) with trivial residual old Frobenius. The section of §96 may be chosen X,U-equivariant. Its remaining error is represented by
\[
        \widehat e_V=(\lambda/t)\widehat B,\qquad
        B\in b'S,\qquad a B=0,\qquad
        C=(a\widehat B/t)\bmod t .
\]
Indeed apply the active calculation separately at the two places, redoing it at the second place after normalizing at the first. For \(g=X^kU^iV^j\) choose \([j]_V\widehat e_V\). The V-period is harmless since \([r]_V=0\) integrally. On S the raw residual p has defect
\[
 p(gg')-p(g)-g p(g')=
        T_0\left(k B+[i]_U C\right)V^j[j']_V.                 \tag{184}
\]
This follows on expanding \(X^kU^i-1=(X^k-1)U^i+U^i-1\) before division and using \(aB=0\).

For \(r\to\infty\), suppose the allowable old first space relaxed at the bounded active and mixed positions has uniformly bounded dimension. Assume the other raw p conditions of §96, including the pure passive and ordinary split conditions. Then the minimal number of generators of S over \(R=k[[a,b']]\) is bounded. Indeed (184) costs at most two directions on its head and the other directions give independent upper restrictions. In particular the inverse limit along stabilized finite presentations has positive rank over R. To verify this, present all S with a fixed number of generators and stabilize the kernel modulo each power of \(\mathfrak m=(a,b')\). If the limiting quotient were torsion, one nonzero series f would kill every generator. Lift the corresponding relations to the finite presentations through a fixed precision greater than their determinant order, giving an annihilator of bounded order at every late stage. But
\[
       a^b S=(b')^b S=0
\]
by the two primitive cyclotomic polynomials, and the colength of \((a^b,(b')^b,f)\) is \(O(b)\) for any f of bounded order. For instance count standard monomials modulo the initial monomial of f in the \(b\)-by-\(b\) square, using a local degree order. This contradicts dimension \(b^2\).

Project to the torsion-free quotient L of the limiting module. One can use L modulo any fixed \(\mathfrak m\)-power already at late finite stages. Then \(B=0\), and both active inertia readings vanish in L since their a- or \(b'\)-multiples vanish. These statements only use stabilization of the operators and the indicated readings and are available on each finite quotient. The upper readings continue to generate L modulo every fixed power.

At an extra good mixed place \(I=U,F=V\) with trivial residual old Frobenius, the tame equation gives
\[
                   b' p_I-a p_F=T_0 C .                       \tag{185}
\]
This uses residue cardinality one modulo r, hence the full primitive norm, and the same lifts as (184). In particular \(C\in\mathfrak m S\). Take a linear coordinate \(\pi\) with \(\pi T_0=1\). The corrected cochain
\[
           p^\sharp(g)=p(g)-T_0
             \bigl([j]_V\,\pi p_F+V^j[i]_U\,\pi p_I\bigr)
                                                                  \tag{186}
\]
is genuine on L. Indeed the subtracted term has defect \(T_0 [i]_U V^j[j']_V (b'\,\pi p_I-a\,\pi p_F)\), exactly (184) after (185) and \(B=0\). Use (186) throughout. Both periods vanish. The correction preserves upper restriction and vanishes on the active inertia and passive normalized Frobenius. At a mixed place, \(p^\sharp_I=a D,\ p^\sharp_F=b'D\) for a vector D in the old space tensored with the reflexive hull of L, by (185) after correction and coprimality of a and \(b'\). It is not proved that D lies in L.

The remaining integrality problem matters. On the reflexive hull the corrected class is locally strict at the mixed positions modulo the maximal ideal. But the image L may be contained in that maximal ideal times its hull. The first derivatives in such a presentation have mixed readings \((D,0)\) and \((0,D)\) in the normalized frames. Reciprocity would test their mutual pairing. With both characters anti under the exterior sign, the Frobenius exponent of V on the conjugate mixed place changes sign if the U inertia generator is kept fixed. For a single signed vector the two self-contributions then cancel. Thus the existence of a second growing axis and the explicit correction (186) alone do not prove a strict upper bound.
