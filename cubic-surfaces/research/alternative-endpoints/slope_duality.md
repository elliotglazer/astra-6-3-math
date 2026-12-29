> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 1866–2233*

## 21. Structure forced on the support at the endpoint

Here is a conditional way to go past the finite error of §20. I keep the unit markers and the toric x pair. In (20.6) take the equality case
\[
             \ell_O(\lambda D)\le \mu(\mu+1)/2.              \tag{21.1}
\]
I use this as an upper-bound hypothesis, independently of how it is supplied. One candidate source is discussed below. Retain \(s=2\mu+2\), \(f\) of that distinguished degree, and the conclusions of §20. The finite error in (20.6) need not vanish for the argument.

### 21.1. Computing the kernel of N, including its index at the closed point

Assume M is \(t\lambda\)-injective and
\[
             M[N]\longrightarrow I
\]
is injective with nonzero image J. This last property, for example, follows if the image is generically nonzero, its kernel vanishes at all height-one horizontal primes except possibly \(t,\lambda\), and the kernel is killed by some power of \(t\lambda\). At a selected crossing the simple local cyclic model has no N-fixed vector in its N-ideal, provided the characteristic relation modulo N has nonzero residual factor after removing one N in the localized domain. The global injectivity requirement is a statement about all support. Use only the elementary consequence
\[
                            J\subseteq fR .
\]
It follows on applying the projection to \(M_2\), since \(n_2\) there has kernel \(fR\).

By (20.6) and (21.1), \(\lambda D\to\lambda D_2\) is an isomorphism, and
\[
 (\lambda D_2)[\lambda]= k[t]\,t z,\qquad t^{\mu+1}z=0
                    \text{ in }D_2,\qquad t^\mu z\ne0 .       \tag{21.2}
\]
In fact equality holds for every socle dimension used in (20.6). The first socle has dimension \(\mu\) and contains \(tz,\ldots,t^\mu z\), and \(t^{\mu+1}z\in\lambda^{\mu+1}D_2=0\). The t-primary part of \(D[\lambda]\) is exactly \((\lambda D)[\lambda]\), since \(\bar D\) is t-free and \(\lambda D\) is finite.

There is a natural exact sequence
\[
 0\longrightarrow J/\lambda J\longrightarrow
   \ker(N:\bar M\to\bar M)\xrightarrow{\partial}
              D[\lambda]\longrightarrow0,\qquad
             \partial(\bar m)=Nm/\lambda\bmod NM .             \tag{21.3}
\]
This is the reduction sequence for N on M, using \(\lambda\)-injectivity and \(U[\lambda]=D[\lambda]\). On composing the right map with the projection to \(D_2[\lambda]\) one gets exactly
\[
                   n_2(\pi m)/\lambda\bmod n_2 I,
\]
where \(\pi:M\to I\) is the projection. For \(x\in\ker N\cap N\bar M\), this value vanishes. Moreover \(\partial x\) is t-torsion provided
\[
         \ker N\cap N\bar M\ \text{vanishes after inverting t}. \tag{21.4}
\]
This is part of the simultaneous shallow transfer input if \(\bar M[1/t]\) is the transferred module with \(N=0\). Thus \(\partial x=0\) by (21.2).

Put \(L=\operatorname{im}(\ker N\to\bar U)\), a finite free \(k[[t]]\)-module. Equation (21.3) now gives
\[
                  0\to J'\to L\to D[\lambda]\to0,
       \qquad J'=\operatorname{im}(J/\lambda J\to\bar U).
\]
The t-torsion of \(J/\lambda J\) maps to zero in \(J'\). Conversely its kernel is t-torsion if the reduction of J in \(R/\lambda\) is nonzero. Assume this last nonvanishing, as at a split horizontal fixed line with unit projection at the completed \(\lambda\) prime. Thus \(J'\) is free cyclic, and by (21.2) it has a generator
\[
                         j'=t^\mu l_0                  \tag{21.5}
\]
where \(l_0\) is primitive in L. The class \(\partial l_0\) maps to a unit multiple of \(tz\) in (21.2), with the unit in \(k[[t]]\). Under the projection \(L\to\bar I\), its free coefficient therefore has order exactly 2. Indeed modulo the image of \(\bar f\), this projection equals that same unit multiple of \(t\pi\bar w\), by the connecting identification in §20.3. The free coefficient of \(\bar f\) has order \(\mu+2>2\). Hence the image of \(j'\) has order \(\mu+2\) relative to \(\bar g_0\), and order \(2\mu+2\) as a series in \(R/\lambda\). Since \(J\subseteq fR\), some element of J is f times a unit. This proves
\[
                  \boxed{M[N]\simeq J=fR.}                    \tag{21.6}
\]
In particular (21.3) shows \(\ker N\cap N\bar M=0\). The equality of (21.6) in the actual coefficient ring, not merely at height one, is essential here.

### 21.2. Consequence for any further horizontal torsion

Write \(P=N\bar M\). Then N is injective on P. If \(N\bar M[1/t]=0\), finite generation over \(k[[t,N]]\) gives \(t^dP=0\) for some fixed d. Thus P is a finite free module over \(k[[N]]\). It follows that either \(N\bar M=0\), or there exists a quotient of \(\bar M\) isomorphic to \(k[[N]]\) with t acting as zero. Indeed apply the surjection \(\bar M\to P\) and project \(P/tP\) onto its nonzero free part over \(k[[N]]\), which exists by nilpotence of t after inverting N. This conclusion does not require the order d to be one. Equivalently, if \(\bar M/(t)\) is known to be finite dimensional, then
\[
                           N\bar M=0 .                        \tag{21.7}
\]
No assumption that \(\bar U\) embeds back in \(\bar M\) has been used.


### 21.3. Why (21.7) contradicts the unit norm

Assume (21.7) and retain the full horizontal comparison on \(\bar M\), with the same local hypotheses as (20.3). Then \(\bar M=\bar U\) is t-free. One can divide N by \(\lambda\) on M, obtaining an integral endomorphism V. The section \(c_h\in N\bar M\) vanishes, so use zero section lifts. With ordinary normalization of w the residual moving Frobenius minus ordinary ratio times w is a unit times \(\bar V\bar w\). On the markers the residual inertias are \(\bar a_l\bar D_l^{-1}\bar V\bar Y(F_l)\). The signed toric components are zero since they are killed by t. The full comparison of (20.3) against the inverse old free horizontal row now gives
\[
                         t\,\bar V l=0\quad\text{in }\bar M ,
\]
where \(l\) is the moving unit times \(\bar w\) plus the sum of the contractions of \(\bar Y(F_l)\) with the transported \(\bar a_l\bar D_l^{-1},\bar V_l(t)\) from that comparison. The endomorphism \(\bar V\) is on coefficient coordinates throughout. Thus the free coefficient of \(\pi l\) in \(\bar I\) is the free coefficient of \(\mathcal C(t)\pi\bar w\), of order one. Terms from \(\bar g_i,\ i>0\), are torsion.

But \(\bar V l=0\) by t-injectivity. By (21.3) this says that \(\partial l\) maps to zero in \(\bar D\). Therefore \(\partial l\in(\lambda D)[\lambda]\). By (21.2) its projection corresponds to a multiple of \(tz\), and hence the free coefficient of \(\pi l\) has order at least two. This is a contradiction.

Taken together, §§21.1–3 give the following alternative under their stated hypotheses. At equality in the support bound, the entire limit admits a quotient \(k[[N]]\) modulo \((t,\lambda)\). A bounded-length h test on this quotient alone would suffice. This statement includes the case of an unbounded t-nilpotent thickness occurring before one reaches the limit.

### 21.4. The h cochain in the remaining alternative

On M use a lift \(v'\) with \(c_h=\overline{Nv'}\), and let \(\mathbf H=\widetilde H_0\) denote the old torsion lift. Then
\[
                  Y^\#=(N X_\lambda-d_{\rho XH}
                                      (\mathbf H N v'))/\lambda
\]
is an integral cocycle. Indeed \(tc_h=0\) and \(c_x=0\), so its numerator reduces to zero on the full chart by the scalar section identity. More explicitly, modulo \(\lambda\) it differs from \(N\bar Y\) by
\[
             - F_T(g) X_g H_g c_h
             - H_0\, S_{a_g}(x)\,\bar k_h,\qquad
                         k_h=tNv'/\lambda ,
\]
using the section lift \(Nv'\) in Y. In the quotient \(k[[N]]\) of §21.2, all three terms are divisible by N. For the last term this uses the first comparison of §20.2. Divide the image by N to get a cocycle \(\mathscr Y\) with genuine upper restriction readings spanning \(k[[N]]\).

At a unit marker its Frobenius vanishes, since the reduced tame equation for \(Y^\#\) gives \(((1+N)^{a_l}-1)\bar Y^\#(F_l)=0\). At the moving place the inertia vanishes by the reduced moving equation and injectivity of N. At the toric x pair the resulting cochain can have both component inertia and an étale Frobenius correction. In particular the term
\[
                     -A(g)(\bar k_h/N)|_{N=0}
\]
can change the measured étale Frobenius on the first row. Thus an h test imposing the old Kummer condition at S, without first justifying it for \(\mathscr Y\), would be insufficient. The calculation does give the actual h cochain and its marker condition without imposing the old Kummer condition there.


## 22. Two strict tests at the endpoint

This is a conditional exclusion of the h quotient in §21, including its t-thickness, after modifying the marker readings. It uses one strict test of each sign in addition to the old free class and A. The modified old table and the angular response condition are substantive hypotheses. A final subsection discusses the smallest table. No simultaneous arithmetic realization is asserted.

### 22.1. Assumptions

Change the first conditions of §20 as follows. Use \(c(t)=-t\) by using the signed parameter \((x-x^{-1})/2\) in linear or graded statements. The two choices of uniformizer differ by a unit and give the same \(t\)-filtrations. Keep the full horizontal, toric, moving, marker and upper-restriction hypotheses of §§20–21 on the compact module and all indicated quotients, with these specifications.

1. Let \(W\) have dimension \(2\mu+3,\ \mu\ge2\), and use \(A,B,F_T,\eta,F,C_x\) of §20. In particular B is the **actual** invariant scalar, ramified at the new markers. Require \(C_x(B,\eta)\ne0\). The evaluation on W at all m marker Frobenius coordinates now has kernel
\[
                      kA+k\eta+k Z_++k Z_- ,
\]
where \(Z_\pm\) have the indicated cohomological signs, lie in \(W^0=\ker F\), and have zero étale Frobenius at S. Assume the evaluations against all marker inertias have the corresponding dual rank. Require the two tests strict at all new markers and on the moving line. In particular the h comparison against \(Z_+\) is allowed at S even if the other input has component inertia. Use
\[
 \begin{gathered}
    C_x(B,Z_\pm)=0,\qquad C_x(Z_+,A)=C_x(Z_+,\eta)=0,\\
    C_h(A,Z_+)=C_h(B,Z_+)=0,\qquad
                         C_h(Z_-,Z_+)\ne0 .                  \tag{22.1}
 \end{gathered}
\]
Here \(C_h(B,Z_+)=0\) is the scalar self-cup comparison, and \(C_h(A,Z_+)=0\) follows from the mixed identity with B under the usual comparisons. Assume as usual \(C_x\) pairs like signs.

2. In the enlarged first space allowing marker and moving inertias, require that the simultaneous kernel of **marker Frobenius and moving inertia** be
\[
                        kA+kB+k\eta+kZ_++kZ_- .             \tag{22.2}
\]
The S condition in this space is unramified, as before. Keep the hypotheses on \(I,f\) of §20.3, including the independence of the singleton readings modulo the column \((\bar D_l H_0)_l\). Require that \(C_x(Z_+,-),C_x(Z_-,-)\) restrict independently to the low first classes of I. The \(\eta\) coefficient of each functional is zero. Keep the full norm comparison (20.3) with a unit norm. Assume the ordinary comparison of §22.2 below, or directly the finite support conclusion (22.4).

3. Assume the whole transfer conditions (20.1) and the assumptions on \(M[N]\) and (21.4) of §21.1, including the nonzero reduction of J in \(R/\lambda\). Use \(N\bar M[1/t]=0\). Write U, D as in §20. Require the following regularity at t of the horizontal response. Over \(k((t))\) the generic reduced horizontal cochain on \(\bar U\), after the scalar correction by a multiple of B with the horizontal factors, has marker inertias that are **integral power series combinations** of its marker Frobenii and moving inertia. The correction changes the marker inertia vector by a common scalar times the inertia vector of B and does not change the given Frobenii or the moving inertia. The exact condition used is
\[
  \bar Y(I_{\rm mark})=P(t)\bar Y(F_{\rm mark})+Q(t)\bar w+
                            I_{\rm mark}(B) l
               \quad\text{in }\bar U[1/t]                    \tag{22.3}
\]
for integral matrices \(P,Q\) and \(l\in\bar U[1/t]\). For example this follows from a graph \(F_{\rm mark}=M_0 I_{\rm mark}+g w\) with \(M_0^{-1}, M_0^{-1}g\) integral on the corrected cochain. In the geometric-sum gauge the residual error \(k_h\) in \(\bar U\) belongs to \(t\bar U\) by the first test. Over \(k((t))\) one may subtract the corresponding scalar primitive divided by t. Condition (22.3) is on the actual response to these readings.

The claims in §§22.3–5 are an algebraic contradiction from these assumptions. In particular an extra h-primary assumption about arbitrary second cochains at S is not needed.

### 22.2. The ordinary upper comparison, including one possible extra digit

Here is one sufficient condition replacing (21.1), also useful when \(I\ne\mathfrak m^\mu\). Use the minimal relaxed and strict models as in e8-affine §86.3, writing the relaxed terms as
\[
           R\xrightarrow{\Delta}R^a\xrightarrow{B_0}R^{a-1}
\]
and the strict model as the transpose complex. Assume \(\Delta\) generates the ideal \(\mathfrak m=(\lambda,t)\) on entries, \(a-1=2\mu+2\), rank \(B_0=a-2\), and the primitive kernel wedge and strict generator satisfy
\[
 \ker B_0^\top=R v,\qquad
             \ker B_0=R\Delta\oplus R C v .
\]
Here C is the comparison matrix. It suffices for the wedge of the two displayed columns to be primitive at every height-one prime. This gives equality of the kernel by expressing an arbitrary element over the fraction field, then using integrality of both coefficients at every height-one prime. Assume the entries of v belong to I, and the values of \(r C v\) for \(r\Delta=0\) generate I. Equivalently it suffices to have that property on the ordinary restriction rows. Use the strict comparison on \(\lambda U\) of the cochain \(X_\lambda\), with its values spanning \(\lambda U\) on these restriction rows and horizontal projection \(\lambda v\), up to a unit. In the strict-to-relaxed comparison the rows factor through C. These conditions require a full comparison through finite modules, not merely one after inverting \(\lambda\).

For this use of strict at S, the toric calculation on U is made on \(\lambda Y\). Since \(p\in N\bar M\), take a lift \(\widetilde p\in NM\). The relative representative on M has inertia measured by \(\widetilde p\) and étale Frobenius measured by \((X(F_S)-1)\widetilde p/\lambda\). Multiplication by \(\lambda\) makes both vanish on U. Corrections of this representative by \(\lambda\) times local primitives are in \(\lambda U\). Assume the genuine toric comparison of §18 for this step. The section term vanishes on U by \(v_{\rm sec}\in NM\), and the marker and moving comparisons on \(\lambda U\) follow immediately from the tame equations before projection. All remaining local comparisons are as in §20.

Then \(\lambda U\) is a quotient of \(G=\operatorname{coker} B_0\) by the strict cocycle equation. The induced map \(G\to I\) uses the row \(v^\top\), with \(I\) identified with \(\lambda I\). Call its kernel T. The module T is finite if \(B_0\) has rank \(a-2\) at every height-one prime, which we now require. Its O-length dual as an R-module is
\[
                T^\vee=\operatorname{Ext}^2_R(T,R)
                                  \simeq k\oplus R/I.
\]
Indeed by projective dimension one of I, \(\operatorname{Ext}^2_R(G,R)\) gives the displayed dual. Use the free resolution of G with last syzygies \(\Delta,Cv\). The matrix with these two rows transposed has image \(\mathfrak m\oplus I\), by the hypotheses on \(\Delta,Cv\) and the values on \(\ker\Delta^\top\). Here the finite-length duality used is the usual duality over a two-dimensional regular local ring. It can also be obtained by taking large powers of \(t,\lambda\) killing all the finite modules and using the perfect top-coefficient pairing on the quotient by those powers.

The quotient \(G\to\lambda U\) is proper. Modulo \(\mathfrak m\), every functional on \(\lambda U\) gives a first cocycle in \(W^0\) with étale Frobenius zero at S. On restriction it is detected by the spanning readings. Thus the first dimension is at most \(2\mu+1\), since \(A\in W^0\) has nonzero étale reading. The minimal G has first dimension \(2\mu+2\). It follows that \(\lambda D\) is a proper quotient of T.

Assume \(t^{\mu-1}\mathfrak m\subset I\). The second-chart argument (20.2)–(20.3) gives \(t^{\mu-1}\lambda D_2\ne0\), since \(tz\in\lambda D_2\). Under duality
\[
               (\lambda D_2)^\vee\subseteq(\lambda D)^\vee
                                     \subsetneq k\oplus R/I .
\]
A vector not killed by \(t^{\mu-1}\) must have unit second coordinate, since \(\mu\ge2\). The cyclic submodule it generates projects onto \(R/I\), and the only strictly larger submodule is the full direct sum. We have proved
\[
       \boxed{\lambda D\xrightarrow{\sim}\lambda D_2,\qquad
                         (\lambda D)^\vee\simeq R/I .}         \tag{22.4}
\]
In particular (21.2) holds without (21.1). Indeed the \(\lambda\)-socle here is cyclic of t-length \(\mu\), by dualizing \(R/(\lambda,I)\), and \(tz\) is a generator by (20.2).


### 22.3. The two finite classes on \(\bar U\)

Use the initial section with \(c_x=0\) and choose \(v'=v'_{\rm sec}\) lifting the invariant correction so \(v_{\rm sec}=Nv'\). As in §20.2, the full A test gives zero toric component on \(\bar U\), and testing against \(\eta\) shows \(k_h=tNv'/\lambda\) vanishes on every first row. These rows are cocycles. The dimension count now gives
\[
                \dim\bar U/t\bar U\le m+3
\]
because the W evaluation rank is \(w_0-4\) in place of \(w_0-2\).

For each \(Z=Z_+,Z_-\), the functional \(\psi\mapsto C_x(Y_\psi,Z)\) on first rows is represented by an element \(\gamma_Z\in\bar U/t\bar U\). It lifts to an element killed by t in \(\bar U\). Indeed if \(\psi=\Psi t\) is a first row, the two-digit x obstruction gives
\[
                        C_x(Y_\psi,Z)=0.
\]
The test Z is strict, and the section term involves \(C_x(B,Z)=0\). This is exactly the criterion for a vector modulo t to lift to the t-socle, as one sees on each \(k[[t]]\) summand. By the assumption on the low classes, their two images in \(\bar I/t\bar I\) are independent. Together with \(\operatorname{rank}\bar U=m+1\), this proves
\[
  \bar U\simeq k[[t]]^{m+1}\oplus\Gamma,\quad
          \Gamma=k\gamma_++k\gamma_-,\quad
       \Gamma\hookrightarrow\bar I_{\rm tor},\quad
                           \bar D\text{ t-free}.              \tag{22.5}
\]
In this identification the two lifts are unique, and have the signs indicated. The argument uses the full U before passing to any finite crossing chart.

The proof of §21.1 applies with the following detail. Write \(L=\operatorname{im}(\ker N\to\bar U)\). The kernel of this map is killed by \(\partial\) for the same reason as in (21.3), since (22.4) holds and \(\bar D\) is t-free. For any t-torsion vector in L, its image by \(\partial\) is therefore defined and t-torsion. Its further image on \(D_2[\lambda]\) corresponds, modulo the image of \(\bar f\), to a multiple of \(t\pi\bar w\), by (21.2). Yet the projection of the vector in \(\bar I\) has zero free part. The nonzero elements in that cyclic submodule all have nonzero free part modulo the free component of \(\bar f\), by the orders \(2,\ldots,\mu+1\). Thus the projection to \(\bar I\) belongs to \(k[[t]]\bar f\) and has zero free part, so is zero. This implies the vector is zero by (22.5). Consequently L is free, and \(\Gamma\cap L=0\). Equations (21.5)–(21.6) now apply verbatim.

Use
\[
    Q=\bar M/\ker N\simeq N\bar M,\qquad Q_0=Q/NQ=\bar U/L .
\]
In particular Q is finite free over \(k[[N]]\), t is nilpotent there, and \(\Gamma\hookrightarrow Q_0\). Write \(v_*\) for the class of \(v'\) in Q. Since \(tc_h=0\), one has \(tv_*=0\). This vector is negative in cohomological signs, with signed lifts understood. The moving inertia vanishes on Q. The marker Frobenii of Y on Q are exactly
\[
                     \bar Y(F_l)=\bar D_l H_0\,v_* .          \tag{22.6}
\]
Indeed the reduction of \(D_l X_\lambda(I_l)=N S_{a_l}(1+N)Y(F_l)\) gives this equation after passing to the quotient by the kernel of N, since \(S_{a_l}\) is a unit. This also explains why \(Y\) need not be an ordinary h-cochain on Q.

### 22.4. No third horizontal digit on \(Q_0\)

First, in (22.3) l belongs to the image of \(\bar U\) in its localization. All other entries do, and some coordinate of \(I_{\rm mark}(B)\) is a unit. Thus we can lift that equation on \(\bar U\) with errors in \(\Gamma\). As \(t\Gamma=0\), (22.6) implies on \(Q_0\)
\[
                   t\bar Y(I_{\rm mark})=
                              I_{\rm mark}(B)\,t l .          \tag{22.7}
\]
In particular on every functional of the form \(\Psi t\) the marker inertia is a scalar multiple of the entire B inertia, with the same scalar for all slots. Its local contribution against every W test sums to zero by reciprocity with B. Here require the old pure, graph and split comparisons between B and W at all other places, including the good complement at the moving place. At S, h splits.

For a functional \(\Psi\) killing \(t^3Q_0\), put \(\psi=\Psi t^2\). Its cochain is a first class with marker inertia in the B direction and zero moving inertia. Subtract the corresponding multiple of B to obtain \(Y'\in W\). Its marker Frobenii vanish by (22.6) and \(tv_*=0\). Thus \(Y'\) is in the W evaluation kernel, on which F vanishes. Apply the two-digit comparison on \(\Psi t,\psi\). The upper marker terms cancel by (22.7). In the lower row one has
\[
       C_x(Y',-)=d\, C_x(B,-)\qquad\text{on W}               \tag{22.8}
\]
for a scalar d accounting for both the subtraction of B and the section term. Thus testing on \(\eta\) gives \(d=0\) by \(F(Y')=0\). This puts \(Y'\in kA\), killing \(\psi\) by restriction.

Consequently \(t^2 Q_0=t^3 Q_0\), and nilpotence yields
\[
                              t^2 Q_0=0.                      \tag{22.9}
\]
The marker Frobenius test on this row is important, as (22.7) alone does not test moving Frobenius.

On every positive first row of \(Q_0\) the Frobenii (22.6) vanish by sign. Equations (22.1)–(22.2) now give \(C_x(Y_\psi,Z_+)=0\): modulo A and B the positive class lies in \(k\eta+kZ_+\), and \(C_x\) is alternating. On negative rows this vanishing follows from the sign of \(C_x\). Hence the nonzero class \(\gamma_+\) of (22.5) lies in \(tQ_0\).

### 22.5. A nilpotent operator and a nonzero mixed pairing

The last calculation gives the contradiction. All rows here are rows on the signed cohomological coefficients. By (22.9) and N-injectivity the operator
\[
                             D_* =t^2/N
\]
is integral on Q. It preserves signs, commutes with t and N, and is nilpotent since t is nilpotent on Q. Also \(D_*v_*=0\).

The positive vector \(\gamma_+\in tQ_0\) is nonzero. Choose a positive functional \(\Psi_+\) on \(Q_0\) detecting it and set \(\psi=\Psi_+t\), a nonzero negative first row by (22.9). Since \(tv_*=0\), this row kills \(v_*\). By (22.2) and (22.6), every negative first row killing \(v_*\) has class in \(kZ_-+kA\) modulo B. Restriction is injective modulo the two scalars, so these rows form exactly the line \(k\psi\), and \(\psi\) has nonzero \(Z_-\) coefficient. The line is stable under precomposition by \(D_*\), since \(D_*v_*=0\). Nilpotence implies \(\psi D_*=0\).

Choose a functional \(\Phi\) on \(Q/N^2Q\) with \(\Phi N=\psi\). This is possible by freeness. Then
\[
               (\Phi t)N=0,\qquad
                (\Phi t)t=\psi D_*=0 .
\]
Thus \(\Phi t\) is a first row, and \(\Phi t(\gamma_+)=0\) by \(\gamma_+\in tQ_0\). The mixed first comparison on \(\Phi\) against \(Z_+\) is
\[
          0=\pm C_x(Y_{\Phi t},Z_+)
                 \ \pm C_h(Y_\psi,Z_+) .                     \tag{22.10}
\]
In detail the functional kills \((t,N)^2\), so these are the two action terms. The first projections kill \(k_h,c_h\), and \(\Phi c_h=\psi v_*=0\). The remaining section term is a scalar times \(C_x(B,Z_+)=0\). The marker and moving tests are strict, and at S the test is unramified with zero measured étale Frobenius. In particular a component inertia on the upper row gives zero there. These are the full two-direction primary comparisons, not comparisons on a second cocycle obtained by assuming a pure h lift.

The first term of (22.10) is \(\Phi t(\gamma_+)=0\). The second is nonzero by (22.1) and the nonzero \(Z_-\) coefficient of \(\psi\). This is the desired contradiction. In particular the proof works even if the t-action on the residual free h module has nonzero nilpotent thickness.


### 22.6. A small target and its unresolved arithmetic

A possible smallest target for the residual table has \(\mu=2,\ I=(t^2,\lambda t,\lambda^3)\) in signed parameters. Its free generator has positive cohomological sign and the two singletons positive, negative, respectively. The upper support calculation uses \(t\mathfrak m\subset I\). Use W of dimension seven with signed decomposition
\[
       W^+=\langle \eta,F^\prime,Y_1,Z_+\rangle,\qquad
       W^-=\langle A,Y_2,Z_-\rangle .
\]
Take \(C_x\) pairing \(\eta,F^\prime\), \(Y_i,Z_{\pm}\) in their respective signs, with no other entries except their negatives. Take \(\eta,Y_1,Y_2\) as low classes. The intended marker readings detect \(F^\prime,Y_1,Y_2\) modulo the column \((\bar D_l H_0)_l\), with the other four classes strict. In particular the polar part coming from the alternating form on \(W^0/(kA+k\eta)\) has zero compression on these marker readings. This is a reason to try a regular response at zero. It does not establish the regular invertible constant term.

At the level of signed dimension counts the enlarged first space in (22.2) would have \(m/2+3\) positive and \(m/2+2\) negative dimensions before removing A and B. Indeed positive inertia is tested by the one negative reading and negative inertia by the two independent positive readings, including the moving one in their span. After removing A and B, the desired kernel has two positive and one negative dimensions. This leaves \(m/2\) of each for the image in marker Frobenius and moving inertia. The single missing negative output is consistent with the relation from the actual B. These counts are only compatibility checks.

Several inputs remain substantial. They include the seven-dimensional or a larger suitable first table, the strict/relaxed ordinary comparison with primitive wedge and actual restriction rows, the changed h and x first pairings with the strict slots, and the full shallow transfer with (22.2)–(22.3) and unit norm. In particular one cannot deduce the independent action of an h perturbation on \(C_h(Z_-,Z_+)\) just from the ability to vary old mobile pairs if its arithmetic construction changes the new marker conditions. The calculation of §§22.1–5 is a conditional exclusion, not a proof of these inputs or of general termination.


## 23. What survives with hidden residual branches

The assumption \(N\bar M[1/t]=0\) of §§21–22 is stronger than completing at \((\lambda,N)\). In particular branch_purity §8.2 alone does not supply it. Here is a sharper version of §22 that requires only the latter completion for transfer and identifies the remaining possible support.

### 23.1. A slope forced on a free h-module

Retain §22 except discard \(N\bar M[1/t]=0\), keeping the completed transfer. That transfer suffices for (21.4). Indeed \(\ker N\cap N\bar M\) is killed by N, and is a finite \(k[[t]]\)-module. Its localization at the generic point of this line vanishes by flat base change to the completed transfer, on whose reduction N acts by zero. The same argument shows \(Q_0\) is finite dimensional over k, since
\[
                Q_0=N\bar M/N^2\bar M
\]
and N is zero on the completed reduction. Thus Q is finite over \(k[[N]]\). For this last assertion choose lifts of a k-basis of \(Q_0\) and expand recursively in N. The successive remainders tend to zero in the closed-point topology. The proof through (21.6) and (22.5) is unchanged, so Q is free over \(k[[N]]\). The endomorphism t on Q is topologically nilpotent. It need not be nilpotent.

The use of nilpotence in (22.9) requires only nilpotence on \(Q_0\), which holds. The operator \(D_*=t^2/N\) is therefore still defined. On the negative first line \(k\psi\) of §22.5 one has
\[
                          \psi D_*=d\,\psi,\qquad d\in k^\times .
                                                                  \tag{23.1}
\]
Indeed the line remains stable. If the scalar were zero then (22.10) would apply with exactly the same contradiction. In particular the displayed eigenvalue is nonzero. This is a necessary support condition, without a no-hidden-branch assumption.

### 23.2. Reciprocal support from height-one data

Write \(A_0=R[[N]]\), assume the compact M is torsion over \(A_0\), and use its characteristic element with height-one multiplicities. Put \(P=NM\). The map \(M[N]\to U\) is injective since its composite with I is injective. Consequently
\[
 P[N]=0,\quad
 P/NP\simeq U/\operatorname{im}(M[N]),\quad
 \operatorname{char}_{A_0}M\sim N g,\quad
                       g=\operatorname{char}_{A_0}P .
\]
The last equality uses (21.6) and \(P\simeq M/M[N]\). In particular N does not divide g. Specialization gives
\[
                         g(t,0)\sim \lambda^m f.              \tag{23.2}
\]
In fact the quotient of U by this image is an extension of \(I/fR\) by D, and (20.1) gives the order m at \((\lambda)\). At all other height-one primes D is zero. As \(P[N]=0\), specialization is exact at the level of characteristic elements. To see this last assertion one can localize at \((N,\pi)\) for each horizontal prime \(\pi\). On finite-length modules the kernel and cokernel of N have equal length, and on a height-one cyclic factor distinct from N the difference is the order of its restriction at \(\pi\). A prime filtration and additivity give the assertion. The same argument applies to reduction modulo \(\lambda\) below.

Assume that f is a product of distinct selected primes and the localized hypotheses of §8 hold through every order at each such prime for this same g. Require also the completed transfer at \((\lambda,N)\) to have characteristic polynomial reciprocal in H. It suffices to know reciprocity after injection into the Gauss field, with the characteristic coefficients of that same transfer and their inverse coefficients represented by the comparison Laurent series. Invariance of a nonsingular matrix gives the reciprocal property by similarity to the inverse transpose.

Then
\[
                           g(t,N)\sim g(t,H^{-1}-1) .          \tag{23.3}
\]
Here and below \(\sim\) denotes equality of principal ideals. At each \((\pi,N)\) for \(\pi\mid f\), §8.1 gives equality of those ideals in the completed local ring, by all orders and closedness. The same equality at \((\lambda,N)\) follows from the reciprocal transfer by the determinant presentation over the completed DVR in the horizontal variable. These statements descend to the localizations by faithful flatness. Each irreducible factor of g belongs to one of these primes, because its value at \(N=0\) is a nonunit divisor of (23.2). The same holds after inversion of H. Thus the height-one factors with multiplicities agree globally, proving (23.3).

Since \(\lambda\) is injective on M, reduction gives
\[
       \bar g\ \sim\ N^m\det(t-\mathcal T(N)),                 \tag{23.4}
\]
where \(\mathcal T(N)\) represents t on Q in its free \(k[[N]]\) basis. Indeed \(0\to N\bar M\to\bar M\to\bar U\to0\) is exact, \(\bar U\) has characteristic \(N^{m+1}\) by (22.5), and Q has the indicated determinant presentation. The monic polynomial in (23.4) reduces modulo N to a pure t-power. Thus under (23.3) its polynomial coefficients agree exactly after the substitution \(N\mapsto H^{-1}-1\), by distinguished division.


### 23.3. The complete nonzero spectrum of \(t^2/N\)

Under (23.3), exactly two nonzero eigenvalues occur on \(D_*\bmod N\), namely d and \(-d\). Each has multiplicity two. Here the spectrum is counted over an algebraic closure of k, and multiplicity means algebraic multiplicity.

To prove this, use (23.4). The characteristic coefficients of \(t^2\) on Q are polynomial expressions in those of t, and hence are unchanged under the same substitution. Write \(a_j(N)\) for the coefficient of characteristic degree j of \(D_*\), so the corresponding coefficient of \(t^2\) is \(N^j a_j(N)\). Substitution and cancellation gives \(a_j(0)=(-1)^j a_j(0)\). Thus nonzero eigenvalues come in opposite pairs.

On a nonzero primary part of \(D_*\bmod N\) the square-zero map \(t:Q_0\to Q_0\) has all blocks of length two. To verify this, lift a vector x killed by t to \(\widetilde x\) in Q. Then
\[
                        D_*x=t(t\widetilde x/N)\bmod N .
\]
Hence the kernel of t on the nonzero primary part equals its image there, by invertibility of \(D_*\) and projection to that part. Every such length-two block has opposite signs at its two ends. In particular a negative first row detects a block with negative leading class, and a positive first row detects one with positive leading class. The negative first rows in nonzero primary parts together have dimension one, by (23.1) and \(D_*v_*=0\).

For positive first rows the following bound gives the other half. Denote by \(E_+\) the positive first row space of \(Q_0\). It embeds on restriction into \(k\eta+k Z_+\) by (22.2), so has dimension at most two. If two of its dimensions occur on nonzero primary parts, the two corresponding blocks have negative terminal vectors. The block for (23.1) has a positive terminal vector. This is at most three length-two blocks altogether, or at most six dimensions on nonzero primary parts. Opposite pairing and even multiplicity on each primary part force the total to be divisible by four. Since one part already exists, the total is four and the pair must be exactly \(d,-d\). The second block has positive first class. In particular the multiplicities on each of the nonzero primary parts are two, as claimed.

Thus a further obstruction would only need to exclude the two opposite residual branches of degree two in t. More precisely the characteristic polynomial in (23.4) has over \(k[[N]]\) two factors of the form
\[
       t^2-N d_1(N),\qquad t^2-N d_2(N),
                  \quad d_1(0)=d,\quad d_2(0)=-d .            \tag{23.5}
\]
Indeed the unit primary parts lift as direct summands over \(k[[N]]\) by coprime factorization, preserving signs and commuting with t. Each summand has one generator of each sign, t interchanges the signs, and its square is scalar. The other summand has \((t^2/N)\bmod N\) nilpotent. Equations (23.4) and (23.5) do not imply that either of these branches is visible at the completed \((\lambda,N)\) comparison.

### 23.4. Total residual length in the small table

For the following count put \(U'=\bar U/\Gamma,\ D^s=\ker(U'\to\bar I/\bar I_{\rm tor})\). These are free \(k[[t]]\)-modules of ranks \(m+1,m\). The image of \(\bar D\) in \(D^s\) has index length \(\mu-2\). Indeed \(\bar D\) injects by (22.5) and the quotient is the torsion in \(\bar I\) modulo \(\pi\Gamma\). From (21.3) the reduction of \(\partial\) gives a map \(L\to\bar D\). Its image has index \(\mu\): the quotient is \(\lambda D/\lambda^2D\) via multiplication by \(\lambda\), and (22.4) gives that length. The kernel is the saturated rank-one submodule \(k[[t]]l_0\) of (21.5), with projection to \(U'/D^s\) of index 2. The map thus induces an isomorphism over \(k((t))\) on \(D^s\). Let e be the t-order of this last determinant, computed in a fixed basis of \(D^s\) on both sides. Equivalently this is the determinant on the nonzero quotient for \((N/\lambda)\bmod\lambda\) in the completed transfer. Then
\[
        \ell Q_0=2+\ell(U'/L)=2\mu+2-e .                     \tag{23.6}
\]
Indeed \(L\cap D^s\) has image in \(D^s\) of index
\[
             (\mu-2)+\mu+\ell\big(\pi_{\rm free}L/
                                      \pi_{\rm free}(k[[t]]l_0)\big).
\]
Subtract e for the index of \(L\cap D^s\) itself, add the index of \(\pi_{\rm free}L\), and then add \(\ell\Gamma=2\).

For \(\mu=2,e=0\), (23.5) therefore leaves just two dimensions. If \(v_*\ne0\) then one has \(tv_*=0\), so t actually has square zero on those remaining dimensions. Indeed its characteristic polynomial on them is even by the sign and has constant term zero, giving the claim by Cayley–Hamilton. Nonvanishing of \(v_*\) is not needed for (23.1)–(23.6).

The residual hidden factors in (23.5), rather than an unspecified large vertical divisor, are the current unresolved outcome under these hypotheses. In particular, using the completed transfer to assert (21.7) or nilpotence of \(t^2/N\) would lose the possibility of these factors.


## 24. Status and limits of the auxiliary tower argument

The strongest implication in this log is conditional. Under the ordinary strict comparison of §22.2, the finite support error is exactly the dual of \(R/I\), even for the shifted ideal of §22.6. The saturation in (21.6) follows without assuming an isomorphism from a localization back to the integral module. Under the additional paired strict tests in §22, the h quotient cannot be nilpotent in the horizontal variable. With the weaker completed transfer one instead gets (23.1), and with the height-one reciprocal input one gets (23.5). These are different conclusions.

In particular, neither the absence of the extra factors in (23.5) nor the entire old arithmetic table in §22 has been established. At the prime \((\lambda,N)\), t is invertible and a factor with initial shape \(t^2-dN\) is already a unit. The calculation on that completion therefore cannot exclude such a factor. The same problem occurs if one tries to read a second x lift by evaluating the \(N\)-difference on \(M_2\) alone. A functional with prescribed precomposition by N need not descend to the quotient by \(\ker N\) on the full module. The possible correction factors through U and can affect its second x digit. Also a new h-toric component with unit invariant Frobenius changes the horizontal relative comparison. The étale reading after division can contain the connecting image of a difference of components. Its vanishing cannot be imposed as an old local condition without an additional argument.

I therefore do not use these tower alternatives to justify a surface theorem. The subsequent hyperplane audit is independent of them.
