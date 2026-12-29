> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 5–170*

## 1. The derivative and the ordinary lift selected by the ideal

Write \(R=O[[t]]\), \(\mathfrak m=(\lambda,t)\), \(k=O/\lambda\) and \(I\subset R\) for the finite-colength ideal. Assume the \(t\)-torsion of \(I/\lambda I\) is killed by \(t\). Write \(Z\) for the full cochain. At each active place normalize \(a(F_v)=0\), put \(a_v=a(I_v)\) and retain
\[
 Z(F_v)=\lambda f_v Q_v,\qquad Z(I_v)=t U_v(t)Q_v,\qquad
 U_v(0)=a_v,\quad f_v\in\operatorname{GL}(\mathcal T),\quad a_v\in O^\times .
\]
Here \(a\) in the deformation denotes the exponent of \(1+t\). In residual formulas it denotes its first reduction. Let \(S_o\) be the ordinary first space, \(V\) its strict subspace at the active sites, \(aT\) the scalar torsion and \(\tau T\) the ordinary torsion. Use the strict detector and pure hypotheses of §136 there, and assume \(B\) from [e8-parity (291)](e8-parity.md) perfect on \(S_o/(V+\tau T)\).

Use the two bases of §135, writing \(D=I/tI=O u_0\oplus\bigoplus_{i>0}(O/\lambda^{n_i})u_i\), with the same letters for lifts. Set \(t v_i=\lambda^{n_i}u_i\) for \(i>0\). The \(\bar v_i\) for \(i>0\) span the torsion in \(I/\lambda I\) and extend by \(v_0\) to a basis of \(E=I/\mathfrak m I\). Denote by \(\mathcal V=E^\vee\) the space of heads, identified with their residual classes via \(Z\). Write \(w_i\) for the \(v\)-dual basis and
\[
 e=w_0=\eta,\qquad T_0 r=\sum_{n_i=1}r(u_i)w_i,\qquad T_0 e=0 .
\]
The identifications and the exact last two assertions are (136.1)–(136.4). In particular \(e(u_i)=0\) for \(n_i=1\). Assume the exact first mark \(\eta\) has an ordinary second lift \(\eta_2\).

### 1.1. Matching a horizontal derivative to a vertical lift

Take an \(O\)-linear \(\psi:I\to k\) with \(\psi(tg)=e(g)\) for \(g\in I\). This exists by projecting \(I/\lambda I\) to its free \(k[[t]]\)-quotient and reading its linear coefficient after normalizing the generator. Any two such \(\psi\) differ by a row \(r\in\mathcal V\).

There is an \(O\)-linear \(\alpha:D\to O/\lambda^2\), reducing to \(e\), with
\[
                 \alpha(\lambda q)=\lambda\psi(tq)
                       \qquad(q\in J:=(I:\mathfrak m)).             \tag{1}
\]
Indeed \(J/I\) has basis \(q_i=v_i/\lambda\bmod I\) for \(i>0\). Multiplication by \(\lambda\) identifies this quotient with \((I/\lambda I)[t]\), since \(tg\in\lambda I\) implies \(g\in\lambda R\) by coprimality. Also \(t q_i=\lambda^{n_i-1}u_i\), so \(e(tJ)=0\) and \(e(\lambda J)=0\). Thus \(\psi(tq)\) kills \(\mathfrak mJ\) as a functional of \(q\). An arbitrary lift \(\alpha_0\) exists by the vanishing of \(e\) on factors of length one. The difference in (1) vanishes on \(I\) and takes values in \(\lambda O/\lambda^2\). It can be corrected by \(\lambda\) times a row of \(E^\vee\) since the \(\bar v_i\), \(i>0\), are independent in \(E\).

Set \(X=\psi Z\), \(A=\alpha Z\). In compatible cocycle frames, \(A\) is a relaxed ordinary lift of \(\eta\) through two digits and \(dX=-a\cup\eta\). Their active readings obey
\[
         X(I_v)=a_v f_v^{-1} A(F_v)/\lambda \pmod{\lambda}.        \tag{2}
\]
This follows componentwise from (1) because the entries of \(Q_v\) lie in \(J\). The \(t^2 Q_v\) term in \(X(I_v)\) vanishes by \(e(tJ)=0\). The other old conditions pass as in the cited sections. For example at a split control both projections are \(O\)-linear on a coefficientwise Kummer cocycle. All calculations on limiting cochains mean fixed projections, with any needed extra precision first, on a common sufficiently late member.

Define the head
\[
 b=\sum_{n_i=2} e(u_i)w_i+
                \sum_{n_i=1}\big(\alpha(u_i)/\lambda\bmod\lambda\big)w_i .
                                                                    \tag{3}
\]
The second summand is essential. By (135.1) or by applying \(\alpha\) to \(tq_i\),
\[
              A(I_v)=\lambda a_v f_v^{-1} b(F_v)\pmod{\lambda^2}.
\]
Ordinary reciprocity with the relaxed first difference \((A-\eta_2)/\lambda\) gives \(B(b,S_o)=0\). Here on a relaxed first argument \(B\) uses the normalized Frobenius only. Replacing \(\psi\) by \(\psi+r\) permits replacing \(\alpha\) by \(\alpha+\lambda T_0r\), by (1) on the \(q_i\), and changes \(b\) by \(T_0^2r\). Thus we may arrange that \(b\) belongs to the generalized kernel of \(T_0\), removing its entire invertible component. By §136.2 there is a decomposition
\[
                      b=w+a s+\tau s',\qquad w\in V,\ s,s'\in T .
\]
In particular \(A^o=A-\lambda a s'\) is ordinary, with unchanged active Frobenius readings. There is an ordinary first class
\[
                    z=(A^o-\eta_2)/\lambda\in S_o.                \tag{4}
\]
At the level of classes a division ambiguity by an ordinary torsion Kummer is harmless. One can first choose identical residual cocycles. This construction uses the moving control with \(a=0\) and the same ordinary comparison off the active sites as in §136.

### 1.2. What the height actually annihilates

For **every** old ordinary first test \(v\) the two conclusions are
\[
     H_a(v,A^o)=0,\qquad
     H_a(v,\eta_2)+\epsilon B(v,z)=0,\quad \epsilon\in k^\times .  \tag{5}
\]
Normalize \(\epsilon\) by the change-of-lift convention of [xu_reciprocity §128](xu_reciprocity.md). Indeed take a primitive \(d h=\eta\cup v\), with the same order and cochain convention as [e8-affine §98.2](e8-affine.md). Reciprocity on \(X\cup v-a\cup h\) gives the first vanishing by (2). Off the active places the contributions vanish by the usual split, ordinary and unramified conditions, keeping the ramification of the primitives protected. Only inertia of \(X\) enters at these sites. In particular changing \(\psi\) as above causes no loss of this comparison. Changing the second lift by (4) gives the second identity. Equivalently, (5) prescribes the entire image of \(z\) in \(S_o/(V+\tau T)\) via the nonsingular \(B\).

For strict tests \(v\in V\) the other comparison is
\[
         C_x(w,v)=-c_v(\eta_2)-C_o(z,v).                          \tag{6}
\]
Here \(c_v\) uses the supplied second lift and the obstruction to the next ordinary digit. To see this, lift \(\alpha(u_i)\) arbitrarily through \(\lambda^3\) and prescribe \(tg\mapsto\lambda^2 b(g)\) for \(g\in I\). This gives an \(O\)-linear map on \(I\) to \(O/\lambda^3\). The presentation relations \(t v_i=\lambda^{n_i}u_i\) hold precisely by (3), and their positive \(t\)-multiples vanish on both sides. These relations generate by reduction modulo \(t\), \(t\)-injectivity and Nakayama. The cochain pushout gives \(C_2^r(A,v)+C_x^r(b,v)=0\). The contributions of \(a s'\) in the ordinary correction and \(\tau s'\) in \(b\) cancel by (136.3), and \(a s\) is in the scalar radical. This gives (6).

In particular if \(P\) is the genuine augmentation, the equality \(B(P,\mathcal V)=0\) from §135.2 or (95.2) does **not** imply \(H_a(P,\eta_2)=0\). The class \(z\) need not belong to the head space even after passage to the visible quotient. The next section checks this ambiguity on an explicit formal presentation.


## 2. A nonzero independent marked entry at a genuine endpoint

Extend the five-coordinate formal test of [exchange_split §76.2](../alternative-endpoints/exchange_split.md). This is an algebraic compatibility calculation. No arithmetic realization of the coordinates is claimed. Use a scalar parameter odd under inversion, for example \((x-x^{-1})/2\) in place of \(x-1\). It is a change by a unit with unchanged first coefficient. Continue to call it \(t\). Take \(m\ge2\) **even**, \(h\in O^\times\) fixed by conjugation, and the skew presentation over \(R[1/\lambda]\)
\[
 \lambda^m\eta\wedge y+t U\wedge y+\lambda U\wedge V_*
          +(t/\lambda)P\wedge V_*+t h\eta\wedge P.               \tag{7}
\]
Use signs \(+\) on \(\eta,P\) and \(-\) on \(y,U,V_*\), so every term has common negative sign. Regard \(k\eta+kU+ky\) as the strict space. The old first form has just \(C_o(U,V_*)=1\), the old terminal entry is \(c_y^{(m)}=1\), and the genuine space is \(kP\). The strict first scalar form has \(C_x(U,y)=1\). The symmetric pole form on the visible quotient has \(B(P,V_*)=B(V_*,P)=1\), with both diagonal entries zero. In the skew presentation the opposite-sign pole entries have opposite signs. This amounts to reversing one sign in the test argument relative to the symmetric convention.

The kernel of (7) in the coordinate order \((\eta,y,U,V_*,P)\) is generated over the fraction field by
\[
                   (t^2,-h\lambda^2 t,-\lambda^m t,
                                    h\lambda t^2,\lambda^{m+2}).
\]
For instance the \(P\) row forces \(V_*=\lambda h\eta\), and the \(y,U'\) equations (with \(U'=V_*\)) give \(U=-\lambda^m\eta/t\) and \(P=-\lambda^2 U/t\). Direct substitution verifies the other two rows. The displayed vector is primitive in codimension one, by its first and last entries. The coefficient ideal and both elementary lists are
\[
 I=(u_1=t^2,\ u_2=\lambda^2t,\ u_0=\lambda^{m+2}),
 \qquad t u_2=\lambda^2u_1,\qquad t u_0=\lambda^m u_2 .
\]
Thus \(n_1=2,\ n_2=m,\ v_0=u_1,\ v_1=u_2,\ v_2=u_0\), and \(T_0=0\). The three heads are
\[
       \eta,\qquad w_1=-\bar h y-[m=2]U,\qquad w_2=P .
\]
They are independent, \(B\) vanishes between any two of them and against genuine tests, and the visible projection consists only of \(kP\). They can all be taken ordinary at first level. Both \(C_o\) on strict versus ordinary heads and \(C_x\) on strict heads vanish as in (95.4). The second cyclic row is \(-h y-\lambda^{m-2}U\) through \(m\) digits. Its ordinary obstruction at length \(m-1\) pairs by \(-1\) against \(V_*\) and zero against the other coordinates, agreeing up to the common sign with \(B(P,-)\) in (135.2). The first cyclic row is ordinary through two digits.

Take the supplied second lift to be the uncorrected coordinate \(\eta_2=\eta\) and the test convention \(H_a(P,\eta_2)=\bar h\), \(H_a(v,\eta_2+\lambda z)=H_a(v,\eta_2)-B(v,z)\) on positive tests. Reading the \(u_1\)-coordinate gives
\[
       A^o=\eta+\lambda h V_*,\qquad z=\bar h V_*,\qquad
       H_a(P,A^o)=\bar h-B(P,\bar h V_*)=0.
\]
On all other tests the height of this corrected lift is zero as well. The correction is exactly the omitted ordinary partner. It is outside the span of the heads modulo the strict space. For (6), \(b=w_1\), so
\[
        C_x(b,U)=\bar h=-C_o(z,U),\qquad
        C_x(b,y)=-[m=2]=-c_y(\eta_2).
\]
There is no incompatibility even when the independent entry is a unit and \(m=2\). For \(m>2\) this new entry shortens the first finite length from \(m\) in the unperturbed presentation to \(2\), with \(w_1\) now entirely in the \(y\) direction. The exact marked second lift selected by the ideal has changed at the same time. In this example the genuine height against the terminal test \(y\) has no scalar entry of its own. A restriction on the actual correction in (4), beyond the displayed ideal identities, would be needed for the proposed nonvanishing at \(P\) alone.


## 3. Why a full horizontal ideal can already exist at the Selmer level

Here is a structural limitation on the method, conditional on the signed finite-model inputs below. The argument also addresses the restriction independence in this comparison, which does not follow from a formal kernel vector alone.

Take the **shallow** signed data over the old field. Work along a sequence where the horizontal character is multiplicative at each required fixed precision and the old representations and normalized local exponents have simultaneous finite limits. Thus one can use \(R=O[[t]]\) and the scalar action \((1+t)^{a(g)}\) in the limiting notation. At the original active places use unit \(x\)-inertia, normalized \(x(F)=0\), norms tending to one, old residual action trivial and \(\rho(F)-1=\lambda f\) with \(f\) invertible. Use ordinary Kummer conditions at the split controls and at the ordinary moving site, and unramified conditions otherwise. Allow additional good unramified sites for this limiting character and its degree-one cochains. All counts of varying sites are bounded. Suppose:

* The finite signed minimal complexes, comparison morphisms, compact duality and maps to actual cocycles can be retained along a diagonal subsequence, in the precise sense of [e8-affine §§81.1–82](e8-affine.md) and [e8-initial §97](e8-initial.md). In particular the old local models give the actual ordinary conditions through fixed precisions and the degree-one classes inject into the corresponding global cohomology. For the signed product, the pairing between strict and relaxed is perfect with shift three. The pairing induced on the strict complex by its inclusion into relaxed has the usual graded antisymmetry, up to homotopy. This is the signed convention yielding an alternating middle differential. The strict complex here uses zero local complex at **all** original active places, the relaxed complex the full local complexes there.
* On residual horizontal specialization use the self-dual pure condition of zero normalized Frobenius. Its first group with ordinary moving place is \(V+aT\), with scalar radical \(k\eta+aT\) as in §1. Here \(T=M^{G_K}\), \(M=\mathcal T/\lambda\), and \(\eta\) is independent of \(aT\). Assume the signed first pairing and simultaneous finite-model inputs for this pure specialization as well.
* For the restriction assertion, suppose the finite upper fields have unchanged primary torsion \(T\), killed by \(\lambda\). Assume the additive residual characters of the upper group are generated by \(a\), or by \(a,b\) with \(b=h\bmod 3\) and a good site where \(a(I)=0,\ b(I)\ne0\) and the limiting horizontal cochains are unramified. The latter holds for the disappearing horizontal inertia of [scalar_geometric_escape §113.1](scalar_geometric_escape.md), under its stated hypotheses. One can also just use the first alternative for the horizontal cyclic fields.

Under these inputs the **rank-one ideal cochain with saturated restriction rows exists at the formal Selmer level**. No primitive upper point assumption is used. More precisely there is a finite-colength ideal \(I\), with a compatible limiting horizontal cochain \(Z\) in \(\mathcal T\otimes I\) satisfying the local conditions in §1 and giving independent heads on upper restriction modulo saturated coboundaries. The residual torsion in \(I/\lambda I\) is killed by \(t\). The statement concerns this cochain and its finite readings, not a realization of all point lattices, integral transition maps or invariant tensors on growing metacyclic prefixes. The extra good site in the second restriction alternative matters to the proof.

### 3.1. Existence of a generic line

Denote the limiting strict and relaxed complexes over \(R\) by \(\mathscr S,\mathscr R\). In the triangle comparing them the local quotient at a shallow active place is the Koszul complex for \(\lambda f,tU\) on the Tate module, where \(U(0)\) is a unit. Indeed the tame norm and actions give the commuting presentation to every fixed precision as in e8-affine §82. The two displacements are the indicated matrices and \(tU\) is scalar. Thus after inverting \(t\) this quotient is acyclic. In particular
\[
                 \mathscr S_{(\lambda)}\simeq\mathscr R_{(\lambda)}
\]
over the DVR \(R_{(\lambda)}\), and the induced signed pairing is perfect there. Over its residue field \(k((t))\) one can equivalently use the pure complex. For this, on the \(\lambda=0\) specialization the active local pure complex is the two-term complex with differential \(tU\), also acyclic after inversion of \(t\).

In the minimal pure complex over \(k[[t]]\), write \(d=\dim(V+aT)\), \(\tau=\dim T\). The ranks in degrees zero through three are \(\tau,d,d,\tau\). Boundary columns have linear part \(t aT\), of rank \(\tau\) by inertia, and the alternating middle map has linear part \(t C_x\) of rank \(d-\tau-1\). Over \(k((t))\) the middle rank is exactly \(d-\tau-1\). It cannot increase since it is even and the preceding columns are in its kernel. Thus the only nonzero cohomologies after this inversion are one-dimensional in degrees one and two.

Cancel residual units over the DVR \(R_{(\lambda)}\). The resulting minimal complex consists of a single map between two rank-one terms with a perfect signed pairing. The graded antisymmetrization using \(1/2\) is still perfect, as one sees after reduction. The map is therefore alternating in dual bases and is zero. This proves generic rank one over the fraction field of \(R\). This argument retains the signed hypothesis on the **induced** pairing, rather than deducing parity from abstract duality of two different complexes.

### 3.2. Choosing global and active coordinates

Take a nonzero generic class, clear denominators, and reconstruct integral global cocycle readings. Use a bounded generator tuple for degree-one cocycles as in [scalar_h3 §63.3](scalar_h3.md), passing to convergent coordinates. One can use generators over the residual splitting field of the relevant maximal pro-three quotient and a bounded number of coset lifts. A crossed cocycle with these finite coefficients on the residual kernel, together with its linear action, has image in a three-group. Hence its full tuple is determined by those readings. The generator bound is the bounded first-cohomology input of that section. The tuple cannot be a generic global coboundary. If so, after clearing a denominator it would be a global coboundary at every fixed precision on sufficiently late members. Injectivity of degree-one Selmer classes into global cohomology and compactness of the finite free comparison matrices would give a boundary in the original generic complex.

Write \(d_{\!a}\) for the twisted global coboundary on a zero-cochain. There are two successive normalizations.

1. Choose a complement to \(T\) in \(M\) and lift it and \(T\) to complementary summands of \(\mathcal T\). On the generator tuple impose the vanishing of a list \(L\) of linear functionals inducing an isomorphism on the residual coboundaries from the complement. This is possible by their independence. The corresponding matrix over \(R\) is invertible by reduction. Subtract a global coboundary from the lifted complement to achieve this normalization.
2. At one shallow active site \(p\), the tame equation gives the unique vector \(Q_p\) with the two local readings of §1. Indeed the equation is \(tU_p Z(F_p)=\lambda f_p Z(I_p)\) and \(t,\lambda\) are coprime. Here use the integral tuple before the final division. A change by \(d_{\!a}y\) changes \(Q_p\) by \(y\) in common Tate frames. Take a projection \(\pi_T:\mathcal T\to\widetilde T\) along the chosen complement, for the lift \(\widetilde T\) of \(T\). We can also impose \(\pi_T Q_p=0\). In fact an arbitrary change by a vector in \(\widetilde T\otimes R\) is corrected uniquely by a vector of the complement to keep the first normalization. This correction has zero projection to \(\widetilde T\) and vanishes residually on the generator tuple for a residual invariant vector. Hence the second normalization is available while keeping the first.

Local frames here are fixed by the embeddings giving the generator evaluations. All subtractions can be made through arbitrary fixed precision, with their limiting entries as above. For instance the linear map on generator tuples defining a twisted coboundary, the \(F_p,I_p\) evaluation maps and the finite linear projections can be kept in the diagonal subsequence. No choices of compatible global generators on different number fields are needed.

### 3.3. Removing divisors and passing to ideal coefficients

Divide the resulting nonzero tuple by the greatest common divisor \(g\) of its entries in the two-dimensional regular local ring \(R\). The new tuple generates a finite-colength ideal \(I\), allowing \(I=R\). Indeed no height-one prime contains it. The global linear normalization is preserved. The same division works on each \(Q_v\), since both \(\lambda Q_v\) and \(tQ_v\) are divisible by \(g\) and the two parameters are coprime. In particular the normalization on \(Q_p\) persists.

Here are precision details for the division when the ramification list varies. For a target ambient precision \(n\), choose \(l\) with \(g^{-1}(\mathfrak m^l)\subset\mathfrak m^n\), where the inverse image refers to multiplication by \(g\). This follows from compactness and injectivity. Use stabilized tuples through \(l\). Each relation word for the relevant Galois quotient gives a linear condition on the tuple. Multiplying the value of that condition on the divided tuple by \(g\) gives zero through \(l\), so the condition holds through \(n\) simultaneously for every relation. Equivalently use the free profinite generators with the action and the tuple as a map into the finite semidirect product, and apply the same argument to its kernel relations. Unramified conditions pass in the same way. For an ideal precision \(I/\mathfrak m^j I\), first take \(n\) so large that \(I\cap\mathfrak m^n\subset\mathfrak m^j I\). All cochain values of the divided tuple land in \(I\) at that precision, since the generator tuple does. These two deepenings justify the use of the divided tuple in the varying families.

At the fixed split controls take compatible limits of local restrictions. Integral Kummer conditions on a single Tate lattice have torsion-free quotient in integral first cohomology. Taking products of \(O\) coordinates as in e8-affine §93.2 shows that multiplication by \(g\) is injective on the quotient with \(R\) coefficients. Indeed on the torsion-free, finite free single-coordinate quotient this is just multiplication on copies of \(R\). Thus division preserves the condition. Likewise the inclusion \(I\to R\) is injective on these quotients, so one gets the condition with \(I\) coefficients. At the moving site the same argument works, or one cancels the scalar directly in the ordinary integral moving ratio. At the active sites there is no condition on the cochain beyond its cocycle relation, which gives the two readings of §1. For cochain entries valued in \(I\) the resulting \(Q_v\) need only be in \((I:\mathfrak m)\).

### 3.4. Why the first restriction rows are saturated

Let \(\chi\in(I/\mathfrak m I)^\vee\), and suppose the residual cocycle \(\chi Z\) restricts to zero modulo saturated coboundaries over the upper field. A saturated integral coboundary is the differential of a rational Tate vector whose residue modulo the integral Tate lattice is a fixed torsion point. Thus the corresponding residual class differs from zero at most by an old torsion Kummer on restriction. Subtract it and apply inflation–restriction. The residual kernel is \(\operatorname{Hom}(G,T)\), since the upper torsion is unchanged. Accordingly on the old field the first class has form
\[
                          \tau v+a s+b u
\]
for \(v,s,u\in T\), omitting the last term for the cyclic alternative. In the other alternative the indicated extra good inertia forces \(u=0\), since the other terms and the recovered horizontal cochain are unramified there.

At \(p\) the normalization \(\pi_T Q_p=0\) kills both \(\pi_T f_p^{-1}Z(F_p)\) and \(\pi_T Z(I_p)\) identically, hence also on this head. The displayed form gives respectively \(v\) and \(a_p s\), so \(v=s=0\). Residual coboundaries have zero readings at that site. The head is now a global coboundary, so the first normalization forces its entire tuple to be zero. Since the tuple generates \(I\), this implies \(\chi=0\). These tests are simultaneous for the finite-dimensional head space through the requisite precision. Equivalently the restricted coordinate maps annihilating saturated coboundaries span the dual of the head space. Lifting such maps over \(O\) uses that the saturated sublattice is a direct summand in a finite free evaluation module. One may take a full generator tuple on the finite-index subgroup for this argument, without a uniform bound on the number of generators of that subgroup.

Finally a two-digit projection of \(I/\lambda I\) has first row in the radical of \(C_x\) modulo scalar torsion. Indeed its first normalized Frobenius vanishes by the tame equation and its second obstruction pairs with the strict tests as in §136.1. The free summand already supplies one such row and upper restriction excludes two independent ones. Hence every torsion summand has length one. The prior calculation of §§1–2 applies to this formal ideal when the additional nonsingularity and second-lift hypotheses hold.

This argument explains why adjusting a finite number of horizontal mixed heights, while retaining these self-dual and first-rank inputs, cannot exclude **every formal horizontal ideal** of the indicated kind. It leaves open a restriction specifically using an upstairs point or the noncommuting action before the fixed-prefix limit. In the second restriction alternative the additional site is essential to this version of the argument. The existence proof alone does not prove persistence of primitive upper points after adding it.
