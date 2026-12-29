> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 5988–6306*

## 97. Three simultaneous cubic slopes over one primitive horizontal order

Here is an integral refinement of the abelian variant. It identifies the last possible elementary divisor and explains why an earlier proposed strictness deduction at that divisor is unjustified. The conditions on the first groups and their horizontal series are explicit hypotheses. Arithmetic_actuator §60 treats the quadratic variation required below.

### 97.1. Hypotheses and normalizations

Use the setting of §96 without U. For this calculation take one old torsion generator \(T\), and choose \(\pi=\zeta-1\) so the first coefficient of \(\zeta^j\) is \(j\bmod3\). The tower is a product of X of order \(3N\), \(N\ge 9\) a power of three, and V of order three. Retain one primitive X orientation and **all three** V orientations including the trivial one. As in §96 use point lines over the horizontal cyclotomic field, with saturated preimage including the old torsion and dual O-lattice D. Assume exactly the old torsion over the tower. Index the three rational lines so that V acts on D by \(\zeta^\epsilon,\ \epsilon=0,1,-1\), and take \(R=\mathcal O_X\) on that dual. This is a DVR with \(t=X-1,\ t^N\sim\pi\), residue field \(k=\mathbf F_3\). Use \(M=D/\pi D\) for the finite free \(k[t]/t^N\)-module of rank three.

Assume disjoint good horizontal and cubic positions with normalized tower Frobenius one. At the former the inertia is a generator of X and old Frobenius is the identity through \(\pi^3\). At the latter the inertia is a generator of V and
\[
       \rho(F_i)=1+\pi f_i\bmod\pi^2,\qquad f_i\text{ invertible}.
\]
Write \(v_i=v(I_i)\), and \(\kappa\) for the old first Kummer of T. At the old sensitive positions both characters split. Impose ordinary conditions elsewhere.

Let \(W_\epsilon\) denote the first comparison with pure horizontal condition, and with the following cubic conditions, written in the original physical coordinates and common local frames,
\[
                   I_i=\epsilon v_i f_i^{-1}F_i .
                                                               \tag{S97.1}
\]
All three are linear. The \(x\)-deformation over \(k[t]/t^\ell\) uses the same conditions since X is split at these positions. Assume
\[
  \operatorname{rad} C_x(W_\epsilon)
       =\langle xT,\kappa+\epsilon vT\rangle.                    \tag{S97.2}
\]
Here \(x\) denotes both a horizontal exponent modulo \(3N\) and its residual additive character. The two classes in (S97.2) restrict to zero modulo old torsion Kummers on the upper field. The dimension form of the argument only needs the first obstruction kernel as displayed.

Suppose there are actual horizontal series K and b through \(t^{N+1}\), where K has physical coefficients, b scalar coefficients, both with the horizontal action, satisfying
\[
   K(0)=\kappa,\qquad b(0)=v,\qquad
   K(F_i)=f_iT,\ K(I_i)=0,\qquad b(F_i)=0,\ b(I_i)=v_i.
                                                               \tag{S97.3}
\]
Use pure conditions at the horizontal places, and the indicated ordinary conditions, with b locally zero at the old controls. Then \(K+\epsilon bT\) belongs to the full horizontal deformation of \(W_\epsilon\).

### 97.2. The section and the projected comparison

Take the V-equivariant section by reducing at any one cubic position. Indeed the rational primary group of the residue field is killed by \(\pi\) and T injects. The argument of §96 gives a retraction there since V is inertia. Thus \(e_V=0\). Put \(w=V-1\), choose \(e\in D\) lifting the X-error \(e_X\in M\), and put \(z=w e/\pi\in D\). Integrality follows from \(w e_X=0\). Use the hats
\(\widehat e_g=[x(g)]_X e\), with geometric sum notation. This is independent of the exponent representative, as \([3N]_X=0\) on D. For the raw cochain p of §96 the exact formula modulo \(\pi\) is
\[
 \begin{split}
     p(gh)-p(g)-X^{x(g)} V^{v(g)}\rho(g)p(h)
       &=X^{x(g)}[x(h)]_X
             \left(\kappa(g)\otimes e+
                          T\otimes[v(g)]_V z\right).
 \end{split}                                                    \tag{S97.4}
\]
For the first term one uses \(V e=e\bmod\pi\), and for the second the difference of the hats divided by \(\pi\).

At every horizontal position \(p(F)=0\) in M. In fact for primitive X the relation for the reduction of the section gives t times that reduction in T, so \(\pi\) times the reduction lies in T. Hence it is annihilated by \(\pi^2\). The old displacement divisible by \(\pi^3\) makes its first Kummer zero, and F has no section error. At the cubic positions let \(\eta_i\in M_0\otimes M\) be the reductions of the section, expressed in the residual Tate frame. Then
\[
        w\eta_i=0,\quad p(F_i)=f_i\eta_i,\quad
        p(I_i)=[v_i]_V w\widehat\eta_i/\pi\bmod\pi               \tag{S97.5}
\]
in compatible local division frames. For general global divisions the formula has the addition of \((V^{v_i}-1)C_i\) on the last reading. Its projection to every rational line modulo \(\pi\) is zero. This last error should be kept when using the integral basis of D. At old controls \(p\) is ordinary because all section errors there are zero.

For each rational line use the R-basis on its projection of D, whose dual corresponds to the saturated pure point line. Denote coordinates on that projection by the corresponding subscript \(\epsilon\). Each \(e_\epsilon\) is a unit. Otherwise alter the section on that pure line alone by a T-valued map to remove the X-error, since \(e_\epsilon\in tM_\epsilon\). This preserves V equivariance, because V acts trivially on the residual pure line. The genuine first Kummer then has a two-letter x deformation in \(W_\epsilon\), by the same local calculations. Its upper restriction is nonzero modulo old torsion Kummers by saturation of the pure line. This contradicts (S97.2).

Normalize these three coordinate bases by \(e_\epsilon=1\). Projection of (S97.4) and multiplication by t now give a genuine horizontal cocycle through \(t^{N+1}\)
\[
     K_\epsilon^{\rm act}(g)=X^{x(g)}
       \big(\kappa(g)+\epsilon v(g)T\big)-t\,p_\epsilon(g).
                                                               \tag{S97.6}
\]
Here the coefficient \(X^{x(g)}\) and the geometric sums are read in \(k[t]/t^{N+1}\). They are defined there because \(N+1<3N\). The correction has exactly the same differential as the first term, and all the local conditions follow from (S97.5), including (S97.1). This proof is stronger by one t digit than merely applying the genuine Kummer to the actual t-multiple of the line. It uses the exact geometric-sum formula, not a coefficient homomorphism from \(R\) to \(k[t]/t^{N+1}\).

Modulo \(t^N\), \(K_\epsilon^{\rm act}\) is \(q_\epsilon(t)(K+\epsilon bT)\) up to ordinary boundaries and the scalar lift \([x(g)]_X T\), with \(q_\epsilon(0)=1\). This follows by leading-coefficient subtraction using (S97.2) each time there are two digits left.
 The scalar lift and ordinary boundaries have zero readings on these cubic positions. At the very last digit a first class of \(W_\epsilon\) is allowed, without a lift. In particular
\[
        f_i^{-1}p_\epsilon(F_i)=a_\epsilon T
                   \pmod {t^{N-1}},
       \qquad
        p_\epsilon(I_i)=\epsilon v_i a_\epsilon T
                    \pmod {t^{N-1}},\qquad
        a_\epsilon=(1-q_\epsilon)/t.
                                                               \tag{S97.7}
\]
The same scalar occurs at every i for a fixed orientation. There is no general equality in (S97.7) modulo \(t^N\).

### 97.3. The elementary divisor

In the three rational coordinates write \(r_\epsilon=(\zeta^\epsilon-1)/\pi\). Then \(e=(1)_\epsilon\), \(z=(r_\epsilon)_\epsilon\), \(z^2=(r_\epsilon^2)_\epsilon\), with the square taken coordinatewise. The full coordinate lattice is free on these three vectors by the Vandermonde determinant. It contains D and \(D\supset Re+Rz\). Also \(\pi z^2=w z\in D\). Thus
\[
       D=Re+Rz+R g,\qquad
       g=t^m z^2,\qquad 0\le m\le N .
                                                               \tag{S97.8}
\]
This is a consequence of the integral section calculation, with no assumption of freeness over the group ring in the vertical variable. The action is given by
\[
       we=\pi z,\quad wz=(\pi/t^m)g,\quad
       wg=-(3/\pi)t^m z-3g.
\]
In particular modulo \(\pi\), \(w\) has the single possible nonzero entry \(z\mapsto d g\), \(d=\pi/t^m\bmod\pi\), of t-order \(N-m\) when \(m>0\).

Write \(p=p_e e+p_z z+p_g g\). If \(m\le N-2\), then (S97.7) implies that
\[
       p_g(F_i)=f_i T a,\qquad p_g(I_i)=v_i T b_0
                     \pmod {t^{N-1-m}}                         \tag{S97.9}
\]
for two scalars independent of i. Indeed extract the quadratic coefficient in the variable \(\epsilon\in k\) in (S97.7), then divide by \(t^m\). The same analysis works for \(m=0\). By (S97.4), \(p_g\) is a genuine horizontal cocycle through \(t^{N-m}\), with the old and pure horizontal conditions. If \(m\le N-3\), subtract \(b_0 b(t)T\) to kill all cubic inertia through \(t^2\). This places its leading class in \(\operatorname{rad} C_x(W_0)\). The subtraction has leading class a multiple of \(vT\), trivial on upper restriction. The original leading coefficient is nonzero on the upper field modulo old torsion Kummers, by saturation of the whole lattice and the nonzero coefficient functional at \(g\bmod t\). Contradiction. We conclude
\[
                          m\ge N-2.                            \tag{S97.10}
\]

For \(m=N-2\) only the first digit of (S97.9) is known. After subtracting the displayed multiple of \(bT\) and also \(a K\), the first class is strict on all cubic positions. Its horizontal lift may have arbitrary cubic inertia. Thus it is in the radical of the x obstruction restricted to the cubic-strict subspace. If the radical on that subspace has zero restriction to the upper field modulo torsion then \(m=N-2\) is likewise excluded. This extra condition is not implied by (S97.2).

### 97.4. The quadratic obstruction and the two remaining cases

The e and z coordinates satisfy
\[
 \partial_x p_e(g,h)=X^{x(g)}[x(h)]_X\kappa(g),\qquad
 \partial_x p_z(g,h)=X^{x(g)}[x(h)]_X v(g)T,
\]
where \(\partial_x Z(g,h)=Z(gh)-Z(g)-X^{x(g)}\rho(g)Z(h)\). The g-coordinate satisfies
\[
    \partial_x p_g(g_1,g_2)=
     d\,X^{x(g_1)}
       \left(v(g_1)\rho(g_1)p_z(g_2)
       +\binom{v(g_1)}2 [x(g_2)]_X T\right) .                  \tag{S97.11}
\]
The first term in the parenthesis comes from the action on the left of (S97.4) and the second from \([v(g_1)]_V z\) on the right. Define
\[
 c_v=xv-[t]b(t),\qquad
 D_v=v\cup c_v+\binom v2\cup x .
\]
Comparing the three orientations in (S97.6) through \(t^2\) when \(m\ge1\) gives
\[
     p_z(0)=c_v T+a_1\kappa+a_2 vT+a_3 xT+
                        \text{an ordinary boundary}.           \tag{S97.12}
\]
Indeed extract the linear coefficient in \(\epsilon\) of \([t]K_\epsilon^{\rm act}\), using \(q_\epsilon(0)=1\). After summing on the three orientations, all terms from the higher scalar changes and the ordinary gauges are among the displayed corrections. The scalar lift has no nonzero constant coefficient in the change of representative because \(xT\) and \(\kappa+\epsilon vT\) are independent.

For a dual test A strict at the cubic positions, \(C_v(\kappa,A)=0\), use the compact pairing convention of arithmetic_actuator §60. Then the leading coefficient in the parentheses of (S97.11) tests as \(D_v T\) against A. The \(v\cup vT\) term is removed by the binomial primitive, \(v\cup xT\) by \(c_v T\), and ordinary boundaries by exact cup homotopies.
 At cubic positions these homotopies are harmless because the test is strict. At horizontal positions v is zero and the scalar lift has zero Frobenius. Assume the usual split homotopies on the old controls.

If this compact test is nonzero, \(m=N\) is impossible since \(d\) is then a unit and \(p_g(0)\) supplies a correction. At \(m=N-1\), \(d\) has t-order one, so the first class \(p_g(0)\) is genuine and may be ramified at the cubic positions. Against each such strict A the next test now gives
\[
                 C_x\big(p_g(0),A\big)
                 =\pm [t]d\ \langle D_v T,A\rangle .          \tag{S97.13}
\]
Use the relaxed first argument, strict second argument on the cubic positions, with the displayed sign depending on the obstruction convention. There is no reason for \(p_g(0)\) to be strict here. In particular (S97.7) gives **no digit** of (S97.9) in this case, and a witness B with \(C_x(B,A)\ne0\) can absorb the right hand side. Treating \(K_\epsilon^{\rm act}\) as an unrestricted horizontal power series beyond \(t^{N+1}\) would lose precisely this possible term.

### 97.5. Refinements using the actual raw last readings

In the case \(m=N-2\), the second coefficient of the cubic inertia in (S97.9), after subtracting the scalar part, belongs to the sum of the projected last readings of \(W_\epsilon\). More precisely this is obtained by extracting the quadratic coefficient in \(\epsilon\) of the possible terms \(t^N Y_\epsilon\) of (S97.6), then dividing by \(t^{m+1}\). In particular assume the weighted vectors
\[
             \big(v_i f_i^{-1}Y_\epsilon(F_i)\big)_i,
                \qquad Y_\epsilon\in W_\epsilon
\]
are all orthogonal to the Frobenius rows of \(W_0\) in the local reciprocity pairing. Then all the last inertia readings are invisible to every \(W_0\) test.
 Thus \(C_x(W_0)\) kills the corrected first class, ruling out this case by (S97.2) and saturation. This orthogonality is automatic for c-paired cubic slots if the Frobenius arrays in all three groups lie in a single common c-sign space. The reason is \(f_{ci}=-c f_i c^{-1}\), \(v_{ci}=v_i\) in the common inertia convention, so the two local terms cancel. When the three groups have arrays of both signs the extra orthogonality must be imposed separately.

At \(m=N-1\) the same argument bounds the possible inertia of \(p_g(0)\) by those same projected rows, and analogously for the Frobenius. Orthogonality alone still does not give strictness of either. For instance a common retained strict A with a mobile partner B of nonzero cubic Frobenius is compatible at the first linear-algebra level with a last \(Y_\epsilon=B_\epsilon\) on just one of the orientations. Consequently (S97.13) survives this calculation as a genuine remaining condition.

## 98. A residual realization of the penultimate elementary divisor

Under the natural perfectness on the strict test subspace, the remaining case of §97 has a full model over \(k[t]/t^N\). This matters because ruling that case out by checking more horizontal coefficients of the **same** first cocycle does not work. The model concerns residual cochains and the section extension. It does not construct global points or lifts through further ordinary \(\pi\)-digits.

### 98.1. Input on the strict tests

Retain the hypotheses of §97 and \(\beta(T,T)=0\). Write \(S_!\) for the first comparison strict at all cubic positions, pure on X and ordinary at the remaining controls. Write \(S_*\) for the comparison relaxed at the cubic positions and otherwise unchanged. They are dual to one another. Assume
\[
     S_!=\langle xT\rangle\oplus C,\qquad
     C_x|_{C\times C}\ \text{perfect}.                         \tag{S98.1}
\]
For example C may be a mobile symplectic pair. The scalar x lift \([x(g)]_X T\) and its dual lift with \(X^{-1}\) satisfy the strict conditions. Make the usual residual Poitou–Tate hypothesis for the obstruction to an inhomogeneous global lift with prescribed local conditions. Explicitly, a two-cocycle with local primitives (ordinary, pure or zero as specified on the constrained positions) has a global primitive with these local conditions if and only if its obstruction on the dual first space vanishes. This is the first-degree obstruction used to define \(C_x\), and no high-degree vanishing assumption is needed. The lower-level local lift condition used here is coefficientwise at split places. At pure X sites it uses the free inertia value and zero normalized Frobenius.

Assume the compact obstruction for \(D_vT\) on \(C\) is nonzero. The term \(D_v\) and its scalar lift are as in §97.4. For this test no additional pairing \(C_v(\kappa,-)\) occurs, because the constructed cochains have a fixed normalization.

### 98.2. Construction through all N residual digits

Take \(D=Re+Rz+t^{N-1}R z^2\) in the normalized coordinates of (S97.8). Put \(g=t^{N-1}z^2\) and \(d=\pi/t^{N-1}\bmod\pi\), of t-order one. On the dual point lattice choose the extension by T having errors \(e_X=e\bmod\pi,\ e_V=0\). These define a group cocycle because \([3N]_X=0\) and \(we=0\bmod\pi\). Set
\[
 p_e(s)=\frac{X^{x(s)}\kappa(s)-K(s)}t,\qquad
 p_z(s)=\frac{X^{x(s)}v(s)-b(s)}t\,T
                   \quad\bmod t^N.                            \tag{S98.2}
\]
The divisions are available by the extra digit in (S97.3). These cochains satisfy exactly the first two coefficient equations of §97.4. Both have zero readings at all cubic positions. They satisfy the required horizontal and old conditions. In particular \(p_z(0)=c_vT\) in the notation for leading coefficients. Here and below a zero in the argument of a series means specialization of t, not an element of the Galois group.

It remains to solve
\[
 \begin{split}
          \partial_x P&=d\,D(t),\\
 D(t)(s,h)&=X^{x(s)}
       \left(v(s)\rho(s)p_z(h)+\binom{v(s)}2 [x(h)]_X T\right)
 \end{split}                                                    \tag{S98.3}
\]
with the \(S_*\) local conditions. The right side is closed by the \(p_z\) equation and the geometric-sum identity. Equivalently it is the g-coordinate of the compatibility condition of (S97.4) after solving its other coordinates. It has values in the scalar T direction, and vanishes locally on the constrained X and old split positions.

At order zero take \(P_0\in C\) solving
\[
               C_x(P_0,-)=\pm[t]d\,\langle D_vT,-\rangle
                                  \quad\text{on }C.              \tag{S98.4}
\]
Use the sign of the obstruction convention in (S97.13). The vector is nonzero by hypothesis. The scalar test \(xT\) gives no further constraint. More generally, for any partial solution up to \(t^a\), \(a\ge1\), the next obstruction pairs trivially with \(xT\). Indeed use the lift \([x(s)]_{X^{-1}}T\) over the next coefficient length as dual test. Its pairing with the right hand side of (S98.3) is identically zero by \(\beta(T,T)=0\). At the cubic places it has zero local reading, and on pure X both cochains can be lifted with zero Frobenius. At split positions use the ordinary local lifts. Compact reciprocity, applied before taking the coefficient of \(t^a\), gives the assertion since the cochain defect vanishes through \(t^{a-1}\). In elementary terms the coboundary part of a trial lift pairs to zero with the lifted dual cocycle, including the prescribed local trivializations.

Thus \(P_0\) extends through the first derivative. For \(a\ge2\), changing the coefficient of \(t^{a-1}\) of a partial solution by a cocycle in C changes the next obstruction by \(C_x(C,-)\) while preserving all earlier equations and the local conditions. By (S98.1) this eliminates the remaining tests. The first-degree Poitou–Tate criterion at each step supplies the coefficient of \(t^a\). The local equations at X allow the required trial lifts: with unramified old action trivial residually, the only tame relation for arbitrary inertia and zero Frobenius is the excess norm multiple; it vanishes to the required order since the residue cardinality is one modulo \(3N\). This constructs P modulo \(t^N\).

### 98.3. The local division equations impose no additional condition in this model

With \(p=p_e e+p_z z+P g\), all the equations (S97.4) hold. At every cubic position \(P(I_i),P(F_i)\) are divisible by t since \(P_0\) is strict. In (S97.5) take
\[
                        \eta_i=f_i^{-1}P(F_i)\,g .
\]
It is w-invariant modulo \(\pi\). Its contribution \(w\widehat\eta_i/\pi\) vanishes modulo \(\pi\) when the lift of \(f_i^{-1}P(F_i)\) is taken t-divisible. Indeed \(wg/\pi=-(3/\pi^2)t^{N-1}z-(3/\pi)g\), so both terms vanish after this multiplication. The entire remaining inertia value \(P(I_i)g\) is in \((V^{v_i}-1)(M_0\otimes M)\), by \(wz=d g\) and \(\operatorname{ord}_t d=1\). This is exactly a local change of the division frame and does not change the Frobenius. Therefore all the local first Kummer equations on the cubic coordinates hold simultaneously. The section normalization at one chosen cubic marker can also be enforced if \(f_i^{-1}P(F_i)\) lies in the kernel of the chosen retraction to T there. For instance one may modify the global section by a V-invariant T-valued map to impose that normalization, transporting the cochain and the hats with it. This change preserves the leading data since the required map is t-divisible. No use of this last normalization is needed for the residual equations.

Over X positions one may additionally realize the section's reduction by a primary vector satisfying \(t\eta=e_X T\) in the actual primary tensor, using the fraction \(e T/(\pi t)\) in the rational Tate frame. It is killed by \(\pi^2\), so the deep horizontal Frobenius condition suffices. The first discrepancy on inertia after subtracting the lifted section error is then zero in this local frame.
 Adding a primary vector \(A/t\) for an arbitrary integral physical coefficient A leaves the reduction equation unchanged and gives an arbitrary first inertia reading by dividing once more by \(\pi\). For \(I=X^a\) the factor \([a]_X\) is a unit and can be absorbed. These are local realizations in the primary tensor, with no assertion of a global point having these reductions.

### 98.4. Upper restriction remains of full residual span

Let H be the subgroup for the full upper field. On H the leading cochains are
\[
                p_e(0)|_H,\qquad c_v T|_H,\qquad P_0|_H .
\]
They are independent in \(H^1(H,M_0)\) modulo the old torsion Kummers. Here are the details. The first transforms under conjugation by an element with \(x=1\) by addition of a nonzero multiple of \(\kappa|_H\) in cohomology, as is seen directly from the equation \(\partial p_e(0)=\kappa\cup x\). The other two have invariant cohomology classes, the second since its defect is inflated. The restriction of \(\kappa\) remains nonzero because the old primary torsion has not grown. Applying conjugation **before** quotienting by torsion therefore removes the first coefficient in any relation modulo \(\kappa\).

Next \(c_vT|_H\) cannot be the restriction of an ordinary global cocycle. Otherwise subtract that cocycle and an ordinary boundary so that the difference is literally zero on H. Its defect is inflated, so it descends as a cochain on the deck group with values in \(M_0^H=\langle T\rangle\). But its prescribed defect is \(v\cup x\) times a nonzero T, which is not a coboundary on the abelian deck group. Its antisymmetrization on V and X is nonzero, whereas a coboundary with trivial coefficient action is symmetric. Finally \(P_0\) cannot lie in \(\langle xT,vT,\kappa\rangle\): at cubic places the latter two coefficients are detected separately by inertia and Frobenius, and \(P_0\in C\) is strict and nonzero.
 Inflation-restriction proves the claim for \(P_0\).

In fact the full map \(M^\vee\to H^1(H,M_0)/\langle\kappa|_H\rangle\) obtained by applying functionals to the restriction of p is injective. The kernel is X-stable by (S97.4): conjugation adds only boundaries and scalar multiples of the restricted old torsion Kummer. Any nonzero stable kernel would contain a nonzero functional annihilated by t, which contradicts the independence just proved. In particular the model survives the first restriction test furnished by saturation.

This verifies the residual and local mechanism behind (S97.13). The quadratic variation of arithmetic_actuator §60, even when it achieves a nonzero value on a strict test, can be absorbed by the strict mobile block itself when (S98.1) holds. An exclusion using a different choice of strict subspace would have to account for the possibility \(m=N-2\), or use information on actual higher ordinary divisibility or other characters.

## 99. The same realization for arbitrary strict subspace

The extra perfectness assumption (S98.1) can be removed. This also covers the attempt to use a strict mobile test A whose only x-partner has nonzero cubic readings. Use the §97 input, including (S97.2), and the local obstruction conventions of §98. Suppose \(D_v T\) has a nonzero compact test on \(S_!\).

### 99.1. Use one nonzero slope for the leading correction

We have \(S_!\subset W_+\), where \(+\) denotes the orientation \(\epsilon=1\). The radical of \(C_x(W_+)\) meets \(S_!\) precisely in \(xT\): the other generator has nonzero cubic inertia. Consequently
\[
  W_+\longrightarrow(S_!/\langle xT\rangle)^\vee,\qquad
                    B\longmapsto C_x(B,-)|_{S_!}              \tag{S99.1}
\]
is onto by finite-dimensional duality. On the indicated tests this is also the relaxed-strict ordering of the obstruction. To justify the equality compare local trial lifts. At a cubic position x is split, and a strict dual test has zero readings, so changing the first argument's local condition while leaving the readings of the first cocycle unchanged contributes zero. All other local conventions agree.

Choose \(B\in W_+\) matching the order-one obstruction in (S98.4) on \(S_!/\langle xT\rangle\). It does not lie in the radical, since the prescribed functional is nonzero. There is no longer any requirement that B be strict. Set \(P_0=B\), and solve (S98.3) through \(t^N\) by the same induction, this time adjusting the penultimate coefficient by \(W_+\) at each step. Formula (S99.1) eliminates all tests except \(xT\), and the lifted scalar test again removes that obstruction. All adjustments lie in the relaxed comparison. No constraint on a higher coefficient at a cubic slot has been used.

### 99.2. The missing last letter supplies exactly the necessary local lift

Keep \(p_e\) as in (S98.2) and replace \(p_z\) there by
\[
                   p_z'=p_z+t^{N-1}B .
\]
This preserves the z-coordinate equation since \(B\) is an ordinary residual cocycle. It does not change (S98.3), because \(d\,t^{N-1}=0\) in \(k[t]/t^N\). With \(p=p_e e+p_z'z+P g\), write
\[
       h_i=f_i^{-1}P(F_i),\qquad a_i=f_i^{-1} B(F_i)=h_i(0),
       \qquad \eta_i=h_i g+t^{N-1} a_i z .
\]
Then \(w\eta_i=0\) modulo \(\pi\), and \(f_i\eta_i=p(F_i)\). Lifting the displayed expression for \(\eta_i\) term by term gives
\[
       w\widehat\eta_i/\pi =
                   t^{N-1}a_i z+a_i g\bmod\pi .
\]
Indeed \(-3/\pi^2=\zeta^{-1}\) is 1 in k, so \(wg/\pi\) contributes the displayed z-coordinate, and \(wz/\pi=t^{1-N}g\) gives the other. Applying \([v_i]_V\) multiplies the result by \(v_i\), since the displayed vector is w-invariant modulo \(\pi\). The actual prescribed inertia is
\[
          p(I_i)=t^{N-1}v_i a_i z + P(I_i)g,
                      \qquad P(I_i)\equiv v_i a_i\bmod t,
\]
by \(B\in W_+\). The difference belongs to \(tM_0[t]/t^N\) times g, precisely the image of \(V^{v_i}-1\). Here \(M_0[t]\) denotes polynomials with physical coefficients. As in §98.3 this difference is a local division change with no Frobenius effect.

The global section can be used without normalization at a particular marker, since V equivariance is exactly what (S97.4) needs. If a normalization by a chosen linear retraction at one marker is imposed, change the section by the resulting V-invariant T-valued map on the point lattice. This is the ordinary section-change operation on an extension by T. To check that no elementary divisor changes, let \(u\in M\) be the retraction applied to \(\eta_i\). A lift \(\widehat u\) is an R-linear combination of g and \(t^{N-1}z\). The new X-error lift can be taken \(e'=e\pm t\widehat u\); then \(z'=w e'/\pi=z\pm t w\widehat u/\pi\). These two new elements agree with the old e and z modulo t in D. The third basis element changes from g to \(t^{N-1}(r_\epsilon^2 e_\epsilon')_\epsilon\), which again agrees modulo t, since \(t^{N-1}\) times the full coordinate lattice lies in D. Thus the section normalization gives the same elementary divisor. Explicitly the division cochain changes by the old torsion divisions evaluated on \(\widehat u\), with the hat discrepancy divided by \(\pi\) as in (S96.1). On upper restriction this adds only old torsion Kummers and ordinary boundaries. The formulas before renormalization suffice to verify the model.

### 99.3. Consequence

The upper restriction proof of §98.4 is unchanged, with \(P_0=B\). Here the intersection
\[
            W_+\cap\langle xT,vT,\kappa\rangle
                      =\langle xT,\kappa+vT\rangle
\]
follows from the cubic graph. Thus B has nonzero upper restriction modulo old torsion Kummers because it does not belong to the radical. The z-coordinate change made in §99.2 has not changed its leading class.

The model can also be made equivariant under the exterior involution when the data have the usual c signs. Choose X over the given primitive field with conjugation sending both X and \(\zeta\) to their inverses. Then \(r_\epsilon^c=\zeta^{1-\epsilon}r_\epsilon\), which differs from \(r_\epsilon\) by a combination of \(\pi r_\epsilon,\pi r_\epsilon^2\) over \(\mathcal O\). Thus D is stable for coefficient conjugation fixing e up to a common unit of the required sign. Choose the unit so that the section error is c-equivariant: if \(cT=\sigma T\) in the point frame, take \(ce=-\sigma X^{-1}e\). This is an involution, and \(c(e_X T)=-X^{-1}e_X T\) on the extension. The geometric hats and the torsion divisions may also be chosen with these symmetries. Transport and average the division data by c after choosing the X-error extension with this action. More explicitly, before taking residual differences the lifts of the error with negative exponent use \([-a]_X=-X^{-a}[a]_X\); thus the residual error term has exactly the symmetry of (S97.4). The coordinate g has leading sign \(-\sigma\) since \(m=N-1\) is even. In the Kummer coefficient convention the division by \(\pi\) introduces the extra negative sign, so the leading \(P_0\) has sign \(\sigma\). This is precisely the sign of the nonzero test (S98.4) in the common tame frames. Take B of that sign by (S99.1) and equivariance. For the leading z-coordinate the change under c of the basis z may involve the g-coordinate, but only by a t-divisible multiple since \(\pi z^2=d g\); thus the three leading coordinates survive averaging with their prescribed signs. Equivalently one can perform the construction first after forgetting c, then average the affine solution with its transport. This last observation is relevant only if the common X and cubic conditions and chosen leading scalar cochains are c-stable.

Consequently simultaneous three-orientation first control and a nonzero quadratic scalar variation are compatible even with full residual upper span, the integral elementary divisor lattice, and the local reduction and division equations at **every** horizontal and cubic slot. The explicit lift \(t^{N-1}B\) explains why changing the Frobenius of every x-partner of the desired test does not suffice. This is an obstruction to deducing the desired termination result from those residual inputs alone. It leaves open further ordinary \(\pi\)-adic lifting, compatibility across additional levels, and any geometric construction avoiding these data.

## 100. Cyclic cohomology and coincident reductions of the three slopes

This is a separate check on a possible shortcut through cyclic restriction to the V-extension. It applies to a finite vector-space comparison, for instance on a fixed horizontal field with no common strict classes left. It explains the compatible lattice when two slopes have coincident local readings. It also treats local residue groups of exponent greater than \(\pi\).

### 100.1. The linear comparison

Let \(L\) be a finite \(\mathcal O\)-module with trivial V-action, such as the sum of the local primary groups at totally ramified good cubic markers. Write
\[
       P=L[\pi],\qquad Q=L/\pi L,\qquad f:P\longrightarrow Q
\]
for the natural map. The three local graphs in \(Q\oplus P\) are
\[
                (a,0),\qquad (fy,y),\qquad(fy,-y).
\]
Use the normalization of the preceding sections in which the second coordinate is the inertia divided by the local unit weight. Let W be a linear subspace of the relaxed readings, \(Y_0\subset Q,\ Y_+,Y_-\subset P\) the parameter spaces where each graph lies in W. Then
\[
   C=Y_+\cap Y_-=\{y\in Y_+:fy\in Y_0\}
               =\{y\in Y_-:fy\in Y_0\}.                       \tag{S100.1}
\]
Indeed the sum of the two nontrivial graph vectors for y is \((-fy,0)\); conversely any two of the three give the third by linearity. In particular the pairwise intersection when f is an isomorphism, using f to identify the spaces, is always the triple intersection. Two coincident one-dimensional nonzero rows with a transverse third one cannot arise in this linear model. Also \(Y_+\cap\ker f=Y_-\cap\ker f=C\cap\ker f=:C_0\). The common first relations among all three graphs are exactly \((fy,y,y)\) for \(y\in C\).

### 100.2. An integral lattice with injective cyclic restrictions in all three orientations

Let \(B_i\) be free \(\mathcal O\)-modules with reductions identified with \(Y_i\), and let V act by \(\zeta^i\) on \(B_i\), \(i=0,1,-1\). In their rational direct sum form
\[
           B=\bigoplus_i B_i+\pi^{-1}
                     \operatorname{lift}\{(fy,y,y): y\in C\}.   \tag{S100.2}
\]
This is independent of lifts and V-stable. Its pure lattices are precisely the \(B_i\), because no nonzero displayed relation is supported on one component.

Use the evident reduction maps \(B_\pm\to P\subset L\), and any lift \(B_0\to L\) of the reduction \(Y_0\subset Q\), possible by freeness. These extend to a V-equivariant homomorphism \(\theta:B\to L\). To see this, use a basis of C and lift the additional generators in (S100.2). The sum of the three images of a numerator lies in \(\pi L\) by the graph equation, so choose a \(\pi\)-division for each generator. These are all the extra relations. The images of \((V-1)\) on the generators vanish since \((\zeta-1)/\pi\) and \((\zeta^{-1}-1)/\pi\) are opposite modulo \(\pi\). On a generator from \(C_0\) one can take the zero representative on the \(B_0\) side, so \(\pi\theta\) there is \(2y\).

For each \(\epsilon\) consider the cyclic cohomology for the operator \(\zeta^{-\epsilon}V\). It is the kernel of its norm modulo \((V-\zeta^\epsilon)B\). Then
\[
 H^1(V,B(-\epsilon))\longrightarrow H^1(V,L(-\epsilon))
                                \quad\text{is injective}.       \tag{S100.3}
\]

For \(\epsilon=0\), the norm kernel is \(B_+\oplus B_-\) enlarged by the divided generators from \(C_0\). The denominator contains \(\pi(B_+\oplus B_-)\) and adds exactly the relations \((y,-y)\) for \(y\in C\) modulo this submodule. On the first two summands the resulting image is \(Y_++Y_-\subset L[\pi]\) with no kernel by (S100.1). The extra generators have independent images modulo \(L[\pi]\) by the formula \(\pi\theta=2y\). They belong to \(L[3]=L[\pi^2]\), which is the actual local cohomology here.

For \(\epsilon=1\), the norm kernel is exactly \(B_0\oplus B_-\), since a displayed relation with vanishing plus component is zero. The denominator contains its \(\pi\)-multiple and imposes the relations \((-fy,y)\), \(y\in C\), by the residues of \((1-\zeta)/\pi\) and \((\zeta^{-1}-\zeta)/\pi\). The map to \(L/\pi L\) is \(a+fy'\), \(a\in Y_0,\ y'\in Y_-\); its kernel is precisely those relations by (S100.1). The other orientation is identical with signs reversed.

Thus the simple norm and cyclic restriction test can be injective in all orientations for every such W. At a deep place it is important that the untwisted local group in (S100.3) is \(L[3]\), which may have \(\pi\)-length two on a cyclic summand. The possible length-two summands from an intersection in \(\ker f\) are matched exactly by these local directions. This is a module calculation, without a realization claim for the full Kummer classes, the residual tower sign constraints, or any prescribed global twists.
