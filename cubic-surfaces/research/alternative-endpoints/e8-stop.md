> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 3532–3789*

## 54. Signed local reductions and the surviving two-cycle

### 54.1. The irreducible local block

Use the symmetric integral matrix and local Frobenius
\[
 S=\begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad
 S^2=2I,\qquad F=g(\lambda^M S).
\]
The residue polynomial of \(S\) is irreducible. Since \(M\) is odd, \(F\) is unitary for the standard Hermitian form. On the opposite orientation take \(\bar F=F^{-1}\), where the bar is coefficient conjugation. The operator of the cyclic generator at either orientation is consequently \(F\). The elementary displacement lengths of \(F^{3^t}\) are \(T+M\). Other orthogonal coordinates, if required in (170), may have zero readings and scalar Frobenius of displacement length \(M\).

For \(Y\in\mathscr B_j\) define
\[
     \ell(Y)=
       \big(\lambda^{-T-b}Y(q),\,\lambda^{-T-M}Y(p)\big)
                             \quad\bmod O^2.                       \tag{183}
\]
The formulas
\[
  wp=\lambda^{2M-b}q-\lambda^M p,\qquad
  wq=\lambda^{T+b}f_0+\lambda^b p+\lambda^M q
\]
give \(\ell(wY)=\lambda^M S\ell(Y)\) exactly modulo \(O^2\). Thus this is an equivariant reduction, of length at most \(T+M\), compatible at all levels. Its conjugate \(\overline{\ell(cY)}\) equals \(-\ell(Y)\). At levels \(j\le t\), the norm relation makes the length at most \(2j\). For \(j>t\), the sum \(1+F+\cdots+F^{3^t-1}\) acts on these points exactly as \(3^t\), since its difference from \(3^t\) has valuation at least \(T+M\) by the binomial expansion. Write \(r(Y)=\lambda^T\ell(Y)\), absorbing the common unit \((-1)^t\). The inertia reading of the cocycle with value \(Y\) at \(g\) is \(r(Y)\) up to that unit. As \(r(wY)=0\), this reading factors through \(\mathscr C_j\). Its first coordinate has length at most \(b\).

For \(\alpha\in(\mathscr B_j[1/\lambda]/\mathscr B_j)^g\), let \(\widetilde\alpha\) be a lift. Directly from (183) we have
\[
 r(w\widetilde\alpha)=
 \big(\alpha(p'+\lambda^{M-b}q'),\,\alpha(-p'+\lambda^{M-b}q')\big).
                                                                    \tag{184}
\]
In particular vanishing means exactly that \(\alpha(p')=\alpha(\lambda^{M-b}q')=0\).

The delayed two-cycle is now explicit. From (182)–(184), at late levels,
\[
 \begin{array}{c|cc}
    & r(Y_i)&r(Z_i)\\ \hline
 i=1&\lambda^{-b}(1,-1)&2\lambda^{-M}(0,1)\\
 i=2&\lambda^{-M}(0,1+O(\lambda^b))&\lambda^{-b}(1,-1).
 \end{array}                                                       \tag{185}
\]
The displayed values are in \((E/O)^2\). In particular \(r(Y_1)\) is carried by the **other** generator \(Z_2\), and the reverse holds up to a unit. This remains true after continuation to arbitrarily high levels. The primary functional on \(f_0\) alone has zero reading in (184), so no use of the largest generator is needed for these two transfers. Looking only for an eigenline of \(S\) omits this possibility.

### 54.2. The old lattice and the two cross conditions

Here is a compatible free ambient lattice with three fixed positive old directions \(P,Q,R\). In the rational direct sum of the old space and \(\mathscr B_j[1/\lambda]\) take \(X=(x_P,x_Q,x_R,y)\) with
\[
 \begin{split}
  \alpha=y\bmod\mathscr B_j&\in(\mathscr B_j[1/\lambda]/\mathscr B_j)^g,\\
  \alpha(f_1)=\alpha(p')=\alpha(\lambda^{M-b}q')&=0,\\
  (x_P,x_Q,x_R)&\equiv(\alpha(f_0),0,\alpha(q'))\pmod{O^3}.
 \end{split}                                                       \tag{186}
\]
All equations are invariant under the signed action. This is a lattice \(\mathscr L_j\) stable under \(g\) with norm kernel exactly \(\mathscr B_j\), since \(f_1,f_0,p',q'\) generate \(I_j\) and an invariant functional vanishes on \(w I_j\). The old fixed lattice is exactly \(O^3\). All lower fixed lattices agree with (186) by the same generators at every level. The residual eigenline of §53.1 does not become old modulo \(\lambda\), since any old congruence forces its value on \(f_1\) to vanish.

There is still at most one nonsingleton Jordan block on \(\mathscr L_j/\lambda\). The dual is generated over \(O[[w]]\) by
\[
 f_1,\quad p',\quad \lambda^{M-b}q',\quad
 f_0-P^\vee,\quad q'-R^\vee,\quad Q^\vee .
\]
Indeed (186) imposes integrality of these evaluations and of \(wI_j\), which is already included by the displayed generators. For the latter assertion use \(wf_0=\lambda^a f_1\) and
\[
 wp'=\lambda^{2M-b}q'-\lambda^M p'+\lambda^{T+a}f_1/2,\qquad
 wq'=\lambda^b p'+\lambda^M q'+\lambda^{T+b-M+a}f_1/2.
\]
Thus \(w\) times every listed generator except \(f_1\) vanishes modulo \(\lambda\), proving the claim.

Extend (183) by
\[
 \ell(X)=
       \big(\lambda^{-T-b}y(q),\lambda^{-T-M}y(p)\big)
       +\lambda^{-M} S^{-1} e_1(x_P+\lambda^b x_Q)
                              \pmod{O^2}.                           \tag{187}
\]
This has length at most \(T+M\), since \(y(p')\) and \(\lambda^{M-b}y(q')\) are integral, while \(y(f_0)-x_P\) and \(x_Q\) are integral. To verify equivariance, the error in applying \(w\) to the first term is \(e_1 y(f_0)\), canceled modulo \(O^2\) by the second term. Use conjugation on the opposite orientation as before. On the old lattice the Frobenius Kummer columns \((F-1)\widetilde\ell\) modulo \(\lambda^M\) are exactly
\[
 U(P)=e_1,\qquad U(Q)=\lambda^b e_1,\qquad U(R)=0
\]
at the first site and their conjugates at its partner. In particular (176) has valuation \(b\). On every norm-kernel point the paired local reciprocity test against \(P\) cancels across orientations, that against \(Q\) vanishes because the first coordinate of \(r\) is killed by \(\lambda^b\), and that against \(R\) vanishes immediately.

The leading shallow height relation also has the prescribed size. If
\(Y\in\mathscr B_j\) agrees with \(P_0P+Q_0Q+R_0R\) modulo \(\lambda^k\mathscr L_j\), (186) applied to their difference divided by \(\lambda^k\) gives \(Q_0\equiv0\), \(Y(q')\equiv-R_0\) modulo \(\lambda^k\). For the integral correction use the displayed lifts of the old columns, which are attained by the rational local lifts \((F-1)^{-1}U\) at the first orientation and their conjugates at the other. Read \(r(Y)\) here as \(\lambda^T\widetilde\ell(Y)\), using the rational representatives of (183), so a change of representative costs only terms in \(\lambda^T O^2\). At the new sites the paired correction against the old \(Q\) is
\[
     \sum h(U(Q),r(Y))=-2Y(q)\equiv 2R_0\pmod{\lambda^k}
                   \qquad(k\le T+b-M).
\]
The other old tests give zero, in this normalization taking the displayed lifts of \(U\). Thus the test on the space of actual congruences has an alternating extension on the positive old lattice with kernel \(P\) and unit \(R,Q\) entry, up to the common unit and scaling by nine in (137). This verifies the form of the shallow relation on this space. It does not realize the global cochain defining that form.

For clarity, at \(a+b<\Delta=2j-T<M\) the relation eliminating \(p_u\) expresses it as a multiple of \(f_0\) of valuation at least \(2j-a-2\). Since \(\lambda^{2j-a}\) kills the three-generator block, the first remaining equation gives \(\lambda^{h_1}q=0\). The next gives \(\lambda^{T+b}f_0=0\). These orders are exact by the determinant. Further, \(p=0\) in the coinvariants. Use the dual functional on \(q\) alone for the second summand and that on \(f_0\) alone for the largest. Formula (184) gives \(r(Z_0)=\lambda^{-b}e_1,\ r(Z_1)=0\), and the length-\(a\) generator also has zero reading. The lift \(Y_1\) satisfies
\[
   Y_1\equiv -R\bmod\lambda^{h_1}\mathscr L_j,\qquad
   r(Y_1)=(\lambda^{-b}\cdot\text{unit},0).
\]
Here \(\lambda^{M-b}\) kills the second functional, and \(p\) is divisible by \(\lambda^M\) already in \(I_j\). Hence \([Y_1]\) has a unit coefficient on \([Z_0]\) and length \(T+b\) in \(\mathscr C_j\). The equality at (138) is attained by a unit alternating entry before the common factor nine. The later change to (185) is compatible with the same lower lattice and its saturated inclusion. In particular the argument that (138) should keep the head exclusively on the primary direction after the first jump cannot follow from these relations.

## 55. A necessary Taylor bound independent of the local representative

This supplements [twist_sieve (205)–(210)](twist_sieve.md). It concerns a *global* test satisfying the ordinary local conditions below. It applies even if there is no choice of integral parameters in the two local graphs of (210). It is an obstruction to one proposed dual argument, not to the existence of the point generating (205).

Fix \(d\ge2\). Use \(q=3^j\), \(L=2j\), \(b=1+z\), and the ring
\[
                  O[[z]]/(z^d,\lambda^{L-c_0}),
\]
where \(c_0\) is fixed and sufficiently large in terms of \(d\) to permit the scalar action \(b^\theta\) as in (206). Replacing \(z\) by \(b^{-1}-1\) is denoted by a superscript \(\iota\). Suppose a global cocycle \(W\) on the Tate module with this scalar action has the following properties.

* It is signed under \(c\), acting also by \(\iota\) on the scalar variable. If only its initial global class is prescribed with a sign, one may first project to that sign when the other conditions are stable under the projection.
* At split old controls its coefficients are local Kummers. Elsewhere it is unramified at good primes away from the scalar ramification. At the good ramification primes assume every local Tate displacement \(F-1\) has bounded elementary lengths, with just the following exception. At a single pair \(p,\bar p\) allow an orthogonal line of unit norm, matched by conjugate transport, with Frobenius scalar \(f\) at \(p\), \(\bar f=s/f\) at \(\bar p\), where \(s\) is the residue cardinality. Calculations on a line split to surplus precision are equivalent.
* The scalar is anticyclotomic. At \(p,\bar p\) write its exponents on Frobenius as \(\epsilon,-\epsilon\) with \(\epsilon=\pm1\), and on tame inertia as \(U=3^t\) at both sites, using transported generators with an inversion on inertia. Take \(T=2t\), \(\Delta=L-T\) and
\[
 v_\lambda(f-1)=M,\qquad v_\lambda(s-1)=\Delta+e,\qquad
        \Delta>M\ge3,\quad e\ge0 .
\]

Use \(x,y\) for lifts of the inertia and Frobenius readings on the exceptional line at \(p\) in \(O[[z]]/(z^d)\). Put \(x'=\overline{x^\iota}\), \(y'=\overline{y^\iota}\), where conjugation acts on coefficients. At \(\alpha=f^{-\epsilon}-1\) the following necessary estimate holds:
\[
 \boxed{ v_\lambda\big(y(\alpha)y'(\alpha)\big)\ \ge\
   \min\{\Delta-M,\ (d-1)M-e,\ L-M-e\}-C . }                       \tag{188}
\]
Here \(C\) depends on \(d,c_0\) and the fixed depth bound on all the other local directions. Evaluation uses polynomial lifts. Extra terms of degree at least \(d\) cost multiples of \(\lambda^{dM}\), harmless in (188).

### 55.1. The two principal local terms agree

Take the global cup with the dual obtained by coefficient conjugation and \(\iota\), using the Hermitian polarization, linear in the first slot after choosing this order of the cup. Equivalently take both scalar Weil pairings, inserting \(\lambda\) in one of them. Fixed bounded changes to the precision when passing between the scalar components are included in \(C\). The local contribution at \(p\) on this line is the expression \(\mathscr P(x,y;x',y')\) in (209), multiplied by the unit norm of the line. Use
\[
 t_*=b^U,\quad a=f b^\epsilon,\quad A=s/a,\quad
 D_1=a-N_s(t_*),\qquad D_2=A-N_s(t_*^{-1}).
\]
With the indicated coefficients one has \(t_*^{s-1}=1\) after reduction by the working modulus. The local cocycle equations are
\[
           D_1x=(t_*^s-1)y,\qquad D_2x'=(t_*^{-s}-1)y'.           \tag{189}
\]

At the second prime the data are \(A,a\) instead of \(a,A\), and
\[
       (-t_* x',y'),\qquad (-t_*^{-1}x,y)
\]
up to the common sign. This follows by evaluating the signed cocycle on the inverted tame generator. If the signed condition holds in cohomology, take the transported representative locally at the second site, which does not change its cup invariant. The lift of the negative automorphism can be taken with cyclotomic character exactly \(-1\), since the closed cyclotomic image contains this Teichmüller unit and the subgroup over \(K\) is the kernel modulo three. In (209) the last terms therefore agree, and the remaining difference, with the second site first, is
\[
             -t_*^{-1}D_1 x y'-D_2 y x'=0
\]
by (189). Both sites have the same invariant normalization for the chosen tame generators. In particular the two contributions add even though the scalar Frobenius exponents have opposite signs.

At every bounded-displacement good ramification prime the corresponding cup is zero up to a fixed loss in \(L\). To check this use rational Taylor representatives of (189). At \(z=0\), the two matrices to be inverted are \(F-s\) and its dual analogue. The lengths are bounded since \(F^\dagger=s F^{-1}\) and \(F-1\) has bounded elementary lengths. Inverting modulo \(z^d\) costs boundedly many digits. Thus the replacement by the two formal graphs in (210) costs only bounded precision. The calculation works with matrices as well, since the Frobenius adjoint is a rational function of the same matrix. For \(t_*=b^{\theta(I)}\) the factor
\[
                  (t_*^{-s}-1)(1-N_s(t_*))
\]
is divisible by \(\lambda^{L-O_d(1)}\). Indeed the first factor is divisible up to bounded loss by \(\theta(I)\) and the second by \(s-1\), using the degree-\(d\) binomial expansions and the tame relation. This proves the assertion for these sites. Old split controls give zero by local Kummer isotropy and good unramified terms vanish. Reciprocity consequently gives
\[
                    \mathscr P(x,y;x',y')\in
                        \lambda^{L-C_1} O[[z]]/(z^d)            \tag{190}
\]
for a fixed \(C_1\ge c_0\). The number of other sites causes no further loss.

### 55.2. Clearing both denominators before specializing

Work now in \(R=O[[z]]/(z^d)\) before reducing the coefficients. Write \(J=L-C_1\). Multiplication of the two inputs of (209) by \(D_1,D_2\) gives by (189) the two formal graph pairs
\[
      ((t_*^s-1)y,D_1 y),\qquad ((t_*^{-s}-1)y',D_2 y')
\]
up to errors in \(\lambda^J R\) in their first coordinates. By bilinearity the total error belongs to
\(\lambda^J(D_1,D_2,\lambda^J)R\), since each of the two pairs is itself in the ideal of its corresponding denominator and \(\lambda^J\). By (190) the cup of the original multiplied inputs belongs to the same ideal. Using the second identity of (210) **before reduction** gives
\[
       s(t_*^{-s}-1)(1-N_s(t_*))\,y y'
                        \in\lambda^J(D_1,D_2,\lambda^J)R.          \tag{191}
\]
There has been no choice of a graph parameter in the singular directions.

The scalar factor on the left equals \(z\lambda^{L+e}\) times a power series with unit constant coefficient and coefficients of bounded denominator through the indicated degree. This follows by dividing the two factors respectively by \(Uz\) and \(s-1\) in the binomial expansions. Its normalized inverse also has bounded denominator. Moreover \(\Delta+e\) is a lower bound, up to \(O_d(1)\), on the valuations of \(D_1(\alpha)\) and \(D_2(\alpha)\). Indeed \(a(\alpha)=1\), \(A(\alpha)=s\), and both \(N_s\) terms agree with \(s\) up to terms divisible by \(s-1\) with bounded loss. These substitutions are taken modulo \(\lambda^{dM}\).

Divide (191) first by \(\lambda^J\), cancel the normalized unit series up to bounded loss, and only then substitute \(\alpha\). The right side has valuation at least \(\min(\Delta+e,J,dM)-O_d(1)\). The left side has valuation \(L+e-J+M+v_\lambda(y(\alpha)y'(\alpha))\) up to the bounded losses. This proves (188).

In particular if the initial Kummer reading \(y(0)\) has bounded valuation, both evaluated factors retain this valuation for large \(M\). Such a test cannot exist with bounded precision loss when \(\Delta-M\), \((d-1)M-e\), and \(L-M-e\) all grow. For instance this covers \(\Delta=4M+O(1)\), bounded \(e\), already at \(d=2\), and \(e=M+O(1)\) at \(d=3\). The assertion allows arbitrary homogeneous changes in (189). Multiple deep pairs can cancel the global cup used in (190), and an initially weak reading need not violate (188).

## 56. Simultaneous prescription of a height line and a terminal pairing

Here is a refinement of §50.4 for the old shallow tower. It uses the same hypotheses on the axis, old witnesses, new point specialization, finite three-primary groups, and the first signed constructions as [xu_reciprocity §§63,72,74,86](../antecedents/xu_reciprocity.md). The purpose is to produce a specific class in the old Tate–Shafarevich group from the first correction of an old Kummer cocycle. The argument concerns the **shallow reference** before changing any later scalar ratios.

Write \(x_P\) for the integral Tate Kummer cocycle of an old point, and use \(T\) for the Tate lattice in this section. Use \(f=(\rho-1)/\lambda\bmod\lambda\) on the residual kernel. A point of actual sign \(\epsilon\) gives a first class in \(A[\lambda]\) of sign \(-\epsilon\), since the reduction \(T/\lambda\to A[\lambda]\) uses division by \(\lambda\). Use the identification over \(K\) for all the residual pairings below. For the old mark \(\eta\) assumed nongenuine, take signed terminal lifts \(\gamma_b,y_b\) through \(b\ge2\) as in (229) of that note. Thus the first class \(y_1\) has sign \(\epsilon=(-1)^{b-1}\) when the mark is positive and
\[
                   \langle\operatorname{WC}(\gamma_b),
                              \operatorname{WC}(y_1)\rangle\ne0.
\]
In particular \(y_1\) is independent of the old witness space \(W^o\), point torsion boundaries and **all** genuine old first point classes together. Indeed subtracting a point class from \(y_1\) leaves a member of the old first radical. Its occurrence in \(W^o\) modulo torsion would make its class a multiple of the mark by the restricted radical hypothesis. For \(b\) even this is excluded by the signs. For \(b\) odd it is excluded by alternation and self-adjointness of \(\lambda^{b-1}\), which give
\(\langle\operatorname{WC}(\gamma_b),\operatorname{WC}(\eta)\rangle=0\).
These observations persist under the prime-to-three field changes used here by restriction and corestriction.

### 56.1. A new signed generator

Use [e8-parity §40](../antecedents/e8-parity.md) in the order of choices of [xu_reciprocity §86.1](../antecedents/xu_reciprocity.md), before the final quadratic balance. Take one fresh point \(P\) of **actual** sign \(\epsilon\) on the corresponding signed form. Keep full Kummer translations over the previous finite data through a chosen large even length. Include the old linear fields through this depth and the constant determinant and cyclotomic quotient (231) of the cited note. Keep the split contact copies with \(x_P\bmod\lambda\) equal to \(r\) and zero on separate copies of the same inertia, for every one of the 84 root lines. This is possible by the local point prescription of §40.3. It gives a primitive free point. Complete to a signed basis on the final old field. Multiple fresh points can be chosen with independent such contacts, but only one is needed here.

Use \(\Gamma\) for the common kernel on the enlarged residual and sufficiently deep cyclotomic kernel of
\[
                         f,\quad \xi^0,\quad W^o
\]
in the conventions of [xu_reciprocity §75.1](../antecedents/xu_reciprocity.md). The original witnesses used in the detecting condition may also be included as there, assuming the corresponding restricted radical and independence statements. The following two facts are used.

* On \(\Gamma\), \(x_P\bmod\lambda\) fills the residual module. If another first Selmer reading \(x\) equals \(A x_P\) there for an endomorphism \(A\), the differences of the contact copies give \(A r\in\langle r\rangle\) on all 84 root lines. Thus \(A\) is scalar. For the last implication one may use two label differences and their sum to get one scalar on the label plane. Each pair of roots \(\ell-E_i,\ell-E_j\) differs by a label difference independent from either root, so has this same scalar. These roots span.
* A first Selmer class zero on \(\Gamma\) lies in \(W^o\) plus first torsion Kummers. This is the argument following (195) in the same source. Before using the point hypothesis, that proof only uses the radial condition on first Selmer inertias, the witness copies, and conjugation to deduce the assertion. In particular it applies to combinations of old points with \(y_1\).

For an additional detector used below one needs only the case of these facts for combinations of point classes and \(y_1\). The relevant independence was verified above. The references prescribing \(f=B\) for arbitrary invertible self-adjoint \(B\), with the other required reference readings zero, are supplied by the same witness-zero controls.

### 56.2. A row of the rational shallow form

Use the scaled form of [e8-parity §58.1](../antecedents/e8-parity.md) divided by nine, with surplus working precision. Write it \(H(P,P')\), linear in \(P\) and conjugate-linear in \(P'\). Its sign and adjoint identities are
\[
             H(cP,cP')=\overline{H(P,P')},\qquad
             H(P',P)=-\overline{H(P,P')}.
\]
It is defined on free points with fixed lifts, since multiplying by three kills old primary torsion. Its terms at a shallow prime \(q\) have denominators at worst \(\lambda\). To see the denominators explicitly take integral finite-level cup primitives for the unscaled point Kummers, using local isotropy and Brauer injectivity as in (167). Multiply the primitives by the indicated factors before division back. The rational primary lifting vector giving the local correction in (167) is
\[
                    b_{P,q}=(F_q-1)^{-1} x_P(F_q),
\]
with an error of arbitrarily high prescribed precision on choosing the finite data sufficiently large. Indeed the rational primary division of \(P\) gives this identity by applying \(F_q-1\). The inverse loses just one digit. Thus modulo the integral lattice the corrected primitive, evaluated with the tame weight \(u_q\), has value
\[
                \pm u_q\, h(x_{P'}(F_q),
                                   (F_q-1)^{-1}x_P(F_q)).
\]
Here and below a fixed unit or global sign from the pairing convention is immaterial. The unscaled primitive is integral. On using one representative of each pair the negative-valuation term survives only for \(P'\) of actual sign \(-\epsilon\), where the two contributions agree.

Write \(B_q=f(F_q)\), and for \(x\) a first class in \(A[\lambda]\) of sign \(\epsilon\) set
\[
          b_Q(P,x)=
            \sum_{q\in Q} u_q\,
                  \beta\big(x(F_q), B_q^{-1}x_P(F_q)\big)
                          \in\mathbf F_3 .                        \tag{192}
\]
Use both orientations or divide the sum by two. Here \(x_P\) inside \(\beta\) is reduced modulo \(\lambda\). This is the possible coefficient of \(\lambda^{-1}\) in the old row when \(x\) is the Kummer of \(P'\). It has the same sign compatibility for any first class of that sign.

Add matching triples at \(\delta,\delta z,\delta z^{-1}\) with weights \((-2,1,1)\), \(z\in\Gamma,\ f(\delta)=B\) as above. Their contribution to (192) up to a common unit is
\[
                     x\longmapsto
                   \beta\big(x(z),B^{-1}x_P(z)\big).              \tag{193}
\]
The triples preserve the root-of-unit requirements in the ray construction, since every relevant Kummer reading is additive on this cyclotomic kernel. The scalar primitive contributions for pairs in \(W^o\) cancel by the same argument on their common zero kernel. Their use in the first-space count is as for (157)–(158) of [twist_sieve](twist_sieve.md). One keeps the original large reference list, allowing a bounded further list of exceptional columns. Each type can be taken with sufficiently many copies, having the required total weight modulo three, and extra repeated triples with all the same data. In particular equal-size physical pairs can be used by taking four copies for a multiplicity one modulo three, with the weights on each such group divided by four over \(\mathbf Z_3\). The projected old scalar difference is still fixed. No equality of all protected regular-source columns is required. Subsequent drops use their original matching triples with identical new finite data on all three members.

The rows (193) span the full dual on the old point classes of this sign together with \(y_1\). Indeed for a vector in the annihilator, at each \(z\) with \(x_P(z)\ne0\) one has \(x(z)=0\). The inverses of the invertible self-adjoints span the self-adjoints, which send a fixed nonzero vector onto the whole space. For the span assertion, in a diagonal basis take diagonal sign changes for all diagonal entries, and use invertible symmetric two-by-two blocks with off-diagonal entry one and both diagonal entries zero for the remaining symmetric entries, identifying self-adjoints with symmetric forms. By additivity \(x\) vanishes on all \(\Gamma\), including the kernel of \(x_P\), by addition of any element with nonzero \(x_P\) there. The two preceding independence facts give the conclusion. Hence one may impose
\[
 \boxed{ b_Q(P,\kappa_\lambda(P'))=0\quad\text{for every }
       P'\text{ of sign }-\epsilon,\qquad b_Q(P,y_1)\ne0 . }       \tag{194}
\]

### 56.3. Killing the rest of this row

In the special reference of unit total weight in §50.4 also allow right multiplication by \([g,h]\) for \(g,h\in\Gamma\). These changes fix the required root data and the \(W^o\) cup primitives. The linear action changes only in depth four and each point translation changes only in depth two, since both factors have depth at least two on the linear representation. Thus the change in the local rational correction is in \(\lambda O\). The integral primitive on the other hand has the following change modulo \(\lambda\) for points \(P'\) of the same sign as \(P\):
\[
    P'\longmapsto
          \beta(x_P(g),x_{P'}(h))-
          \beta(x_P(h),x_{P'}(g)).                                \tag{195}
\]
This follows by the commutator formula for the cup primitive on the residual kernel, as in §50.3. On the conjugate site it gives the same value. The formula can also be read directly in the real component by inserting \(\lambda P'\) in the scalar Weil pairing.

These rows span the full dual on the old point classes of that sign modulo \(P\). An element of the annihilator vanishes on \(\ker(x_P|_\Gamma)\), since \(x_P(\Gamma)\) is the entire residual module. Thus \(x_{P'}=A x_P\) there, and the contact test of §56.1 makes \(A\) scalar. Independence modulo \(W^o\) gives exactly the asserted kernel.

Apply (195) first to eliminate the real entries modulo \(\lambda\) in the row of \(P\). For subsequent digits one can use \(3^l\) powers of the commutators for the digit \(2l\), and add or subtract \(3^l\) times matching triples of (193) for the digit \(2l-1\), \(l\ge1\). In the latter operation vary the weights on an already installed full set of triples by these multiples, keeping all individual weights units and their residues fixed. Initially one can install any missing triple types in three copies of the whole triple. These changes therefore leave (194) unchanged.

For precision on the powering assertion, the commutator acts trivially on the cyclotomic coefficients and has linear displacement in \(\lambda^4\) and point translations in \(\lambda^2\). After a \(3^l\)-th power these two bounds increase by \(2l\), by the ordinary binomial formulas. The primitive of the power is \(3^l\) times the original primitive modulo \(\lambda^{2l+1}\): the extra sum is a bilinear expression in the two translations with at least four initial digits and geometric sums with coefficients \(\binom{3^l}{k+2}\) times \(k\) displacements of depth four. The loss \(2v_3(k+2)\) is absorbed. Right multiplication at the fixed reference additionally involves only a cross term with a translation of depth at least \(2l+2\). The inverse-displacement term in the local correction changes in depth at least \(2l+1\). Thus the two operations control exactly their indicated next digits and do not disturb earlier ones. The signs imply there are only even digits on the same-sign rows and odd digits on the opposite-sign rows, in the expansion by powers of \(\lambda\) with rational integer representatives. The \(P,P\) entry is always zero.

We can now take the kernel of the old rational form to contain the specified signed line through \(P\) to any requested finite precision while retaining (194). To obtain rank \(r-1\) off this line use §50.3 on the remaining positive signed basis vectors \(U_i\), putting the corresponding alternating form into block form and filling the high blocks as in §50.4. Use translations zero on \(P\) through the required precision. This construction leaves the selected line fixed and keeps the old bounds on the complement. When \(P\) is negative one uses \(\lambda P\) in the positive basis and the saturated old line is still generated by \(P\).
