> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Separating the two affine branch classes on the 243-cover

Research note, 21 December 2026. Read [vertex-slice.md](vertex-slice.md), [vertex-pro3.md](vertex-pro3.md) and prym.md, especially its §6, first. This argument uses their geometric hypotheses. It removes one apparent extra upper class in the branch descent. It does **not** prove there are no further global classes or that induced lower conditions have no local excess.

## The lattice and the division cover

Use \(R=H_X^\perp,\ \Lambda=\operatorname{Pic}\bar X/\mathbf ZH_X,\ \mathcal R=R/3\Lambda\). The inclusion \(R\subset\Lambda=R^\vee\) has index three, with quotient the degree modulo three. Let \(E\) be the Jacobian of \(t x^3+g(y,z)=0\), \(\epsilon\) the sign of the action on the three binary roots, \(\chi\) the cyclotomic mod-three character and \(\lambda=\sigma-\sigma^2\) with \(\sigma\) the order-three CM action. Denote \(\mathcal O=\mathbf Z[\zeta_3]\). Over the cyclotomic field \(\lambda^2=-3\). The companion flex differences form \(E[\lambda]\simeq\epsilon\).

Write \(A'=E\otimes R\), \(A=E\otimes\Lambda\), \(B=E\otimes_{\mathcal O}M\), with the semilinear notation of prym.md,
\[
 M=R_{\mathcal O}+\lambda\Lambda_{\mathcal O},\qquad
 A'\xrightarrow{a}B\xrightarrow{b_A} A.
\]
The inclusion \(R_{\mathcal O}\subset M\) gives \(a\) and the inclusion \(M\subset\Lambda_{\mathcal O}\) gives \(b_A\). The root form gives a principal polarization on \(B\). On \(M/\lambda M\) the images of \(R\) and \(\lambda\Lambda\) split as \(\mathcal R\oplus\chi\), since
\[
 M=R+\lambda\Lambda,\qquad \lambda M=3\Lambda+\lambda R
\]
over \(\mathbf Z_3\) in the basis \(1,\lambda\). Hence
\[
 F=B^\chi[\lambda]=\epsilon\chi\mathcal R\oplus\epsilon .
\]
The map \(\lambda:B^\chi\to B\) factors as \(a\lambda'\) with \(\lambda':B^\chi\to A'\) induced by multiplying \(M\) by \(\lambda\). On \(F\), this latter map is the projection to the second summand onto \(\ker a\), up to a fixed choice of sign and generator. In fact \(\lambda(\lambda\ell)=-3\ell\) for a line class \(\ell\), and \(-3\ell\) generates the radical of \(R/3R\). In the identification \(A'=\operatorname{Hom}(\Lambda,E)\) using the root pairing, \(\ker a\) consists of the homomorphisms \(D\mapsto\deg(D)T\) for \(T\in E[\lambda]\). For example a line class projects in the rational orthogonal space to \(L-H_X/3\), so pairing \(3\ell\) with any projected divisor is its degree up to sign modulo three.

Start with the **unlifted** curve \(C\to D\) given by \(u^3=\alpha_g/t\). We first use \(t=t_0\) so there is a marked point \(x_0\in C(k)\) over \(P'\) with \(u=1\). At a geometric point \(x\) use the isotrivialization to send the plane section to the companion cubic, and write \(P_L(x)\) for the point from a geometric line \(L\) of \(X\). Choose a geometric binary flex \(O\) of the companion. The map
\[
 f_O:C\longrightarrow A',\qquad
 D'\longmapsto \operatorname{res}_x(D')-\deg(D')O
\]
is defined initially where the sections are smooth. Indeed the hyperplane class restricts to \(3O\), so this depends on \(D'\in\Lambda\). It extends by properness. A change of \(O\) changes this map by an element of \(\ker a\), so \(f=a f_O:C\to B\) is defined over \(k\). The deck action transports \(f_O\) by a primitive CM generator on the target because \(O\) is fixed. Use the corresponding generator on \(B\) and \(B^\chi\).

At each ramification point of block \(i\) all the \(P_L\) specialize to the same binary flex \(O_i\), for a general slice avoiding the finite exceptional coincidences of lines and flexes. In the cusp chart of vertex-slice.md §7 this follows because the two coalescing coordinates have simple poles while the surviving-vertex coordinate has order zero. After multiplying the latter by \(u\), its relative order is positive since \(u^3\) has order \(-2\) on that chart. The surviving ratio of the coalescing coordinates is exactly the binary root marked by the cancelling factor of §7. Thus \(f_O\) at that point is \(D'\mapsto\deg(D')(O_i-O)\), and \(f\) is zero there.

Consider the pullback along \(f\) of the étale isogeny \(\lambda:B^\chi\to B\). The deck action lifts by the same CM unit on the division point \(y\). Above a ramification point it fixes every \(y\in F\); hence the quotient is étale over \(D\). This can be checked in an étale local trivialization of the division torsor over the strict henselization, where the deck action fixes every sheet. It also acts trivially on \(F\). The construction descends when \(\zeta_3\notin k\), since inversion of the chosen generator does not affect the quotient.

Geometrically the component \(\lambda'y=f_O(x)\) has deck translations \(\epsilon\chi\mathcal R\). It is connected. Indeed restricting \(b_A^\chi y\) to differences of lines gives precisely the \(\lambda\)-divisions of their section points. Their Kummer characters span dimension five on the ordinary surface by vertex-slice.md §7 and on a sufficiently ample slice by Lefschetz. They stay independent on \(C\) since a ramified cyclic triple cover cannot factor through a nontrivial étale cyclic triple cover. Here the restriction operation uses \(\Lambda=R^\vee\) and \(b_A^\chi:B^\chi\to\operatorname{Hom}(R,E^\chi)\). Since the group acting on this component has order \(3^5\), no larger geometric image is possible. Equivalently, the quotient over \(D\) is geometrically the restriction of the ambient elementary abelian cover.

On branch fibres in this component one has \(\lambda'y=D'\mapsto\deg(D')(O_i-O)\). The remaining coordinate \(v\in\epsilon\chi\mathcal R\) describes the 243 sheets. Subtract the division-torsor class at the marked point in order to normalize it to have a rational chosen lift. More precisely choose \(y_0\) with \(\lambda'y_0=f_O(x_0)\). Then
\[
 h(\gamma)=\gamma y_0-y_0,\qquad
 [h]=\partial_\lambda f(x_0)\in H^1(k,F).
\]
The \(\lambda'\)-projection of \(h\) is \(\deg(-)(O-\gamma O)\). The twisted action \(y\mapsto\gamma y-h(\gamma)\) preserves the chosen geometric component and fixes \(y_0\) over \(x_0\). The induced translations on branch labels \((v,i)\) are consequently the negative components of \(h\), with the origin of \(i\) chosen at \(O\). In particular, with consistent signs, if \(b\) is the sheet translation and \(c_g\) the root-orbit class then
\[
 \boxed{\quad (b,c_g)=-\partial_\lambda f(x_0).\quad}
\]
This proves **simultaneous** ordinary Kummer membership at \(t=t_0\). It does not imply ordinary Kummer membership for either component individually. One may make this construction over the whole smooth-section locus before restricting to the ample curve. Extension of the geometric component over the ambient surface follows from the unramified Kummer calculation there. The normalized descent is independent of the slice.

The corresponding inclusion of \(B^\chi\) in the Prym on the lifted cover can be seen directly. The map \(y:\widetilde C\to B^\chi\) just constructed is defined up to translations, inducing a \(k\)-homomorphism on Jacobians. Pullback by this map, with the principal polarization, gives \(i:B^\chi\to P\) since the deck action on the elliptic factors has nontrivial cubic character. On the \(\lambda\)-torsion the composition \(ji\) maps to the branch vectors given by the six linear functions in \(v,i\), modulo constants. Indeed the usual equivariant description of degree-zero invariant line bundles gives their characters at the fixed points. Concretely a \(\lambda\)-invariant line bundle in \(\operatorname{Pic}^0(B^\chi)\) is trivialized by the isogeny \(1-\sigma\). It therefore corresponds to a character of \(B^\chi[1-\sigma]\). At a fixed point \(r\) of \(\sigma\), choose \(z\) with \((1-\sigma)z=r\); the shift on this trivializing torsor is \(\sigma z-z=-r\). Thus the fibre character evaluates that linear form at \(-y(r)\). On the curve, invariant line bundles modulo pullbacks are recorded by the ramification coefficients modulo three, up to simultaneous constant since every ramification exponent is one. This identifies the image as asserted, and injectivity follows since all labels occur. Hence \(i,ji\) are both injective on 3-primary torsion, by the filtration by powers of \(\lambda\). The comparison identifies the upper projection of the branch-point cocycle with \((b,c_g)\) up to the corresponding dual identifications.

## A place that separates the summands

Suppose an auxiliary old finite prime \(q\) of residue characteristic different from 2 and 3 has the following local data.

* The line field is unramified and its arithmetic Frobenius \(g_0\) acts on \(\Lambda\) as an elliptic element of order three, meaning that it has no eigenvalue 1 in characteristic zero.
* The marked section is in ordered form \(t_0x^3+y^3+cz^3=0\) with \(v_q(t_0)=v_q(c)=2\) and \(-c/t_0\) a local cube. Hence the companion is locally soluble. Its binary-root sign \(\epsilon\) is locally \(\chi\) and \(c_g\) has nonzero inertia.
* We keep the twist class of \(t_0\) at \(q\).

Then
\[
 (0,c_g)\notin \partial_\lambda B(k_q),\qquad
 (b,0)\notin\partial_\lambda B(k_q)
 \quad\text{inside }H^1(k_q,F).
\]
Here \(\partial_\lambda\) is for \(\lambda:B^\chi\to B\).

First, the class \([(g_0-1)\ell]\in\mathcal R_{g_0}\) is nonzero. Otherwise there exists \(r\in R\) with \((g_0-1)(\ell-r)\in3\Lambda\). Apply \(g_0-1\) again. The result belongs to \(3R\), but \((g_0-1)^2=-3g_0\) on \(\Lambda\), since \(1+g_0+g_0^2=0\). This contradicts \(\deg(\ell-r)=1\bmod3\).

For the local calculation first pass, if necessary, to the unramified quadratic extension containing \(\zeta_3\). The line Frobenius becomes \(g_0^2\) and remains elliptic of order three. It suffices to rule out Kummer membership after this extension. Keep \(g_0\) as notation for the resulting line Frobenius. The underlying Fermat Jacobian has good reduction here. The diagonal Jacobian has inertia acting by a nontrivial cubic CM scalar because \(v_q(t_0c)=4\) is prime to three. To see this, rescale the first and third coordinates by their cube roots. The coordinate scalings by \(\zeta_3\) act by the same primitive unit on the Jacobian, being conjugate by coordinate permutations in a commutative endomorphism ring. The two exponents therefore add. The resulting inertia scalar on \(B\) has the same property because the line action is unramified.

Consequently the inertia-fixed 3-primary torsion of \(B\) is precisely \(B[\lambda]\). One can compute local Kummer images on the rational 3-primary torsion: over a residue characteristic different from 3 the pro-residue-characteristic subgroup and the prime-to-three torsion give no Kummer classes. More explicitly, quotient by an open pro-residue-characteristic subgroup and use the primary decomposition of the resulting finite group. Thus all Kummer classes arise by dividing a Frobenius-fixed \(\lambda\)-torsion point \(Y\) in \(B[\lambda^2]\).

Write the latter module as \(M/\lambda^2 M\) after a choice of generator for \(E[\lambda^2]\). Its inertia acts by a scalar \(1+u\lambda\) with \(u\ne0\bmod\lambda\) for a suitable inertia generator. The discrepancy of a division point on this generator determines \(Y\) uniquely and is a fixed nonzero scalar times \(Y\) under the identification with \(M/\lambda M\). As inertia acts trivially on \(F\), a class with inertia that of \((0,c_g)\) therefore requires \(Y\) proportional to the nonzero class of \(\lambda\ell\) modulo \(\lambda M\).

Use the lift \(\lambda\ell\bmod\lambda^2 M\) for a representative of that division point, ignoring a nonzero scalar. The CM Frobenius scalar is \(1\bmod\lambda\), because \(\epsilon\) is now trivial. Its extra contribution after taking a Frobenius difference and dividing by \(\lambda\) is in the line spanned by \(\lambda\ell\bmod\lambda M\). The \(\mathcal R\) coordinate in the Frobenius coinvariants is therefore the nonzero class of \((g_0-1)\ell\) computed above. A change of lift adds only a coboundary. This is incompatible with \((0,c_g)\), proving its nonmembership. Since the sum \((b,c_g)\) is Kummer, the other component cannot be Kummer either. This argument also proves \(b\ne0\).

For the full independent arithmetic image \(W(E_6)\times S_3\times\langle\chi\rangle\) the nonzero class \(b\) restricts to a surjective translation map on the kernel of that image. Indeed \(H^1\) of the displayed group on \(\epsilon\chi\mathcal R\) vanishes by the central involution acting by \(-1\), and \(\mathcal R\) is irreducible by the reflection argument in vertex-slice.md. Thus the full sheet translation group is present. If \(\chi\) or the binary field is not independent, this last deduction needs rechecking.

## Local selection

For full line image one may choose \(q\) split on \(\chi\) by Chebotarev: an order-three element acts trivially on a quadratic intersection. The requisite order-three action is, for example, a product of fixed-point-free rotations in an \(A_2^3\) root subsystem. If the cyclotomic field and line field are independent one may instead choose \(q\) inert on \(\chi\). One may use several such places at once. Take the primes sufficiently large and of good reduction for the geometric data. The open cuspidal part of \(\Gamma_2\) has smooth rational residue points by the Weil bound. In the ordered surface choose a \(q\)-adic point very near such a smooth cusp, at local transverse parameter of valuation one. In the notation of vertex-slice.md, the surviving vertex is \(v_2\), the two coalescing ones are \(v_1,v_3\). Their values vanish to order two with equal leading units after compatible lifts. This gives exactly the valuations above, and \(-c/t_0\) is a unit reducing to \(-1\), hence a cube by Hensel's lemma.

One can impose this choice in the specialization construction of vertex-slice.md §8. Work locally on the one-vertex surface \(V\) using the image of the chosen smooth-section point. Near this point ordered vertices still exist locally and the prescribed classes are open conditions. Choose a local smooth point \(x\) of this plane cubic and a general sufficiently ample local slicing curve on \(V\) through the marked point, transverse to the divisor of planes containing \(x\). For general choices the other intersections are also transverse with smooth plane sections. To justify the choice, the incidence of smooth plane sections with their points is smooth and its projection to \(X\) generically smooth. The local pairs above range over a nonempty analytic open of this incidence, so can avoid any prescribed proper Zariski closed subset. For a general \(x\), the locus of excluded planes through it on \(V\) is finite, and a general slice through the marked point avoids that finite set. All remaining plane sections over the local divisor are soluble because they contain \(x\). Approximate the local curves by a global curve and then use the Hilbert specialization with the local conditions in §4 of that note. Simplicity of the divisor and smoothness of its marked points preserve the chosen degree-one local factor and local solubility of every factor. At each chosen prime there is thus a completion of the resulting field equal to the original local field, with the stated data.

## What the local calculation gives, and what remains

The upper \(F\)-condition obtained by projection from the branch Selmer condition is contained in the ordinary \(\lambda\)-Kummer condition by local Tate duality and the dual lower inclusion from \(ji\). Consequently among the two component classes displayed above only their diagonal combination can occur in that upper space. On the lower side both components are automatic coboundaries in the full branch module for equal block sizes divisible by three: the differences of \(i^2\) and of the invariant quadratic form in \(v\), respectively, give the two linear translation classes modulo constants, up to invertible scalars. Thus one should **not** require exact lower equality with the ordinary Kummer space at the mixing place. Its excess is at least one there. This leaves the control of further classes, including the exact local excess at every old place, as a separate arithmetic problem.



## Exact excess at the prescribed mixing place

Assume the special slice and simultaneous good reduction from vertex-bad-prime.md, §§3–4. These hypotheses are stronger than merely prescribing the marked point. Let \(p\) be sufficiently large, \(c,t\) both of valuation 2 and \(t/c\) a local cube. On the smooth special curve after the common tame cubic twist, write \(u,s\) for the two commuting rotations, choosing them so that inertia is generated by \(\tau=us\) or its inverse. The lower map of curves is denoted
\[
 \pi:C\longrightarrow D=C/\langle u\rangle.
\]
Here \(C,D\) now denote the **lifted** curves. The reduction of \(C\) is the simultaneous cover of the chosen smooth base divisor on \(\widetilde B'\), as in §3 of the cited note. We use the following features of its special fibre.

1. On \(D\), \(\tau\) fixes the points over \(\Gamma_2,\Gamma_3\), with both sets nonempty. On \(C\) its fixed points lie precisely over \(\Gamma_2\), three points permuted by \(u\) above each corresponding point of \(D\). These follow from the valuation vectors and transversality. The slice avoids the exceptional intersections.
2. Above at least one such point of \(D\) all three lifts are rational over the residue field after adjoining \(\zeta_3\). Use the marked reduction over \(\Gamma_2\) and \(t/c\) a cube.
3. The geometric division maps and their fixed-point identities specialize as in vertex-theta.md, §4. More explicitly the split data are of fixed finite type in characteristic zero, so one can spread the maps after a finite field extension and exclude finitely many more residue characteristics. Normalizing by geometric translations does not change the induced maps on Jacobians.

Write \(L_F\) for the inverse image of the \(d\)-Kummer condition under \(F\to U\), and \(L'_F\) for its \(\chi\)-twist using \(e\). Denote by \(L_\lambda,L'_\lambda\) the ordinary Kummer conditions on the two lattice factors. Put \(g_0\) equal to the **original** local line Frobenius. Then
\[
 \boxed{\quad
 \dim L_F/L_\lambda=\dim\mathcal R_{g_0},
 \qquad \dim L'_F/L'_\lambda=\dim(\chi\mathcal R)_{g_0}.
 \quad}
\]
In the second expression the Frobenius acts by \(\chi(\mathrm{Frob})g_0\). In particular, for \(\chi(\mathrm{Frob})=-1\) and either a Coxeter element or an order-nine element, these excesses are \(1,0\). For split \(\chi\) they are \(1,1\) with either such choice. An elliptic order-three element at a split place costs more.

Here is the proof. First pass if necessary to the unramified quadratic extension containing \(\mu_3\). The \(\chi\)-twist becomes identical over that extension. Inertia acts trivially on \(F\), and on the lattice factor by a nontrivial scalar cube root of unity, since \(tc\) has valuation four. Its invariant 3-primary torsion on that abelian variety is therefore its \(\lambda\)-kernel. The ordinary Kummer group is disjoint from unramified cohomology and maps onto all possible ramified residues. Indeed the computation with \(M/\lambda^2M\) above identifies its inertia restriction with the full Frobenius-fixed part of the kernel, by multiplication by a nonzero scalar. This is precisely the space of possible residues by the tame inertia exact sequence. Thus only the **unramified** part of \(L_F\) needs to be computed.

Under the inclusion \(F\to Q\) from \(ji\), the condition on a cocycle is exactly vanishing upon mapping to \(H^1(K,Q)\), where \(K\) is the local field. An unramified cocycle represented by \(z\) at Frobenius dies if the specialization of \(z\) lies in the connected component of \(Q_0^\tau\); here \(Q_0\) is the good geometric special fibre. Indeed Lang's theorem solves \((\mathrm{Frob}-1)y=z\) there. We can take the 3-primary part of \(y\), and lift it using the unique lifting of prime-to-residue-characteristic torsion to the good model. The lift is inertia invariant. Conversely a cobounding point, if it exists, must be inertia invariant and must solve this equation upon reduction even if it is not torsion.

The characters in \(\epsilon\chi\mathcal R\) give \(\tau\)-invariant line bundles on the geometric special \(C\) whose fibre weights at the three points over any given \(\Gamma_2\)-point are equal. The complementary \(\epsilon\)-character has three distinct weights there. To verify this, normalize the map \(y:C\to B^\chi\) by subtraction of its value at one \(\tau\)-fixed point. It then intertwines \(\tau\) with a primitive scalar on the target: this is clear after composing with \(\lambda\), and the residual difference is constant, zero at the chosen point. Indeed on the companion the simultaneous rotation of the first and third coordinates acts by a primitive scalar on the Jacobian; changing the binary flex contributes only a constant. The fixed-point characters on pullbacks are therefore evaluations on differences of the \(y\)-values, as above. Over the points above \(\Gamma_2\), all line evaluations at each point specialize to the same flex on \(y=0\) in the diagonal plane, and the three lifts give its three distinct flexes by the same coalescing-vertex calculation with coordinates permuted. Their differences under \(\lambda'\) are nonzero degree characters in \(\ker a\). On the other hand, each root difference has value zero there. Its division by \(\lambda\) has value in \(E[\lambda]\) and is unchanged under \(u\); equivariance of that division under \(u\) follows by choosing the component \(\lambda'y=f_O\), or by evaluating the constant equivariance discrepancy at any \(u\)-fixed point over \(\Gamma_1\). This proves the assertion on weights. We have used the orthogonal decomposition of the reduced Hermitian form into the five-dimensional root part and the one-dimensional part, immediate from \(M=R+\lambda\Lambda\).

All equal-on-triples weights arise, modulo the common constant, from \(\tau\)-invariant degree-zero bundles on \(D\). Prescribe the weights by integral multiples of the corresponding fixed-point divisors on \(D\), using the invertible normal characters. Correct the degree at a fixed point over \(\Gamma_3\), where there is no fixed point on \(C\). Since \(\pi\) is étale over the chosen \(\Gamma_2\)-points, pullback realizes the prescribed weights. The difference on \(C\) has trivial stabilized fibre action after rescaling and hence descends to \(C/\langle\tau\rangle\). Its degree is zero, so its image lies in the connected component. After passage to \(Q_0\) this proves that every unramified root-part cocycle dies locally.

To see that the remaining weights are detected in \(Q_0\), every \(\tau\)-invariant geometric point of \(Q_0\) lifts to a \(\tau\)-invariant geometric point of \(J_{C,0}\). Indeed
\[
 H^1(\langle\tau\rangle,J_{D,0}(\bar\kappa))=0 .
\]
The kernel of \(1+\tau+\tau^2\) is the connected norm kernel of \(D\to D/\langle\tau\rangle\), as ramification makes pullback injective. The image of \(1-\tau\) is that whole kernel by dimension. Thus the difference of fibre weights at two points of the same fixed triple is a well-defined homomorphism on \(Q_0^\tau\): changing the lift by a \(\tau\)-fixed pullback from \(D\) has zero such difference. Choose a residue-rational fixed triple. The difference functional is Frobenius invariant and nonzero on the \(\epsilon\) coordinate. Hence a Frobenius value with nonzero \(\epsilon\) component cannot be a coboundary.

This proves that over the field containing \(\mu_3\) the excess consists exactly of the unramified root part. Descent to the original local field, for either twist, follows by restriction and corestriction of degree two, or by taking invariants in the tame cohomology sequence. The unramified groups are Frobenius coinvariants. Over the original field \(\epsilon=\chi\), so the two root parts have actions \(g_0\) and \(\chi(\mathrm{Frob})g_0\), giving the formulas.

Finally, the same mixing argument works for the Coxeter and order-nine line actions considered here, both of which satisfy \((g_0-1)\Lambda=R\). Its class \((g_0-1)\ell\) generates \(\mathcal R_{g_0}\) since \(3\Lambda\subset R\); this class is nonzero since the kernel of \(g_0-1\) on \(\Lambda\) is zero and \((g_0-1)^{-1}3\Lambda\subset R\) in the cases here. Alternatively, the characteristic polynomial of a Coxeter element is \(\Phi_{12}\Phi_3\), and that of an order-nine element is \(\Phi_9\). Both have value three at 1 and value one at \(-1\), so the index of \((g_0-1)\Lambda\) is three and the minus-eigenspace on \(\mathcal R\) is zero. To see the nonzero coinvariant without an inverse-lattice calculation, write \(\bar\Lambda=\Lambda/3\Lambda\). The endomorphism \(g_0-1\) has image \(\mathcal R\) and one-dimensional kernel. In both cases the multiplicity of \(1\) in the reduced characteristic polynomial is at least two. The single Jordan block at 1 therefore has length at least two. Its restriction to the image still has nonzero coinvariants and the generator of \(\bar\Lambda/\mathcal R\) maps to their generator. Squaring \(g_0\) in the unramified quadratic argument does not change this conclusion because \(g_0+1\) is invertible at three. The characteristic polynomials may also be checked from the simple reflections listed in vertex-slice.md for the Coxeter element, and from the minimal polynomial of a primitive ninth root for the order-nine case.


## Original slice before taking the degree-243 cover

There is a companion calculation for the original slice at the same type of local prime. Assume the simultaneous good reduction of the original curve with rotations \(u,s,\tau\) as before, with a rational fixed triple after the unramified quadratic extension. These local hypotheses can equally be imposed before lifting. In the notation of prym.md §6 put \(S=\epsilon\mathcal R\), \(w=\epsilon\). Then
\[
 L_w=\langle c_g\rangle,\qquad
 L'_w=\begin{cases}\langle c_g\rangle&\chi(\mathrm{Frob})=1,\\
 0&\chi(\mathrm{Frob})=-1,\end{cases}
 \qquad L_S=H^1(K,S),\quad L'_S=H^1(K,S^\chi).
\]
For the displayed equality for \(L_w\), the ramified root cocycle is killed in \(H^1(U)\) by the single-block-sum coboundary (all block sizes divisible by three). The unramified direction over the field containing \(\mu_3\) is detected as above by the difference of weights at two rational points of one fixed triple. In this case a lift of the \(w\)-generator is the pullback of a nonzero element of \(E[\lambda]\) by any line evaluation map. The target cubic rotation fixes the three flexes on \(y=0\) and their opposite-support divisor has three distinct fibre weights. This gives the required nonzero difference. For \(\chi(\mathrm{Frob})=-1\), \(H^1(K,\epsilon)\) has only ramified part and \(H^1(K,\epsilon\chi)\) only unramified part.

To check \(L_S,L'_S\), first all ramified residues are already achieved by the ordinary \(\alpha\)-Kummer condition for \(\alpha:A\to B^\chi\) and its twist. Indeed on the unramified quadratic extension a residue is represented by \(r\in R\) fixed modulo \(3\Lambda\) by the line Frobenius. Divide the corresponding vector of \(S\subset A[\lambda]\) by \(\lambda\) in \(A[3]\). Its tame inertia discrepancy is the desired residue up to a fixed nonzero scalar. Its Frobenius discrepancy is still in \(S\): the lattice difference belongs to \(3\Lambda\) and the CM scalar differs from 1 by a multiple of \(\lambda\). Thus the lifted vector maps to a rational point under \(\alpha\). Passing to character eigenspaces proves the assertion over the original local field.

The unramified root classes all vanish upon mapping to \(H^1(K,P)\). On the simultaneous special fibre write \(D_0\) for the bottom curve, \(D=C/\langle u\rangle\) and \(D_2=C/\langle\tau\rangle\). The root classes come by pullback from \(J_{D_0}[3]\), since the geometric five-dimensional part is pulled back from \(B'\) in vertex-slice.md §7. This identity specializes on the good model away from the finitely excluded small primes. Their pullbacks to \(J_{D_2}\) lie in the connected kernel of the norm to \(J_{D_0}\), as \(D_2\to D_0\) is ramified. The pullback of this connected kernel to \(J_C\) lies in \(P^\tau\) by the norm–pullback identity in the two degree-three quotients of the common \(C_3^2\)-cover. Thus these classes land in its identity component, and Lang's argument applies again.

For precision let \(a_g=[(g_0-1)\ell]\in\mathcal R_{g_0}\). The unramified ordinary \(\alpha\)-condition is the image of \(w^{\mathrm{Frob}}\to S_{\mathrm{Frob}}\) in the exact sequence \(0\to S\to A[\lambda]\to w\to0\). This follows by lifting to inertia-invariant torsion, which on \(A\) is \(A[\lambda]\). If \(\epsilon\) is trivial, the image is exactly \(\langle a_g\rangle\); otherwise it is zero. The twisted calculation replaces \(\epsilon\) by \(\epsilon\chi\).

At a Coxeter or order-nine prime it follows that
\[
 L_S=L_\alpha,\qquad L'_S=L_{\alpha^\chi},
 \qquad L_{b_A^\chi}=L_{b_A}=0 .
\]
Indeed the relevant plus-eigenspace on \(\mathcal R\) has dimension one and \(a_g\) generates its coinvariants. The minus-eigenspace is zero. For the two \(b_A\) maps it suffices to argue after the unramified quadratic extension. A Kummer class lifts a local point of \(A\), whose 3-primary torsion lies in \(A[\lambda]\). Every such rational point has degree zero modulo three, by \(a_g\ne0\). The map on the inertia-invariant torsion from \(B[\lambda]\) to this degree-zero subspace is surjective even on Frobenius invariants, by \(M/\lambda M=\mathcal R\oplus\chi\). Thus the ordinary \(b_A\)-condition is zero. The known lower excess \(\langle c_g\rangle\) at this place is exactly the root-orbit coboundary. This assertion concerns the prescribed place, not other primes of bad reduction or the places over 3.
