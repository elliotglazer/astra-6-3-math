> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 9886–10350*

## 116. Finite independent Z and a Smith-form obstruction at the old origin

This is a conditional endgame for the independent scalar coordinate Z of mixed-tower-audit §§136–137. It uses the idea of taking all nontrivial Z characters together discussed with exchange_nonnorm, and a high old displacement on a mixed auxiliary pair. The obstruction below uses actual simultaneous integral evaluations. It does not follow just from solutions separately normalized at every nontrivial character.

### 116.1. The common lattice and assumptions

Let $O=\mathbf Z_3[\zeta_3]$, with odd uniformizer $\lambda$, $k=\mathbf F_3$, $D=3^b$ and $w=Z-1$. For the moment suppose
$$
                  I\otimes_O K_0 \simeq K_0[Z]/[D]_Z,\qquad
                     K_0=\operatorname{Frac}O,                  \tag{494}
$$
where I is a Z-stable O-lattice and $[D]_Z=1+\cdots+Z^{D-1}$. In particular w is injective. One sufficient source of I is the image of the common integral point dual under the product of primitive origin functionals on the H-eigenvalue one lines, with $t=v=N=0$, one per nontrivial character of Z. It suffices to take one per orbit over $K_0$, provided **both** orbits for each order are used. If every component is nonzero and the system is a Z-equivariant map into that product, its rational image is all of (494) by the relatively prime factors. One must still check the simultaneous cochain and generation assertions below.

Use a Tate module $\mathscr T$ with symmetric residual form $\beta$ and invariant generator $T_0\in M=\mathscr T/\lambda$ of positive c sign. Let x,h be the horizontal and h first characters with c signs minus and plus, and let z denote the additive exponent of the independent Z coordinate. Thus the common specialization acts by the old action times $Z^z$, with X, H, Y specialized to one. Assume an integral cocycle P with values in $\mathscr T\otimes I$ for this action, representing $\lambda p_{\rm rat}$ of mixed-tower-audit §106, with:
$$
 P(g)\bmod\lambda =
        T_0\otimes\{x(g)R+h(g)S+[z(g)]_Z U\},\qquad
          R,S,U\in I/\lambda I,\quad wR=wS=0.                 \tag{495}
$$
The first x,h characters suffice in (495). This is the inflation formula when the error is a first cocycle on the product of the Heisenberg deck group and the independent Z group. Indeed X,H act trivially on I, hence the commutator Y has zero error. Commutation with Z gives $wR=wS=0$. Powers of Z give the displayed geometric sum.

Use upper restriction evaluations on which P has values in $\lambda I$ and on which the rows of $P/\lambda$ generate I over $O[Z]$. These may be scalarized combinations with the generator properties of (N180) and (N182). We require them to commute with changing the coefficient module and to kill boundaries and all first scalar rows to be discarded, in particular $xT_0,hT_0,zT_0$ and the old torsion Kummer. For example the evaluations can be taken on the common upper absolute group with the boundary and torsion annihilation of decision-product §100.3. If using contracted complexes, the same identities are required on the finite cochain data and must pass through simultaneous contraction.

At the old marker r assume the indicated tame frame has $I_r\mapsto Z$ and $F_r\mapsto H$ with other exponents zero on the good direct summand containing $T_0$. Assume
$$
                 w P(F_r)\in\lambda^{2b+a+2}
                              (\mathscr T_r\otimes I),            \tag{496}
$$
where a is the required terminal height. For instance the tame relation gives this if the old Frobenius and residue cardinality are one to that precision on the good part, and the other old inertia part is contractible. For a finite-order specialization require that the local tame relations at r give the stated congruence on the chosen tuple. The geometric series with residue-cardinality exponent must also be checked, as discussed below.

At a single distinguished conjugate pair q, cq impose
$$
 I_q=YZ,\quad F_q=XH,\qquad
      w P(F_q)=\lambda^B f_q P(I_q),\qquad B\ \text{odd},\quad B>a+1.
                                                                    \tag{497}
$$
Here $f_q$ is an integral automorphism of the local old lattice, with residue f such that $fT_0$ is independent of $T_0$. For cq use $I_{cq}=YZ,\ F_{cq}=X^{-1}H$, and residue $f_{cq}\bmod\lambda=-c f c^{-1}$. These conventions use the inverted conjugate tame inertia and the direct conjugate Frobenius. The old coefficients required in (497) follow from good reduction and limiting normalized residue cardinality one if the prescribed old Frobenius is $1+\lambda^B f_q$. The old place may vary with the tower. The same fixed B is used at the pair. This B, the displacement order, need not be the B of §113.

In fact at either unit-Z inertia, if the residue cardinality Q is $1\bmod D$ then $[Q]_Z=1$ on I by (494). With the old inertia trivial this gives the exact relation $wP(F)=(\rho(F)-1)P(I)$ after the specialization. Thus (492) with sufficiently many extra local digits supplies (496) for this relation. At the old tangency take the good summand. If one uses a unit power of Z instead, divide by the corresponding group-ring unit on both sides.

Here are the first and terminal hypotheses.

1. At sites other than the indicated exceptions, take the old conditions and the ordinary pure tests in (N238)–(N239), or the strengthened test of §134.3 there. For a quotient $I\to O/\lambda^l$ killing w, the projected P is an untwisted cocycle. If divisible by $\lambda$, require the divided cocycle through $l-1$ to satisfy these conditions off r, q, cq. At r use the condition of zero Frobenius. At q and cq allow the inertia in (497) for the moment.
2. Assume a first test W unramified at q, cq, strict at r, with the dual conditions at all other places and
$$
       \beta(f^{-1}T_0,W(F_q))
           +\beta(c f^{-1}T_0,W(F_{cq}))\ne0 .                    \tag{498}
$$
For example take $W=h_* T_0$ with $h_*$ c-positive, vanishing at r and nonzero on $F_q$. It suffices then that $\beta(f^{-1}T_0,T_0)\ne0$ with c an isometry. For an isotropic $T_0$ a compatible self-adjoint f on the residual eight-space interchanges $T_0$ with its isotropic dual in a hyperbolic plane and is invertible on the orthogonal complement. It can have zero trace by taking three plus and three minus signs on the complement. These are local linear conditions only.

3. Require that the untwisted terminal test excludes a lift through $a+1$ with **first** inertia zero at q and cq, first zero Frobenius at r, and nonzero upper evaluations at first level. Higher inertia at q and cq need not be assumed zero. For the two old terminal lifts the sufficient condition of mixed-tower-audit §131 is their local triviality at the exceptional sites through level a. This makes a last discrepancy pair only with the first digit. If more first obstructions are involved, the corresponding statement with the allowed higher inertia must be checked on them too. In particular a first test with a nonzero unramified reading cannot automatically be used for this last purpose just because it is allowed in (498).

### 116.2. The size and shape of the coefficient module

Let $J=I/wI$ and write a Smith factorization of w on an O-basis of I:
$$
              w=A\,\operatorname{diag}(\lambda^{k_i})\,C,\qquad
                  k_1\ge k_2\ge\cdots\ge0,\qquad A,C\in GL(I).
$$
Put $L_i$ equal to row i of $A^{-1}$, and $Q_i$ equal to row i of C. Denote by $g$ the number of strictly positive $k_i$. Then
$$
        \operatorname{length}_O J=\sum k_i=2b,\qquad
           \operatorname{tr}(w^{-1})=-(D-1)/2\in O .             \tag{499}
$$
The first follows by the determinant $[D]_1=D$. For the second, the terms for $\xi,\xi^{-1}$ in the sum of $(\xi-1)^{-1}$ add to $-1$. In particular the inverse matrix has denominators bounded by $\lambda^{-2b}$. By (496) one has $P(F_r)\in\lambda^{a+2}$ on the good part, so $S=0$ in (495).

By (497) at q and the corresponding relation at cq one has the exact equality
$$
          \lambda^B f_q L_i P(I_q)=\lambda^{k_i} Q_i P(F_q).
                                                                    \tag{500}
$$
For $k_i<B$, this gives $Q_i R=0$ modulo $\lambda$. For $k_i=B$ its reduction gives
$$
                 f T_0\,(L_i U)=T_0\,(Q_i R).
$$
Independence of these two vectors gives $Q_i R=0$ as well. For $k_i>B$ the same equality gives $L_i U=0$.

Take a residue linear combination of $L_i$ with $k_i>B$ which kills R. Lift the coefficients to O and write its row L. Then $Lw=0\bmod\lambda^{B+1}$ and $LP=0\bmod\lambda$. Consequently
$$
                         p_L=LP/\lambda\bmod\lambda^B
$$
is an ordinary cocycle on the original variety. Its first upper evaluations do not all vanish if the combination was nonzero. Indeed these are the L evaluations on the designated generating rows, and L on the closed fibre is nonzero. Multiplication of the generating rows by Z has no effect on that fibre.

Equation (500) says that the two first inertia readings of this class are
$$
         p_L(I_q)=c_L f^{-1}T_0,\qquad
                 p_L(I_{cq})=c_L c f^{-1}T_0                  \tag{501}
$$
modulo $\lambda$, where $c_L$ is the indicated combination of $Q_i R$ for $k_i=B+1$ only. The sign at the mate uses the two minus signs from the x-coordinate of Frobenius and the odd old displacement. There is no dependence on an unknown second coefficient of P. By global reciprocity against W the quantity in (498) multiplied by $c_L$ vanishes. Thus $c_L=0$. The terminal hypothesis now excludes every nonzero such combination since $B\ge a+1$.

It follows that at most one $k_i$ exceeds B, and if there is one, $L_1R\ne0$. In that case $Q_i R=0$ for every $i>1$. But (499) gives
$$
             \sum_i\lambda^{-k_i}(A^{-1}C^{-1})_{ii}
                                    =\operatorname{tr}(w^{-1})\in O.
$$
Since $k_1>k_2$, this forces $(A^{-1}C^{-1})_{11}=0\bmod\lambda$. Hence
$$
              L_1R=\sum_i (A^{-1}C^{-1})_{1i}\, Q_iR=0\bmod\lambda,
$$
a contradiction. In conclusion
$$
                            2b\le B g.                            \tag{502}
$$
This argument proves (502) under the stated terminal hypothesis without classifying the integral Z lattice.

### 116.3. A sufficient bound for g

Suppose the cochains are on a common deck quotient with additive x and h lifts to $\mathbf Z_3$, or finite high lifts with the same formulas modulo $\lambda^2$. Use arbitrary lifts $\widehat R,\widehat U$ of the first error rows in (495) and set
$$
     \widehat e(g)=x(g)\widehat R+[z(g)]_Z\widehat U,\qquad
               p=\frac{P-\tau\widehat e}{\lambda}
$$
with $\tau$ an old lift of $T_0$. There is no lift for S needed since $S=0$. These are integral cochains. Because $[D]_Z=0$ exactly on I, all central carries in the formula for $\widehat e$ vanish. Its differential has only the terms from
$$
                   x(g') [z(g)]_Z w\widehat R .
$$
For finite character lifts any omitted x carry is zero even after division by $\lambda$ and reduction, by taking sufficient precision.

Thus every functional on $I/(\lambda,w)I$ killing the three rows
$$
                  \widehat R,\quad\widehat U,\quad
                          w\widehat R/\lambda                    \tag{503}
$$
gives upon applying it to p a first cocycle on the original residual system. Indeed the differential is a combination of the old first displacement of $\tau$ times $\widehat e$ and of the displayed differential divided by $\lambda$, which all vanish there. The count with a nonzero S would add at most two rows. Suppose these projected cocycles satisfy the ordinary first problem relaxed at a bounded list including r and both q positions, and that this relaxed space has dimension at most g₀. At a split control with $\widehat e=0$ this is the old literal condition on $P/\lambda$. At a new pure control it suffices to have that same assertion on its normalized Frobenius. Require the generating upper evaluations to give the same rows on p as used above. Then the map from the annihilator of (503) to the relaxed first space is injective, by the generating evaluations and boundary annihilation. Consequently
$$
                  g\le g_0+3,\qquad 2b\le B(g_0+3).              \tag{504}
$$
For a finite number of relaxed good positions, an upper bound is the dimension of the known first problem plus the sum of the dimensions of their residual local cohomology. In particular this estimate does not pay a factor of D. To contradict (504) one must take $b>B(g_0+3)/2$ with all the inputs uniform, after the height and the first count have been controlled. This last step is precisely where the local enlargement of §115 is useful.

## 117. The residual implication in the fixed-Z endpoint

Use §§115–116. There are two separate arithmetic issues at the pair q, cq. One concerns the primary unramified condition and the other the lift of its tests. This section isolates the precise assertion needed at the exceptional length. In particular the first reciprocity test (498) alone need not justify §116.1(3).

### 117.1. Two first spaces

Let $W_r$ denote the untwisted first space with the unramified marker condition, unramified at q and cq, and the intended fixed conditions elsewhere. Use a perfect pairing between the switched marker inertia and the unramified marker Frobenius. Let
$$
                    W^0=\ker(F_r:W_r\to M_r).
$$
If the displayed map is onto, the first space with $F_r=0$ and arbitrary marker inertia, but still unramified at the q pair, equals $W^0$. Indeed pairing an incoming class with arbitrary elements of $W_r$ kills its inertia at r, and the converse inclusion is immediate. If the Frobenius map misses even one row the same reasoning gives only membership in the perpendicular of its image. In this case a further test at r is needed, or one must enlarge $W^0$ to the full switched space and verify the remaining assertions there. In particular, later occurrences of $W^0$ refer to the actual switched space, with that proviso.

Choose scalar rows $\mathcal D\subset W^0$ on which every upper evaluation vanishes. Require that the remaining first and terminal obstructions have joint kernel contained in $\mathcal D$ on $W^0$. For the strict terminal pair this condition follows from (N238)–(N239) and (N182) if the old torsion Kummer is in their kernel and their terminal two-by-two block is nonsingular. With extra rows require enough additional functionals to kill them modulo $\mathcal D$. One can first use first obstructions whose restriction to the extra rows is nonsingular and which kill the other rows, and then use the terminal rows. These are linear conditions on the **same** comparison.

Suppose a divided cochain $p_L$ as in §116.2 has zero first inertia at the q pair. For any fixed relative test of height e whose chosen lift vanishes locally there through that height, the obstruction on the first $p_L$ is zero if $p_L$ lifts through $e+1$ in the relaxed comparison. One checks this directly by the compact obstruction against the chosen test lift. Use zero local test through degree e at q and cq. The omitted local factors at precision $e+1$ pair the last discrepancy with the first $p_L$, and in an unramified test only its Frobenius pairs with the first inertia. The same reasoning applies at each other exception when its indicated strictness holds. Hence the old functional vanishes. For $e=1$ a nonsplit unramified test also works if $p_L$ is unramified through both digits. In general it need not work if $p_L$ is only unramified at first level.

### 117.2. A narrow sufficient test at length B+2

Assume the strict terminal pair at height a meets the preceding hypotheses at q and cq, and every additional test has height one and is unramified there. Assume the other sites give the intended adjunction with those tests, including the higher condition at r when required. Write
$$
               D_q=f^{-1}T_0,\qquad D_{cq}=c f^{-1}T_0 .
$$
Consider the two additional tests:
* For any first class in the relaxed comparison with first inertia a common multiple of $(D_q,D_{cq})$, that multiple is zero. A sufficient criterion is (498).
* For any first class $u\in W^0$ with a compatible lift through $a+1$ or two digits, whichever is larger, whose two second inertia digits are a common multiple of $(D_q,D_{cq})$, whose higher inertia digits are unrestricted, all the upper evaluations vanish. For this assertion it suffices to impose the strict terminal rows on u and the first-obstruction equations
$$
         L_j(u)=s\{\beta(D_q,W_j(F_q))
                         +\beta(D_{cq},W_j(F_{cq}))\}          \tag{505}
$$
for a common s and every additional first test $W_j$, and to check that all solutions lie in $\mathcal D$. Here the $L_j$ are the actual first obstructions, with a common sign convention absorbed into s. Indeed the local failure of unramifiedness of the lift of u is precisely the second inertia digit, paired with the original unramified value of each test. Alternatively it suffices that every such first test be orthogonal to the indicated inertia vector. Notice the distinction between a detector for the first test and a dual witness used for the second test.

Under these weaker hypotheses one still obtains $2b\le (B+a+2)(g_0+3)$. To see this suppose $k_1>B+a+2$ in the notation of §116.2. For all $k_i>B$ one has $L_iU=0$. If $L_1 R=0$, apply $L_1$ to P and divide by $\lambda$. This lifts through $a+1$ with zero inertia at the pair throughout those digits, by (500). It is excluded by §117.1 and the generating property of the upper evaluations. Thus $L_1 R\ne0$.

For $i>1$ with $k_i>B$, choose $L=L_i-c_i L_1$ killing R modulo $\lambda$. At $k_i=B+1$ the first inertia of $p_L$ is (501), with coefficient $Q_i R$. The first test gives $Q_i R=0$. No terminal or second test is needed at this length. At $k_i\ge B+3$ the divided inertia vanishes through two digits and the strict terminal tests work, so this is impossible. At $k_i=B+2$ the divided inertia vanishes modulo $\lambda$ but the next digit is exactly $(Q_i R)(D_q,D_{cq})$. Here the second test is the required exclusion. Thus $k_2\le B+1$, and $Q_iR=0$ for $i>1$ by the previous argument and (500). Again the trace in (499) contradicts $L_1 R\ne0$.

Even **without** the second test, there is at most one extra summand of length $B+2$. Two independent rows there give a nonzero combination killing both the initial R and the common coefficient $Q_iR$, after first adjusting by the leading row. Its divided inertia would vanish through two digits, a contradiction. The same reasoning shows that in the sole remaining case $L_1R$ and $Q_2R$ are both nonzero and the second-inertia scalar is a unit after the adjustment. This is the precise possible exception to the length bound under the first test only.

### 117.3. Why a scalar witness may leave this exception

Suppose after the strict old tests the remaining extra directions are a scalar $h_* T_0$ and a mobile b with
$$
                       C_1(h_*T_0,b)\ne0 .
$$
Let $\mathcal D$ include $h_* T_0$ but not b. Suppose the detector of the first test is $h_* T_0$ itself. The equation (505) against that witness now permits a nonzero b coefficient when $s\ne0$. The other first equation, against b, can determine the scalar coefficient instead of forcing $s=0$. Thus a nonsingular alternating pair and (498) by themselves are insufficient for §117.2. This is a linear compatibility observation, not an example of an arithmetic counterfamily. The second test is a real hypothesis in this argument.

## 118. Common finite-Z selection, one orientation and residual descent

This spells out sufficient inputs for §§116–117 starting at the presentation stage. It is useful to separate exact characteristic-zero quotient identities from the conditions that must be preserved before taking the point lattice. In particular no restriction of a cocycle of the primitive character **alone** to the trivial character is used.

### 118.1. One orientation per order suffices

In (494) one may replace $[D]_Z$ by the product of any nonempty subset of the distinct polynomials
$$
            G_{i,\epsilon}(Z)=Z^{3^{i-1}}-\zeta^\epsilon ,
              \qquad 2\le i\le b,\qquad\epsilon=1,-1 .
$$
The argument then uses
$$
 \sum k_j=p,\qquad
 \operatorname{tr}(w^{-1})
               =-\sum_{(i,\epsilon)}
                   \frac{3^{i-1}}{1-\zeta^\epsilon}\in O,          \tag{506}
$$
where p is the number of factors. Indeed each $G_{i,\epsilon}(1+w)$ is Eisenstein at $\lambda$, by reduction of the power of three in characteristic three and the exact valuation of the constant term. Its companion action contributes one to the determinant valuation. Its inverse trace is the negative logarithmic derivative at zero. Each summand in (506) has valuation $2(i-1)-1\ge1$. One can also include both orientations at order three together, contributing two to the valuation and $-1$ to the trace. A single primitive order-three factor alone does not have integral inverse trace.

Thus choosing one orientation for each $i\ge2$ gives $p=b-1$, still arbitrarily large. Replace $2b$ on the left of (502), (504), and the conclusion of §117.2 by p. The precision $2b+a+2$ in (496) remains sufficient. The residual estimate in (503) is unchanged since the operator $[D]_Z$ still vanishes.

### 118.2. Passing a finite list to the origin

Fix b and use the **whole** finite list of selected scalar characters on the same upper tower. Suppose a finite module $\mathcal M$ over $O[[t,v]][Z]/(Z^D-1)$ with continuous H action as in decision-product §100 has been obtained. It need not be free over this ring. Assume the integral cochains of that section exist with their specified deck inflations for X,H,Y,Z and the old split controls, including:
$$
       C=\lambda p_{\rm rat}=\lambda p_{\rm int}+\tau\widehat e ,
                \qquad \tau\bmod\lambda=T_0.
$$
Here C is an actual integral cocycle, $p_{\rm int}$ an integral cochain, and the reduction of $\widehat e$ is the section cocycle. Keep the literal control equations for C, together with the corresponding mapping-fibre data before division, and a family of boundary-annihilating upper evaluations zero on the inflated correction. Require the evaluation rows of $p_{\rm int}$ to generate $\mathcal M$ on the common selection. For finite generating lists one may allow generation after the commuting coefficient actions, with the actions retained in the evaluation formulas. In the simultaneous construction the lifts and the evaluations must live on the **unsplit** module. This is stronger than generation after projection to each rational character.

For every selected $(i,\epsilon)$ assume that
$$
  (\mathcal M/(v,H-1,G_{i,\epsilon}))\otimes_{O[[t]]}
                      \operatorname{Frac}O[[t]]
$$
is nonzero. A sufficient criterion for this assumption is given below. Require that the local homogeneous identities needed for the upper evaluation and the active conditions in §116.1 hold on the whole quotient, or at least on a nonzero rational quotient for each factor with these identities continuing through the origin. At v zero H is linear. The scalar factor ring after tensoring is the field $\operatorname{Frac}(O[\xi_i][[t]])$ with $\xi_i$ an indicated root. Indeed $G$ is Eisenstein at the prime $(\lambda)$ in $O[[t]]$.

Take a nonzero functional into that field. Clear the common denominator on a finite generating list and divide all coordinates by the largest common power of t. The induced map after $t=0$ has values in $O[\xi_i]$ and is nonzero. Project the **original integral** module $\mathcal M$ by the product of all these maps and take its image I. There is no further division on individual rows. Its rational dimension is that of the selected product by the Chinese remainder theorem over $K_0$. The specialized cocycle P is the image of C with X,H,Y acting as one, hence is integral on I. All upper evaluations project together and still generate I, because the coefficient actions of t, v and $H-1$ are zero and the remaining action is that of $O[Z]$. Even if denominators at individual characters differ, their product projection as above forms a single integral image with the rows of C, the rows of $p_{\rm int}$ and the section errors. These data supply (495) directly by the deck relation, with the section vanishing at the identity.

Some local implications in this argument are worth noting.

* At a good horizontal place with limiting old action one, tame inertia $X^s H^u Y^v$ and normalized Frobenius one, the relation at $v=H-1=0$ is $(X^s-1)C(F)=0$. Here v in the specialization denotes $Y-1$, independently of the displayed inertia exponent. If $s\ne0$, the value is zero before specialization in t by injectivity in each character field. Thus the integral P has zero Frobenius simultaneously. To deduce the same after dividing a projected class by $\lambda$, use that the zero reading holds in I itself. With split Z there is no extra factor in the tame equation.
* If a position instead has inertia Y and Frobenius $X^rH^s$ with $r\ne0$, limiting old action one and Z split, the same reasoning gives $P(I_q)=0$. Here the resulting condition is unramified. These two implications presume the limiting coherent local readings exist and the given tame equations hold on them. An identity known after reduction modulo $\lambda$ alone would not suffice.

* At a tower-split old control the term of $\widehat e$ comes from the identity of the deck group. Use normalized lifts there, and the integral Kummer datum of $p_{\rm int}$. Thus when $LP$ is divided by $\lambda$ that local condition is still satisfied, and the cocycle constructed from (503) has the ordinary first local condition. More generally use the asserted properties of the simultaneous mapping-fibre datum. At r and q use (496) and (497), checking the actual compatible local exponents and the tame norms, including the part of the old module removed at r. A fixed displacement in the first bullet or a Frobenius which involves Z there requires a separate computation.

### 118.3. A sufficient rational factor criterion

For a selected orbit put $\pi=\xi_i-1$ and $O_i=O[\xi_i]$. In this paragraph $K_i=\operatorname{Frac}(O_i[[t]])$ and $B_i$ is the completion of $O_i[[t]]_{(\pi)}$. The following are sufficient conditions at this **one** factor, repeated on the common arithmetic grid. Use $M_i=\mathcal M/G_{i,\epsilon}$, and $M_i^\circ$ its torsionfree image over $O_i[[t,v]]$. One may equally take an equivariant quotient. Assume:

1. There is a nonzero generalized-one part of $M_i^\circ/(\pi,v)$ after extending to $k((t))$. For example, a nonzero torsionfree horizontal image for some sufficiently high finite Y order, with H of three-power order, suffices if it kills the module torsion. It suffices to have such images at infinitely many Y orders for the indicated Z orientation. Indeed a common nonzero annihilator of the torsion specializes nontrivially for all but finitely many of those orders by Weierstrass preparation on a nonzero coefficient in t. Use the actual image lattice. Localizing that image at the central coefficient uniformizer and reducing gives a nonzero $k((t))$-quotient with H unipotent; if the scalar ring is enlarged first, use spans and extend the residue field accordingly.

2. The horizontal hull comparison satisfies the presentation and tensor hypotheses of mixed-tower-audit §136.3 on the full generalized-one block, with $\pi$ in place of $\lambda$, $m$ odd and the two post-scaling first blocks invertible as stated there. In particular the horizontal field block after extension to $\operatorname{Frac} B_i$ is a quotient of that presentation with *induced* telescope. Require that the degree-m residual characteristic polynomial for J is irreducible. A single slope of denominator m suffices, including when the matrix has acquired a nonzero scalar factor from changing the Z orientation.
3. The symmetric H-invariant, c-anti-invariant tensor on the chosen torsionfree hull has the integrality properties of decision-product §113, or the meromorphic variant of §114 with the indicated regularity on the horizontal generalized-one part. Use only invariant clearing factors of even horizontal $\pi$-valuation, nonzero on the horizontal field. Any complementary eigenvalues must reduce away from one and minus one. A continuous pro-three action at the origin gives the second exclusion. In checking the pole order, a denominator $1/(\xi_i-1)$ at the seven-dimensional marker has order one in $\pi$, independently of the ramification of $O_i/O$.

For clarity, a nonzero generalized-one part in item 1 suffices even before taking a double dual, provided the module in that item is already torsionfree over $O_i[[t,v]]$. Localize and complete at $(\pi,v)$. The map into the double dual is injective because the module is torsionfree. If the hull had no such eigenvalue on its closed fibre, H minus one would be invertible on each subsequent grade, which is a quotient of copies of the closed fibre since $\pi,v$ are fixed. Intersections of the original module with the powers of the maximal ideal of the hull induce a separated descending filtration contained eventually in the maximal ideal times the original module, by Artin–Rees. This contradicts item 1. The same assertion would be false without removing the original module torsion or accounting for its survival.

Apply the parity argument with uniformizer $\pi$, for which $c(\pi)/\pi=-\xi_i^{-1}$ is minus one on the residue field. In particular c must have the given action on this orientation. The conclusions in (N251) remain the scalar pair $(1,0)$ and its complement $(2m,m\bmod2)$. Both single choices contradict parity, so H has the exact eigenvalue one. To descend from the completed field note that the torsionfree module and its double dual agree over the horizontal discrete valuation ring at v. The rational eigenvalue condition for the original quotient is an ordinary matrix-rank condition on the horizontal fibre, preserved and reflected by field extension. Thus the corresponding quotient in §118.2 is nonzero.

This criterion does not assert that a nonzero image for one fixed joint Y,Z slope exists, or that the upper presentations, primitive parity, and matching local controls follow from each other. They have to be proved on the same towers. The criterion also distinguishes the origin conditions after the integral product projection from the localized conditions used to find the functionals. In particular it does not replace (505) at the exceptional label.

### 118.4. Orders of choices

A conditional contradiction follows by taking a fixed displacement order $B\ge a+2$ odd, assuming the relaxed first dimension in §116.3 is bounded by a fixed $g_0$, and then choosing $b$ with $b-1>(B+a+2)(g_0+3)$. In §115 use a residue-extension exponent $b'$ sufficiently larger than b to give $2b'+1\ge 2b+a+2$ in (492). Install the whole finite list of Z orders through $3^b$ on this field. For each chosen order the assumptions above may use infinitely many Y orders and sufficiently many horizontal orders over each of those. A uniform presentation on the finite Z list and finite-order arithmetic preserving the old terminal and signed tests are required. Under these conditions and the two tests of §117.2 the bound (506) contradicts the choice of b. Neither a single high Z orientation nor a collection of separately normalized first cocycles would give that conclusion.

### 118.5. Logical limitation of the simultaneous criterion

Mixed-tower-audit §139 gives a serious test for these hypotheses. Suppose nonzero rational cohomology classes on all the indicated finite character factors are available without the use of points upstairs. On a subgroup L cutting out the whole tower, suppose that $(\mathscr T\otimes K_0/O)^L=kT_0$ and that the ordinary saturated boundary tests of (N256) are available. Then (N257)–(N258) supply the **same** integral shape (495) and the same upper generation, by normalizing the finite product of rational classes against a unit minor on L. This works for a product in (506) as well, since its coefficient ring is O-free, the indicated factors are relatively prime over $K_0$, and $[D]_Z=0$.

In particular the common integral projection in §118.2 is sufficient for the module identities, but its existence by itself does not distinguish a point system from this formal model. A rational normalization by boundaries is harmless for pure readings with scalar tower Frobenius and old Frobenius both one, for the exact tame equations at the other sites, and for the split Kummer conditions under the saturation hypotheses of §139. A proof of all the assumptions in §§116–118 would therefore have to defeat the formal model as well, or use an additional condition unavailable under its boundary changes. The analytic reason to suspect persistence is the odd skew presentation discussed in §139.3. In particular this note makes no claim that the second test in §117.2 is available in such a comparison.

### 118.6. Checking the primitive switch for the finite-Z list

Here are precise sufficient parity conditions for the finite characters used in §118.3(1). This comparison only obtains the local inputs and the primitive rank under the stated hypotheses. A common integral module and a nonzero horizontal image as in §118.3 are separate requirements.

Let $d=3^j>D=3^b$ be the common order of H and Y and let $E/K$ be the cyclic h field of degree d. Take $n$ a power of three with $d^2\mid n$ and $n/d>d$. In the tower use $X^n=H^d=Y^d=Z^D=1$, $HXH^{-1}=XY$, with Y and Z central. Fix a primitive value for X of order n, a primitive value for Y of order d, and any one selected value for Z of order $3^i$ with $2\le i\le b$. These are characters of the commutative subgroup over E. Work over its coefficient ring with $v_\varpi(\xi_n-1)=1$. We have $v_\varpi(\lambda)=n/3$. Allow the compatible conjugate embeddings of the old scalar ring. At a good tame place with old inertia trivial, write $a_I$ for the scalar inertia displacement and $A_F$ for the complete Frobenius operator on this lattice. Use the following two elementary rules.

* If $a_I$ is nonzero and $v_\varpi(a_I)<v_\varpi(A_F-1)$, the residual Kummer condition is zero Frobenius and arbitrary inertia.
* If $A_F-1$ is a scalar of order e times an integral automorphism with $0<e<v_\varpi(a_I)$, the residual Kummer condition is unramified. The case of trivial inertia is included by putting $v_\varpi(0)=\infty$.

In fact the local fixed points in the torsion module are represented by lattice vectors divided by the smaller displacement, modulo the lattice. Their residual Kummer cocycles have readings obtained by applying the two displacement operators to these representatives and reducing. The smaller displacement yields a surjective residual reading and the other yields zero. This computation uses the good-prime local Kummer identification with the fixed part of the torsion module and assumes the places are away from three. A summand with a prime-to-three inertia operator having no fixed vector contributes no residual cohomology.

Apply the rules to the following actual lifts.
   
1. At $I=X^s H^aY^\ell$, $F=1$, s nonzero, with old residual Frobenius one, put $d'=d/\gcd(d,a)$. The relative inertia is $I^{d'}$ and its X component is $X^{sd'}$. Conjugation by H adds only a Y component. Choose $n/d>3^{v_3(s)}d$ simultaneously on this finite list. Thus the inertia displacement has order $3^{v_3(s)}d'$ and the Frobenius displacement has order at least $n/3$. This is pure, including the case of a fixed large horizontal multiple $s$ in §113.
2. At the q pair in (497), or at $I=Y,F=X^{\pm1}H$, E is unramified of full residue degree d. The relative Frobenius is $F^d=X^{\pm d}$ since $d\mid\binom d2$. Its displacement has order d times an integral unit matrix in the sense of the second rule, namely $A_{F^d}-1=\varpi^d U$ with U invertible, since the old residual Frobenius is one. The inertia displacement has order $n/d$ because Y has strictly larger character order than Z. Thus the condition is unramified, including at q despite its nontrivial central inertia. The same argument applies if the two central exponents are changed with the Y exponent a unit.
3. At r the unramified degree is d again. On the good rank m summand the inertia displacement from Z has order $n/3^i$ and Frobenius has displacement of order at least $n/3$. Thus this condition is pure, independently of the relative orientation of Y and Z. An old order-two moving summand stays contractible if it was contractible before the twist. We require the old residual Frobenius on the good summand to be one throughout, as in §115. Since E has only one place over r, the switch here is a single odd-rank switch for odd m.

No assumption that the unramified E comparison has small actual rank is made in these local calculations. For the parity step assume that the unramified-at-r residual comparison on E with the other indicated local conditions has dimension congruent to the residual torsion dimension modulo two. A sufficient set of conditions is e8-parity §172.1, with its h lift and division requirements, $\operatorname{rad} C_h=hT$, $\dim W\equiv\dim T\bmod 2$, and no new residual invariants. In particular the lift of h through one extra digit and the division property must be verified if that sufficient condition is used. Assume also the signed local-index rule for the c-stable switch at r, the primitive Selmer parity comparison and finiteness needed to pass to point rank. The index change modulo two is m, since the signed difference of dimensions of the switched seven-space is congruent to its dimension. The residual torsion is unchanged. Consequently the primitive rank is odd on each of these selected characters for all sufficiently large n at the given d. This calculation does not apply to the single order-three orientation at r without an extra old displacement estimate. It makes no parity assertion if any other place has an uncompared change.

## 119. A scalar test of the fixed-Z hypotheses

There is a further check on §118.5. Subject to the usual scalar parity input, the formal classes in mixed-tower-audit §139 can already be produced by characters of the **abelianization**, before using H or the horizontal tensor. This gives a conditional incompatibility statement. In particular, if a proposed realization has all the following properties and uses the full saturated tests, checking (505) is a necessary place to look for a failure.

### 119.1. Scalar characters on the same grids

Keep b fixed. Assume a sequence of grids realizing the characters in §118.6 with horizontal orders tending to infinity. For each sufficiently large fixed horizontal order n, all sufficiently late grids must have the indicated quotient at that n, with the same local exponents or with exponents tending to the specified ones. Take the character on the **ground** group
$$
            X\longmapsto \xi_n,\qquad Z\longmapsto \xi_i,\qquad
                           Y,H\longmapsto 1,                 \tag{507}
$$
using $\xi_i$ of order $3^i$, $2\le i\le b$. This character exists on the product deck group, since it kills the commutator. It is enough to have one compatible orientation of $\xi_n$ over the given $\xi_i$ for each n. Use the compatible coefficient extension and assume the scalar parity comparison for this twist.

Suppose the ground residual problem with the unramified r convention has dimension congruent modulo two to the residual torsion, and no local comparison outside the displayed list changes this parity. In particular the signed table of mixed-tower-audit §134.3 has dimension $m+6$ odd and one residual torsion direction. On the mixed positions in §118.6(1) the first rule there applies with the order of the inertia displacement now $3^{v_3(s)}$. At q and cq the inertia displacement has order $n/3^i$ and the Frobenius displacement order one, so these positions remain unramified at first. At the additional corrections $I=Y,F=X^{\pm1}H$ the inertia is trivial and the Frobenius displacement again has order one. At r the first rule gives the pure condition on the odd good summand, as before. Thus there is one odd switch on K, without any h induction. Under the parity input this gives nonzero rational Selmer cohomology at (507). One can either require the corank parity directly or use the primitive point parity and finiteness as in §118.6. The latter use of points is just the ordinary cyclic twist theorem on K.

### 119.2. Limit of the scalar cochains

The precise compactness needed in this check is as follows.

* Use a bounded common number of profinite generators for the groups supporting the old action, the deck characters and these scalar cocycles. The groups may be quotients of a fixed finitely generated free profinite group $\mathcal F$. Mark a fixed list of tame frames and the coefficient and local control maps. Require a convergent subsequence in which all limiting relations needed for the residual comparison occur as limits of relations on the finite grids.
* Require the old split controls in these presentations to be closed linear conditions on the limit of the cochains, defined over O and preserved by coefficient extension. They can be finite evaluation relations, or any family of continuous linear relations with values in O on the old split group. A rational Kummer condition imposed by restriction to a fixed subspace of the old local cocycles, including the boundary space, has this property on integral cocycles when its integral lattice is saturated. At nonsplit places in the displayed list it is enough for this step to retain the literal tame readings, the limiting old Frobenii and the absence of additional control equations. Any other equations required for the comparison must be included and checked separately.
* The good part and contractible complement at r must give
$$
             \xi_i\rho(I_r)-1 \text{ invertible over }
                           \operatorname{Frac} O[\xi_i].           \tag{508}
$$
This holds at a good identity summand with the order-two moving part used above. Here $x(I_r)=0$ on all the grids. Assume the only old local conditions at r are those preserved by all rational boundaries.

For example a bounded number of moving primes over a fixed field with fixed residual splitting field permits the bounded-generator reduction. Adjoin $\mu_3$ and cut out the residual representation by a fixed finite Galois extension. On its absolute subgroup the scalar action, the congruence subgroup of the old action, and the additive module of an integral cocycle form a pro-three semidirect system. Thus they factor through the maximal pro-three quotient unramified outside the fixed and moving bad sets. This quotient has bounded generator number, by the dimension of $H^1(-,\mathbf F_3)$ and the pro-three generator criterion. Indeed the Kummer description bounds that dimension by the fixed unit rank, a fixed torsion allowance, the class group three-rank and the number of allowed primes upstairs. The number of primes upstairs is bounded by the fixed field degree times the downstairs count. Add generators for the fixed finite quotient. This argument is for fixed b and can allow the fixed field to depend on b. It requires that all the representations and cocycles be unramified off the indicated sets.

One may take limits of the kernels of the maps from $\mathcal F$ by diagonalizing their images on a cofinal sequence of finite quotients of $\mathcal F$. The limiting compatible closed normal subgroup is their inverse limit. Every element of it is approximated by relations on the finite grids. Convergence of the markings follows by compactness on each fixed finite list, with diagonalization for countably many specified markings. Local maps themselves can be kept by marking lifts of a dense generating set and its needed words. Passing arithmetic adjunction or a dimension bound to this limiting presentation is an additional requirement if these were previously known only on individual finite grids.

Fix i and then n. Normalize a nonzero rational scalar class on each sufficiently late grid by the unique rational boundary change that makes its entire value on $I_r$ zero. This is possible by (508) and leaves a nonzero cocycle. Rescale so all of its $\mathcal F$-generator values are integral and at least one is a unit. This suffices for integrality on all of $\mathcal F$ by continuity and the integral coefficient action. Compactness gives limiting generator values with a unit. They define a cocycle on the limiting group. Indeed evaluation on a convergent sequence of words is continuous jointly in the action, the generator values and the word, as one sees by reducing the semidirect product modulo each fixed power of the coefficient uniformizer. The cocycle therefore vanishes on the limiting kernel. It satisfies the specified limiting controls and cannot be a boundary by its normalization at r. The normalization and subsequence for each choice of n may be different, since the limiting marked group was already fixed.

### 119.3. Interpolating down to the old origin

Put $R_i=O[\xi_i][[t]]$. Use the representation
$$
             g\longmapsto \rho(g)\xi_i^{z(g)}(1+t)^{x(g)}
$$
on the common limiting group. Here x is the inverse limit of the scalar exponents and z is needed modulo $3^i$. Work with free generator values of cocycles on $\mathcal F$. These values are unconstrained before imposing the group relations, since they give a homomorphism to the semidirect product by the defining property of $\mathcal F$. Every relation gives homogeneous linear equations over $R_i$ in the generator values. Their coefficients can equivalently be obtained by evaluating the cocycles with a single unit entry and all other generator entries zero. Impose the normalization at $I_r$ and the specified linear control equations as well. On split groups the old action has no varying scalar part. All evaluations commute with specialization to $t=\xi_n-1$.

At a mixed position with old limiting Frobenius one the tame equation forces the normalized cocycle value on Frobenius to be zero at each sufficiently large n because $\xi_n^s\ne1$. At a correcting position with $I=Y,F=X^{\pm1}H$ and old limiting Frobenius one the inertia value is zero by the same argument. These homogeneous equations can thus be imposed at this step. The assertion uses limiting normalized tame norm one, or the corresponding exact tame reading identity. No such zero condition is imposed on the q pair with fixed old displacement.

Let the total number of generator coordinates be l. By §119.2 every $l$-row minor of the homogeneous system vanishes at infinitely many $t=\xi_n-1$. A nonzero integral power series over this finite coefficient DVR has only finitely many such zeros by Weierstrass preparation, after removing its coefficient content. Thus all these minors vanish identically. This holds even for an infinite family of equations, by taking each finite choice of rows. In particular at $t=0$ the system has a nonzero vector over $\operatorname{Frac}O[\xi_i]$, and (508) ensures again that the class is nonzero. This gives a rational class at every selected Z factor with only the old action and independent Z remaining. It is not an assertion about the specialization of any chosen point upstairs.

### 119.4. Consequence for the endpoint

Take the product of these classes, clearing a common denominator so it is integral on the order $A=O[Z]/\prod G_{i,\epsilon}$. Such clearing is possible on finitely many generator values because A is a full O-lattice in the product of the fields. Assume (N256) on the common upper subgroup L, with $G/L$ the indicated deck group, and take the full saturated evaluations of mixed-tower-audit §139.1. Then §118.5 applies. Both zero readings imposed in §119.3 are preserved by rational boundary changes at the origin, since the corresponding operators on boundaries are zero. The exact tame identities at q and r are preserved. The split Kummer conditions pass by saturation as in §139.2. The product therefore gives all the common lattice, error and generation hypotheses in §116, with no extra point comparison after (507).

It follows that if these scalar inputs hold, together with the uniform bound on $g_0$, the residual exclusion in §117.1, the strict terminal and other adjunction assumptions of §117.2, and the detector (498), then for
$$
                         p>(B+a+2)(g_0+3)
$$
the second exclusion in §117.2 **must fail**. In fact the product just constructed has $k_1>B+a+2$ and the proof of §117.2 forces exactly one further length $B+2$, with nonzero $Q_2R$ and a nonzero upper evaluation of the adjusted divided class there. Its first value and second inertia provide an actual solution of (505) outside the discarded space in the common comparison. The same conclusion holds with the switched space enlarged as indicated in §117.1 if all its required bounds and tests hold.

This explains why solving (505) merely by adding ordinary scalar controls of these types would require a separate argument that a hypothesis used here fails. The possible differences include an upper evaluation or a local primitive relation that is not preserved by the rational boundary normalization, or a change of the parity comparison on the ground scalar characters. The latter would have to preserve the desired primitive comparison over E by a separate mechanism. In particular the conditional obstruction in §§116–118 is not a proof of general termination.

### 119.5. Direct residual check for the two extra columns

There is also a finite-dimensional incompatibility of the proposed *linear* sufficient test in §117.2 in the usual six-column table. It is independent of the passage to limiting scalar characters. Write
$$
       W^0=D_0\oplus U_0\oplus B_0,\qquad
       D_0=\langle xT_0,\kappa T_0\rangle,\quad
       U_0=\langle\eta,z_{\rm old}\rangle,\quad
       B_0=\langle \theta,\theta'\rangle.
$$
For this paragraph assume every additional first test is a row of the ordinary first form $C_1$ on $W^0$. Assume $D_0$ is radical, $B_0$ is nonsingular and orthogonal to $U_0$, and $U_0$ is in the radical for $a>1$. The latter holds when these two columns have true lifts in the comparison through level two. For $a=1$ assume the two terminal rows are the corresponding first rows. In both cases take the two terminal rows to be nonsingular on $U_0$. These assumptions also describe the analogous larger table with any even nondegenerate supplementary space in place of $B_0$.

Denote the functional on the right in (505) with $s=1$ by $\ell$. Suppose it kills $D_0+U_0$. For the stipulated strict terminal columns this is automatic on $U_0$, and at q with $B>1$ the torsion reading $\kappa(F_q)$ vanishes. The x column has opposite Frobenius signs at q and cq and hence cancels if c is an isometry fixing $T_0$. Suppose there is a detector (498) in $W^0$. Then $\ell|B_0\ne0$. There is a unique nonzero $u_B\in B_0$ with $C_1(u_B,-)|B_0=\ell|B_0$. For $a>1$ add the unique element of $U_0$ that kills the two terminal rows. This does not affect any equation (505). For $a=1$ no correction is necessary by orthogonality. The resulting vector solves (505) for **every** first test in the table, as well as the strict terminal equations.

Thus these equations alone cannot imply the desired exclusion if the discarded space projects to zero on $B_0$. This remains true if it projects to the line of a detector there, because $C_1(u_B,\theta)\ne0$ for a detector $\theta$ and the form is alternating. In particular making the extra pair nonsingular and orthogonal as in mixed-tower-audit §134.3 cannot prove the stated sufficient condition. This argument alone does not give an actual compatible higher lift of the constructed vector. The stronger conclusion in §119.4 uses its extra assumptions, in particular that the rows discarded in the argument are killed by the saturated evaluations used there. If a different set of upper evaluations discards a further visible direction, that assumption must be rechecked.

### 119.6. Returning the scalar test to finite grids

For bounded fixed b the group-limit version in §119.2 admits a useful refinement. It avoids inferring a terminal obstruction or a reciprocity theorem on an abstract limiting group. Assume the group and marking compactness of §119.2, with kernels $K_j\triangleleft\mathcal F$ tending to $K_\infty$ in the topology described there. Assume the deck quotients are the full Heisenberg products with independent Z, with orders of X tending to infinity and fixed or growing compatible three-power orders of H and Y. In the product limit require the full deck quotient. Normalize the projections on $\mathcal F$ to converge in every fixed finite quotient of the deck group. Write $L_j$ and $L_\infty$ for the preimages in $\mathcal F$ of the kernels of the respective deck projections. Then
$$
                         L_j\longrightarrow L_\infty
$$
in the same topology.

Indeed any limit of elements of $L_j$ is in $L_\infty$. To see the reverse approximation, take a pro-three Sylow subgroup of $\mathcal F$. Its image in every finite three-group quotient is the whole quotient, and its image in the limiting pro-three deck group is also all by compactness. Choose lifts of the limiting X, H and Z there, and use their commutator for Y. Their images at level j generate for large j, by reduction modulo the Frattini subgroup. More explicitly their abelianized coordinates in $(X,H,Z)$ and their central commutator coefficient tend to the standard ones. An element with deck image tending to the identity can be corrected by a word in these lifts tending to the identity. For any fixed integer q, on large grids that image has every coordinate divisible by $3^q$ in the standard ordered coordinates. The subgroup with those coordinates is the closed subgroup of $3^q$-th powers, since the group has class two, $3^q$ is odd, and the ordered coordinate powers generate it. The lift from the free pro-three group on the chosen lifts therefore admits the correction within its own closed subgroup of $3^q$-th powers. These subgroups tend to the identity in the profinite topology since every finite quotient has finite exponent. Let q increase sufficiently slowly. This proves the approximation, also when a coordinate order is bounded.

Two consequences concern the upper evaluations.
   
1. Suppose (N256) holds on all finite $L_j$ with the same residual generator. Choose a unit minor as in §139.1 of mixed-tower-audit on each $L_j$. The number of words is bounded by the old Tate rank. After taking a subsequence the words and the coordinate choices converge, and the minor remains a unit on $L_\infty$. The invariant assertion modulo $\lambda$ for $T_0$ persists. The minor implies (N256) there, since if $d_L b$ is integral then the coefficients of b on $\tau/\lambda,b_2,\ldots,b_m$ are integral by applying that minor. It also rules out a rational invariant. Thus the required full upper normalization at the limit does not require a new torsion conjecture.
2. A finite list of upper evaluation rows generating I can be chosen from the normalized residual-coordinate tests in the proof of (N257). Namely subtract the interpolation on the fixed unit minor from each coordinate evaluation and choose finitely many resulting rows generating I. At a late finite grid use approximating upper words and the same coordinate choices, subtracting interpolation with the new unit minor. These finite tests still annihilate all saturated upper boundaries and vanish on the deck scalars. They converge to the chosen tests. In this version require any other to-be-discarded rows to be killed by these full tests as well, for instance because their upper restrictions are saturated boundaries.

Finally choose a fixed integer $M>B+2b+a+5$. The limiting cocycle P of §119.4 modulo $\lambda^M$ has values in a finite group and the semidirect action can be included in its target. As a map on $\mathcal F$ it thus factors through a finite quotient. It kills $K_\infty$, hence kills $K_j$ for every sufficiently late j, by equality of the images of the kernels in that quotient. The finite actions also agree there for these coefficients by convergence of the generator actions. Thus this *same* reduction is a cocycle on the late finite grids. Formula (495), the indicated tame readings to the necessary precision, and the pure or unramified zero readings imposed in §119.3 transfer by convergence of the markings. The evaluations in item 2 on its upper restriction divided by $\lambda$ generate I modulo $(\lambda,w)$ there, by continuity and the finite generation test on the limit. At the old split places require that the marked maps and the local lattices are fixed or have the same evaluation and membership conditions at the finite precisions used. This is automatic for fixed maps evaluated on finitely many words with a fixed saturated local condition. It is an additional hypothesis when the local fields or the local conditions change.

Apply §§116–117 on these late finite grids. All uses of the cochain require only finite precision. For example (496) costs at most $2b$ digits in solving for its Frobenius value, (500) uses at most $\max(B,2b)$ digits in cancellation, and the remaining divisions and terminal tests use at most $a+2$ more. The trace identity is an identity on the original integral lattice I and requires no cochain precision. Consequently the incompatibility in §119.4 applies with the dimension, duality and strict terminal hypotheses verified on the **finite** comparisons and with (N256) there. The transferred reduction is a cochain, not necessarily the image of any integral point functional on these grids. An extra hypothesis specifically involving such a functional does not transfer by this argument.

## 120. A finite version of the scalar obstruction

For a fixed b one can dispense with the passage to a limiting group in §119.2–6. Here is an explicit sufficient finite-grid criterion. It is useful when the upper tests and local adjunctions are known on each actual arithmetic group but the scalar Kummer choices need not be coherent across grids.

### 120.1. A minor estimate

Let $O_i=O[\xi_i]$, $\pi_i=\xi_i-1$ and $e_i=3^{i-1}$, so $(\lambda)=(\pi_i^{e_i})$. Take any matrix A with l columns, with possibly infinitely many rows over $O_i[[t]]$. Take r distinct exponents $m>i$. At each of these exponents choose any primitive $3^m$-th root $\xi(m)$ in the fixed algebraic closure. Suppose the specialized matrix at $\xi(m)-1$ has a kernel vector modulo $\pi_i^r$ in $O_i[\xi(m)]$ with at least one unit entry. Then
$$
  \text{every full minor of } A(0) \text{ belongs to }(\pi_i^r).
                                                               \tag{509}
$$
Indeed each full minor $f(t)$ is zero modulo $\pi_i^r$ at all the chosen arguments by the adjugate identity. Order the exponents increasingly. The distinguished Eisenstein factor at m is
$$
    G_m(t)=(1+t)^{3^{m-i}}-\xi_i^{a_m},
               \qquad \xi_i^{a_m}=\xi(m)^{3^{m-i}}.
$$
The quotient by $G_m$ is the indicated coefficient DVR, by Eisenstein and monogenicity. Division by the first such factor gives $f=G_m f_1+\pi_i^r g$ with integral series. At each later argument the factor $G_m$ has $\pi_i$-valuation $3^{m-m'}<1$ for the corresponding later $m'>m$, since the two roots being subtracted have different orders. Hence $f_1$ vanishes there modulo $\pi_i^{r-1}$. Iteration and $v_{\pi_i}G_m(0)=1$ prove (509).

The row span of $A(0)$ is finitely generated over $O_i$. Its Smith factors therefore give a primitive vector modulo $\pi_i^{\lfloor r/l\rfloor}$ annihilated by all the rows. If that span has rank less than l one can use an exact primitive vector. The proof is valid when the rows arise from all relators of a profinite group. In particular there is no bound needed on the number of relators.

### 120.2. A single arithmetic grid

Use the finite list (506), with $i\ge2$ throughout. Fix
$$
 M>B+2b+a+5,\qquad K=M+2b+3.
$$
Take a single finite grid with the deck coordinates and local conventions of §§116,119.1. Assume the split controls are saturated literal linear conditions, including local boundaries. More explicitly they are imposed on cocycle values by O-linear equations, with the following reduction property. For coefficients in any finite free O-lattice J, satisfaction through $\lambda^l$ of those equations and the cocycle equations implies the required finite local conditions at that precision. It suffices to use a fixed saturated subspace of the literal values at a finite list of local generators, including all boundary values, if membership there detects the required finite local condition. Use zero tower characters at these controls. Outside the split controls and marked frames assume unramifiedness or other homogeneous conditions with the same reduction property.

Use a free profinite cover as in §119.2 supporting the scalar cocycles, old action and deck characters, on which the upper subgroup is defined by the deck kernel. Let l be the number of free generators times the old Tate rank. For each selected $i,\epsilon$, require at least
$$
                             r_i=l e_i K
$$
distinct exponents $m>i$ below or equal to the available horizontal exponent. Require the scalar conclusion of §119.1 for these exponents on this very grid, with $n=3^m$. In particular there are nonzero rational classes with the indicated local conditions. Require the mixed and extra correcting positions to have old good Frobenius displaced from one by a multiple of $\lambda^{lK+2}$, with normalized tower Frobenius one on the mixed positions. At the extra corrections use $I=Y^\ell,F=X^{\pm1}H^u$ with $\ell$ a unit and old inertia trivial. The scalar displacement of F has valuation less than one in units of $\lambda$ there. At all these positions require the normalized tame norm one modulo the relevant character orders. At the q pair retain (497), and at r retain (496) with the stated sufficient Frobenius and norm precision. In particular these last two types are **not** subject to the growing old precision requirement on the other positions. Take the old inertia on the good part at r trivial, and that on the moving complement such that the inverse in (508) is integral on the complement.

These are finite size requirements. With bounded l for fixed b, simultaneous lifting to arbitrarily large horizontal orders and arbitrary old precision on the specified positions provides room for them if the scalar conditions are maintained. If only the old Frobenii converge and the marked cochain presentation varies, the estimate still applies on any grid meeting the displayed bounds. There is no assumption that h has a distinguished eigenvalue on a point module in this criterion.

On the free group lift the finite x character to $\mathbf Z_3$ by lifting the values of its generators. It need not descend to the arithmetic group. Use this lift to form the linear equations in §119.3 on the free generator values over $O_i[[t]]$, including the equations on **all** relators of the given arithmetic group and the zero value at $I_r$. At every indicated m the action descends and is the specified scalar action. At $t=0$ it descends as well. It is only at these arguments that descent of the action is used.

Impose also zero Frobenius at the mixed positions and zero inertia at the correcting positions. The scalar classes at the arguments need satisfy these additional rows only modulo $\lambda^{lK}$. In fact normalize their cocycles at $I_r$ by a rational boundary and then to a unit among the generator values. All their readings are then integral. At a mixed position the scalar inertia displacement has $\lambda$-valuation less than one. The tame relation gives the Frobenius reading by dividing the old Frobenius displacement times the inertia reading by this scalar displacement. At a correcting position the scalar inertia is one and the full Frobenius minus the tame norm is invertible over the fraction field, so the inertia reading is zero. This proves the required estimates, with no condition of exact zero on a finite-grid reading that only has high valuation.

The minor estimate, since $\pi_i^{r_i}$ generates $(\lambda^{lK})$, gives at $t=0$ a cocycle $P_i$ through $\lambda^K$ primitive modulo $\pi_i$, zero at $I_r$, with the required extra zero rows and linear controls to this precision. Here and below i labels the chosen orientation as well. A cocycle modulo $\lambda^K$ on the free group that kills every relator is an actual cocycle modulo that ideal on the arithmetic group. Each step used an integral extension of O and the same finite group data.

### 120.3. Simultaneous finite normalization

Set
$$
         A=O[Z]/\prod G_{i,\epsilon},\qquad
               \widetilde A=\prod_i O_i .
$$
Use any continuous integral lifts P of the just-constructed tuple, with values in $\mathscr T\otimes\widetilde A$. Its cocycle defect lies in $\lambda^K$ times this module. Take L the upper kernel and assume (N256) for the full old representation on L. Apply the unit-minor interpolation of (N257) on L, giving
$$
         q=P-d_\chi u_*,\qquad
         u_*\in\mathscr T\otimes\widetilde A+
                              (\tau/\lambda)\widetilde A .
$$
Here $\chi=Z^z$ and the lift of the residual invariant is $\tau$. The values of q on L are integral. Define I as the **A-submodule of** $\widetilde A$ generated by the coordinates of $q(L)$. These are exactly the residual-coordinate evaluations after subtracting the fixed minor, so they are obtained by saturated boundary-annihilating tests on P. In general I need not be an ideal of $\widetilde A$.

We have
$$
                         \lambda^{2b+2}\widetilde A\subset I.
                                                                 \tag{510}
$$
First, if the projection to some $O_i$ were contained in $\lambda^2 O_i$, the identity of §139.1 with its possible defect in $\lambda^K$ would give
$$
           q_i(g)\in\lambda\mathscr T_i\quad\text{for all } g.
$$
Indeed the values of $(\rho(l)-1)q_i(g)$ are in $\lambda^2$ for the elements l in the unit minor, so the coefficients on $\tau/\lambda,b_2,\ldots$ are divisible by $\lambda^2$. Since $P_i(I_r)$ is zero modulo $\lambda^K$, (508) would then give $(u_*)_i\in\lambda\pi_i^{-1}\mathscr T_i\subset\pi_i\mathscr T_i$, where $\mathscr T_i=\mathscr T\otimes O_i$. This contradicts the unit generator value of $P_i$. The projection of I is an $O_i$-ideal because A surjects onto $O_i$, and thus contains $\lambda^2 O_i$ at every i. Next A contains $D\widetilde A$. Indeed the idempotent of any selected orbit in $K_0[C_D]$ becomes integral upon multiplication by D, by the character sum formula. Multiply it by an integral lift of any element of that factor and project to A. This proves (510) since $D=3^b$ generates $(\lambda^{2b})$.

Now repeat the same unit-minor argument **on I**, since all defects in $\lambda^K\widetilde A$ are in I by (510). It gives
$$
 q(g)\in\mathscr T\otimes I+(\tau/\lambda)I,\qquad C=\lambda q .
$$
The cocycle defect of C is zero modulo $\lambda^M I$ by (510). On L, $C/\lambda=q$ and the saturated tests generate I. The residual error on G is in $T_0(I/\lambda I)$, vanishes on L and is a deck cocycle. It has precisely (495), including the zero error on Y. This establishes the simultaneous shape on an actual finite group presentation to the required precision.

At the mixed positions $d_\chi u_*(F)$ lies in $\lambda^{lK+1}$ times the old module with $\widetilde A$ coefficients. At the corrections $d_\chi u_*(I)$ is zero. Thus the required zero readings hold modulo $\lambda^M I$. At the tower-split old controls, interpolation uses ordinary saturated boundaries on the old action, so the assumed linear equations hold on q there modulo $\lambda^K\widetilde A$. Since q has values in I there, they hold modulo $\lambda^M I$. This is where the stated local reduction property is used. At r and the q pair, apply the tame relation directly to C modulo $\lambda^M I$. The geometric sums act exactly as in §116.1 on I, so (496)–(497) hold to the necessary precision. In particular the fixed displacement $B$ at the two q positions has not been increased.

Consequently §119.4 applies on this single grid with the stated finite hypotheses. There is no assumption of a common point lattice in this last argument. The lattice I was constructed from scalar cochain evaluations alone. If all hypotheses there other than the second test hold and $p>(B+a+2)(g_0+3)$, the exception $k_2=B+2$ and a nonzero adjusted class in (505) follow. A proposed use of stricter evaluations or a genuinely point-dependent integral gauge has to explain why the finite construction does not supply them. This test of the endpoint is conditional on the scalar input and the precise reduction and evaluation hypotheses above.

### 120.4. Including a genuine upper Kummer condition

In the finite argument even an upper Kummer condition can be retained, if the classes at (507) are supplied by ordinary genuine points. One must distinguish the **whole** upper point space from a designated rational isotypic summand.

Let L be the absolute subgroup of the finite deck field and let $B_{\rm up}$ be the free quotient of the completed old point lattice over that field. Let $B_{\rm sc}$ be the intersection with a deck-stable rational subspace of $B_{\rm up}[1/\lambda]$ containing the restrictions of the scalar classes of §120.2 after rational coefficient extension. One can always take $B_{\rm up}$ for this assertion when the scalar classes are Kummer on the upper field. One may take just the saturated sum of the requisite scalar character spaces, provided the scalar classes restrict there. Assume the literal Kummer lattice on L is saturated in integral cocycles, that its quotient by saturated boundaries identifies with $B_{\rm up}$, and the upper torsion is as in (N256). These assumptions hold for the usual full Kummer lattice with the identification from the Kummer sequence. The quotient of integral cohomology by that lattice injects into the Tate module of the Weil–Châtelet group, which is torsionfree. The saturation of ordinary boundaries is the preimage of the torsion subgroup in cohomology.

Let $\mathcal U$ be the lattice of integral literal Kummer cocycles on L with free class in $B_{\rm sc}$. It includes $\mathcal B^+$ of (N257) and
$$
                       \mathcal U/{\cal B}^+=B_{\rm sc}.
$$
It is finite free over O and saturated even in the module of all continuous functions $L\to\mathscr T$. Indeed if $\lambda f$ is a cocycle then so is f, and the two saturation assertions give the rest. Hence a basis of $\mathcal U$ is independent as functions modulo $\lambda$ and admits a finite unit minor on coordinate evaluations. Interpolate on this minor and require every coordinate value on L to equal its interpolation from that minor. These are homogeneous linear equations over O. Their solutions over an O-free coefficient lattice J, also modulo $\lambda^a J$ for any a, are precisely the literal linear combinations of the basis with those coefficients.

Add **all** these equations to the matrix of §120.2, using lifts of L to the free group. The column count l is unchanged, even if the upper point rank grows very rapidly. At each sampled character, restriction gives the old coefficient action on L. Integral normalization at r followed by the primitive rescaling gives integral generator values, and the rational upper Kummer property gives membership in $\mathcal U$ after extension of coefficients, by saturation. Thus the extra equations hold there. If the bounded free cover is a quotient of an absolute group, use lifts of the images of all the upper words, including the ones in the unit minor, and inflate the resulting cochains back to the absolute group.

Now $P|_L$ of §120.3 satisfies these equations modulo $\lambda^K\widetilde A$. Subtracting the rational boundary used to construct q does not change them since its restriction is in $\mathcal B^+\otimes\widetilde A$. All q values on L are in I. By (510) and the unit-minor criterion,
$$
     q|_L\bmod\lambda^M I \ \in\ \mathcal U\otimes I/\lambda^M I.
$$
This is an actual finite-precision combination of integral upper Kummer cocycles. It is stronger than an assertion that separate rational scalar classes exist.

### 120.5. Generation and equivariance

The free class of the last display gives a deck-equivariant surjection
$$
                   B_{\rm sc}^{\vee}\longrightarrow I/\lambda^M I
                                                               \tag{511}
$$
with the given action on I. Indeed for $l\in L$ the twisted conjugation formula for q differs from invariance by the boundary $(\rho(l)-1)q(g)$ modulo $\lambda^M I$. By §120.3 $q(g)$ lies in $\mathscr T\otimes I+(\tau/\lambda)I$, so this is a saturated boundary. Hence the projected class in $B_{\rm sc}\otimes I/\lambda^M I$ is invariant. Evaluation on it by dual vectors gives (511). To see surjectivity, coordinate evaluations after subtraction of the fixed boundary interpolation are integral functionals annihilating $\mathcal B^+$, therefore define elements of $B_{\rm sc}^{\vee}$. Their values on the class generate the target over A by construction, and the image is A-stable by equivariance. The same reasoning permits upper boundary-annihilating homogeneous linear restrictions common to all the sampled scalar points, provided they hold integrally and are imposed in the free generator system.

There is no claim that (511) lifts to an equivariant map to the torsionfree I, or that it comes from the dual of an upper lattice supported only on primitive **nontrivial Y** characters. Scalar restrictions have Y trivial in characteristic zero. A comparison depending specifically on a restriction to that disjoint rational sector, a compatibility across growing precision on the same grid, or a stricter integral choice of local primitives must be justified separately. Merely requiring an upper Kummer representative and finite-level generation from the whole point module does not remove the finite scalar obstruction.
