> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 5–90*

## 1. Statement

Keep the centre in the open specified in §2 and make one extra open local prescription on the axis of the pencil. Its place $v$ can avoid any fixed finite set. Write $A$ for the pencil Prym, $U$ for its signed operator, $M=A[U]$ and $\eta$ for the mark of [conductor_three (52)–(53)](conductor_three.md). There is a scalar twist $A_t$ with the following properties.

* The class $\eta$ remains locally Kummer everywhere.
* The sum of the first signed Selmer dimensions modulo torsion Kummers is odd. Under the rank input the ordinary rank over $F$ is odd, equivalently the Eisenstein rank over $K$ is odd.

The scalar can be either the initial choice or a modification of it. This works with initial scalar $1$, and also with any locally admissible initial scalar when its class at $v$ is left free. Subsequent changes supported modulo cubes at good split primes outside the protected set and locally cubes on that set preserve the parity. To preserve the mark at the new primes one can require complete splitting of the residual data there.

This addresses the parity and first local conditions. The implication from genuineness on a twisted Prym to a point of the surface, and construction of the global two-digit lift needed for the proposed switching argument, are separate questions.

### Integral order-three automorphism

Write $\pi:D\to D_+$ for the étale double cover with involution $\iota$ and $\Delta=1-\iota$. Write $\widetilde U$ for the full correspondence on $\operatorname{Jac}(D)$. The kernel of $\Delta$ is precisely $\pi^*\operatorname{Jac}(D_+)$. Indeed over an algebraic closure every invariant line bundle descends. Rescale an isomorphism with its pullback by the involution to make its square one, and apply étale descent. The degree is divided by two, preserving degree zero. Equality on geometric points suffices in characteristic zero. The image of $\Delta$ is the Prym $A$, by dimension and connectedness.

The correspondence satisfies $\widetilde U\pi^*=-\pi^*$ on degree-zero classes. On the étale open the correspondence applied to the two points of a pair gives all the other three pairs, each with its two points. The full fibre contribution factors through $\operatorname{Jac}(\mathbf P^1)=0$. It follows that $1+\widetilde U$ factors through $\Delta$ as an integral morphism $A\to\operatorname{Jac}(D)$. Restricting to $A$ gives $1+U=2B$, with $B$ landing in $A$ by connectedness of its image. Consequently
$$
             \sigma=-(1+U)/2=-B,\qquad
             1+\sigma+\sigma^2=0,\qquad \sigma^2-\sigma=U
$$
give an actual order-three automorphism on the original Prym. It preserves the principal Prym polarization since $U^\dagger=-U$ and $U^2=-3$. Negative Galois elements send it to its inverse. Thus cubic scalar twisting makes sense over $F$ and leaves the first module unchanged.


## 2. Choosing the extra place

Over characteristic zero consider pairs $(P,L)$ where $P$ is a smooth point of $X$ and $L$ is an axis through $P$ inside its tangent plane. There is a dense open with these properties.

* $P$ is off the surface lines, the tangent section has an ordinary node at $P$, and the axis avoids the two tangent directions of the node. Thus $L\cap X=2P+Q$ with $P\ne Q$.
* The pencil line in dual space has ordinary tangency to the dual surface at $T_P X$ and is otherwise transverse in the ordinary smooth locus.

Use the ordinary-tangent open of [conductor_three §19](conductor_three.md). For general $P$ the plane of hyperplanes through $P$ contains no curve component of the exceptional closed subset of the dual surface. Each such component would force $P$ into the common proper linear subspace of its hyperplanes. Thus a general pencil in this plane through $T_P X$ misses the exceptions. At $T_P X$ the second fundamental form on the dual surface is nondegenerate by inversion of the differential of the Gauss map, so contact is exactly two in general. Tangency elsewhere at $T_R X$ would require $R\in L$ and $P\in T_R X$, as well as $R\in T_P X$. The line $PR$ would then lie on $X$, by the cubic equation, which is excluded.

For a general fixed centre $z$ outside $X$ the relevant $P$ range over the geometrically smooth integral polar curve
$$
                     F_X(P)=0,\qquad dF_{X,P}(z)=0 .
$$
Indeed the polar system on $X$ is base-point free, has ample class and is induced by the finite Gauss map. Bertini and connectedness give the assertion. The above open conditions on $P,L=Pz$ exclude only finitely many points for general $z$. To check this, add a point $z$ on $L$ to the incidence of tangent axes, an irreducible variety of dimension four dominating the three-dimensional centre space by the polar equation. Its bad closed subset has dimension at most three. The conditions are compatible with choosing the centre in [conductor_three §1](conductor_three.md).

Choose a sufficiently large finite place $v$ of $F$, of residue characteristic other than $2,3$, inert in $K$, with Frobenius of two-power order on the surface lines. Indeed in the joint Galois group take an odd power of a negative element to remove the odd part of its order, and apply Chebotarev. Such Frobenius fixes a surface line since there are $27$. Exclude the finitely many bad specializations of the polar, incidence and covering data. By the curve Weil bound at all sufficiently large such places there is a residue point of the polar curve away from the exclusions. This gives the required residue axis through the already fixed centre.

In the plane of axes through $z$ the basepoint discriminant has a simple zero at this axis. Indeed the double root has nonzero quadratic coefficient. Moving the point at that root transversely to $T_P X$ while retaining $z$ on the axis varies the constant term to first order. The third root stays simple. Thus choose local lifts with discriminant of valuation exactly one. The basepoint action at $v$ is a ramified transposition and fixes the third point. These open conditions can be combined with other disjoint local prescriptions and Hilbert conditions on the pencil.

In particular the decomposition group at $v$ on the surface lines, the three basepoints and $\mu_3$ together is a two-group. Write $L_0/F$ for this joint splitting field. The mark is zero locally, either by using the fixed surface line or by using the fixed basepoint in (53).


## 3. The local parity switch

Let $\mathcal O=\mathbf Z_3[\zeta_3]$ act via $\sigma$. For an abelian variety $B$ here use $\alpha=U:B\to B^\chi$ over $F$ and write
$$
 d_w(B)=v_3\#\operatorname{coker}(\alpha:B(F_w)\to B^\chi(F_w))
                    -v_3\# B(F_w)[\alpha] .
$$
The global parity formula with the principal Prym polarization is
$$
 \begin{split}
 \sum_w d_w(B)&\equiv s_+(B)+s_-(B)\\
 &\equiv \operatorname{rank}_{\mathbf Z} B(F)+
             \operatorname{corank}_{\mathbf Z_3}\Sha(B/F)[3^\infty]\pmod2 ,
 \end{split}                                                        \tag{1}
$$
where $s_\pm$ are the two first signed Selmer dimensions after quotient by torsion Kummers. This is the principal case of C23 §7 (earlier note `result.md`). Equivalently subtract the two Greenberg–Wiles dimensions with their rational kernels. Subtracting torsion Kummers in both signs removes in total the sum of the dimensions of these kernels, by applying the two maps to the finite rational primary torsion. The finite Cassels–Tate quotients have square order and the two signed maps are adjoints up to sign. Their kernel lengths therefore have even sum. The free and divisible Tate indices add to the displayed rank plus corank since the composite is $[-3]$.

At $v$ use this geometric input. Inertia on $T=T_3 A$ is cyclic of order six, generated by $h$ with $h^3$ acting by $-1$ on a rank-one $\mathcal O$ summand and by $+1$ on a rank-seven summand, the latter unramified. This is the ordinary simple-tangency calculation of [e8-monodromy](e8-monodromy.md). In fact one only needs the involution and the trivial action on the second summand. The decomposition
$$
                  T=T_{-}\oplus T_{+}
$$
is integral via $(1\pm h^3)/2$, stable by Frobenius since the inertia involution is unique. On $M=T/UT$ the minus summand is the reflection line of the transposition in §2. Indeed $E_1-E_2$ is a root of norm $-2$ and its orthogonal has dimension seven on reduction.

At a finite place away from three the local term $d_v$ is the difference of the lengths of the local three-primary torsion groups in the target and source. This follows from the formal open subgroup and the inverse up to three. These torsions are the fixed groups of $-\Phi$ and $\Phi$, respectively, on $(T[1/3]/T)^I$, for arithmetic Frobenius $\Phi$. The same applies with twisted inertia and Frobenius. The $T_-$ part has zero invariants even after either nontrivial tame cubic twist, since the cube of the inertia generator still acts by $-1$ there.

On $T_+$ before twisting the two lengths agree. They are the valuations of $\det(\Phi-1)$ and $\det(-\Phi-1)$, which agree since $U$ intertwines the two Frobenius actions rationally. There are no fixed rational vectors by finiteness of the local three-primary torsion. A local unit is a cube since the residue cardinality is $-1\bmod3$.

After a scalar twist by a uniformizer or its inverse the inertia invariants on this part are exactly
$$
             U^{-1}T_+/T_+\simeq T_+/UT_+ ,
$$
a space of dimension seven over $\mathbf F_3$. On this space $\Phi$ acts through a two-group by §2 and the first-kernel identification, since a scalar power of $\sigma$ is trivial on that kernel. Under the displayed identification the two Frobenii can be exchanged by a sign, which is harmless. A two-power order operator over $\mathbf F_3$ is semisimple and all its irreducible factors other than $X\pm1$ have even degree. Therefore the two fixed dimensions for $\Phi$ and $-\Phi$ have odd sum. We obtain
$$
              d_v(A)=0,\qquad
              d_v(A_\varpi)\equiv d_v(A_{\varpi^{-1}})\equiv1\pmod2 .
                                                                      \tag{2}
$$

This avoids a root number assumption and uses only the order-two part of the nontrivial local summand. Either valuation sign works. At a good place away from three where $\chi$ splits, $d_w$ stays zero after any scalar change since source and target are locally isomorphic. At a good place with unramified twist and nonsplit $\chi$ it also vanishes by the unramified determinant argument.


---

*Original lines 3720–3800*

## 67. Stabilized cyclic towers with the smallest pure first group

This gives necessary conditions on capitulation in one proposed small pure family. Unlike §§64–66, the consequences below use the arithmetic local conditions. They still leave an obstruction in the case of a single genuine point direction.

Use one cyclic tower through level $J$ with $\operatorname{Gal}(L_j/K)=G_j=C_{3^j}$, compatible generators $g$ and $D=g-1$. At $Q$ assume full tame inertia, good reduction off three, residual-split Frobenius $F_q$ with zero tower value and $B_q=(F_q-1)/\lambda$ invertible on $M$. The exponent $\nu_q$ of the chosen inertia generator is a unit. Take the other controls split, and assume unramifiedness elsewhere. Put $T=A(K)[\lambda]$, $r=\operatorname{rank}_O A(K)^{\wedge}$, $\mathcal A=\Sha(A/K)[\lambda^\infty]$ finite, and use the polarization and duality conventions of §50. All completed torsion upstairs is $T$ by good inertia and the shallow condition. At a single total place a retraction onto $T$ in the primary reduction splits torsion equivariantly, compatibly throughout. Write $\Lambda_j$ for its free complement. All local point readings below use primary reduction.

In the ordinary first cohomology relaxed at $Q$, write the local readings of $x$ as
$$
             m_q=B_q^{-1}x(F_q),\qquad p_q=-\nu_q^{-1}x(I_q).
$$
The ordinary first group $S$ has $p=0$. Suppose the pure first group $m=0$ is exactly $\langle\eta\rangle+a T$, with $a$ the residual tower character and $\eta$ ordinary strict on $Q$ and nongenuine. Assume the point ranks $\operatorname{rank}\Lambda_j$ grow unboundedly with $j$, uniformly for sufficiently long such towers. For instance a single rational constituent of growing exact order at each sufficiently high level suffices. The old data and the number of sites are bounded independently of $J$.

On $\bigoplus_Q M$ let $b(u,v)=\sum\nu_q\beta(B_q u_q,v_q)$, with the tame orientation factors included consistently. This is symmetric and nondegenerate. The global first relation is Lagrangian for the resulting cross pairing by Poitou–Tate. Its $m=0$ axis is diagonal $T$ in the second slot, and the $p=0$ axis includes diagonal $T$ in the first slot from the old torsion. Thus $T$ is isotropic, the first projection is $T^\perp$, and modulo torsion in each slot the relation is a self-adjoint graph
$$
         p=H m,\qquad H:\mathcal D=T^\perp/T\longrightarrow\mathcal D .
$$
Its kernel $E$ is the image of $S$ on the first axis modulo torsion. In other words $E$ is the quotient of $S$ by the marked class and the old torsion Kummers.

### 67.1. Passage past an earlier layer

Write $L$ for the simultaneous primary point readings modulo diagonal $T$, $V_j=L(\Lambda_j)$, and
$$
      B_j=\ker\big(H^1(K,A)\longrightarrow H^1(L_j,A)\big),
               \qquad C_j=B_j\cap\mathcal A .
$$
These groups increase with $j$. At $Q$ the local image of a cyclic cocycle with generator value $Z$ is measured faithfully by its inertia reading $\nu_q Z_q$ in $M$. This follows from good reduction and the prime-to-three formal kernel, or directly by the local cohomology of the totally ramified cyclic extension on completed points. At the split controls and at the other unramified good places the image is zero. Hence $\lambda B_j\subseteq C_j$ and the orders of $B_j$ are bounded by $\#\mathcal A\cdot3^{\sum_Q\dim M}$.

For any $\bar Y\in(\Lambda_j/\lambda)^G$ write $DY=\lambda Z$ literally in the complement. Then $N Z=0$ and the first comparison
$$
                  x_Y=d(Y/\lambda)-z_Z
$$
is in relaxed cohomology, where $z_Z$ denotes the cyclic cocycle with generator $Z$. Its readings are $(Y_q,Z_q)$ by the inertia and Frobenius choices. Thus an invariant first vector with zero $L$-reading restricts to the marked line modulo torsion Kummers. This proves that the kernel of $L$ on the invariant first space has dimension at most one. In this assertion one can subtract old torsion before applying the pure hypothesis. A torsion-free residual vector is recovered from its Kummer after restriction to the tower, by Kummer injectivity.

The total number of Jordan blocks in $\Lambda_j/\lambda$ is now bounded by $1+\sum_Q\dim M$, and every socle vector in $D(\Lambda_j/\lambda)$ has zero reading. Thus for high enough levels there is exactly one block of length greater than one and its length tends to infinity. Its socle realizes $\eta$ upon restriction, so the old marked Weil–Châtelet class capitulates. If $i<j$ and the long block at $j$ has length greater than $3^i$, every point from $L_i$ maps modulo $\lambda$ into the sum of the singleton blocks and the image of $D$ at $j$. The reading kills the latter and is injective on the former. In particular
$$
  R\in\Lambda_i,\quad L(R)=0
               \quad\Longrightarrow\quad R\in(D,\lambda)\Lambda_j. \tag{153}
$$
Also $V_i\subseteq L((\Lambda_j/\lambda)^G)\subseteq V_j$ and $H V_i\subseteq V_j$, applying the comparison above to the singleton part. This also justifies membership of $V_i$ in $\mathcal D$.

There are such levels with $B_i=B_j$ and $V_i=V_j$ in every sufficiently long tower. Indeed select successively levels with the required gap in block length, then use the uniform bounds on the number of strict increases. Write $B,C,V$ for the common groups and image. One obtains
$$
  HV\subseteq V,\qquad C=\lambda B,\qquad
  V\cap E=m\{x\in S:\operatorname{WC}(x)\in C\}/T.                 \tag{154}
$$
For the middle equality, a cyclic cocycle representing an element of $C_i$ has generator value $Z$ with all local readings zero. It belongs to the torsion complement. Equation (153) gives $Z=D R+\lambda W$ in the larger complement. Taking norms gives $NW=0$ there, so the inflated class belongs to $\lambda B_j$. For the last assertion any $v\in V\cap E$ has an invariant representative at the upper level. Its comparison has second reading zero modulo $T$, so subtract a tower-character times torsion to obtain an ordinary first class capitulating there. Conversely if an ordinary first class capitulates at that level its restriction is a point Kummer, and at each site the chosen Frobenius belongs to the local subgroup upstairs. This recovers its first readings from that point. In particular the last space has dimension $r+\dim C[\lambda]-1$.


### 67.2. An ordinary alternating-pairing constraint

Assume additionally that $H$ is semisimple at zero, equivalently that $b|_E$ is nonsingular. Let $P\subseteq E$ be the image of the old genuine points modulo torsion and $W=V\cap E$. Write $\mathcal B\subset V$ for the local generator readings of $B$ modulo diagonal $T$. They are well defined, since a cyclic coboundary has trivial primary reduction at every total site and $T$-valued cocycles contribute just $T$.

For $c\in C$ choose $d\in B$ with $\lambda d=c$, and let $v_d\in\mathcal B$ be its reading. For every old first test $y$ the global-division formula gives
$$
       b(v_d,m(y))=\pm\langle c,\operatorname{WC}(y)\rangle_{\rm CT}.       \tag{155}
$$
The values use the residual identification of order-three invariants, with one common sign depending on the cup convention. Indeed the local class of $d$ is the tame class with inertia $\nu_q (v_d)_q$, while the unramified test has reading $B_q m_q(y)$. In particular $C$ is orthogonal to the first marked class. This rules out capitulation of a terminal dual generator paired nontrivially with it.

If $c\in C\cap\lambda\mathcal A$, the right hand side of (155) is zero. Thus $v_d\in E^\perp=\operatorname{im}H$. Semisimplicity and stability of $V$ imply $v_d=H v$ for some $v\in V$, since the inverse on the nonzero primary summands is polynomial there. Use an invariant point representative of $v$ at level $j$. Its first comparison gives a class in $B[\lambda]$ with the required generator readings up to sign and diagonal torsion. Adjust by a cyclic cocycle in $T$ and subtract from $d$. The resulting division has zero local readings and belongs to $C$. Hence
$$
                     C\cap\lambda\mathcal A=\lambda C.            \tag{156}
$$

This proves injectivity on heads $C/\lambda C\hookrightarrow\mathcal A/\lambda\mathcal A$. It does not by itself give injectivity on heads at later filtrations. For example the submodule generated by $(1,\lambda)$ in $O/\lambda^2\oplus O/\lambda^4$ has (156) but is not a direct summand.

The projection along $\operatorname{im}H$ onto $E$ is polynomial in $H$. It carries $V$ to $W$, and it carries $\mathcal B$ to the image of $C/\lambda C$ under (155) and $b|_E^{-1}$. Denote this image by $W_0$. It has dimension $d=\dim C[\lambda]$ by (156) and perfectness of the finite old pairing. In particular $W_0\subseteq W\cap P^\perp$.

Thus
$
              W_0\subseteq W\cap P^\perp,\qquad
              \operatorname{rank} b(P,W)\le r-1.                    \tag{157}
$$
The following count also describes the role of the genuine rank. let $m_j=\dim(\Lambda_j/\lambda)^G$. By (153) and the single long socle, $\dim V=m_j-1$. The rank of $\Lambda_j^G$ is $r$. Thus $H^1(G_j,\Lambda_j)$ needs $m_j-r$ generators by the invariant sequence modulo $\lambda$. The torsion complement splitting adds precisely $\dim T$ generators to obtain $B$. Since $C=\lambda B$, its local image modulo diagonal torsion has dimension $m_j-r$, so $\dim\mathcal B=m_j-r$. In particular $\mathcal B$ has codimension $r-1$ in $V$. Further,
$$
                    \operatorname{im}(H|_V)\ \subseteq\ \mathcal B
$$
by the same first comparison that gives (154). Consequently $W_0$ has codimension $r-1$ in $W$.

If $b|_P$ has rank $r-1$ then both assertions in (157) are equalities. In rank one it follows that the image of every old genuine point pairs trivially with all of $V$. In the signed setting this can hold even for a nonzero point reading. The argument has not excluded a rank-one ordinary point and a single maximal cyclic summand of $C$ carrying the obstruction to the marked class. For instance at the level of (154)–(157), take a homogeneous old hyperbolic pair with first classes $\eta,\tau$ and put $E=\langle P,\tau\rangle$ with $P,\tau$ isotropic and paired nontrivially by $b$. Taking $C$ to be the $\eta$ string gives $W=W_0=P$. Hence these conditions do not justify continuing the divisions in (153) past the first nonzero terminal local reading.


---

*Original lines 6209–6346*

## 106. Signed arithmetic for the extra moving orbit of conductor-audit §49.2

Here return to the shallow unit probes and the two exterior signs of §94. Use $\epsilon,\delta$ for the independent quadratic signs (the second sign denoted by $\nu$ there), and $c,\delta$ also for the two generators, so $\alpha=c\delta$. Both generators invert $x$ and fix $h$. The local $x$-exponent $\nu v$ in conductor-audit §49.2 uses $\nu$ a fixed sufficiently large power of three, unrelated to the quadratic sign.

Choose the moving signs as follows, in the geometric first cohomology convention.
\[
\begin{array}{c|cc}
 & (c,\delta)&\alpha\\ \hline
 F_q &(s,-)&-s\\
 I_q &(-s,-)&s\\
 F_R,\ F_{R^c}\ \text{jointly}&(s,+),(-s,-)&s\\
 z &(s,+)&s
\end{array}
\]
In particular the common sign is that of $F_R$ and $I_q$. Requiring the same sign for $F_R$ and $F_q$ would prevent $F_R(z)\ne0$, since $C_x$ pairs equal first signs and opposite second signs. The pairing on $M$ is numeric and the local invariant contributes $\epsilon$, giving product of signs $\epsilon\cdot\epsilon\delta=\delta$ for $C_x$. The product for $C_h$ is $\epsilon$.

Use the second geometry of §94.2, now making the formal unramified replacement at $R$ as well as $q$. Thus $L_+=L_-=0$. Put $t_+=\dim T_{+,+}-\dim T_{-,+}$. After removing $b_hT$ the two differences between the $c$ signs at each fixed $\delta$ are both zero, as required for the invariant perfect pairing. After removing $a_xT$ they are both $t_+$: in column $j$ the raw difference $t_j$ gains $t_{-j}$. Choose equal sizes in the two $\delta$ columns of each row and difference $t_+$ between the rows.


To obtain $z$, use the formal detector of prime_values-norm-audit §48 at the **prior** quadratic ramified at $R$. Choose the sign $s$ by the local lift and the exterior twist there. Retain order six at the later designated $q$ before its quadratic choice. The other ordinary indices from the first movement can sum to zero by §48.5 there. During the final auxiliary movement which supplies the formal detector at $q$, retain one rational copy of $R$ with nonsplit unramified auxiliary lift. Replace the extra degree-two copies in §94.3 at this orbit by unramified degree **six** copies. Their exterior sign splits, and on the signed field the relative unramified degree is three. Hence the earlier formal unramified moving value restricts to zero there, since the residual signed Frobenius on the moving line is one. The ordinary test can thus be retained at every extra copy. The same trace of a submersive Abel sum works in degree six, since the trace differential is onto in characteristic zero. With $N\equiv1\bmod6$ the remaining degree after the one designated point is a multiple of six. The same open exact-degree and padding arguments apply. At earlier copies whose ordinary indices canceled, choose a common unramified auxiliary type and use one degree-one branch with the remaining degree-six padding as needed. This keeps both sums zero. On ordinary split sites retain the isolated contacts and deficits of §94.3. This gives $z$ with $F_q(z)=0$ and $F_R(z)\ne0$, and a mobile $P_q$ with $F_q(P_q)=1$.

Use the unit-ray argument of xu_reciprocity §119 also at $R,R^c$, now with the four signed translates, and at $q$ with the required lower valuation. The earlier formal readings are unramified, so their values on each old inertia used there are zero. The local weight multiplier is the order of the stabilizer of the corresponding place, a power of two. The invariant scalar can have the required unramified unit at $R$, with the transported value on its mate. Apply the formal invariant primary switch to a larger paired list as in §94.4.


In the crossed PT construction of e8-initial §82 and xu_reciprocity §108 prescribe the unramified $x$ value $\nu v$ at $R$ and its opposite at $R^c$. These are compatible with the stabilizer $\alpha$. Inertia there is trivial on the bounded field $L_*$ used for invisible crossed duals, since all retained first classes use the formal unramified condition, and is trivial on the character $\chi$. Thus every such dual is unramified there and has zero local cup with this prescription. Do not enlarge $L_*$ by the old first **matrix** before applying this argument. The later reference condition of invertible first matrix uses the generation argument on the $L_*$ kernel as in §108.2. Project the construction to the signed component by averaging the order-four group. At new completely split slots the oriented weights have sign $\epsilon\cdot\epsilon\delta=\delta$.

Use the rank removals of §94.4 at fixed $\delta$ column, still with projector $(1-\gamma)(1+j\delta)/2$ for column $j$. Its row on the new scalar character is zero by the label factor. The raw adjoint is unchanged, so it removes equal excesses in the two rows of that column. The primary matrix itself uses the different paired signs computed above. Keep the row $C_x(z,-)=F_q$ by pairing $z$ with $P_q$ and leaving other entries in its row zero in an adapted basis. Pair each inflation with a separate opposite-$\delta$ mobile of the same $c$ sign, and fill remaining paired dimensions. This is possible by increasing the signed dimensions and reserving the required witnesses before movement. The construction concerns formal primary control only and does not imply the higher positive jet input in conductor-audit §49.2.


## 107. A projected shallow inertia of the second coefficient

Use §105 and the regular and affine source hypotheses of decision-product §§51,70–71 and xu_reciprocity §108. The letter $D$ below denotes a scalar functional, not a tower operator. Let $z,w$ be the specified positive pair in §105.3 and $H\in T_+$ the hyperplane class. On a first cocycle put
\[
        D(v)=\sum_{i=1}^4 d(I_i)\,\beta(P_E H,v(I_i))
\]
using only the four shallow sites. The common depth-one scalar in §105 can be absorbed into $D$. This is a **projected** reading, not the full cup coordinate $\beta(H,v(I_i))$.

Take the actual moving first space $W^0=\ker(F_q|W)$. The extra formal detector forces the moving inertia of every actual first class to vanish as in §108.3 of xu_reciprocity. Its actual $C_x$ radical is $k z+a_xT$. On the full $W$, $D$ vanishes on the old list by strictness, and on $a_xT,b_hT$ by the four-place table. Its restriction to $dT$ is nonzero, since $P_E H\ne0$ and $E$ pairs perfectly with $T$. It has negative sign. Reserve one further negative mobile $u$ and choose
\[
                         C_x(u,-)=D
\]
on $W$, with a fixed common sign convention. This is a special case of §105.3 after choosing a basis of $dT$ adapted to $D$. In particular the class $u$ does not need to be in the primary radical.

We seek to set $D(z_1)$ for a first companion $z_1$ of $z$ in the $x$ direction which extends through the next digit. Only the projected value is at issue. Any ambiguity in that companion after extendibility is in the actual radical and does not change $D$. The following argument controls the value by final $x$-only changes with first weight in $\mathbf F_3$ and the full crossed lifts.


### 107.1. A weak companion for the tester

Write $a=a_x$ for the initial scalar and use the parameter with expansion $1+t a+t^2 a^2/2$ through order two. Choose any actual first companion $z_a$ for $z$, so $d z_a=-a\cup z$ in the differential convention of decision-product §71. Use the actual local conditions, including the moving condition at $q$. For $u$ there is a global companion $u_a$ with the ordinary local comparisons off the four shallow sites and exactly the Frobenius errors $d(I_i)P_E H$ there, up to common sign. Indeed replace the local lifts for the first obstruction of $u$ by those lifts plus the indicated unramified first classes. The obstruction changes by the local Tate sum $D$ against every first test, hence becomes zero by the chosen row of $C_x$. This is the same local and global lifting exact sequence that defines the primary pairing. One may use the formal moving condition for $u_a$. The moving first readings of $u,z$ there are both zero, so the possible moving corrections of their first companions do not pair with either first reading.

For a choice of companion of $z$, let $B(a;u)$ denote its next obstruction tested against $u$. Replacing $z_a$ by $z_a+y$ with $y$ actual first changes $B(a;u)$ by $C_x(y,u)$, hence by $-D(y)$ with the above convention. Consequently the desired projection for an extendible companion is $D(z_a)+B(a;u)$ up to the fixed choice of signs. This identity is necessary for every extendible companion. Equivalently the value may be defined by killing just the next obstruction against $u$, without assuming global extendibility.


### 107.2. One balanced addition

Take an earlier $x$-only inertia $\tau$ with $a(\tau)=1$, trivial $h,d,\kappa_0$, trivial old linear action and zero readings on all old tests. Use a new anti addition $p$ at fresh $x$-only probes. Take $a(F)=1$ on representatives before adding $p$, $h(F)=3^s$, $d(F)=0$, $\chi(F)=1$, old linear action trivial through $\lambda^N$, and zero readings on $W$ apart from the old scalar $aT$. Require $z_a(F)=u_a(F)=0$. These last two readings are adjustable by $[\tau,g]$, using isolated translations of $z,u$ with $a=h=d=0$, $\kappa_0=1$. Such translations are products of the protected old contact inertias, corrected on the linear image as in §102.4. Their commutators with $\tau$ preserve the earlier requirements and change the two companion readings independently. The old scalar reading is obtained using $\tau$. This is only a prescription for a reference, before the later choice of actual primes. Use the matching at all the indicated finite data.

Use an unshifted subtype and a shifted subtype differing by the word
\[
                        [g_z,[\tau,g_u]] ,
\]
where $g_z,g_u$ are the isolated translations of the two mobiles, with readings $l,r$ respectively satisfying $\beta(l,r)\ne0$. Use trivial linear action on both. The word preserves the original, scalar and first companion readings. Its letters have trivial $\chi$, so it also preserves all crossed dual readings. In particular the total balanced weights can be lifted at full precision by e8-initial §82.3, with nonzero shifted sum modulo three. An addition can have either sign, and omission is allowed.


Use the affine regular source projection for the two simultaneous translations and zero raw matrix on the pair-constant coordinates as in decision-product §§51.1–2 and 71.1. Here $\tau$ belongs to the kernel of the old residual and two-witness field. On the abelianization of that kernel the additional protected column is $(g_z-1)(1-g_u)$ applied to the column for $\tau$, in the translated-coordinate convention of §51.1 there. It vanishes both on the old residual module and the affine extension with the two independent translations in one square-zero block. This justifies balancing the subtypes together at the old controls. Use the pair-difference completion avoiding both shifts $a(F)=\pm1$ and both additions. The comparison of §51.2 gives exactly the former first space, with $aT$ replaced by $(a+p)T$. For that comparison the earlier classes $b_hT,dT$ may have nonzero old inertia. What is needed is that they have zero readings on these new probes and that the addition split at every earlier place. Both hold. The primary pairing on the complementary list is unchanged because a triple commutator on the residual kernel has zero reading on every ordinary cup primitive. The affine companions $z_p,u_p$ are zero at the fresh slots and have zero inertia at the earlier shallow probes, where $z,u$ themselves are zero. Thus $D(z_a+z_p)=D(z_a)$.

The cross term of the next obstruction is the polarized calculation of decision-product §71.1. To specify the local issue in this application, take the first variation of the cup of $z+t z_a$ and $u-t u_a$, with opposite scalar parameters. Its scalar primitive exists by the local isotropy and Brauer injection: away from the shallow and moving slots the two inputs use the usual comparison conditions, and at those slots each exceptional companion term pairs with a zero first class. Protect any additional primitive ramification, taking the new scalar split there. In the cross-cup calculation with $p$ the old errors do not add terms: $p$ is locally zero there and $z_p$ has zero shallow readings. On the moving line $u_a$ may be unramified instead of ordinary, but $z_p$ has zero local class on that line.


The product differential therefore gives the sum of the new tame weights times the primitive on the corresponding Frobenii, up to a common sign. For the inner commutator $[\tau,g_u]$ the scalar and ordinary readings vanish, the companion of $u$ reads $r$ and that of $z$ reads zero. The primitive on the triple commutator consequently jumps by $\pm\beta(l,r)$. The normalized initial reference has zero ordinary and companion readings, so this is also the difference on the two subtypes. The signed translates add: $z,u$ have opposite signs and both scalar parameters are anti. Thus the coefficient linear in a multiplier $e$ of $p$ in $B(a+ep;u)$ is nonzero.

### 107.3. Prescribing the value

Make two such additions $p_1,p_2$. Use $p_2$ split on the full earlier support including $p_1$, and its new references matched also with zero readings on $p_1$ and its two companions. The translations used in the triple word can be on old contact inertia where $p_1=0$, and $\tau$ is also an earlier inertia with $p_1=0$. To see the additional zero readings are available, first correct $p_1$ by a $p_1$ inertia, and then the two companion readings using commutators of that inertia with isolated translations. The earlier scalar $a$ is unramified at such an inertia. Conversely the $\tau$ corrections of §107.2 do not alter the $p_1$ companions. The new type calculation uses the same earlier scalar value for either sign or omission of $p_1$ and keeps its local data. In particular the first-space calculation can be applied for each choice. In the mixed coefficient of $p_1,p_2$ the primitive difference is zero: the inner commutator now has zero companion readings because $p_1(\tau)=0$. This uses the same cross-cup calculation with $a$ replaced by $p_1$ only for that coefficient.


The polarized second calculation now has the form
\[
 B(a+e_1p_1+e_2p_2;u)=B(a;u)+
     e_1 S_1+e_1^2 T_1+e_2 S_2+e_2^2 T_2,
                    \qquad S_1 S_2\ne0 .
\]
Only the linear and cross entries were computed. At each newly ramified place the pure Frobenius is normalized by the final character. For a nonzero $e_i$ the old companion readings there are zero, and the two choices $\pm1$ differ in the mixed coefficient exactly as above. At $e_i=0$ that place is unramified, so its independent diagonal correction can likewise be absorbed into $e_i^2T_i$. The other new character is locally split there. This explains the use of the polynomial even when an entire packet is omitted. Each one-variable image has at least two elements, since its values at $1$ and $-1$ differ. Their sum is all of $\mathbf F_3$. Since the trial $D(z_a+e_1z_{p_1}+e_2z_{p_2})$ is constant, the projected prescription follows.

Two additional properties hold through these changes. The normalized Frobenius at the four shallow sites has $x(F)=h(F)=0$ at **full** order by §105.2. Also $C_x(b_hT,dT)=0$ on the entire two spaces. Indeed use a single scalar primitive for $a_x\cup b_h$ and scalar local companions at the active places. The second argument $dT$ vanishes at the old controls. The resulting entry on $b_h v,dw$ is therefore a common scalar times $\beta(v,w)$. For opposite signs of $v,w$ this pairing is zero. For equal signs the two input classes have opposite signs, so their $C_x$ entry vanishes. The same scalar argument gives $C_x(b_hT,b_hT)=C_x(dT,dT)=0$ by alternation.


## 108. Both formal readings at the extra orbit

For the variant of §106 with $s=-1$, one can also reserve an independent formal witness of the **other** sign at $R,R^c$. Denote their readings on the two signed lines by $F_{R,+},F_{R,-}$, with the subscript the $\delta$ sign. Use the table
\[
\begin{array}{c|ccc}
 \text{functional}&F_q&F_{R,+}&F_{R,-}\\ \hline
 (c,\delta)&(-,-)&(-,+)&(+,-)\\
 \text{witness}&P_q&z&P_{R,-}.
\end{array}
\]
Under the preceding local geometry the signed readings may be taken independent and normalized by a unit. The earlier formal witness $z$ from the prior movement must not change the ordinary condition on any extra branch in the final movement. Here is the required simultaneous specialization.

### 108.1. The second proper rational component

At the final $\delta$ movement use an additional auxiliary factor with cubic parameter cancelling the order-three inertia of the moving line at $R$. The prior ramified quadratic was already made. Take the local simultaneous quadratic lift unramified nonsplit as in §106, and choose the individual exterior twist to give the sign of $P_{R,-}$. The cancelling factor now has trivial inertia on its moving line and nontrivial scalar inertia on the complement. Its abelian part in the tame smooth model is one elliptic curve. The other auxiliary factors may now have additional good parts.


This causes no change in the proper rational curve used in prime_values-norm-audit §48.2. Use the elliptic subgroup in the cancelling factor times the identity of all other factors. Its proper transform and quotient give the same proper rational special curve. The blowup at the geometric two-torsion restricts on this elliptic curve to the blowup of the two-torsion divisor, hence to the curve itself. The tangent at the chosen exceptional point and the other local first jets are imposed exactly as there. The marked nonzero local point is in that single factor and the remaining readings are zero. At $q$ use the separate component of the auxiliary factor of §106. The finite local first-jet prescriptions of §48.3 can be combined.

### 108.2. A degree-six refinement of the divisor correction

At $R$ retain exactly one rational point with the nonzero reading. In the proof of §48.4 there use for $G_0$ only zero-reading points in **unramified degrees divisible by six**. This subgroup is still open by the submersive trace construction of §94.3, now over the unramified degree-six field. The class $[P-o]$ is killed by six in the quotient. Indeed perturb the designated point over this field to exact degree six. Its moving reading becomes zero by residual restriction of degree three on the signed field. The other auxiliary readings were already zero. Openness of the subgroup gives the assertion by trace.

In the special rational curve norm argument one can also take the interpolating rational function $g$ with all its zeros and poles in degrees divisible by six. Here are details to avoid a hidden degree restriction. Write $\kappa$ for the residue field, $q_0=|\kappa|>7$, and use the point $o_0$ on the source as infinity. It lies over the smooth designated branch image, so only a unit value is needed there. Include every finite local requirement and avoidance point, with the necessary multiplicities, in a modulus $P$ of degree $D$ on the affine line.


On the finite ring $\kappa[t]/P$ the norm from the constant degree-six extension is surjective on units, by finite-field norms and traces on the successive nilpotent layers. Prescribe a preimage of the numerator interpolation data and the value one for the denominator, over $\kappa_6$. There are monic polynomials $r$ of any sufficiently large degree $n$ with either of these residues all of whose roots have degree over $\kappa$ divisible by six. To see this choose $r$ uniformly with the prescribed unit residue. A bad base irreducible of degree $m$ not divisible by six has at most three irreducible factors over $\kappa_6$, each of degree at least $m/3$. For factor degrees at most $n-D$ the probability of divisibility by some such factor, summed over all bad irreducibles, is bounded above by
\[
                     \sum_{m\ge1}3q_0^m q_0^{-2m}
                       =\frac{3}{q_0-1}<1.
\]
Factors over the modulus are excluded. For larger factor degree at most $n$, the probability per factor is at most $q_0^{-6(n-D)}$ by uniqueness of the residue-compatible multiple, and necessarily $m\le3n$. Their total contribution tends to zero. Take the ratio of the two norm polynomials with equal $n$. This has the prescribed interpolation, leading value one, and exactly the required degree restriction on its divisor.


Lift the pushforward terms through the residue fields of the source points exactly as in §48.4. They all use extension degrees divisible by six. The rest of the argument makes $[P-o]$ have residue-characteristic-power order in the same quotient, hence zero since the prime is greater than three. Positive effective approximation, padding and compensation can all use the restricted degrees, with a last submersive block of degree-six points. Thus $N\equiv1\bmod6$ still works, the earlier $z$ vanishes at every extra copy and no extra signed contributions occur there.

### 108.3. The exact two dual rows

Use $\eta$ of sign $(+,+)$ with nonzero old class. The $\delta$-negative inflation through the independent augmented old field vanishes by the auxiliary central involution. Thus **every** entry tested by the $C_x$ row of $\eta$ is on a $\delta$-negative mobile, apart from scalar torsion. The translated-column prescription of xu_reciprocity §108.3 and §94.4 applies to every entry of this row. In particular no vanishing assumption on an uncontrolled inflation-inflation block is needed here. Impose
\[
                      C_x(z,-)=F_q,\qquad
                      C_x(\eta,-)=F_{R,-}.
\]
Keep just the two paired blocks on $z,P_q$ and $\eta,P_{R,-}$, and choose the other rows on the kernel of all three readings. Complete the perfect pairing and carry out the rank removals as in §106. For $C_h$ use the larger list with separate opposite-$c$ partners. On reinstating all three ordinary conditions, when the scalar tests compare by these unramified/ordinary replacements, the three formal detectors force the moving inertias to vanish separately by reciprocity. The intersection is the common kernel of the three Frobenius readings. Its restricted $C_x$ radical modulo scalar torsion is then exactly the line of $\eta$.


An old terminal witness of §101 can be retained without changing these signs. Choose it before the prior and final movements. Both degrees are prime to three, so restriction and corestriction preserve its nonzero terminal pairing with the restricted mark, up to multiplication by a unit. Its $\delta$ sign is positive, and its $c$ sign is $(-1)^{m-1}$ for the ordinary terminal height $m$. Before the ramified quadratic choices the moving summands had order-six inertia, with invertible displacement, so the restricted old inputs remain locally zero there on the moving summands. To require strictness at the new scalar sites, keep this first test in the old list, with a genuine mobile adjustment as in §101 if needed. A zero first reading there suffices at higher levels when the old displacement divided by $\lambda$ is invertible.

This proof uses the two-sign common condition for $x$ on the indicated finite comparisons. A nonzero unramified scalar at $R$ is not zero in the entire tower. For $x(F_R)=\nu v$ with $\nu$ a positive power of three, an unramified first comparison at $R$ agrees with split $x$ only through the residual $x$ digits of order strictly less than $\nu$, or on an actual quotient in which $x^\nu=1$. No higher unramified lift at $R$ is inferred by the row calculation alone.


---

*Original lines 6981–7083*

## 119. Simultaneous cyclic detection on two isogenous residual modules

Use the surface and label notation of conductor_three §24, over the field $K$ containing $\mu_3$. Write $P=\operatorname{Pic}\bar X/3$, $P_0=H^\perp$ and $M=A[\lambda]$. Work with an independent full label group. Use the full symmetric first image over the residual kernel as in §117. For a finite module $V$, write $H^1_{\rm cyc}(G,V)$ for the classes whose restrictions to all cyclic subgroups vanish. Equivalently a cocycle $z$ has $z(g)\in(g-1)V$ for every $g$. For a profinite group use the same pointwise test. Such a class factors through the finite image on $V$ because it vanishes on the kernel of that action.

After the prime-to-three reduction described in §119.3 one can choose a stable subspace $S\subset M$, of dimension one or two and containing $H$, such that **both**
\[
     H^1_{\rm cyc}(G_K,(A/S)[\lambda])=0,\qquad
     H^1_{\rm cyc}(G_K,(A/S)^\vee[\lambda])=0 .
\]
In particular the nine exceptions for $M$ in conductor_three §24 do not give an unavoidable obstruction for all isogenous lattices. This statement concerns testing by unrestricted Frobenius classes. It does not impose a cyclotomic splitting condition, preserve a prescribed first table, or identify the marked line after isogeny.


### 119.1. A general reduction

Let $U\subset M$ be any proper stable subspace, $V=U^\perp$, $J=U\cap V$, and $Z=M/U=V^*$. If $\Lambda$ is the old Tate lattice, put $L=\{v\in\Lambda:\bar v\in U\}$. Over $K$ we have
\[
        0\to Z\to L/\lambda L \to U\to0 ,
        \qquad
        H^1_{\rm cyc}(G_K,L/\lambda L)
                 \simeq H^1_{\rm cyc}(G_0,Z),                 \tag{317}
\]
where $G_0$ is the old residual image. The identification of $Z$ with the lower submodule uses multiplication by $\lambda$. The quotient map $A\to A/S$ puts the Tate lattice of the target between $\Lambda$ and $\lambda^{-1}\Lambda$, with quotient $S$ by the old lattice. Thus the target has this description with $U=S$, by multiplying that lattice by $\lambda$. The dual isogeny has the description with $U=S^\perp$ by §117.1, so its $Z$ is $S^*$. All of this is over $K$ and the signs of the uniformizer play no role here.

On the old residual kernel the image on $L/\lambda L$ is the full space of shears
\[
       \mathcal D=\{D:U\to V^*:D|_{J\times J}
                                       \text{ is symmetric}\}.
\]
Indeed the shear is the bilinear form $\beta(f\,\cdot,\cdot)$ restricted to $U\times V$. In a basis adapted to $U,J,V$, symmetry on $J\times J$ is exactly the consistency requirement for extending a form to a symmetric form on $M$.


A cocycle satisfying the cyclic test on this normal kernel restricts to an additive map $l:\mathcal D\to V^*$ with $l(D)\in\operatorname{im}D$. Every such map has the form $D\mapsto D u$ for a common $u\in U$. To see this, write $U=J\oplus U_1$, $V=J\oplus V_1$. On each unrestricted rectangular block the assertion follows by using a single input coordinate at a time: the induced endomorphism of the output space preserves every line, hence is scalar. On the symmetric block use the diagonal maps $e_i e_i^\top$ to set the entries $u_i$ of the desired input. Subtract evaluation at that input on the symmetric block. Testing $(e_i\pm e_j)(e_i\pm e_j)^\top$ makes the value on each off-diagonal pair simultaneously proportional to $e_i+e_j$ and $e_i-e_j$, so it is zero. Finally the inputs on $J$ for its two output blocks agree by testing the maps with column direction $(w,z)$ and row $w^\top$ for $0\ne w\in J^*$ and $0\ne z\in V_1^*$. Omit empty blocks throughout.

Subtract a coboundary with this input. The cocycle is now zero on the old residual kernel and hence descends to $G_0$ with values in $Z$, the full shear invariants. Indeed $V\ne0$ and the simultaneous kernel of the maps in $\mathcal D$ on $U$ is zero.


To prove the cyclic test in $Z$ itself, fix $g\in G_0$. For a lift $\tilde g$, the connecting map $U^g\to Z/(g-1)Z$ can be read against $V^g$. It is the form
\[
        (v,w)\longmapsto
              \beta\big((\tilde g-1)\tilde v/\lambda\bmod\lambda,w\big)
                    \qquad(v\in U^g,\ w\in V^g).
\]
Changing the lift of $v$ contributes zero by invariance of $w$. On $J^g\times J^g$ this form is symmetric. In fact apply the old Hermitian pairing to the two lifted vectors under $\tilde g$, use $\bar\lambda=-\lambda$ and compare the first digit. The multiplier is one modulo $\lambda^2$ since $K$ contains $\mu_3$. The full first image thus allows alteration of $\tilde g$ to make the entire connecting map zero. For this lift
\[
              (\tilde g-1)(L/\lambda L)\cap Z=(g-1)Z .
\]
This gives the required test. The converse is immediate by inclusion and inflation, which is injective on cohomology since a coboundary trivial on the normal kernel has a shear-invariant primitive. This proves (317).



### 119.2. Removing the label group

Use the subgroup $\mathcal J\times S_3$, with $\mathcal J$ a Sylow three-subgroup of the surface group. Restriction is injective by the prime-to-three index. For $kH\subseteq S\subset P_0$ stable we have
\[
 H^1_{\rm cyc}(\mathcal J\times S_3,M/S)
              \simeq H^1_{\rm cyc}(\mathcal J,P_0/S).          \tag{318}
\]
Indeed in $M/S$ the label coordinates are taken modulo the constant label vector because $H\in S$. The space is the subspace of
$(P/S)\oplus(k^3/k\mathbf1)$ satisfying the common degree equation (up to the chosen sign on the labels). As an $S_3$-module it is the sum of $P_0/S$ with trivial action and the reduced permutation triple $k^3/k\mathbf1$. The latter has no invariants and no first cohomology. This follows by Shapiro and $H^1(S_3,k)=H^2(S_3,k)=0$, the latter also following by restriction to $C_3$ where inversion acts by minus on degree two.


A cocycle on the product is therefore represented by a surface cocycle in $P_0/S$. For $g\in\mathcal J$ test it on $(g,\sigma)$ with $\sigma$ a label cycle. Any primitive has label vector fixed modulo constants by $\sigma$, so its entries are an arithmetic progression in $k$ and sum to zero. Its surface vector consequently lies in $P_0/S$. Conversely such a surface primitive suffices for any label element. This proves (318). For the other module $S^*$ in (317) the cyclic test has zero kernel as soon as $\dim S\le2$: it suffices to use the finite image, whose Sylow three-group is cyclic since $3$ divides $|{\rm GL}_2(k)|$ only once.

### 119.3. The finite choice

Use $S=kH$ except for the two groups of order 27 with generators
\[
                 (2100,1001),\qquad (2100,2001)
\]
in the coordinates of conductor_three §24. In those two cases take the inverse image in $P_0$ of the invariant line of $\mathcal J$ on $V_0=P_0/kH$. In particular the required second subspace is canonical for the given Sylow subgroup.


Here are reproducible checks of the small calculation used in (318). Start with the four seven-dimensional matrices in e8-affine §6.1 and their 81 products in the given order. Restrict each matrix to $P_0$ by applying it to the columns $h,e_1-e_6,\ldots,e_5-e_6$ and retaining the first six coordinates. Pass to $V_0$ by killing $(0,2,2,2,2,2)$, dropping its first nonzero coordinate. For a quotient by a column $w$ with pivot $j$, this means taking each matrix $A$ to
\[
                 (A_{il}-w_i A_{jl}/w_j)_{i,l\ne j}.
\]
Use the Cayley enumeration of §24.1. The cyclically trivial dimensions on $V_0$ are as follows.
 
| Order | Dimension zero | Dimension one |
|---:|---:|---:|
| 1 | 1 | 0 |
| 3 | 22 | 0 |
| 9 | 22 | 0 |
| 27 | 2 | 2 |
| 81 | 1 | 0 |

For a direct check on the two exceptional groups, the fixed vector space is generated by $(0,0,0,1,1)$ in both cases. Kill this vector by the same quotient operation. On the resulting four-dimensional module, the cyclically trivial dimension is zero for both groups. The check consists just of the following operations for each generator list $g_1,\ldots,g_m$ and dimension $n$.


    Z[1] = zero matrix of size n by nm
    For each element g reached, including those added below:
        append to A all rows of L Z[g], where L spans the left kernel of g−1
        For each generator g_i:
            D = Z[g] with the matrix g added to block i
            If gg_i is new, put Z[gg_i] = D
            Otherwise append to A the rows of D − Z[gg_i]
    Return nm − rank A − rank of the vertical stack of g_i−1

Keep the Cayley table of the original 81 matrices even when the module under test is not faithful.

For the signed version first use the joint group of the surface and cyclotomic sign, before adding independent labels. The normalizer of the Sylow three-subgroup maps onto the sign group, since its index is the number of Sylow subgroups, prime to three, and the subgroup itself lies in the sign kernel so every sign coset conjugates it within that kernel. More explicitly, correct any chosen negative element on the left by an element of the kernel to normalize the Sylow subgroup. Retain the subgroup generated by this Sylow subgroup and a negative normalizer element of two-power order. Its index is prime to three. The selected $S$ is stable there, as the exceptional invariant line is unique. Thus this step does not give up the exterior sign. The full shear input after the base change is still required; retaining the isolated inertia contacts is one way to ensure it.
