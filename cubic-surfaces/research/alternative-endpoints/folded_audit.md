> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 3455–3571*

## 66. Lower orders, the cyclic quotient, and the whole pencil

Here and in §§67–68 I work conditionally with the split-pair arithmetic of [quartic_centralizer §§171–172](quartic_centralizer.md). No assertion of simultaneous arithmetic existence or of a termination proof is implicit.

At the top order in §172, the signed parity calculation of [e8-parity §173.1](../antecedents/e8-parity.md) applies independently to all four choices
$$
                         X^N=\zeta^\epsilon,\qquad Y=\zeta^\delta
                   \quad (\epsilon,\delta\in\{1,-1\}).
$$
Indeed at the field of h the split pairs each give zero change to the signed difference, since c acts by inversion on X and Y and exchanges the two sides. The sensitive old contributions repeat three times and the invariant module remains T. Thus the indicated signed parity is even before removal of T. This uses the same hypotheses on the old signed comparison, on disjointness of h, on primitive parity and on finiteness. On a selected rational component H acts by the conjugation $X\mapsto X^{1+N\delta/\epsilon}$, which fixes $\zeta$, and the involution acts by conjugation on both cyclotomic actions. With multiplicities, obtaining stable rational lines requires descent on the multiplicity space as well.

A separate source of points is the cyclic subfield $L=K_x$ itself. For every lower order $3N_i\mid N$ both horizontal orientations have odd multiplicity under the stated primitive parity assumptions. This time one works over K, before adjoining h. For §171 the neutral inertia $YX^{-N}$ becomes trivial. The split pairs leave the signed difference unchanged, including the tilted pair where the two local first comparisons can differ. The old signed difference is even and removal of T gives odd parity. This is also the split-place calculation of [xu_reciprocity §§53.2,55.2](../antecedents/xu_reciprocity.md). In particular one can select arbitrarily many distinct lower horizontal orders if the tower heights are unbounded. Each individual selection can be made c-stable, by descent for conjugation on its multiplicity space.

There is an important difference between saturation in L and saturation in a larger field. In L both H and Y are literally trivial and there is no H error. But $hT$ need not vanish on restriction to L. The following calculation uses only saturation in L.

Let B be the saturated free lattice on m selected rational lines in L, with the X-equivariant actual torsion complement from a shallow good unit place. Put $O=\mathbf Z_3[\zeta]$, $\lambda=\zeta-\zeta^{-1}$, $k=O/\lambda$, $t=X-1$, $M=B/\lambda$, $g=\dim_k M/tM$. There is no rational t-kernel. For each positive integer a below all $N_i$ write
$$
 \begin{split}
    K_a&=M[t^a],\quad C_a=M/t^a M,\\
    \pi_a(P)&=P\bmod t^a,\qquad
    T_a(P)=(t^a\widetilde P/\lambda)\bmod(t^a,\lambda),
                      \qquad P\in K_a .
 \end{split}                                                     \tag{170}
$$
The tilde denotes an arbitrary lift in B. Both maps are well-defined and commute with t. Their source and target have equal dimension at most $ag$.

**Lemma.** If $m>2g$ the kernel of $T_a-z\pi_a$ over $k(z)$ has dimension at least a. In fact this kernel contains a cyclic $k(z)[t]/t^a$-module of length a.

To check this, work over the DVR $O'=O[z]_{(\lambda)}$ with residue field $k(z)$. On $B'=O'\otimes B$ use $F=t^a-\lambda z$. The reduction kernel of F modulo $\lambda$ is $K_a\otimes k(z)$ and the first connecting map for a lift killed by F modulo $\lambda^2$ is precisely $T_a-z\pi_a$. Its kernel is canonically the subspace of $(B'/FB')[\lambda]$ also divisible by $\lambda$ in $B'/FB'$. Explicitly the isomorphism from the reduction kernel sends $P$ to the class of $F\widetilde P/\lambda$, and commutes with t.

The finite module $B'/FB'$ is over the DVR $R=O'[T]/(T^a-\lambda z)$ with $T=t$, and it has at most g generators. It has R-length am. Indeed on a line the horizontal defining polynomial is $(1+T)^{N_i}-\zeta^{\epsilon_i}$. Its value in R has valuation a, by $N_i>a$ and divisibility of all intermediate binomial coefficients by three. The determinant on the line is the corresponding resultant up to a unit. The computation on the sum follows by multiplicativity of determinants, unaffected by the integral gluing. Both residue fields are $k(z)$, so length over $O'$ and R agree. One R-factor then has length at least $2a$, proving the assertion.

Let $U_a\subset K_a$ be the span of highest coefficients of polynomial vectors in the kernel. Then
$$
        \dim U_a=\dim_{k(z)}\ker(T_a-z\pi_a),\qquad
        tU_a\subset U_a,\qquad U_a\subset t^a M\cap K_a.           \tag{171}
$$
For the dimension, take a polynomial basis with independent highest coefficients as in §41.1, or intersect the rational kernel with the polynomial lattice at infinity and reduce. Each $P\in U_a$ can be realized as a highest coefficient by shifting degrees before adding. If R is the coefficient just below P, taken as zero in degree zero, then
$$
                    T_a P=\pi_a R,\qquad
              t^jP=0\ \Longrightarrow\ t^jR\in U_a .            \tag{172}
$$
The latter statement follows by multiplying the polynomial vector by $t^j$. It is generally invalid to replace the hypothesis $t^jP=0$ by $t^{j+1}P=0$. Also the length-a cyclic summand over $k(z)$ need not retain its length in $U_a$ without a separate argument.


## 67. Forcing the precise additional t-length in the lower field

Keep §171.1 of [quartic_centralizer](quartic_centralizer.md), including $W=kxT+khT$, and §66 here, using $m>2g$, $N_i>D$ throughout. Write $T=kT_0$ and use M for the point lattice modulo $\lambda$. Distinguish the old first module $M_{\rm old}$. On the selected free complement at a tilted place write $\rho$ for primary reduction. The old Frobenius G acts as the identity on all reductions because its deck image in L is trivial. Thus $(G-1)^2=\lambda A$ with A invertible implies
$$
              \lambda\rho(B)=0,\qquad \rho(t^D B)=0.               \tag{173}
$$
For the second equality use the inertia image $X^D$ and the binomial coefficients. The same proof works on all translates. At a horizontal unit place $t$ kills all primary reductions, with no bound on their $\lambda$-length needed in the following argument.

For $Q\in M[t]$ lift in B and put $Z=t\widetilde Q/\lambda$. The integral section gives a crossed correction $Z_{X^j}=[j]_X Z$ on the cyclic group since the norm of Z is zero. Subtracting it from the coboundary of a division of the lift gives a genuine residual Kummer p(Q) over K. Its restriction to L is the Kummer of the lift. This map is linear on cohomology classes and injective after quotienting by $xT$, by saturation. Indeed changing the lift by $\lambda R$ changes the correction by the coboundary of R, and the section is X-equivariant. The tilted inertia and Frobenius values are
$$
          p_I(Q)=-\rho(t^{D-1} Z),\qquad
             [p_F(Q)]=\kappa_G\rho(Q),                            \tag{174}
$$
where the latter is the old local Kummer to Frobenius coinvariants. This uses trivial deck Frobenius, evaluation of the correction on $X^D$, and (173). Here $\kappa_G$ on $\ker(\bar G-1)$ is an isomorphism by the elementary divisors, or by the absence of residual points divisible by $\lambda$ in that finite primary group. At a unit place the Frobenius class vanishes for $Q\in tM$, by choosing a lift in tB. Inertia in the neutral comparison is trivial. This uses the good reduction and protected-place hypotheses in the cited setup.

In particular
$$
                       \dim_k (M[t]\cap t^D M)\le1.              \tag{175}
$$
Every nonzero vector there gives a nonzero multiple of $hT_0$ modulo $xT$. At a unit place with pure comparison the possible Frobenius errors for general Q have dimension at most $\dim M_{\rm old}$. The analogous bound at each tilt is $\dim\ker(\bar G-1)$. Consequently $g\le 1+\sum d_v$ with these costs at the new places. With bounded support it is possible to require $m>2g$ by selecting sufficiently many orders. The support bound is an additional assumption when varying the arithmetic construction.

Apply §66 with $a=D$. By (175) and (171), $U_D$ is a single cyclic module of length D and the unique t-block of M longer than D has length at least $2D$. Choose a highest coefficient P of length D and the preceding coefficient R as in (172), and set $Q=t^{D-1}P$. Then
$$
        V=t^{D-1}R\in M[t]\cap t^{D-1}M,\qquad
             \rho_i(V)=-\xi\,\delta_i T_0                         \tag{176}
$$
at every tilted place i simultaneously, with a single $\xi\ne0$. Indeed choose $\widetilde Q=t^{D-1}\widetilde P$. Its correction $Z=t^D\widetilde P/\lambda$ agrees with R modulo $(\lambda,t^D)$. Apply (174) and evaluate $p(Q)\equiv\xi hT_0\bmod xT$ at the tilted inertia. In particular there is a second t-block of **exact length D**, in the lower cyclic lattice saturated in L. Length $D+1$ in the larger saturation in §171 is compatible with this statement. The lost unit of length need not contradict the pair calculation.

There is also a restriction on every $D/2<a<D$. For such a the dimension of $U_a$ is at least a but its largest t-length is strictly smaller than a. Otherwise take P of length a and $Q=t^{a-1}P$. This time $Q\in t^{2a-1}M\subset t^D M$, so (175) implies the same nonzero tilted inertia. Yet $Z=t^a\widetilde P/\lambda\equiv R\bmod(t^a,\lambda)$ and $t^{D-1}R=0$ in M. The possible error after applying $t^{D-1}$ is killed by (173). This contradicts (174). For example $U_{D-1}$ has at least two blocks, at most one of which can have length greater than one by (175). Its other socle directions are allowed nonzero Frobenius at the tilt. Thus the length-a vector over $k(z)$ of §66 cannot be specialized naively at infinity.

One can also read a finite chain directly on the critical pencil. Take a polynomial kernel vector $\sum_{j=0}^l z^j P_j$ for $a=D$, with highest coefficient P as in (176). Put $V_j=t^{D-1}P_j$ and $V_{-1}=0$. Then
$$
        p_I(V_j)=-\rho(V_{j-1}),\qquad
        [p_F(V_j)]=\kappa_G\rho(V_j)                              \tag{177}
$$
at the tilt, and every $V_j$ gives zero Frobenius at every horizontal unit. The first nonzero $V_j$ therefore gives a class in the switched comparison having **unramified** condition at the tilt. This vector cannot give zero Frobenius there, since that would put its class in W with zero tilted inertia, impossible by restriction to L. This check does not require a splitting of the rational sum into an integral direct sum.


## 68. High integral lifts of truncated horizontal modules

This version of §66 uses the untwisted parameter at zero, with no claim of a nonzero specialization of any one primitive vector. Keep $a<\min N_i$ and take
$$
      L_a^{(H)}=\big\{P\in M:\text{ some lift }\widetilde P\in B
                                      \text{ has }t^a\widetilde P\in\lambda^H B\big\}.
$$
If $m>a g(H-1)$ then $\dim_k L_a^{(H)}\ge a$. Indeed $B/t^a B$ has O-length am by the determinant, and it is annihilated by $\lambda^m$. For the last assertion the product $\prod_i((1+t)^{N_i}-\zeta^{\epsilon_i})$ annihilates B, and in $O[t]/t^a$ each factor is $\lambda$ times a unit. The latter follows from divisibility by three of all the intermediate binomial coefficients. There are at most $ag$ elementary divisors, and $L_a^{(H)}$ has dimension equal to the number of exponents at least H by Smith form. At most $a-1$ such exponents would give total length at most $(a-1)m+ag(H-1)<am$.

Suppose $2\le a\le D$, $H\ge2$, and keep (173). Write $W'$ for the comparison with ordinary unramified condition at the tilt, the passive pure conditions and the unchanged protected controls. Then
$$
         (t L_a^{(H)})[t]\ \hookrightarrow\ W'/kxT_0.             \tag{178}
$$
In fact for $Q\in L_a^{(H)}[t]$ choose its high lift and $Z=t\widetilde Q/\lambda$. Then $t^{D-1} Z\in\lambda B$ by the lift condition, which kills tilted inertia by (174). For Q also in tM the passive condition is automatic. The injection is the same as in §67. If $W'/kxT_0$ is one-dimensional then $L_a^{(H)}$ has at most one t-block longer than one. Its length is at least $a-g+1$ whenever $a>g$ and the preceding dimension bound applies.

There is a fixed-variety test for the extreme length a. Assume that on all the new moving sites the relevant old primary reductions in L are killed by $\lambda^c$, including the tilts. It suffices that this hold on the selected points and that the deck Frobenius be trivial on the moving unit and tilted sites. Keep old protected controls split. Assume also that a nonzero old first class in $W'$ unramified at the unit places and with zero Frobenius class there cannot come from an old point modulo $kxT_0$. Then a t-block of length a in $L_a^{(H)}$ is impossible for
$$
       H>c+\operatorname{exponent}_\lambda \Sha(A/K)[\lambda^\infty].
                                                                    \tag{179}
$$
Here $\operatorname{exponent}_\lambda$ denotes the least killing exponent, using finiteness only on the fixed old variety.

Indeed if P gives such a block use $Q=t^{a-1}\widetilde P$ in B, primitive modulo $\lambda$. Then $tQ=\lambda^H Z$. Use the crossed correction $[j]_X Z$ for the $\lambda^H$-division, and multiply by $\lambda^c$ to obtain a global class through length $H-c$. At a new good place the correction now has zero reduction, so inertia vanishes. At passive unit places Q itself has zero primary reduction and deck Frobenius is trivial. At a neutral place with trivial decomposition group on L one has the ordinary unramified condition on the good part, with the other old controls unchanged. Together with the protected conditions this gives an ordinary old Selmer lift of length $H-c$. On reduction to the first letter it is the class of §67. It is nonzero on L and lies in the indicated part of $W'$. But the first letter of so long an ordinary lift is a Kummer by (179), a contradiction.

The qualification on the new sites in (179) cannot be dropped in this argument. If their exponents grow with m, the cost c can exceed every H obtained from the length bound. Also the lower dimension bound a alone allows a block of length $a-1$ plus a singleton. The transition from such a block to a full one is an arithmetic issue.

A related exact finite observation is useful in comparing these lifts. Let the deck group be cyclic and fix $b\ge1$. If $H\ge 2b$ and $t^a\widetilde P\in\lambda^H B$, choose an equivariant map from $R=(O/\lambda^{2b})[t]/t^a$ to $B/\lambda^{2b}B$ sending 1 to the chosen lift. This uses the truncated horizontal action if the corresponding power of $1+t$ is one on R. Choose O-linear divisions $D_b$ of a basis of B over a finite extension and extend linearly on completed points. The map $g\mapsto(P\mapsto gD_b(g^{-1}P)-D_b(P))$ is a cocycle with values in $\operatorname{Hom}_O(B,A[\lambda^b])$, since the actual section is equivariant. This homomorphism on B factors through $B/\lambda^bB$ and may be pulled back by the reduction of the displayed map. At a unit place the coefficients on $tR$ have zero Frobenius modulo the old drift, by zero primary reduction. At a tilt satisfying (173) the inertia corrections vanish if $X^D-1$ annihilates R. Indeed $I^{-1}P-P=\lambda^{2b}S$ for a lift in B, and the change of argument in $D_b$ contributes the reduction of $\lambda^b S$, zero by (173). The finite lift by itself says nothing about whether the initial coefficient over $O/\lambda^b$ has primitive first letter.


## 69. Scope of §§66–68

The second t-block argument gives a necessary condition only. The inertia of a length-D leading test can be paid for by Frobenius on a shorter coefficient as in (177), and the highest coefficient argument does not show that a length-a summand of the generic pencil specializes with full length. The strict old-point test in (179) also requires a separate proof of strictness and an actual uniform bound on the local exponents. I have no exclusion of the remaining cases.

A possible extension would use several central directions with $H_iX=XY_iH_i$, testing the first directions with $I=Y_i,F=X^J$ and the second directions with $I=XH_i,F=Y_j$. I did not establish the arithmetic realizability or the needed simultaneous rank cut. A direction whose first Y-difference has order three can still contribute to the mixed Frobenius after division by t, because the mixed inertia kills $t^3$ but can leave nonzero $t^2$ on the reductions. Imposing extra signed tests at those places requires also controlling their effect on the opposite sign through first duality. No termination implication is drawn.
