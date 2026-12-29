> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Primitive windows and the upper profile estimate

28 December 2026. This note concerns [twist_sieve.md, (131)–(137) and (159)–(164)](../alternative-endpoints/twist_sieve.md), the correction in [exchange_deep.md, §60](../alternative-endpoints/exchange_deep.md), and the integral normalization from [decision-interpolation-audit.md](decision-interpolation-audit.md).

**Scope.** A window can be any subset of high primitive orientations. Its degree estimate depends essentially on the number of orientations chosen. The second part of this note gives a sharpness check on that method. In the abstract lattice and interpolation problem the degree can be the number of orientations minus two, even with the delayed first matrix semisimple, strict local first readings and the two orientations at every high conductor. The construction proves no arithmetic impossibility statement. It supplies neither global point varieties nor a simultaneous family of global Galois cocycles. In particular the higher arithmetic relations used to produce the estimates could potentially give further constraints.

**Use §§6–7 for the strict version of the test.** They replace the unshifted initial slot of §§2–4 to account for the extra exact comparison on invisible vectors. With one extra digit of starting divisibility, the coinvariant excess has length one, the first head has nonzero inert profile, and the shifted lattice is exactly the integrality domain of the Fourier and local readings. Section 8 imposes compatibility on all overlapping windows. Section 9 adds a formal old invariant line. For the full high range and $h_0=2$ this gives inert profile degree $2j-6$, old norm exponent $d=2j-1$, and $u,b=j+O(1)$. The added low-direction comparison in §9.1 permits an unrestricted constant error. In the actual construction, §63.3 of [xu_reciprocity.md](xu_reciprocity.md) puts old errors on indicator coordinates and routes them through specific feeders. The test does not impose that extra restriction.

## 1. Degree for a window

Write $X=1+D$, $n=3^j$, $O=\mathbf Z_3[\sigma]$ with $\lambda=\sigma-\sigma^{-1}$ and $\sigma=\zeta_3$. For a branch $a=(l,\epsilon)$ put
$$
 e_a=3^{l-1},\quad P_a=X^{e_a}-\sigma^\epsilon,\quad
 u_a^{e_a}=\sigma^\epsilon,\quad \rho_a=u_a-1 .
$$
Each $P_a$ is Eisenstein in $D$. Take any subset $J$ of the branches of conductor at least $27$, write $r=|J|>0$, $P=\prod_{a\in J}P_a$ and $Q=(X^n-1)/P$. Consider points in the subspace annihilated by $P(g)$ in the completed point lattice. One may take their saturation modulo primary torsion and work with any lifts.

For such points $f_i$ in (133) has the factor $Q$ in $O[D]$ when represented in degrees below $n$. Indeed it vanishes in the omitted fields by rank support and the reading kills torsion. Monic division gives the integral statement. Likewise (132) is zero on these fields after rational differential normalization. At each selected branch the loss in the inverse transform, after the factor $Q$, is at most
$$
 c_a=\sum_{b\in J,\ b\ne a}\min(1,e_b/e_a)\le r-1.
 \tag{1}
$$
For if $b\ne a$ then $v_\lambda P_b(u_a)=\min(1,e_b/e_a)$ using $u_a$ as the $X$-argument. Each strictly higher conductor gives $1$, the paired orientation at the same level gives $1$, and a strictly lower conductor gives $e_b/e_a$. Differentiating $X^n-1$ at $u_a$ now gives
$$
 v_\lambda Q(u_a)=2j-2(l-1)-c_a .
$$
The factor $2(l-1)$ is exactly the trace gain of the integral power basis used in (135).

For the profile at an active position $p$, restrict the slice to sets containing $p$. The inertia factor $\sigma^{\beta_i(\tau_p)}-1$ is now fixed and divisible by $\lambda$. In (132)–(133) it cancels the possible denominator $\lambda^{-1}$ of $H$ without any cost in the other activation variables. This is sufficient for the ordered profile. For each chosen point and slot, first obtain the polynomial on this restricted slice, then record its monomial coefficients together with the distinguished index $p$ in the second Ramsey selection of (161). All monomials now use positions other than $p$.

At total Neumann order $k$ the pointwise valuation of the unscaled primitive reading is at least $k(1-4/e_a)$. A mixed difference in $d$ disjoint transpositions away from $p$ has valuation at least $d-4k/e_a$ by the character order, and retains the pointwise bound as well. With (1), after trace and inverse transformation the contribution is zero modulo $\lambda$ whenever
$$
            \max(k,d)-4k/e_a-c_a\ \ge\ 1 .
$$
The trace can round the left side down to an integer, so this sufficient condition retains the full digit. In particular all such differences vanish for $d(1-4/e_{\min})\ge r$, where $e_{\min}=\min_{a\in J}e_a$. Using the slice argument of (137) and the subsequent order selection, the degree of the inert profile is at most
$$
                 \left\lceil\frac{r}{1-4/e_{\min}}\right\rceil-1 .
 \tag{2}
$$
The selections use common colours for $f_i$ through fixed precision as before and fixed simultaneous torsion corrections. The formula is independent of the distances between the chosen conductors. If $e_{\min}>4(r+1)$ it gives degree at most $r$. This includes windows containing just one orientation at each level.

The dimension accounting in §60.2 needs to be redone if a different window is used. In particular one cannot replace the number of all high branches by $r$ in (161) while keeping the original space $Z$ in (160). The test below illustrates the obstruction.

## 2. A lattice attaining the endpoint

Use any $r=2s+1$ branches as above, ordered in nondecreasing $e_a$ with paired orientations in either order. All arguments below also work for $r=2s$ by stopping one step sooner. We shall indicate the minor changes for this case. Thus one can take the **entire** high range $l=3,\ldots,j$, with both orientations and $r=2j-4$.

Put $R=O[D]/P$. For $q=0,\ldots,r-2$ let
$$
 A_{2i}=D,\qquad A_{2i+1}=X^3-\sigma^{\epsilon_i},
                \qquad \epsilon_i=(-1)^i .
$$
Define $\nu_q=\deg A_q$, so it alternates between $1,3$. Set
$$
 F_0=1,\quad F_q=\prod_{h<q}A_h,\quad
       f_q=\lambda^{r-1-q} F_q,\quad
       B=\sum_{q=0}^{r-1}R f_q\subset R .
 \tag{3}
$$
Here $B$ is a simultaneous rank-one lattice over all the rational factors, since $f_0=\lambda^{r-1}$. Its Fourier readings will use $Q f_q$ on the original full group ring. The index $q=r-1$ corresponds to one long block. Its degree is
$$
                    \nu_{r-1}=\deg P-\deg F_{r-1}>3.
$$

Expand $P$ in the monic basis $F_q$ by successive divisions, writing $P=\sum b_q F_q$ with $\deg b_q<\nu_q$ for $q<r-1$ and $b_{r-1}$ monic of degree $\nu_{r-1}$. The first $r-1$ coefficients satisfy
$$
                b_q\in\lambda^{r-q} O[D].
 \tag{4}
$$
Indeed give $\lambda$ weight three and $D$ weight one. Every $P_a$ has weight at least three, since modulo $\lambda$ it is $D^{e_a}$. Each $A_q$ has weight at least $\nu_q$ and its leading coefficient is one. Monic division by $A_q$ preserves the minimum weight in the remainder and decreases it by at most $\nu_q$ in the quotient. Thus $b_q$ has weight at least $3r-\deg F_q$. Since $\deg F_q\le3q$ and $\deg b_q<3$, this proves (4). Also $b_{r-1}\equiv D^{\nu_{r-1}}\bmod\lambda$.

An $O[D]$ presentation of $B$ is given by the $r-1$ relations $A_q f_q=\lambda f_{q+1}$ and the last relation $\sum(b_q/\lambda^{r-1-q})f_q=0$. Indeed its determinant is $P$ up to sign by direct expansion. Reduction modulo $\lambda$ gives the $r$ separate monomials of lengths $\nu_q$. Thus the presented module is finite over $O$, with $O$-rank $\deg P$ by its rational determinants and residue dimension $\deg P$. The surjection to $B$ is an isomorphism. In particular
$$
  B/\lambda B=\bigoplus_{q<r} \mathbf F_3[D]/D^{\nu_q},
 \qquad
  \dim B/(\lambda,D)B=r .
 \tag{5}
$$
The cyclic quotient $B/DB$ has length exactly $r$ by $\det D=\pm P(0)$, so it is killed by $\lambda$. Its long block has the only socle in $D^3(B/\lambda B)$.

For the ordinary response use two channels for the $U$-positions and two for the $V$-positions. Let realisations of the basis elements $f_q$ in the local readings be denoted by $y_q$. For $q=0$ use zero. For $q=2i>0$ take $y_q$ in the $U$-channel of parity $i\bmod2$ with profile $\binom h{q-1}$, where $h$ counts earlier active positions. For $q=2i+1$ take the same profile $\binom h{q-1}$ in the $V$-channel of parity $i\bmod2$ with canonical lift to the generator of the regular triple. This rule also specifies the long generator, using $U$ for it in odd size and $V$ in even size. It extends equivariantly on (5), with $D$ acting by zero at $U$ and regularly with $D^3=0$ at $V$. For $m>r$ active positions these profiles are independent except for $y_0=0$. Hence
$$
 u=r/2+O(1),\qquad b=r/2+O(1),\qquad
        \dim\ker\iota=1 .
$$
In odd size the largest inert degree is $r-2$. In even size it is $r-3$.

For clarity the sign in the delayed response is $t_i=(\sigma^{\epsilon_i}-1)/\lambda\bmod\lambda=-\epsilon_i$. Let $T^\top$ be the summation over earlier active positions. It maps the $k$-th binomial to the $(k+1)$-st. On the displayed channels let $A$ send $U_i$ to $V_i$ by $T^\top$, $C$ send $V_i$ to $U_{i+1}$ by $T^\top$ and $H$ act on $V_i$ by $t_i$, with channel indices taken modulo two. The uneliminated ordinary matrix is
$$
                   \begin{pmatrix}0&C\\ A&H\end{pmatrix}.
$$
For $q=2i<r-1$ the pair $Y=f_q$, $P'=DY/\lambda$ gives $P'=f_{q+1}$, which is the indicated first column except that at $q=0$ a constant error is needed. For $q=2i+1<r-1$ take $Y=D^2 f_q$. The second column follows from
$$
        D^3 f_q/\lambda\equiv t_i f_q+f_{q+1}\pmod{\lambda B}.
$$
The last socle gives a bounded error. More precisely $Y=D^{\nu_{r-1}-1}f_{r-1}$ has $DY/\lambda\bmod(\lambda,D)$ supported only on the initial generators. To see this, $b_q$ in (4) has $v_\lambda b_q(0)\ge r-q+1$ for $q\ge1$ since $\deg F_q<3q$. For $q=0$ its possible value multiplies the zero reading. The remaining term from $b_{r-1}-D^{\nu_{r-1}}$ may be taken zero in this calculation at the head since the same weight bound gives $v_\lambda b_{r-1}(0)\ge2$. Thus the last socle has zero readings in both columns.

Eliminating the delayed diagonal gives $-CH^{-1}A$, a constant invertible two-channel matrix times $(T^\top)^2$. This has exactly the required leading term in (162) since $T=-1-T^\top+\mathbf1\mathbf1^\top$ and all changes of this identity in a square give terms of degree at most one apart from the constant-coefficient polynomials in $T^\top$. The ordinary partial shift takes each nonterminal $y_{2i}$ to $-t_i^{-1}y_{2i+2}$ where both relations are present. Indeed take $Y=f_{2i}-t_i^{-1}D^2 f_{2i+1}$. The source $q=0$ is omitted on defining the section. For even size the final inert slot before the long block has no next simultaneous step. The partial domain thus has codimension at most one in the inert image, with the long socle contributing the sole possible kernel of (159). For the relative first matrix the induced arrows go from $U$ to the socle of $V$ via $A$, and from the augmentation of $V$ to $U$ via $C$. One has $A_s C_s=0$ on each delayed sign, so the lifted operator has cube equal to itself. This last statement follows directly on the three grades, or from (152) with $N=0$.

## 3. Simultaneous Fourier multipliers at the two orientations

The following construction verifies all the branch valuations directly. It is useful that coefficients may be supported on an initial segment of the ordered branches. A high-order tail correction in the integral group ring need not be small everywhere. The ordering below keeps its denominators on the low branches within exactly the allowed budget.

Number the branches $1,\ldots,r$. For $q=1,\ldots,r-1$ put $t=r-q$ and
$$
           L_t=\prod_{a\le t}P_a,\qquad
           J_t=\prod_{a>t}P_a .
$$
Use $C_q=A_q$ for a short generator. For the long generator use $C_q=D$ in the inert case and $C_q=X^3-\sigma$ in the delayed case. Write $\delta_q=\deg C_q\in\{1,3\}$ and let $R_t$ be the remainder of $L_t$ upon division by $C_q$. All its coefficients are divisible by $\lambda^t$. This follows from the weight calculation of (4) applied to the single divisor. Its constant term has valuation exactly $t$. For $C_q=D$ this is immediate. For $C_q=X^3-\sigma^{\pm1}$ one even has $P_a\equiv 1-\sigma^{\epsilon_a}\bmod C_q$ since $e_a$ is divisible by nine, so $R_t=L_t(0)$ exactly.

Define a rational multiplier $a_q$ on $R$ by its values
$$
   a_q(u_a)=
     \begin{cases}
       \displaystyle-\frac{J_t(u_a)R_t(u_a)}
                {\lambda^{t-1} F_q(u_a) C_q(u_a)},&a\le t,\\
       0,&a>t.
     \end{cases}
 \tag{6}
$$
Here and below $u_a$ as an argument means substitution for $X$. It defines an $R$-linear map $B\to R$ by multiplication. More precisely with $N=\deg P$ one has
$$
            a_q f_k\equiv
         \begin{cases}
             D^{N-\delta_q},& k=q,\\
             0,& k\ne q
         \end{cases}\pmod{\lambda R}.
 \tag{7}
$$
For $k=q$, the product is represented by $J_t(L_t-R_t)/C_q$. For $k>q$ it is represented by
$$
          -J_t R_t\lambda^{q-k}F_k/(F_q C_q)
$$
and $t+q-k=r-k\ge1$. For $k<q$ it suffices to divide the tuple by $J_t$ on $a\le t$ and show it belongs to $\lambda O[D]/L_t$. Its branch valuations there are
$$
 t+q-k-\frac{\delta_q+\deg F_q-\deg F_k}{e_a}
             \ \ge\ t+q-k-\frac{3(q-k+1)}9\ \ge\ t .
$$
A tuple on $t$ branches with all valuations at least $t$ belongs to $\lambda O[D]/L_t$. Indeed to interpolate the value in any one branch multiply by the product of all other factors, whose valuation there is at most $t-1$, and lift the resulting integral coefficient divisible by $\lambda$ using the integral power basis. This proves (7) over the whole order, including both orientations.

Multiplying (7) by $Q$ for the embedding in the full group ring gives $D^{n-\delta_q}$ modulo $\lambda$. For $\delta_q=1$ this is $1+X+\cdots+X^{n-1}$. For $\delta_q=3$ it is $1+X^3+\cdots+X^{n-3}$. Thus the coefficient at the identity gives the required inert generator or the selected generator of the delayed triple. Augmentation of the latter at a delayed place and passage to its socle have exactly the conventions used in §2.

For every nonzero entry of (6),
$$
 v_{\rho_a} a_q(u_a)=(q+1)e_a-\deg F_q-\delta_q
                    \ \ge\ (q+1)(e_a-2).
 \tag{8}
$$
Here $J_t$ contributes exactly $q e_a$, since all its factors are higher or the paired orientation. The alternating degrees starting with $1$ give $\deg F_q+\delta_q\le2(q+1)$. This is the step at which using the low-to-high ordering avoids any accumulated loss from low conductors in the high components.

To realize the ordered profiles as tuples, let $x_p$ indicate whether a position is active, and use the integer-valued functions
$$
       b_{p,q}=\binom{\sum_{h<p}x_h}{q-1}.
$$
On each binary subset this is a multilinear polynomial of degree $q-1$. Each $\lambda x_p$ belongs to the character order by the single-position character. For the inert or delayed slot at $p$ take the primitive inertia reading to be the sum, over its assigned $q$, of
$$
                    x_p b_{p,q} a_q(u_a).
 \tag{9}
$$
For the local generator $\sigma^{x_p}$ this is exactly the graph of the common Frobenius reading
$$
             b_{p,q} \frac{R(F_p)-1}{\sigma-1}a_q(u_a)
 \tag{10}
$$
on each summand, taking scalar Frobenius zero and a common Frobenius displacement of valuation $\delta_q$ times an invertible matrix at this slot. One can use a fixed vector for the inertia direction and the matrix in (10) on it. By (8), the readings (10) vanish modulo $\rho_a$, including $q=1$. The first mark is therefore strict at these scalar supports. The graph is zero on inactive inertia without requiring the inactive Frobenius to be zero.

For (9) take total order $q$. Its tuple belongs to $\rho_a^{-4q}(\Gamma_a\otimes R_I)$ and has pointwise valuation at least $q(e_a-4)$ in $\rho_a$ units. In fact $x_p b_{p,q}$ requires at most $q$ powers of $\lambda$ as denominator in the character order, and (8) gives the stronger assertion with $\rho_a^{-2q}$ and $q(e_a-2)$. For (10) the same (weaker) order-$q$ assertions hold by $\deg F_q\le2q$ and the degree of $b_{p,q}$. The factors can even be retained in the augmentation ideal as in §8 of the interpolation audit, since each $\lambda x_p$ is a unit times a character difference. These are finite expansions with estimates independent of list size. Multiplication by the common Fourier polynomial $Q f_k$ followed by (7) reproduces exactly the indicated profile at every slot. One can take a separate common reading equal to one for normalization.

Thus the primitive precision bounds at every level, the relative signs, the actual group-ring divisibility and the local interpolation graph are compatible with degrees $2j-O(1)$ at the numerical endpoint. The same normalized readings are used for every point of the test lattice. This rules out deriving an unbounded improvement from the inequalities and branch projections alone. It leaves open whether imposing the full global cochain equations, the arithmetic realization of their common precision solver, or an extra arithmetic constraint on the marked lift rules out this pattern.

## 4. A common rational multiplier and a common local recursion

There is a stronger version of §3. It avoids choosing separate formulas on different branches. Extend the alternating sequence $A_q$ indefinitely, including the long generator index and all later indices. Write $\delta_q=\deg A_q$ in this continuation and keep $F_{q+1}=\prod_{h=0}^q A_h$. The different value of $\nu_{r-1}$ as a block length in §2 is unchanged. Replace (6) on **every** branch by the same rational expression
$$
                  a_q(D)=-P(0)/(\lambda^{r-1-q} F_{q+1}(D))
                       = c\,\lambda^{q+1}/F_{q+1}(D),
 \quad c=-P(0)/\lambda^r\in O^\times .
 \tag{11}
$$
This works also for $q\ge r$. It belongs, on all the high conductors, to the convergent expressions generated over $O[[D]]$ by $\lambda/D^3$. Indeed the inverse of $X^3-\sigma^\epsilon$ is $D^{-3}$ times a unit series in $D,\lambda/D^3$ because
$$
    X^3-\sigma^\epsilon=D^3+(1-\sigma^\epsilon)+3D+3D^2 .
$$
The constant $c$ is a common unit and may be removed by rescaling the chosen point coordinates.

For $q=k$, $a_q f_q=-P(0)/A_q$ is represented by $(P(D)-P(0))/A_q$, an integral polynomial since $P\bmod A_q=P(0)$. This is $D^{N-\delta_q}\bmod\lambda$. For $k>q$, the expression $-P(0)\lambda^{q-k}F_k/F_{q+1}$ is integral and divisible by $\lambda$. For $k<q$ its valuation on every branch is at least
$$
              r+q-k-3(q-k+1)/9\ \ge\ r .
$$
The interpolation argument of §3 again gives divisibility by $\lambda$ on the whole order. This proves (7) for the one formula (11) and gives zero reductions on the entire lattice for the continuation $q\ge r$. Its valuation is exactly (8), also for that continuation. Consequently it realizes the same ordered outputs (9)–(10) even when used to all orders through the list length. If both orientations of each level are retained then $c$ depends only on the parity of the number of levels since their constant product is $3=-\lambda^2$.

The elementary recursion behind (11) is useful. Write $b_{p,1}=1$, with $b_{p,q}$ as in §3. The identity
$$
            b_{p,q+1}=\sum_{h<p} x_h b_{h,q}
$$
holds over the integers by counting the largest selected index. Therefore the successive terms $z_{p,q}=a_q x_p b_{p,q}$ satisfy
$$
       z_{p,q+1}=x_p\,\frac{\lambda}{A_{q+1}(D)}
                         \sum_{h<p}z_{h,q}.
 \tag{12}
$$
They terminate after the list length. The transition denominators in (12) alternate between the inert and the two delayed factors of the correct valuations. For instance the displaced local matrices $X-1$ and $\sigma^{-\epsilon}X^3-1$ give these denominators up to units. The initial $q=1$ term uses a seed $c\lambda/D$ before the first delayed multiplier. This seed is zero modulo $\rho_a$ for every high conductor. The construction does not establish that this seed or the subsequent responses come from the arithmetic two-layer marked problem. In particular there is no claim that the scalar generators have all the prescribed old Frobenius letters or that (12) is the inverse obtained from the global Selmer equations. It shows that a uniform Laurent expansion, common coefficients on opposite orientations, and the local recursion with the stated denominator sizes still permit the endpoint.

## 5. Check on the two relative length tests

For this lattice the arithmetic *numerical* inequalities of the weaker case of §60.1 are also consistent with equality to bounded errors. Fix $A_*=X^3-\sigma^\epsilon$ and form $C_*=B/A_* B$ over the ring $O[D]/A_*$ of uniformizer $\rho$ with $\lambda$ of valuation three. The total length is $3r$ in $\rho$ units, by the determinant $P(\rho)=P(0)$. The first-layer length is the sum of $\min(3,\nu_q)$ over the blocks of (5), hence $2r+O(1)$. Here the first layer uses $\lambda$, or equivalently three $\rho$ digits.

To check the next layers ignore the last row and column of the presentation, and any incomplete end pair. This changes the length *in each $\lambda$ layer* by $O(1)$, irrespective of individual elementary divisors. Indeed over a discrete valuation ring adding a row can change the rank of the image modulo any $\rho^h$ by a module generated by at most one element. For each fixed $h$ the length difference is therefore at most $h$. Adding a column satisfies the same bound, and differences give the claim for the first three layers. Equivalently one can interlace the elementary divisors. In the truncated chain the diagonal and subdiagonal are respectively $A_q(\rho)$ and $-\lambda$. The inert diagonal entries have valuation one. Eliminate each of these pivots by integral row and column operations. This leaves the delayed entries with a subdiagonal of valuation five, from $\lambda^2/\rho$. Half the delayed diagonal entries are zero and the other half have valuation three, alternately. Eliminate the latter pivots. Up to bounded end effects the remaining matrix has zero diagonal and subdiagonal of valuation seven from the two five-digit entries and a three-digit pivot. Consequently its elementary divisors consist of valuation seven and at most one infinite endpoint after the truncation.

The resulting lengths of the successive $\lambda$ layers, beginning with layer zero, are therefore
$$
                  2r+O(1),\qquad 3r/4+O(1),\qquad r/4+O(1).
$$
The sum already accounts for $3r+O(1)$. There are $r/4+O(1)$ delayed coordinates of each sign. The two-layer test with $k_+=k_-=2$ gives exactly these necessary bounds. A stronger test with $k_s=1$ on either sign would exclude the pattern. Equality in this length calculation is compatible with the uniform recursion in §4, so taking separate traces at the two orientations and then using these necessary length bounds does not yield a strict upper profile estimate.

## 6. Corrected initial position for the strict pure comparison

There is a further exact restriction on the start of (12). As pointed out by the author of [e8-parity.md](e8-parity.md), the invisible $f_0$ of §2 with $D f_0=\lambda f_1$ would imply $\iota_V(f_1)=0$ under the exact strict pure comparison at all scalar places. Indeed its associated first cocycle has zero inertia and is pure at $Q$ if $f_0$ is locally zero there, so (151) kills its delayed Frobenius readings. The bounded constant error allowed in §2 is therefore insufficient for that stronger comparison. Use the following **replacement** for the starting position when imposing strictness.

Fix $h_0\ge2$ independently of $r$, write $r'=r-h_0+1>1$ and retain all $r$ primitive branches in $P$ and $R$. In (3) use
$$
               f_q=\lambda^{r'-1-q}F_q,\qquad 0\le q<r' .
$$
Stop the list of short blocks at $r'-2$. In the monic-basis expansion the estimate $v_\lambda b_q\ge r-q$ is unchanged for the short coefficients, so the presentation still works with this number of blocks. The last relation divided by $\lambda$ now has zero head on every generator, including the first, since its first coefficient was $P(0)/\lambda^{r'-1}$ of valuation $h_0$. Now the coinvariants have length $r$ with $r'$ generators, giving $\operatorname{length}_O\lambda(B/DB)=h_0-1$. In (11) use
$$
           a_q=c\,\lambda^{q+h_0}/F_{q+1}
                     \qquad(q\ge0).
 \tag{13}
$$
The product $a_q f_k$ in the rational algebra is unchanged from §4. Thus all reductions, including the zero contributions for $q\ge r'$, still hold.

At each slot use **all** indices starting at $q=0$ in (9), with $b_{p,q}=\binom{\sum_{i<p}x_i}q$. The same recursion (12) starts with $x_p c\lambda^{h_0}/D$ on the first inert channel. Formula (10) for the Frobenius reading is integral and strictly zero in the first residue even at $q=0$, since its valuation is $(h_0-1)e_a$. For the inertia expansions take order $q+1$, since the binary polynomial including $x_p$ now has degree $q+1$. Their valuations are at least $(q+h_0)e_a-2(q+1)$. Formula (10) has degree $q$ and valuation at least $(q+h_0-1)e_a-2q$. Thus the Neumann precision and order conditions continue to hold.

Consequently $y_q$ now uses $\binom hq$ on the indicated alternating channel, with $h$ the number of earlier active positions. In particular $y_0$ is the constant profile on the first inert channel, not zero. The first relation sends it to the first delayed profile of degree one exactly. No error occurs on these first-column comparisons. The last socle still has zero delayed and inert readings and its divided derivative now has zero head. The relation (137) of exchange_deep therefore holds on the displayed short and long socles without an exceptional initial column. The delayed exact matrix is $H$, invertible. The first head is outside the image of division by $D$ of $\lambda$ times an integral point, as required by the strictness issue above. The map $\iota$ is injective on $W$ and the partial shift again has codimension one. The inert degree is $r'-1$ for $r'$ odd and $r'-2$ for $r'$ even. Taking $h_0=2$ gives $2j-O(1)$ on all high levels. The layer counts of §5 change by at most $O(h_0+1)$. This construction concerns a fixed starting order, and does not assert that such a seed is supplied arithmetically.

## 7. Recovery of the lattice from the integral readings

The point lattice of §6 can be recovered exactly as the common integrality domain of the readings. Include the constant unit reading and the local sums (9) with the new (13). On any active list of size at least $r'$, the local readings include in their $O$-span all $a_q$ for $0\le q\le r'-2$. Indeed at the $(q+1)$-st active position the slot containing $q$ uses only summands with index at most $q$ and its diagonal coefficient is one. This remains valid for the untruncated recurrence (12).

Let $\mathscr E=R\otimes_O\operatorname{Frac}(O)$. Then
$$
  B=\{f\in\mathscr E:f\in R,\quad
                 a_q f\in R\text{ for all }0\le q\le r'-2\}.
 \tag{14}
$$
The inclusion from left to right follows from (7) and (11), including $q=0$. To prove the other let $\tau:R\to O$ extract the coefficient of $D^{N-1}$ in the representative of degree below $N$. Use the $O$-basis $D^i f_q$, $0\le i<\nu_q$ from (5), including the adjusted long block. On a short block use the functionals $\tau(D^a a_q\,\cdot\,)$ for $0\le a<\nu_q$. By (7) they give the antidiagonal identity on that block modulo $\lambda$ and vanish modulo $\lambda$ on the other blocks. On the long block use $\tau(D^a\,\cdot\,)$ for $0\le a<\nu_{r'-1}$. These work identically since $f_{r'-1}=F_{r'-1}$ reduces to $D^{N-\nu_{r'-1}}$ and the short generators are divisible by $\lambda$ in $R$. These functionals therefore give a basis of the integral dual of $B$ by their unit determinant. All their values are integral on an element of the right side of (14), proving equality. Adding the remaining higher inertia readings does not change this conclusion.

The Frobenius readings do not shrink (14) either. For a local displacement $A_q$ the multiplier $a_q A_q/\lambda$ is exactly $a_{q-1}$, taking $a_{-1}=c\lambda^{h_0-1}$. Replacing $A_q$ by a unit multiple and adding a multiple of $\lambda$ with coefficients in $O[D]$ preserves integrality, also for a displacement matrix applied to a fixed vector. This permits the usual old Frobenius displacement on each indicated local channel.

Consequently the endpoint model cannot be discarded on the ground that the chosen lattice is smaller than the saturation determined by its displayed integral readings. It satisfies the latter test and has a common marked unit coordinate. A genuine arithmetic argument still has more information. For example the common initial coordinate in (13), its source in the global cocycle equations and its coupling to the old marked obstruction are not established by the model.

## 8. All the windows at once

The shifted test is compatible with simultaneous selection of arbitrary subwindows, even if they overlap or split the two orientations of the same conductor. Take the full list initially and retain the same unit $c$ and the same functions (13) on every subwindow. For $J'\subset J$ let $P'$ be its product, $P''=P/P'$ and $R'=O[D]/P'$. A tuple supported on $J'$ belongs to $R$ if and only if it is $P''$ times an element of $R'$. Indeed its polynomial representative vanishes in all complementary fields and is divisible by the monic product $P''$ over $O$.

For $r_{J'}=|J'|>h_0$, let $B_{J'}$ denote the lattice of §6 built with $P'$ and $r_{J'}$ instead of $P,r$. Its natural unit $-P'(0)/\lambda^{r_{J'}}$ differs from $c$ by a unit. This changes no integrality domain and rescales the resulting profiles by one common nonzero residue. Equations (13)–(14) and the divisibility just proved imply exactly
$$
       B\cap \prod_{a\in J'}\operatorname{Frac}(\Gamma_a)
                             =P'' B_{J'} .
 \tag{15}
$$
Here the omitted rational coordinates on the left are set equal to zero. In applying (14) one may take all the $a_q$ for $q\ge0$ by the vanishing and integrality already proved on the continuation. They are the restrictions of the very same rational functions on $J$. Thus the saturation check applies simultaneously to all subwindows. For smaller windows the multiplier description still defines the common lattice and its support intersection by the same divisibility equivalence, with no need for the long-block notation.

For nested windows the map in the other direction is reduction modulo $P'$, which preserves integrality of every multiplier. When omitting top levels this is precisely the coefficient operation for the norm under the group-ring embeddings, with the complementary product giving inclusion. In those embeddings the product of the original omitted factor $Q$ and $P''$ is the new omitted factor. Hence the identity-coefficient profiles of the pure subwindows are the same up to the indicated common unit. Their dimensions and maximum degrees differ from the separate bounds only by constants independent of both the size and locations of the windows.

In particular the endpoint here is not obtained by fitting mutually inconsistent profiles to different conductors. The full set, its disjoint subwindows and the choices of opposite orientations really do admit the same local profile recursion and simultaneous lattice identities. The missing tests in this model are arithmetic. They include the global Galois action on the cocycles, the marked source at the fixed old variety and its low fields, and the actual occurrence of the higher Selmer restrictions, beyond the necessary dimensions in §5.

## 9. Adding an old invariant line and computing its full norm

Here is a lattice completion of §6 over the lower end. It tests the norm criterion itself. Use the full high set $l=3,\ldots,j$, so $r=2j-4$, $N=\deg P=n-9$, $P(0)=3^{j-2}$. Retain $h_0\ge2$ fixed and write $r'=r-h_0+1$. Take zero rational multiplicities on the two omitted low conductors, and a single old invariant line. This is an algebraic model of ranks, not an assertion of those multiplicities for the arithmetic constructions.

Set
$$
 \widehat R=O[D]/(D P),\qquad
       \widehat B=D B+O\,Y_*,\qquad Y_*=\lambda^{r'} .
 \tag{16}
$$
The high lattice embeds integrally by multiplication by $D$, and $D Y_*=\lambda D f_0$. The displayed $O$-sum is direct by evaluation at zero. To embed $\widehat R$ into the original full group ring, multiply by $(X^9-1)/D$, which accounts for the omitted low factors. The kernel of norm to the degree-nine field in $\widehat B$ is exactly $D B$.

The old invariant generator is $P$. To check this, the invariants of $\widehat R$ are $O P$ by monic division. Use the same basis expansion as in §2 with first factor $D$ followed by $A_0,A_1,\ldots,A_{r'-2}$. There are now $r'+1$ generators and the first $r'$ have powers of $\lambda$ in their definitions equal to $r',r'-1,\ldots,1$. The weight proof gives $v_\lambda b_q\ge r-q$ on these short blocks, so all their terms in $P$ are divisible by $\lambda$ in $\widehat B$ since $r-r'=h_0-1\ge1$. The final coefficient reduces to $D^{N-\deg(D F_{r'-1})}$ and the final block length is $N+1-\deg(D F_{r'-1})$. Equivalently one can use the direct $O$-sum and (5) with the initial length-one block of $Y_*$. This proves both $P\in\widehat B$ and that $P\bmod\lambda$ is the nonzero socle of the long block.

The full norm polynomial acts on $\widehat R$ as $9P$. Consequently the norm exponent of the old line is
$$
       d=v_\lambda(9\lambda^{r'})=4+r'=2j-(h_0-1).
 \tag{17}
$$
The full cyclic cohomology lattice $\ker N/D\widehat B$ has length $r'$ and is killed by $\lambda$. Indeed $D B$ copies the high lattice, whose coinvariants have the additional $h_0-1$ digits on the initial generator, and the relation $D Y_*=\lambda D f_0$ kills exactly those extra digits. Explicitly its short relations modulo $D$ give $\lambda f_{q+1}=0$ on an inert step and $\lambda f_{q+1}=(1-\sigma^{\epsilon_i})f_q$ on a delayed step. Adding $\lambda f_0=0$ therefore kills every $\lambda f_q$, without changing the number of generators. For $h_0=2$ the full norm gain is one and the high coinvariant excess is one.

### 9.1. Local readings of the added generator

Keep the common normalizing reading one also on the old line. At the scalar supports set the old component of the inertia and Frobenius readings to zero. On the high branches use exactly §6. Products of (13) with $D B$ remain integral by §7 and vanish on the old component. For the new $Y_*$ one has on the high components
$$
  Y_* a_q=c\lambda^{r+1+q}/F_{q+1}.
$$
For $q\ge1$ the valuation is at least $r+1+q-2(q+1)/9\ge r+1$. Together with zero on the old component this yields divisibility by $\lambda$ in $\widehat R$. For detail, to interpolate on a single high component the other high factors cost at most $r-1$ and $D$ costs at most $1/9$, so at least one integral digit remains. For $q=0$ use the representative
$$
          \lambda(P(D)-P(0))/D
          -\lambda\frac{P'(0)}{P(0)}P(D)
$$
in $\widehat R$. It is zero at zero, has the correct high values by $c=-P(0)/\lambda^r$, and is divisible by $\lambda$, since $P'(0)/P(0)$ is a sum of terms $e_a/(1-\sigma^{\epsilon_a})$ of valuation at least three. The Frobenius multipliers use $a_{q-1}$ and integral multiples of $a_q$ as in §7. The last extra multiplier $a_{-1}=c\lambda^{h_0-1}$ has product with $Y_*$ equal to $-P(0)$ on the high branches and zero at zero, represented by $P(D)-P(0)$. This is integral. Thus the added generator has zero *inertial* readings at the scalar supports and the old invariant has the required zero readings there.

There is a relevant distinction at the totally ramified places. An invisible generator with $DY_*=\lambda D f_0$ cannot be assumed pure at those places. The local test lattice permits a nonzero local reading of $Y_*$ there. Use one totally ramified place with inertia acting by $X$, tower-trivial Frobenius lift and old Frobenius displacement $\lambda B_0$ for $B_0$ invertible. On a fixed nonzero vector $v$ take normalized primitive readings
$$
       X(\tau)=\lambda^{h_0-2}D v,\qquad
       X(F)=\lambda^{h_0-1}B_0 v ,
$$
and old readings zero. These are an integral coboundary on each high primitive component, given by $\lambda^{h_0-2} v$, hence strict on the first kernel. They are compatible with the local actions. Their products with $D B$ are integral, with zero local first point reading on restriction to the full tower. On $Y_*$ the first is $\lambda^{r-1}D v$, and the second is represented by
$$
        \left(\lambda^r-\frac{\lambda^r}{P(0)}P(D)\right)B_0 v.
$$
Both are integral and the second gives a nonzero first point reading by the identity coefficient after the group-ring embedding. More explicitly modulo $\lambda$ it becomes a unit times $D^{n-1} B_0v$ after that embedding. The chosen Frobenius lift lies over the tower field at this place. Thus $Y_*$ need not supply another strict pure comparison. In the cochain comparison of (137) a single extra unrestricted old right side of constant profile would permit the derivative of $Y_*$, which reads $y_0$.

This last Frobenius reading also gives the exact saturation of (16) among elements integral on the unit and local readings. If $f\in\widehat R$ is such an element, the integrality of the reading equal to $\lambda^{h_0-1}B_0v$ on the high components and zero at zero forces $P(0)\mid\lambda^{h_0-1} f(0)$, by taking a unit component and using monic division. Thus $\lambda^{r'}\mid f(0)$. Subtract the corresponding multiple of $Y_*$. The remainder is $D f'$ for $f'\in R$, and integrality of its products gives exactly (14) by division by $D$. This recovers $\widehat B$.

The conclusion is limited but explicit. The branch expansions, the pure high profile relations, their saturation, the residual marked socle and the numerical cyclic norm can all reach the endpoint on the same algebraic lattice. The local data in §9.1 are separate tests. They are not constructed as restrictions of one global system of Galois cocycles. In particular no assertion is made that the displayed old right side exists globally, that the other low arithmetic conditions hold, or that the rank and pairing data arise on a cubic surface.
