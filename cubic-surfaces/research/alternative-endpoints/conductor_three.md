> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 2813–3218*

## 41. Deep probes in a cyclic tower

This is a signed limitation on a possible refinement of (130). There is a useful exact inequality even without the signed structure. The pairing of the local elementary divisors then explains a loss in the odd-rank case.

### 41.1. A bound using the old points twice

Let $L/K$ be cyclic of degree $e=3^n$, $H=\langle\tau\rangle$. Let $A/K$ have the Eisenstein action over $K$ and a prime-to-three polarization identifying the dual, with $\lambda^\dagger=-\lambda$. Assume that all bad places and those over three split completely, and that the ramified primes $q$ are totally ramified. Use
\[
 \begin{split}
    W&=A(L)^\wedge_3,\quad s=\operatorname{rank}_O A(K)^\wedge_3,\quad
    C=\Sha(A/K)\{3\},\\
    D_q&=\widetilde A(\kappa_q)/e\widetilde A(\kappa_q),\quad
    R_0=\ell\,\operatorname{im}\left(A(K)^\wedge_3\to\bigoplus_q D_q\right).
 \end{split}
\]
The index in the last sum, and in the local terms below, ranges over ramified primes. Length is over $O$. Assume $C$ finite. Write $r_{j,+}$ and $r_{j,-}$ for the two multiplicities in $W$ rationally for characters of order exactly $3^j$. The two orbits over $\operatorname{Frac}O$ have minimal polynomials $x^{3^{j-1}}-\sigma$ and $x^{3^{j-1}}-\sigma^{-1}$, as follows also by shifting $x$ by one and applying Eisenstein. Then
\[
        \sum_{j=1}^n (r_{j,+}+r_{j,-})
          \ \le\ 2ns+\ell C+\sum_q\ell D_q-2R_0.                   \tag{132}
\]
There is no torsion error in this version.

Indeed the cyclic Herbrand quotient gives
\[
 \ell\widehat H^0(H,W)-\ell H^1(H,W)
             =2ns-\sum_j(r_{j,+}+r_{j,-}).
\]
Finite modules have quotient one by the two cyclic operators. Thus one may compute additively on any integral lattice in the rational representation. A trivial rank-one factor contributes $2n$. Each of the indicated nontrivial simple factors has no invariants and contributes $-1$ by the valuation of its characteristic polynomial at one.

The invariants of $W$ are the old completed points by flat scalar extension. Every norm reduces at these primes to $e$ times a point since the residue extension is trivial. Therefore $\ell\widehat H^0(H,W)\ge R_0$. On the other side, inflation-restriction and the same scalar extension identify $H^1(H,W)$ with the kernel on the old Weil–Châtelet group. At the split places localization is zero. At an unramified good place the restriction kernel is zero by the good unramified criterion. At a ramified place local duality identifies the kernel with the dual of the local points modulo norms. This quotient is exactly $D_q$. Reduction is onto, the reductions of the norms give precisely $e$ times the finite group, and the formal kernel is uniquely divisible by $e$. The prime-to-three polarization gives the stated identification also at the level of the dual local quotient. The sum of the local pairings with any old point is zero by global reciprocity. Consequently
\[
                 \ell H^1(H,W)\le\ell C+\sum_q\ell D_q-R_0 .
\]
The two estimates give (132).

In particular, if the old rank is $s$ and one could arrange exactly $s$ elementary divisors of length $2n-O(1)$, of total old evaluation length $2ns-O(1)$, with all remaining divisors of bounded total length, the total number of new simple factors would be bounded. This implication does not require assuming a norm transfer of any specified class.

### 41.2. The signed restriction

Suppose now that $K/k$ is quadratic with arithmetic conjugation reversing $\lambda$, that the polarized abelian variety descends to $k$, that $L/k$ is Galois and the involution acts by inversion on $H$. Work at scalar supports over primes of $k$ unramified in $K$. The elementary divisors of $\bigoplus_qD_q$ occur in equal pairs, including those of length exactly $2n$.

Split primes give identical contributions in conjugate pairs. Let $v$ instead be inert, $q$ the prime above it and $Q$ the residue size at $v$. Tame conjugation and the full inertia assumption give $Q\equiv-1\bmod e$. Let $g$ be the arithmetic Frobenius over $k_v$ on the Tate module and $F=g^2$ that over $K_q$. Use a generator of the integral Tate twist to regard the alternating form as $\langle\ ,\ \rangle$ over $\mathbf Z_3$. The hermitian form
\[
       h(x,y)=\langle x,\lambda y\rangle+\lambda\langle x,y\rangle
\]
is linear in $y$ and has unimodular Gram matrix. Indeed its reduction is the perfect form on $T_3 A/\lambda$ given by the first term: the image and kernel of $\lambda$ on $T_3 A/3$ agree and that image is its own orthogonal. Since the residue characteristic is odd, one can split off a unit diagonal at each step by reducing the symmetric form, so choose an orthogonal basis with diagonal Gram matrix $J$ over $\mathbf Z_3$. Writing $g=U\circ\mathrm{conj}$ gives
\[
                \bar U^{\,t}JU=-QJ,\qquad F=U\bar U .
\]
The first identity follows from $h(gx,gy)=-Q\overline{h(x,y)}$. Thus
\[
        F-1\equiv F+Q
              =U J^{-1}\big(J\bar U-\bar U^{\,t}J\big)
                   \pmod {e}.                                      \tag{133}
\]

The matrix in parentheses is alternating. Its elementary divisors over $O$ come in pairs by splitting off a two-by-two alternating block at an entry of minimal valuation and continuing on the complement. This also pairs all truncations at length $2n$, with any kernel directions counted at that length. The finite-field Kummer calculation identifies $D_q$ with the cokernel of $F-1$ modulo $e$: one can use the rational Tate module modulo the integral lattice to identify the primary finite-field points with the integral cokernel of $F-1$ before truncation. This proves the assertion.

Write $b_1\ge b_2\ge\cdots$ for the paired lengths, padded by zeroes. With $t_0=\ell A(K)[3^\infty]$ one has $R_0\le t_0+\sum_{i\le s}b_i$ by elementary divisors. If $s$ is odd then $b_s=b_{s+1}$, whence
\[
               2ns+\sum b_i-2R_0\ \ge\ 2n-2t_0.
\]
In particular when the old rank is odd the right side of (132) cannot be made asymptotically smaller than one new simple factor of each orientation per level by optimizing the depths of these probes. At the residual level $\dim M^F$ at such an inert prime is even by the same calculation. An isolated deep line compensated by an isolated shallow direction cannot repair the loss.

### 41.3. A common marked reduction need not occupy the long elementary divisor

Here is a purely integral obstruction to a further inference from the cyclic calculation. For $2\le h<2n$ set
\[
      x=\tau-1,\quad N=1+\tau+\cdots+\tau^{e-1},\qquad
      R=O[H]/(N),\qquad D=R+O\,v,\qquad v=\lambda^h/x
\]
inside $R[1/\lambda]$, where $x$ is invertible. This is an $O[H]$-lattice and is stable under $\tau\mapsto\tau^{-1}$ coupled with coefficient conjugation, since $\bar v=(-1)^{h+1}(v+\lambda^h)$. Put $V=D^*$ with contragredient action. Then
\[
          D/xD\simeq (O/\lambda^h)\,1
                           \ \oplus\ (O/\lambda^{2n-h})\,v .        \tag{134}
\]
Indeed the displayed two elements generate, the first is killed by $\lambda^h$, and
\[
        3^n/x=-\sum_{j=2}^{e}\binom e j x^{j-2}
\]
since $N=0$. The constant term on the right is divisible by $3^n$ because $e$ is odd. Hence $\lambda^{2n-h}v=0$ modulo $xD$. The determinant of $x$ has valuation $2n$ by the simple-factor calculation above, proving (134).

For every nontrivial simple branch let $V_i$ be the intersection of $V$ with that rational summand. All the images
\[
                 H^1(H,V_i)\longrightarrow H^1(H,V)
\]
are the **same** line of height $h$ in the sense of maximal lifting length. Indeed $H^1(H,V)$ is dual to $D/xD$ by the rational quotient sequence, with the dual maps given by projection. On a branch of order $3^j$ the projected lattice of $D$ is the entire ring $O_j=\mathbf Z_3[\zeta_{3^j}]$, since $R$ already projects onto it and $v$ projects to an integral element of uniformizer valuation $h3^{j-1}-1\ge1$. The map on coinvariants is therefore the reduction of the first coordinate of (134), killing the second. Its dual is the socle in a summand of length $h$ on every branch. The involution of (134) has one semilinear action on each generator up to a term zero modulo $xD$. Consequently a long summand has sign lengths differing by at most one even with this common short marked line. This is an abstract lattice example only. It does not assert that the lattice is realized by points, or account for gluing to old points, higher Kummer data or local conditions beyond the algebraic setup.

## 42. A residual extension using only deeply split fresh primes

Here is a modification of [e8-initial.md, §41](../antecedents/e8-initial.md) for the full module $M$. It applies to the **first** extension from $R_e$ to $R_{2e}$. All fresh primes in this part can be made to split the old Tate action, one terminal dual test and the current integral point through an arbitrary prescribed finite precision. An additional finite list of Frobenius readings is required at the original fully ramified primes. The calculation concerns the first extension only, before any requirement to stop the new primitive first pairing or lift from $R_{2e}$ to $R_{3e}$.

### 42.1. Inputs

Use $K/k$, $M$, $e=3^j\ge3$, $d=(e-1)/2$, $R_a=\mathbf F_3[t]/t^a$, $t=(x-x^{-1})/2$, $N=M\otimes R_e$, the signed scalar lift $\widehat\Theta$ of order $3e$, $L_0$ and $z\in Z^1(k,N)$ as in that §41. Include the finite cyclotomic constants needed throughout the argument in $L_0$, including all those for the finite Tate precisions below. Retain the disjointness from the scalar there, and use $H=\ker(L_0,\widehat\Theta)$ and $D=\ker(z|_H)$. Write $R$ for the original linear Tate action. Assume the following.

* Keep the old local conditions of that section, the isolated radial contacts of the **actual** $z_1$, the nontrivial leading mark, the actual point $X_j$ on $B_j$, and the old primitive agreements through $R_d$. Use also the hypotheses of §43.1 there, including the original total inertias giving affine span on $z_1$ and the untwisted second cocycle $\xi^0$. Thus $z(H)=tN$. On $D$ the joint image of $f=(R-1)/\lambda\bmod\lambda$ and $\xi=X_j/\lambda\bmod\lambda$ is all the self-adjoints times $M R_d$. On $D$ the augmentation of $\xi$ is $\xi^0$.
* Fix matching finite precisions for $R,X_j$, at least two. Optionally take an old terminal dual test $Y_h$ with first reduction $y_1$. If included, require $y_1(D\cap\ker(f,\xi))\ne0$, as obtained under §44.2 there. With no terminal test omit the corresponding readings below. Take the higher-image assertion of §44.3 there. Explicitly, inside $D$ all corrections with determinant and multiplier one, trivial $f,\xi$ and trivial $y_1$ are supplied through the given precisions by products of commutators in $D$.
* On $U=G_{L_0}$ record the finite additive map
\[
           \Xi=(f,\xi^0,y_1,\partial),\qquad
 \partial(g)=\det R_g\pmod{(\det R(U))^3},                           \tag{135}
\]
using only the fixed finite precision for the determinant. Require a collection of original totally ramified primes with $L_0$ split, good for the untwisted system and unramified on all the readings of (135), for which $\Xi(\operatorname{Fr}_q)$ span $\Xi(U)$. The choices of Frobenius lifts at these primes do not change (135).

* Use the single extra coefficient test of §41 for the $L_0$-inflations. No separate $fT$ test is required here.

The additional condition on (135) by itself allows all original Frobenius matrices to be invertible. Indeed if the projection onto $f$ is full, the available vectors with that property span the whole image, by taking differences on one fibre and spanning the symmetric matrices as in §28.1. Also when $(f,\xi^0)$ is jointly full the prescribed centres from these readings can range over $M$. This is a statement on the references. It does not show that a particular simultaneous initial stop can retain all of them.

**Conclusion.** The first residual extension in §41 can be made with every new prime split on $D$'s defining quotient and on $R,X_j,Y_h$ through the prescribed precisions. Here and below these are the splitting conditions defining a subgroup $\Delta\subset D$, and we use all Frobenius references in $\Delta$. The primitive comparison at the fresh places is then the zero first-matrix comparison of [e8-parity.md, §34](../antecedents/e8-parity.md). The conclusion does not impose a literal primitive of the old integral point there beyond the comparison of that section.

### 42.2. A detection lemma

Fix a total inertia $\tau$ with $\widehat\Theta(\tau)=1$. Its untwisted linear action is trivial. Let $J$ be the closed normal subgroup generated by all original total inertias. It acts trivially on the untwisted data in (135), including the underlying actual Tate action and higher terminal test, by good reduction and the unramified hypotheses. One has
\[
    z(J\cap H)=tN,\qquad
    D\cap\ker\Xi\ \subset\
          \overline{\langle[D,D],[\tau,D],D^3,\Delta\rangle}.              \tag{136}
\]
The right side denotes the closed subgroup generated by the indicated sets.

For the first statement, use the normalized inertia differences killing the full scalar. They give the full $t$ coefficient by the assumed affine span, and conjugation by $\tau$ acts by $x$. For the second, note first that $\det R(D)=\det R(U)$. Indeed from any element of $U$ remove its scalar by powers of $\tau$, then its $z$ reading by $J\cap H$. Neither operation affects the determinant. Thus for $g\in D\cap\ker\Xi$ we can divide off a cube in $D$ to obtain determinant one. The cube leaves $f,\xi,y_1$ unchanged since on $D$ these are additive. The multiplier is already trivial to the required precision. The remaining $\xi$ has zero augmentation. Remove it by commutators $[\tau,u]$ with $u\in D$, $f(u)=0$, and arbitrary $\xi(u)$, since their $\xi$ readings are $(x-1)\xi(u)$. They have trivial old first readings, determinant and multiplier. Now apply the commutator hypothesis, proving (136).

In particular suppose $s$ is a cocycle on the usual $N^*$, identified with $N$ by the top coefficient pairing, zero on $\Delta$ and on every one of the selected scalar-trivial Frobenius lifts. These Frobenii belong to $D$, since the old $z$ is locally a coboundary and the scalar and residual actions on them are trivial. Subtract their products and use (136). On $D$ the restriction of $s$ is additive, and $s([\tau,u])=(x-1)s(u)$. We conclude
\[
                     s(D)\subset t\,s(D),\qquad s(D)=0            \tag{137}
\]
by nilpotence. Only after using this argument is it valid to discard the $[\tau,D]$ contribution.

### 42.3. The alternating tests under deeper splitting

Take the affine module $A=\chi(\mathbf F_3\oplus N)$, the affine equation for $b$ and its preliminary solution $b^0$ as in §41 of the cited note. The strict obstruction to obtaining $b^0$ is unchanged since it does not involve the fresh primes. Choose the coefficient section to send zero to zero. Take inertia $(1,m)$ for arbitrary $m\in N$ and the zero total Frobenius target modulo this vector on $\Delta$. Apply §28.1, using the full finite splitting field for $\Delta$ in the scalar source construction. The same fixed reference, for instance the identity on this field, is available in the triple correction. Thus for a dual test $(\Omega,y)$ annihilating the fresh choices we have
\[
                   y_g-\Omega(-,b_g^0)=0\qquad (g\in\Delta).
\]
Here $y$ is the affine dual cocycle and $s=y|_N$ its projection. The displayed difference remains additive on $D$, so also vanishes on $[D,D]$. The latter assertion uses that the prescribed two-cocycle is zero on pairs in $D$.

As in §41.2, translation by $tN$ shows that the alternating form on the lower part factors through its constant coefficients, giving a form $\omega$ on $M$. For the isolated contact calculation take $u\in H$ and form $u'$ by applying $u\mapsto[\tau,u]$ a total of $e-1$ times. The two readings of §41.2 are
\[
              s(u')=t^{e-1}s_0(u),\qquad
                 b^0(u')=(0,-z_1(u)+O(t)).
\]
Although $u'$ need not itself be in $\Delta$, it lies in $D$. It has untwisted linear action one and trivial terminal translation, since $\tau$ has both properties. Its $X_j$ reading is zero through $\lambda^2$. Indeed after the first commutator the action on the old order is trivial, and the remaining $e-2$ commutators multiply by $(x-1)^{e-2}$. In the first commutator the reading is
\[
               (x-1)X_j(u)+(1-R_u)X_j(\tau).
\]
One has $(x-1)^d\in\lambda B_j$ by reduction of $P_j$. Thus the first contribution vanishes modulo $\lambda^2$ after $e-1=2d$ multiplications. The second has the factor $1-R_u$ divisible by $\lambda$, and $e-2\ge d$. The higher commutator hypothesis now puts $u'$ in $[D,D]\Delta$ at the given precisions. Consequently the displayed annihilator equation holds at $u'$ too.

Varying the last local coefficients at the split controls forces $s_0$ to be locally first Kummer, as in §41.2. At the isolated root inertias the annihilator therefore identifies $\omega(-,r)$ with a radial vector for each required root $r$, up to units. These roots are nonisotropic and span, so $\omega=0$. The remaining cross form and its linear companion are exactly those removed in §41.2 by the extra-coefficient identity for $\ell Z^0$. That identity holds on the larger subgroup $D$ and hence on $\Delta$, and has zero old test value. Subtract it. We are left with an affine **linear** test $y$ zero on $\Delta$.

### 42.4. Using the original ramified places

Keep the local freedom of all first Kummer coefficients at the split controls. In addition use the original fully ramified primes selected for (135). Their local primitive in the lift of $z$ can change by $t^{e-1}v$ for arbitrary $v\in M$. This preserves the projected primitive through $d$ and changes the first new inertia coefficient by any prescribed vector and the scalar-trivial Frobenius by zero. More explicitly, in the affine difference, the inertia value on the lower $N$ is a unit power-series multiple of $v$ with nonzero constant term. The dual projection $s(\operatorname{Fr}_q)$ is fixed by the inertia action on $N^*$, since the scalar-trivial Frobenius acts trivially, and the tame conjugation power is $1$ modulo the scalar order. The possible extra tame norm term on a cocycle vanishes if $3e\mid (Nq-1)$, as here: each $e$-term norm occurs a multiple of three times. Hence this dual vector lies in $t^{e-1}N^*$. Annihilating the primitive variations forces $s(\operatorname{Fr}_q)=0$. These are linear tests after removing the cross companion; one can first quotient by the last-coefficient variations used for $\omega$, as in §41.3.

Equation (137) applies. As in §41.3, $s|_H$ therefore factors linearly through $z|_H$ as multiplication by a matrix polynomial on $tN$. The ordered radial tests force the successive matrix coefficients to be scalar: each coefficient preserves all the root lines, since contributions from earlier scalar coefficients are radial. The relations $(\ell-E_i)-(\ell-E_j)=E_j-E_i$ force the scalars to agree across roots, and inversion kills the odd degrees. Subtract the affine dual cocycle obtained from this even scalar polynomial by the self-pairing formula in §41.3. Its old obstruction is zero by [prime_values.md, §70.2](../antecedents/prime_values.md). Now $s(H)=0$.

There is a slight further issue: the entire affine dual $y$ has not yet been proved zero on $H$. On $H$ its restriction is now scalar and additive. On $D$ that scalar kills $[\tau,D]$ since $\tau$ is positive and the scalar dual line is fixed. By (136) and $J\subset\ker\Xi$ it vanishes on $J\cap D$. Hence on $J\cap H$ it is a linear function of $z$. Subtract the affine dual coboundary of a functional extending it, with the corresponding sign, to make $y(J\cap H)=0$. This does not change $s|_H$. Since $J\cap H$ is normal and its $z$ image is $tN$, conjugation now forces $s(g)|_{tN}=0$ for every $g$.

Thus $s$ has only the constant input slot and factors through the old residual and lifted scalar quotient. The remaining old test depends only on $s$, since the prescribed local lifts have scalar coordinate zero and the global primitive uses the cochain with differential $(0,C)$, in the notation of §41. It vanishes for the ordinary inflations by the assumed single extra coefficient test, and for the scalar torsion by the extending dual lift in §41.3. This proves the asserted first extension by the split-prime construction.


## 43. Keeping a full residual lift through a fresh switch

There is a way to handle extra last-layer tests on **new** primes without making their number part of the dimension estimate. It uses the ordered triple calculation of [level_nine_points.md, §§46.3–47.4](level_nine_points.md). The present assertion assumes a lift through $R_{3e}$ **before** the switch. It does not assert the existence of that initial lift.

Use the setup of [prime_values.md, §§70–72](../antecedents/prime_values.md), now with the whole $M$ in place of the label module. Write $\Theta$ for the current order-$3e$ scalar, $r=t^e$, $N=M R_e$ and $Z$ for the given lift through $R_{3e}$. Its projections through $R_{2e},R_e$ are denoted $Z_{2e},z$. Assume $z\bmod t=\eta$ and $z(\ker(L_0,\Theta))=tN$. Define
\[
 A=\chi(\mathbf F_3\oplus N),\qquad
 \widetilde A=\chi(\mathbf F_3\oplus M R_{2e}),\qquad
 V=D_0+tN\subset N .
\]
The affine terms in the first two modules are $z$ and $Z_{2e}$ respectively. The projection of the raw regular generator is $w=(1,0)$, in either affine module. The ordinary residual action on $N$ is denoted $\rho_g$, including the scalar and coefficient inversion, but no extra sign. The subspace $V$ is stable and is spanned by the $z_g$. This last assertion follows from the displayed translation hypothesis and the exceptional differences spanning $D_0$. The alternating map
\[
       \delta((a,v),(b,u))=a u-bv
\]
on $A$ is equivariant to $N$ and takes values in $V$ on the span of all translates of $w$.

### 43.1. Switch hypotheses and two versions

Let $S_0$ include the old split and scalar controls, all bad and three-adic places and all the given ramification. Let $E/k$ be a fixed Galois quotient field with group $G$ trivializing the coefficient data above, including $\mu_3,\Theta,Z_{2e}$. Use the regular sources over $E$ with the protected-column and finite-pattern inputs of [e8-stop.md, §3](e8-stop.md). The enlarged protected set $S$ may include places killing class groups and additional private primes. At these extra places unramified local differences are allowed. A candidate packet is a fixed finite list of positions $p$, meaning **physical** primes, including separate copies of any nominal role.

1. All references split $E$. Assume $Z(F_q)=0$ at them, or more generally $Z(F_q)=r^2 v_q$ with $v_q\in V$ constant in each type. The protected localizations of each regular source are fixed in cohomology by its type, and the multiplicity in each type is divisible by three in each packet.
2. The raw matrix within each packet kills the common input $w$ on $\widetilde A$ at every physical row. The scalar Frobenius is then zero too. Between distinct packets require zero raw entries, or fixed offsets constant on each pair of types, obeying raw reciprocity. In particular the sum of sources within any packet has zero regular reading on every other packet.
3. The packet construction permits earlier-packet pair commutators to be used in each later position, as in §§46.4, 47.4 of the cited calculation. Concretely the preliminary data prescribed independently of the candidate packets are unramified at the new primes, and earlier fresh data that must be preserved are additive on the common fresh inertia kernel. Assume that off-diagonal prescriptions and diagonal completion can be implemented using separate finite candidate pools for the physical positions, as there. No diagonal colours are presumed.

We obtain the following two versions.

* With the same operation in all packets, retain three, or any fixed positive multiple of three, of arbitrarily many successive candidates. Here one only needs the hypotheses above and the operation must permit that many repetitions.
* One may instead retain one main packet and two helper packets of possibly different kinds, from arbitrarily many candidates of each kind. Require a signed lift of the fresh character $\theta$ to order nine, split on $S_0$ and unramified outside the retained primes, for each such selection. Require the aggregate raw sum over all positions of each packet to be zero, in the group ring, and the additional old-test compatibility of §43.3 below. The result in this version uses the canonical tests suggested by the author of [prime_values.md](../antecedents/prime_values.md).

In either version the new scalar $\Theta+e\theta$ has a lift $Z'$ through $R_{3e}$ with the specified affine transport through $R_{2e}$, the old local comparisons, and local coboundaries at all newly active places. Here raw offsets and aggregate sums refer to the actual regular sources, before any correction in a separate first-space calculation. There is no claim that repetition keeps the separate first-space or rank conclusions.

### 43.2. The remaining quadratic cochain

Write $B_i$ for the sum of the regular sources in packet $i$, and use Boolean selectors $c_i$ and $B=\sum c_i B_i$. Project to $b=(\theta,m)$ in $A$ and to $(\theta,m')$ in $\widetilde A$. Define
\[
 \widetilde Z'_g=x^{e\theta_g} Z_g-r(1+r\theta_g/2)m'_g .
\]
Use the old lift $Z$, with zero differential, in (131)–(133) of [prime_values.md](../antecedents/prime_values.md). The differential in the changed action is $-r^2\delta(b\cup b)/2$. Thus it suffices to take
\[
     Z'=\widetilde Z'+r^2P,\qquad
          dP=\tfrac12\delta(b\cup b),\qquad P\in C^1(k,V).          \tag{138}
\]
Indeed the changed action on the top module is the original action through $R_e$.

At $S$, $B$ is locally a coboundary by the multiplicities. Choose primitives linearly from those of the individual packets and let $(a,n)$ denote their images in $A$. Prescribe $P_v=\delta((a,n),b)/2$ there up to a local coboundary at $S_0$, and allow also an unramified difference at $S\setminus S_0$. These values give the required old transport by (133) there. The extra terms at $S\setminus S_0$ are unramified. At any fresh prime with distinguished local embedding, $b$ and its lift to $\widetilde A$ have Frobenius zero and inertia $c_iw$ by the raw constraints. The differential of $P$ is therefore zero locally. Allow arbitrary inertia on the active packets and require unramified cochains elsewhere. What remains at the active primes is
\[
                              P(F_q)+v_q=0 .                      \tag{139}
\]
Indeed an arbitrary extra inertia in the last layer at these primes is the coboundary of a change of primitive divisible by $t^e$, since $x^e-1$ generates $(t^e)$ and Frobenius acts trivially. The old $Z$ is unramified there.

In the repeated operation one may even impose zero inertia on $P$ at the distinguished embeddings at the fresh primes, before requiring (139). Existence of this $P$ without the Frobenius constraints is tested by a fixed finite number of quadratic expressions in the selectors, zero at the all-zero vector. The dual tests are the classes of $H^1_{S_0}(k,V^\vee)$, with Tate dual coefficients, because the homogeneous unramified condition is paired with the dual unramified condition off $S_0$. This is the Poitou–Tate obstruction to solving a differential with local primitives, as in §28.1. One first tests everywhere locally zero dual classes and then uses local comparison against the remaining dual classes.

The tests are linear in the differential and the prescribed local primitives by the relative cup calculation. Equivalently take a global primitive of each contraction with the fixed dual tests in degree three and sum the local differences. All inputs are quadratic. At a fresh prime viewed in its original local frame the prescribed local primitive for this calculation is zero, also on inactive packets. The expressions can be taken compatible on adding later packets, since an inactive fresh place contributes only unramified cochains.

### 43.3. Preliminary primitives for differing packets

Here is a sufficient old-test compatibility in the second version. For each candidate packet $i$ use the space of tests in $H^1_{S_0}(k,V^\vee)$ vanishing at every reference of $i$. Require the quotient for the regular sources of that packet to carry these tests. For each pair require a common such quotient for the tests vanishing on **both** lists, with zero aggregate raw sum in the cross blocks there. Indeed the latter holds for zero cross entries or for type offsets by the multiplicities. All data used for the two affine modules must be carried as well.

For example one can use a main quotient $E$ enlarged just by the tests vanishing on the main reference list, whose chosen Frobenius elements therefore still split it. For the helpers with identity references take a further quotient carrying every old test. Use the common projection to $E$ for all mixed calculations. In this setup impose the conditions within the helper quotient on the helper packets, and the cross conditions between main and helper packets on $E$. Require the regular source prescription to allow these choices, including the projected raw offsets. All spaces of tests here concern the fixed $S_0$, before adding any private primes.

We can then use in (138) a sum of individual primitives $P_i$ and cross primitives $P_{ij}$, each selected using only its own one or two packets. In the first case solve for $b_i$ allowing all local differences at the primes of $i$. In the second take the cross coefficient of the same quadratic equation and allow these differences on $i,j$. Its differential is zero on the local groups there by the cross hypotheses.

By Poitou–Tate the tests are exactly the indicated old tests, since they must be locally zero on the active set. The obstruction on them is the cochain comparison of [prime_values.md, §72.1](../antecedents/prime_values.md), now using just the submodule $\mathbf F_3\oplus V$ with its affine action and sign. In detail, for a test $v$ use the row
\[
                 h(e_g,e_l)=-\langle v_g,\delta(gw,lw)\rangle .
\]
Its differential contracts the two projections with $v$. Thus the primitive on the regular source cup cancels the prescribed old local corrections: take the differential of the product with the local primitive of the first source. At the fresh primes $v$ is zero and the remaining primitive reads the sum of the raw entries contracted against this same row, since the input at every position is $w$. These sums are zero by the individual or cross aggregate assumptions. For a cross term take both orders in the polarization of this calculation. This proves solvability. In particular $P_{ij}$ is unramified on all other packets. These primitives can be fixed independently for each individual packet and pair, without constraining their own fresh inertias.

### 43.4. Testing individual positions

Work over $E$ with signed regular basis, so that projections of its basis indexed by $g$ give $(1,z_g)$ on $A$ and the sign appears in the permutation action. At a fixed place above each fresh prime fix the distinguished orientation. Over $E$ write $b_{i,p,g}$ for the scalar coordinate characters of the regular source at $p$ in packet $i$, and put $b_{i,g}=\sum_p b_{i,p,g}$. A coordinate has unit residue at the indicated translated prime and zero residue at the others. The aggregate coordinates vanish locally at the old protected places, since the sum is a local coboundary before restriction. They vanish at each other packet by the raw hypothesis. In (138) the scalar and lower components over $E$ are
\[
              \theta=\sum_{i,g}c_i b_{i,g},\qquad
                   m=\sum_{i,g} c_i z_g b_{i,g}.                 \tag{140}
\]

Use a separate set of four permanently inactive spare positions for each type. If types in different kinds of packet have different references, include the kind in the type. At a spare use the same protected data and reference as at its corresponding type. Prescribe every cross raw offset between types as between distinct packets, including between the spares and all packet candidates. On the four spares of a single type choose the within-type matrix so its row sums agree with the row sum of the constant offset matrix. This is possible: subtract the constant matrix, take the actual self-adjoint diagonals and solve for self-adjoint entries on the six edges with the required row sums. The unsigned incidence of a complete graph on four vertices is onto in characteristic three, by a triangle and the remaining vertex. Use the finite-pattern prescription before seeing diagonal colours, as allowed in §43.1. Even with two different quotient fields these conditions are needed only on the common projection for this calculation.

Write $\beta_{i,p,g}$ for $b_{i,p,g}$ minus the sum of the four spare characters of the same type and label. Its old protected readings are zero as $4=1$ in the residue field. It vanishes on all other packets. On the spares of that type it has pure negative unit residue at the indicated orientation, zero elsewhere, by the row-sum calculation. Over its own packet its only nonzero residue is the indicated unit at $p$, with possible unramified readings elsewhere. We have $\sum_p\beta_{i,p,g}=b_{i,g}$ by the multiplicities. Every $b_{i,g}$ vanishes on all spares.

For the repeated operation add these spares to $S_0$ for the preliminary obstruction after they have been fixed, so $P$ is prescribed to be zero there on restriction to $E$. This enlargement is harmless for the finite quadratic tests in §43.2. Set $C=\delta(b\cup b)/2$. Over $E$ use local primitives $P_w$ of $C$ zero on $S$ and at spares, unramified elsewhere away from the candidate packets, and with the prescribed inertias and zero Frobenius at the candidates. Indeed $C$ vanishes locally there because the affine readings are multiples of one tame character. At translated orientations use the transported inertia of the original zero prescription. These inertia values are quadratic in the selectors, with a factor $c_j$ at a position of packet $j$. To see this conjugate in the group with product on the affine and central coordinates given by
\[
       (u,p)(v,q)=(u+v,p+q-\delta(u,v)/2)
\]
and semidirect action of $G$. This adds a bilinear term in the transported first inertia and the value on the conjugating element, with no dependence on the central value of that element. Keep the orientations fixed on adding later candidates.

Define the $V$-valued expression
\[
 \begin{split}
  dJ&=-\beta_{i,p,1}\cup C ,\\
  Y_{i,p}&=v_{i,p}+\sum_w {\rm inv}_w
                       (J-\beta_{i,p,1}\cup P_w).                 \tag{141}
 \end{split}
\]
Identify scalars with $\mu_3$ over $E$ and orient the local invariant so a unit residue paired with an unramified class reads its Frobenius value. The primitive exists by cohomological dimension two, on the group unramified outside the enlarged set of places, and the answer is independent of the primitive by reciprocity. The expression is quadratic apart from the specified constant. When the preliminary global $P$ exists take $J=\beta_{i,p,1}\cup P$. All within-packet unramified readings of the test character have zero effect, since $P-P_w$ is unramified there. Only its residue at the specified position matters, since $P$ vanishes at spares. Thus (141) is precisely the left side of (139). The values with later selectors zero, and therefore all earlier coefficients, are unchanged on adding later packets.

For differing packets do **not** impose vanishing at spares. Use the sum of primitives from §43.3 on each selection of three packets $i,j,k$, one of each kind. In the expression $Y_{i,p}=v_{i,p}+P(F_{i,p})$, every term except $P_{jk}(F_{i,p})$ depends on one or two packets only. For that last term use (141) with $v_{i,p}=0$ and $C=C_{jk}$ the cross differential of $P_{jk}$. One may omit the local correction in (141) on the specified set of places: the testing character vanishes on $S$ and at $j,k$, and the cross differential is zero at $i$ and spares. Taking $J=\beta_{i,p,1}\cup P_{jk}$ gives the required term minus the sum of the four spare readings of $P_{jk}$ of the corresponding type. Those spare readings depend only on $j,k$ and the type, so they can be included in the two-packet terms.

### 43.5. Three distinct indices

For positions $p,q,r$ of distinct packets $i,j,k$, and labels $g,h,l$ not all equal, use the invariant sum of a primitive of
\[
              \beta_{i,p,g}\cup\beta_{j,q,h}\cup\beta_{k,r,l}.
\]
On the indicated set of places this triple is locally zero as a cochain: even on spares at most two factors can be nonzero at one place. The invariant is alternating by adjacent interchange, using the differential of the pointwise product of the interchanged characters and then the third factor. The additional local term is zero by the same support observation. Simultaneous left translation preserves the invariant, since the three factors transform with total sign $\chi^3=\chi$ in constant coordinates, precisely the factor for scalar local invariants. Equal-label triples have coefficient zero in the alternating differential, and will never be needed.

These invariants are independently prescribable on simultaneous orbits for every triple of physical positions. Indeed for $i<j<k$ use the representative $(g,h,1)$. Take a primitive over $E$
\[
              dW=-\beta_{i,p,g}\cup\beta_{j,q,h}
\]
unramified away from $S$, the spares and $i,j$. The product is locally zero in cohomology, including when both entries are the same pure spare character, by the half-square identity. Global injectivity here follows from Poitou–Tate after killing the class group of $E$ modulo three at $S$: a strict dual class is everywhere unramified and split at $S$. Using $-W\cup\beta_{k,r,1}$ gives the trilinear invariant as a fixed spare term plus a unit times the Frobenius reading of $W$ at the distinguished position $r$ of $k$. At the spare orientations contributing, one of the two earlier characters is zero. At other positions of $k$ both local readings are unramified.

Now multiply the new Frobenius by a commutator of the private oriented inertias for $(i,p,g)$ and $(j,q,h)$. The displayed differential changes this single reading by a unit and the other such readings by zero. These commutators preserve the prior raw first readings and the old specified quotients by §43.1. Thus the prescriptions are possible by Chebotarev, already on every candidate of each physical position's pool, independently of diagonal completion.

By (140) the effect of a unit change of the orbit entry on the three outputs, in the slots $(i,p),(j,q),(k,r)$ respectively, is up to a common nonzero factor
\[
   \big(\rho_g^{-1}(z_h-z_l),\
         \rho_h^{-1}(z_l-z_g),\
         \rho_l^{-1}(z_g-z_h)\big).                               \tag{142}
\]
For the first slot use $(1,g^{-1}h,g^{-1}l)$, apply alternation to the two terms of $C$ and subtract $z_{g^{-1}l}$ from $z_{g^{-1}h}$. The other two use cyclic permutations. The correction in (141) has no distinct-index term in the repeated version either: at a position of $i$ its inertia prescription has a factor of $c_i$, and elsewhere on other packets the testing character is zero. Here the affected coefficients in the repeated version are those of $c_jc_k,c_kc_i,c_ic_j$ respectively. Taking $g=h=1$ in (142) and permuting gives, by the span of the $z_l$, every triple of vectors of sum zero in these slots.

### 43.6. Selection for the repeated operation

At each physical position set its own selector to one and reduce the other selectors by $c_j^2=c_j$. Collect the constants into an array $A_i$ and the coefficients of $c_j$ into $B_{ij}$ for $j<i$, $C_{ij}$ for $j>i$. These are known from the one or two packets. When choosing $k$, use (142) for every $i<j<k$ to set the distinct-index coefficients at the corresponding positions to
\[
                     C_{ij}-A_i,\quad -A_i-B_{ji}-C_{ij},
                                      \quad B_{ji}-A_i .
\]
Their sum is zero. Use only triples of identical positions between the packets, setting entries with differing positions to zero. Apply finite Ramsey to the vertex and edge colours consisting of these full one- and two-packet data and the coefficients of the preliminary quadratic tests. The number of colours is fixed independently of the number of packets. On a homogeneous list those tests vanish on every selection of size divisible by three, by counting selected vertices and pairs. For a selected packet with $u$ earlier and $v$ later selected packets its output is
\[
   A+Bu+Cv+(B-A)\binom u2+(-A-B-C)uv+(C-A)\binom v2=0
\]
by $v=-1-u$ in the field. This gives (139) simultaneously everywhere.

### 43.7. The canonical relations in the version with differing packets

For three packets of the specified kinds let $\mathcal T$ be the common subspace of output arrays spanned by (142) on all triples of positions. An annihilator must be a single linear form $L\in V^*$ repeated on every position of all three packets: opposite changes between any two distinct packets are available, and hence also within each. Setting $l=1$ in (142) gives
\[
  (\rho_g L-L)(z_h)=(\rho_h L-L)(z_g),
               \qquad (\rho_g L)(v)=L(\rho_g^{-1}v).
\]
Since the $z_h$ span $V$, this means $\rho_g L-L=H(z_g,-)$ for a symmetric bilinear form $H$. Comparing $g,h,gh$ with the cocycle identity shows $H$ is invariant. The translation hypothesis shows that $tN$ is in its radical. On $V/tN=D_0$ the invariant symmetric forms are spanned by the permutation dot product: on $E_1-E_2,E_1-E_3$ the two diagonal entries agree and equal twice the off-diagonal entry by permutations. Thus $L$ is a combination of
\[
        L_0(v)=E_1\cdot(v\bmod t),\qquad
                  \ell\in (V^*)^G.                               \tag{143}
\]
Here and below the dot product is on the formal permutation space on the three exceptional labels. We used the full basepoint permutation group as in §20, and $\eta_g=g E_1-E_1$.

We verify directly that the defect arrays for **every** selection of three such packets annihilate (143). The targets $v_q$ sum to zero by type multiplicity. In the following comparisons the only contributions away from $S$ are the active places, since our primitives are unramified elsewhere. For local calculations at $S$ one may restrict to the sign kernel of degree at most two.

First put $A_V=\chi(\mathbf F_3\oplus V)$ with the indicated affine action. It has the invariant symmetric form
\[
   B((a,m),(b,n))=(aE_1+(m\bmod t))\cdot(bE_1+(n\bmod t)).
\]
Use $\Phi(w)(v)=B(w,(0,v))$, an equivariant map $A_V\to V^*\chi$. For cochain arguments $g,h,l$ write $u=b_g,\ v=g b_h,\ w=gh b_l$, now using the letter $b$ for the affine source, and let $\alpha$ be its scalar projection. Then
\[
 \begin{split}
 d(P\cup\Phi b)(g,h,l)&=(\alpha(u)B(v,w)-\alpha(v)B(u,w))/2,\\
 J(g,h)&=\alpha(u)(B(v,v)+B(u,v))/2
 \end{split}
\]
satisfy $dJ=d(P\cup\Phi b)$ by expansion on $u,v,w$. Thus $P\cup\Phi b-J$ is a global two-cocycle with Tate twist. At the old controls $b=d e$ locally and $\alpha(b)=0$ on the sign kernel, so $J=0$. The prescribed $P=\delta(e,b)/2$ contributes a scalar times the self-cup for $B$, which is zero in cohomology by symmetry. A closed difference contributes zero since $\Phi b$ is a coboundary. At an active place $b=\theta(1,0)$ and $J$ factors through the order-three character. Its cohomology class inflates to zero there, since degree two of the cyclic group is spanned by the Bockstein of its character and the character lifts to order nine. The remaining invariant is a common unit times $L_0(P(F_q))$. Reciprocity gives the required relation.

Next take an invariant $\ell$ and write $u=\ell z,\ \gamma=\ell m$. Here $u$ is an ordinary scalar cocycle and $(\theta,\gamma)$ has affine term $u$ with sign. In a separate variable $s$ write $x=1+s+s^2/2$, $\bar s=-s$, and use the module $\mathbf F_3[s]/s^3$ with action $x^{\theta_g}$ times substitution $s\mapsto\chi_gs$. Then
\[
   U_g=x^{\theta_g}u_g-s(1+s\theta_g/2)\gamma_g+s^2\ell P_g
\]
is a cocycle by (132) of [prime_values.md](../antecedents/prime_values.md) with $e=1$ and by (138). Pair it using $[s^2]U\overline D$ with the cocycle
\[
                          D_g=(x^{\widehat\theta_g}-1)/s
\]
in the same module with one extra sign. Here $\widehat\theta$ is the signed order-nine lift. Work modulo $s^4$ before dividing: $x^9=1$ and $x(-s)=x(s)^{-1}$ to this precision, giving the stated action and the cocycle law. The pairing has multiplier $\chi$. At $S_0$ the partner is locally zero in cohomology. At extra protected places the data are unramified, since the affine source is locally a coboundary there with unramified coefficients. At fresh positions $u=\gamma=0$ locally, and $D\bmod s=\theta$. Therefore reciprocity gives the remaining sum of $\ell(P(F_q))$ equal to zero.

This proves membership of each complete defect array in $\mathcal T$. In particular after removing the assigned trilinear change the remaining array still lies in $\mathcal T$.

### 43.8. Selection with one main operation

Use $n$ candidate packets of each of three fixed kinds. Before their construction choose a table assigning one element of $\mathcal T$ to each of the $n^3$ triangles with one vertex of each kind. Every such table can be imposed in §43.5. The remaining terms for a triangle are functions of the colours of its vertices and edges, from fixed finite sets independent of $n$. In particular, the readings at the spares for a cross primitive are edge data. Although the actual colours may depend on the table, this dependence need not be controlled.

Indeed assign independent uniform elements of $\mathcal T$ to the triangles. For a fixed colouring on which all the resulting remaining terms belong to $\mathcal T$, the probability of no triangle with total zero is
\[
                           (1-1/|\mathcal T|)^{n^3}.
\]
There are at most $D^{n^2}$ possible colourings for a fixed $D$. Thus for large enough $n$ there exists a table succeeding on **every** such colouring. Impose it. The actual colouring qualifies by §43.7, so some triangle satisfies (139) at every position. This gives the promised lift. The two other kinds of packet can in particular be auxiliary operations but their independent first-space effects must still be checked.

The translation hypothesis used in §43.7 concerns only the unchanged $z$. If in the version with differing packets one knows instead another description of the annihilator of (142), the selection still applies whenever the corresponding sums vanish on each triangle. All constructions in this section are finite for each fixed stage.

### 43.9. Repeated copies of roles and pair completion

The physical-position independence in §43.1(3) can be weakened in the paired construction. This matters because giving distinct commutator prescriptions to two members of a pair could prevent using a common self colour, as pointed out by the author of [prime_values.md](../antecedents/prime_values.md). Here is the version using role sums.

Take a role to consist of a pair and all its identical copies. Its size must be a unit modulo three. Each role has a fixed type. Assume the upstairs raw matrix preserves the arrays constant on each role and their orthogonal complement and acts invertibly on the complement with coefficients in $V$ (ordinary action $\rho$). Require the same for every retained collection. This is available for the pair-antidiagonals by including $V$ in the irreducible-degree condition and for the copy complements by using the identity as in [e8-stop.md, §3](e8-stop.md). Type offsets vanish on these complements. All these conditions are on the upper regular matrix for the affine transport, independently of any first-space changes by old corrections.

Test just the sum of the expressions (141), or of the corresponding defects, over each role. In prescribing a trilinear shift take a single specified position of each of the two earlier roles, zero on the other positions of those roles, and a common shift on every candidate of the last role. This shift is divided by the size of the last role, a unit. Thus (142) holds exactly for the summed outputs, and there is one common commutator prescription throughout the later pool. The earlier positions are fixed before the later prescriptions. All arguments, including the canonical sums and the two selections, apply to these role outputs.

After selection the full physical defect array therefore lies in the complement. Choose $v_q\in V$ in that complement whose raw image cancels it. Add to $P$ the cocycle
\[
                         \sum_q B_q(v_q).
\]
Here $B_q(v_q)$ is the original regular source projected by $e_g\mapsto\rho_g v_q$ in the unsigned basis. This has the prescribed Frobenius readings, arbitrary permitted new inertias and locally zero class at old protected primes since the total input in each type is zero. Consequently (139) now holds at every physical prime. This last change does not affect the transport through $R_{2e}$.

## 44. An initial full residual class with prescribed inertia differences

The repeated version of §43 allows **different** affine columns within each packet. In particular under the initial signed first-class hypotheses one can obtain a scalar of arbitrarily large prescribed finite height, supported only on deeply split primes, and a full residual $Z'$ through $R_3$ with
\[
                  Z'\bmod t=\eta,\qquad
   [t] Z'(I_q)\ \text{spanning } M \text{ affinely}.                \tag{144}
\]
The first coefficient on isolated old contacts can be chosen by a signed old first Kummer class. This is an input for initial first-pairing operations. It does not impose their nonsingularity. The position span computation is related to the variation proposed in [prime_values.md, §74](../antecedents/prime_values.md).

### 44.1. Variable columns in the repeated version

In each candidate packet take the same list of types, with a column $\widetilde w_p=(1,\widetilde m_p)$ constant on each type and $w_p=(1,m_p)$ its reduction to the first block. Replace $V$ by any stable submodule containing $z_g,m_p$ such that the points
\[
                     x_{p,g}=z_g+\rho_g m_p
\]
span $V$ affinely. For instance $V=N$ works when the $m_p$ alone span affinely. Project the sources separately by their columns, keeping the multiplicity per type. Require raw row annihilation on the lifted columns, as in (129) and (131) of [prime_values.md](../antecedents/prime_values.md) at the appropriate precision. Take the references split also on the whole prior $Z$. The cochain formula (138) and the old comparisons are unchanged. At an active position the uncorrected local cochain on inertia is the coboundary of $-\widetilde m_p$, by $x^{e\theta}-1=r\theta+r^2\theta^2/2$. Every additional last-layer inertia is still a coboundary there.

Now (140) is read as the sum over positions with $z_g$ replaced by $x_{p,g}$ in that summand. This remains true on using $\beta$ instead of the individual character, because the subtracted spares have the same columns and the multiplicity in each type is zero modulo three. In (142) replace $z_g,z_h,z_l$ by $x_{p,g},x_{q,h},x_{r,l}$. The translation calculation uses $x_{q,g^{-1}h}=\rho_g^{-1}(x_{q,h}-z_g)$. We may require equal-label triples here. Their coefficient is zero if the types coincide, and otherwise even at a spare position at least one character vanishes because the types do not all coincide. Thus the local and global triple calculation, including the independent prescription via the private inertias, still holds.

The span of these variations on three packets contains every array of sum zero **at each corresponding role**. To see this let the dual rows be $L_{i,p}$ for packet $i$ and role $p$. In the pairing against one trilinear orbit, set the first and second group labels to identity and take the same role $p$ in these two packets. The third entry vanishes, so
\[
       (L_{i,p}-L_{j,p})(m_p-x_{r,l})=0
                            \quad\text{for all }r,l .
\]
Affine spanning forces $L_{i,p}=L_{j,p}$. Permuting the packets proves the assertion by linear duality. Prescribe the three arrays of §43.6 jointly by these variations. They have sum zero at each corresponding role, so this is possible, now allowing all triples of roles. The remaining Ramsey argument and §43.9 are unchanged. This argument needs no classification of the symmetric-form annihilator and no order-nine auxiliary cocycle.

### 44.2. The initial application

Take $e=1$, initial scalar identically zero since the starting character has order one, and use any old first Kummer class $u$ with the sign of the coefficient of $t$ (the sign opposite to $\eta$). Set
\[
                         Z=\eta+t u
                       \quad\text{through }R_3 .
\]
The action has only the sign substitution and the ordinary residual action, so this is a prior full lift. The coefficient at $t^2$ is zero. The old hypotheses here are that $\eta$ and $u$ are first Selmer classes and are unramified outside the split controls. Include their representative cocycles and any fixed finite depth of old data in the splitting field. Use only identity references. Prescribe a type of column $(1,m)$ for $m=0$ and each vector in a basis of $M$, with the evident constant lifts in $\widetilde A$. Use enough copies for total multiplicity divisible by three on each type.

One may simply use the zero operator on the role-constant part of the raw matrix, with the complementary completion of §43.9. Equivalently, with no first-space condition to impose, one can use six single positions per type: take the cross-type entries zero and cancel the self-adjoint diagonals by the edge sums on each complete graph of six positions, exactly as for the spares in §43.4. Use the regular source construction with individual old local data zero. For this take the identity on the full fixed upstairs space of protected scalar character readings. The protected columns then vanish, and reciprocity gives the exact signed transpose. The distinct-position prescriptions of §43.5 preserve all these readings. Both choices have the required row annihilation.

On a retained position the new scalar has unit inertia, and $[t]Z'(I_q)=-m_q$, proving (144). Over a fixed residual-split old contact with trivial $\eta$ on inertia, the old inertial reading of $u$ persists. Indeed the local affine source is a coboundary, and its reduction to the first block evaluates to zero on this inertia. More generally its change in the first coefficient at old controls is the transported local comparison of (133). We can thus reserve any finite isolated radial readings obtained from a genuine auxiliary point by [e8-parity.md, §40](../antecedents/e8-parity.md), including the zero reading on other specified copies. At a new initial inertia with $m_q=0$ one may normalize all of $Z'$ to zero on that generator by a coboundary of a multiple of $t$. This does not affect the displayed first inertial readings.

For clarity about higher scalar lifts, first over $K=k(\mu_3)$ enlarge the initial controls by good primes killing the class group there modulo three, with their conjugates. For a prescribed height $J$ include $\mu_{3^J}$ and the splitting fields of all classes in $H^1_{S_0}(K,\mu_{3^J})$ in the fixed finite splitting field, taking normal closures. Here $S_0$ includes the enlarged initial controls. Such an enlargement costs nothing for identity references. On the retained primes prescribe compatible opposite signed lifts of the cubic inertia to $\mathbf Z/3^J$, with arbitrary unramified part. Require the high scalar zero on $S_0$ and unramified elsewhere. Poitou–Tate gives a solution: the dual tests are unramified away from $S_0$ and vanish on these fresh primes by splitting. Project to the sign. Its reduction differs from our scalar by an everywhere unramified cubic character split at the controls, hence by zero by the class group choice. This verifies (144) for that very scalar with the required finite height, independently of the sizes of the selected packets.

Finally $z=Z'$ has full $t M R_3$ image on the residual and scalar kernel. Indeed products of the chosen total inertias with inverse powers of the zero-column inertia belong to this kernel, also for the high scalar after adjusting the power, and their first coefficient spans $M$. Conjugating by the zero-column generator acts on these translations by multiplication by $x$, so the image spans $t M R_3$ by the filtration. All those elements have zero readings on the old finite quotient chosen before the packets.
