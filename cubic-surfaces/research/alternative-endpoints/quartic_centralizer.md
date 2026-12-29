> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 10551–10990*

## 171. Two orientations with central order three and a mixed auxiliary

This argument is independent of the lists and the chart in §§169–170. The two mixed auxiliary places enter through their actual reduction maps and through a scalar cup. The use of $I=X^D H$ comes from the auxiliary suggested by multiscale_norm.

A correction to §169.1, separate from this argument, is that the displayed divided-difference multiplier has the additional unit $Y^{m(m-1)/2}$. This is seen by applying it to $X^m$ and does not change the estimates. At an ordinary mixed tame place the zero-Frobenius cup calculation in §170.4 can be justified by lifting the two cocycles to the triangular extension computing their cup. If the linear action of inertia factors through order $r/3$ where the cardinality is one modulo r, the additional two rows give nilpotence index at most $r/3+2\le r$, so the lifted relation still has no central Frobenius error.

### 171.1. Precise hypotheses

Use $O,\lambda,k$ as above. Assume the geometric torsion on the upper field is just $T=kT_0$, positive for the exterior involution c, with $\beta(T_0,T_0)=0$ in the old residual representation M with invariant symmetric pairing $\beta$. Work over the intermediate base on which T and the third roots of unity are fixed. Assume the upper Heisenberg quotient has
\[
 X^{3N}=H^3=Y^3=1,\quad HX=XYH,\quad Y\ \text{central},
 \qquad c(X)=X^{-1},\quad c(H)=H,\quad c(Y)=Y^{-1}.
\]
The argument also applies after projecting the deck to this quotient. Here $D\ge3$ and N are powers of three, with $N>4D+4$. Use $x,h$ for the additive first characters. On the common upper field assume the existence of two primitive rational point lines with
\[
                    X^N=\zeta^{\pm1},\qquad Y=X^N.
\]

Each line is rank one over its horizontal field. Let B be the saturated free lattice in the sum of the two, with actual preimage $\widetilde B$. Use $t=X-1$, $v=Y-1$, and $D_H=H-1$. Assume an X,Y-equivariant section $s_0:B\to\widetilde B$, with $Y=X^N$ on actual points. In particular $1+Y+Y^2=0$ on actual points. A neutral inertia $YX^{-N}$ gives actual equality by reduction and torsion injection. Reduction at an X-only good place whose Frobenius is $1+\lambda f$ with $f$ invertible modulo $\lambda$ gives the retraction, as long as the deck Frobenius is trivial.

Use the following two mixed auxiliary places, exchanged by c. Normalize inertia at the mate as the inverse of its conjugate. At each of them the deck images are
\[
                       I=X^D H^\delta,\qquad F=H,
\]
where $\delta=1,-1$ at the chosen place and mate respectively. The old representation is unramified here. Write $g$ for its integral Frobenius and $U=g-1$. Require
\[
                     n=\overline U,\quad n^2=0,\quad
              \ker n=\operatorname{im} n,\quad U^2=\lambda A,
                       \quad A\in\operatorname{GL}_8(O).             \tag{N191}
\]
The old residual condition is zero Frobenius in $\operatorname{coker} n$.

At the other new good places allow $I=X^u H^a$ with u a unit, $F=1$, or $I=X^u,F=Y^a$ with u a unit and old Frobenius trivial through $\lambda^2$. At the former use the pure condition, zero Frobenius modulo the old Frobenius drift. At the latter use zero Frobenius. At the neutral place use ordinary unramified. Old protected conditions are assumed split and stable under restriction and specialization as in §170. Assume
\[
                             W=\langle xT_0,hT_0\rangle                 \tag{N192}
\]
for the resulting first comparison. In particular the order-three upper occurrence is a separate input. Assume the usual Kummer generation on the upper field, meaning any nonzero first linear functional on the divided Kummer rows used below gives a nonzero upper class modulo torsion Kummer. This applies also to either individual saturated line with its own point lattice.

### 171.2. The two integral lattices

On B one has $v^2=-3Y$, $vB=t^NB$, $3B=t^{2N}B$. Indeed $v=t^N+3tR(t)$, and Nakayama applied to $vB$ gives the equality since $3B=v^2B$. The same holds on the O-dual $L=\operatorname{Hom}_O(B,O)$ where the action is contragredient. Let $b=b_+$ and $b_-$ be uniformizer-normalized generators of the intersections with the two rational lines. The coefficient rings on the two lines are DVRs
\[
                     O_\pm=O[X]/(X^N-\zeta^{\pm1})
\]
with common uniformizer t. Write the projected lattices as $t^{-\ell}O_\pm b_\pm$. Here the same exponent occurs since the two quotients of projection by intersection are isomorphic to the same finite gluing quotient.

Multiplication by $X^N-\zeta^{\mp1}$ sends a projection into the intersection after using its preimage, so $0\le\ell\le N$. Choose $u\in B$ and generators so that $t^\ell u=b+b_-$. Put $s=N-\ell$. We then have
\[
       \lambda b=t^N a_+ b,\qquad
       \lambda u=t^s(a_+-a_-) b+t^N a_-u,                        \tag{N193}
\]
where $a_\pm$ are power series in t with opposite unit residues. In particular the residual t-blocks have lengths $s,2N-s$, omitting a block of length zero. These follow by the displayed relations, since B is generated by $b,u$ and the two lengths add to the correct k-dimension. The same lengths hold on the dual.

On each rational line H is the semilinear action $\sigma X=X^{1+N}$ in an appropriate frame, by Hilbert 90. In such a frame it raises the valuation of every element by at least $N-1$ after subtraction of 1. This follows from $\sigma(t)/t=1+Xv/t$. Consequently
\[
 D_H B\ \subset\ O_+ b+t^{N-1}B,\qquad
 D_H^2 B\ \subset\ t^{N-1}B,\qquad
 D_H B\ \subset\ t^{s-1}B\quad(s\ge1).                        \tag{N194}
\]
For the first inclusion subtract a lift of the minus projection in $t^{N-1}B$. For the third, on u both projections after applying $D_H$ are in the individual intersections multiplied by $t^{s-1}$. The same argument holds on the dual which has the same gluing length.

### 171.3. Section errors and single-line detection

Identify the section error $Hs_0H^{-1}-s_0$ with $T_0 e$, $e\in L/\lambda L$. Then $te=ve=0$. For a deck element $X^jY^iH^l$ use the lifted error $\widehat e_g=X^jY^i[l]_H\widehat e$, with $\widehat e$ any integral lift of e and $0\le l<3$. Let p be the residual Kummer cochain obtained by choosing $\lambda$-divisions of the section and subtracting the lifted torsion errors. If $\hat T_0$ is a division of $T_0$, write $\kappa_g T_0=g\hat T_0-\hat T_0$. In particular
\[
 p_{gg'}-p_g-gp_{g'}
   =T_0\,\frac{\widehat e_g+g\widehat e_{g'}-\widehat e_{gg'}}{\lambda}
                            +(\kappa_g T_0)g e_{g'}.                 \tag{N195}
\]
Here the division term denotes reduction modulo $\lambda$ after integral division. This identity follows by writing $p_g=gD-D-\hat T_0\,\widehat e_g$ for a division D of the section, using the induced action on linear maps.

In fact
\[
                          e(b_+)\ne0,\qquad e(b_-)\ne0.                \tag{N196}
\]
Otherwise use the single line on which the section is equivariant. Its residual dual is free of rank one over $k[t]/t^N$. The first projected class is genuine. For the new places with $x(I)$ a unit the tame equation, projected to the old Frobenius coinvariants, gives zero first Frobenius since $H-1$ raises by $N-1$ and $v$ is zero. At the auxiliary place the projected equation is
\[
                   (X^D H^\delta-1)\pi p_F=(H-1)\pi p_I ,
\]
where $\pi$ takes coinvariants by the old Frobenius. Hence $\pi p_F$ is zero modulo t as $N-1>D$. The tame equations use $q\equiv1$ modulo the deck order of I and the full norm in I is zero on the integral dual. Indeed a nontrivial horizontal power of I acts without fixed vectors there. At the neutral place inertia acts trivially on the selected actual points and reduction at good primes gives unramifiedness. Thus the projected class lies in W and vanishes on the upper field, contradicting generation.

For later use let
\[
                              B_* = t\widehat e/\lambda\in L.
\]
If $s\ge D+1$, the defect in (N195) projected to $L/(\lambda,t)$ is always a multiple of $T_0 B_*$. Indeed $e\in t^{s-1}(L/\lambda)$, so the second term vanishes. In the first term, the horizontal differences applied to $\widehat e/\lambda$ are scalar multiples of $B_*$ modulo t. The possible H-period term is zero there as well.

To see this write
\[
        [3]_H\widehat e/\lambda
          =t^{-1}\left(3+3D_H+D_H^2+O(t^{N-1})\right)B_*.
\]
The remainder maps L into $t^{N-1}L$, by semilinearity and the formula for $\sigma(t)/t$, and (N194) handles the square. In particular there is a nonzero functional $\phi$ on the two-dimensional head annihilating $B_*$, and $\phi p$ is a genuine cocycle.

### 171.4. The small gluing lengths measured by s

Let r be actual reduction at one auxiliary place. It satisfies
\[
              r(HP)=g r(P),\qquad r(X^DP)=g^{-\delta}r(P).
\]
Since $X^N=Y$ and $H^3=1$ on actual points, one has $r(YP)=r(P)$ and $3r(P)=0$. The relations also apply to all translates of P, and $r(HX^jP)=r(X^jHP)$ since their difference comes from Y. In particular
\[
      r(t^DP)=(g^{-\delta}-1)r(P),\qquad
      r(t^{2D}P)=\lambda A' r(P),\quad r(t^{4D}P)=0,
\]
with $A'$ invertible. The last equality uses $\lambda^2=-3$.

On $tB$ the error $e$ is zero, and H preserves $tB$ by (N194) and $\sigma(t)/t\in1+t^{N-1}O_X$ acting on B. Thus reduction of $D_H^2 s_0(tB)$ is zero by (N194). Since $U^2=\lambda A$ this implies $\lambda r(s_0(tB))=0$.

By (N193), $r(s_0(t^{s+1}b))=0$. If $s<D$ this implies $r(D_H s_0(b))=0$. But $D_H b$ on the individual line is in $t^{N-1}B$, so the nonzero torsion term in (N196) gives a contradiction. If $s=D$ then $D_H B\subset t B$ and $e$ is H-invariant, hence $D_H^2$ on the actual section has no torsion error even before applying t. The same argument gives $\lambda r(s_0(B))=0$ and $r(s_0(t^s b))=0$, with the same contradiction.

### 171.5. The opposite inequality

Suppose now $s\ge D+1$. On L, $L_D=t^{-D}D_H$ is integral. Its square has zero reduction modulo t, since commuting $D_H$ past $t^{-D}$ costs only an error of relative order at least $N-1$ and (N194) applies. At the auxiliary place the tame equation from (N195) gives
\[
 (X^D H^\delta-1)p_F
   =(gH-1)p_I-T_0 t^{D-1}B_*+(\kappa_F T_0)H e_I
                   \quad\bmod \lambda.                             \tag{N197}
\]
For the term along $T_0$ the integral horizontal factor before reduction is $X^D-1$ in place of $t^D$. Their difference is divisible by $3t$ and gives zero after division. In the commutator the terms involving two H powers cancel with the chosen geometric sums for the lifted errors. The tame power produces no extra correction since the full norm on the integral lattice is zero.

Reduction of (N197) modulo t yields $n p_I=0$. Thus $\pi p_I=0$ modulo t by (N191), and $T_0$ itself has zero projection. Applying $\pi$ in (N197), working through $t^{D+1}$ and dividing by $t^D$ now gives
\[
           (1+\delta L_D)\pi p_F
                =\delta\,\pi(\kappa_F T_0) A_0 \pmod t,\qquad
             A_0=(e/t^D)\bmod t.                                   \tag{N198}
\]
Here the two t-lengths are both at least $D+1$, so the division is unambiguous. If $s\ge D+2$, the right side is zero. The left operator is invertible. For each other new good place with unit $x(I)$, the projected tame equation has right side divisible by $t^2$ since $e\in t^D(L/\lambda)$, and the left operator is a unit times t up to terms of order at least $t^D$. Thus $\phi p$ from §171.3 satisfies all the conditions in (N192). This again contradicts generation.

Consequently the only remaining possibility is
\[
                                  s=D+1.                            \tag{N199}
\]
In that case $A_0\ne0$. In fact $b'=b+t^\ell a_-u/(a_+-a_-)$ is killed by $t^s$ modulo $\lambda$ by (N193), and $e(b')=e(b)\ne0$. Also $L_D A_0=0$ on the head. To verify this, restriction of any lift of $A_0$ to the individual plus line is divisible by t by $t^D A_0=e$ and the length N of that line.

The restriction from L to that dual is surjective by O-saturation. After subtracting an element of $tL$ the lift therefore lies in the minus line, where $D_H$ raises t-order by $N-1$. Since $L_D$ preserves $tL$, the assertion follows.

### 171.6. Why the direct scalar test cancels

Take $C=L/(\lambda,t^D)$, so H and Y act trivially. The scalar $\beta(T_0,p)$ on C is genuine by (N195), since e vanishes on C and $T_0$ is isotropic. Define a deck cocycle with dual values by $\Omega(X)=\psi$, $\Omega(Y)=\Omega(H)=0$. The X period is automatic. At the auxiliary places the local cup, with one fixed tame sign, gives
\[
                 \delta\,\beta(T_0,\kappa_F T_0)
                         \psi(t^{D-1}A_0).                          \tag{N200}
\]
Indeed $\Omega(I)=[D]_X\psi$ and $D-1$ is even. At the c-mate both $\delta$ and the scalar pairing change sign. Thus these terms add. But at an extra unit place $I=X^u H^i,F=1$ the projected tame equation gives
\[
     \beta(T_0,p_F)=
             (i/u)\beta(T_0,\kappa_F T_0)t^{D-1}A_0 \quad\text{on C}.
\]
Multiplication by $\Omega(I)=[u]_X\psi$ restores the coefficient i. Thus when the latter places compensate the former in the global pairing of $hT_0$ with $\kappa T_0$, the same compensation occurs in (N200). This is a real obstruction to that test. No elimination of (N199) is asserted.


## 172. Paired orientations with a central place unramified in the first comparison

This is another conditional reduction, requiring different local arithmetic from (N192). It uses the elementary part of §171 and leaves a single length. In particular the two phenomena at $s=D$ and $s=D+1$ below have distinct origins.

### 172.1. Input

Take $D\ge 3$ and a further fixed power of three $J\ge1$. Take the order parameter N of §171 arbitrarily large relative to both. Retain the tilted pair of §171, with (N191), and the X-only anchor. Use a c-pair q with good old Frobenius trivial through $\lambda^2$ and
\[
                          I=Y^a,\qquad F=X^{Ju},\quad au\in\mathbb Z_3^\times .
                                                               \tag{N201}
\]
Normalize inversions at the mates consistently. Assume every other new place has unit horizontal inertia and trivial deck Frobenius, as in §171. Old protected places are assumed split. No neutral place is used. Require that the following first comparison hold, with the unramified condition at (N201), the pure condition at the tilted places and at the remaining new places, and the given conditions at the protected ones:
\[
      W^+=\langle hT_0,w\rangle,\qquad W^-=\langle xT_0,m\rangle,
\qquad \sum_{q}a_q\beta(T_0,w(F_q))\ne0.                           \tag{N202}
\]
One may take $m=\chi T_0$ for an additional anti scalar character. A further required nonvanishing is
\[
 \mathcal B=\sum_{\mathrm{tilt}}\delta_i
                    \beta(T_0,\kappa_{F_i}m(I_i))\ne0,              \tag{N203}
\]
where $\kappa_{F_i}$ acts on old fixed points by dividing a lift of the Frobenius drift by $\lambda$ and projecting to coinvariants.

Use the two lines of §171 with $Y=X^N$, or both with $Y=X^{-N}$. In particular their c-stability is required. Let $s_0$ be an X-equivariant section, averaged against c if necessary. At q the operator $X^{Ju}$ acts as the old Frobenius on reduction. Since $1+X^N+X^{2N}$ kills actual points, and $g_q^{N/J}$ is congruent to 1 modulo $\lambda^4$ for N sufficiently large, the corresponding sum operator is 3 times an integral unit on the primary part. Thus
\[
                    3r_q=0,\qquad r_q(t^J\widetilde B)=0 .
\]
Inertia kills $Y-1$ on reduction as well. Hence $Y=X^{\pm N}$ on actual points by torsion injection. The conclusions of §§171.2–3 on the lattices and cochains apply, prior to use of (N192). The sign in the chosen relation for Y has no effect on the orders of the semilinear differences.

### 172.2. A single saturated line

Use the short notation $X^jY^iH^l$ for a deck element and $y=i\bmod3$. Then
\[
                       y(gg')-y(g)-y(g')=h(g)x(g').
\]
On the head $L/(\lambda,t)$ of a single line (N195) therefore says that
\[
                                 p+B_* yT_0                       \tag{N204}
\]
is genuine. In fact the first difference of lifted errors on that head is $-h(g)x(g')B_*$ and the H-period term vanishes as in §171.3. At ordinary unit places (N204) is pure. At the tilted pair it is pure by (N197), since the length is N and $e\in t^{N-1}$.

The head of the dual tests a point $Q=\lambda b/t$ modulo $\lambda B$, b a generator of the individual line. At q actual inertia in the Kummer cocycle evaluated at Q is zero. Indeed $(Y^a-1)Q/\lambda$ lies in $t^{N-1}B$ and has zero reduction, and the torsion section error of inertia is zero. Pair (N204) with w. Its only possible nonzero contribution is
\[
                            B_* \sum_q a_q \beta(T_0,w(F_q)).
\]
Hence $B_*=0$. This is equivalent on the individual line to $e(b)=0$. In particular p itself is genuine and ordinary on the head.

One more test excludes the w component. Use the scalar cocycle $\beta(T_0,p)$ through $t^2$, with the dual deck cocycle of §170.4, $\Omega(X)=0,\ \Omega(Y)=\phi,\ \Omega(H)=\psi,\ \psi t=\phi$. Here $\phi$ is the functional on the head. Both H and Y act trivially through these digits. At the tilted pair one has
\[
                    \beta(T_0,p_I)=\beta(T_0,p_F)=0\bmod t^2.
\]
For inertia use $n p_I=0\bmod t^2$ from (N197) and $T_0\in\operatorname{im} n$. For Frobenius project the same equation using $N>D+3$. At the unit places the scalar Frobenius vanishes through both digits as well. Thus the only possible contribution is the unramified reading at q against $\Omega(I)=a\phi$. This gives
\[
                          \sum_q a_q\beta(T_0,\phi p_{F_q})=0 .
\]
It follows by (N202) and upper generation that the first class projects to a nonzero multiple of m modulo $xT_0,hT_0$.

Choose b in a c-eigenline at the head, as is possible by averaging. The residual Kummer sign is the negative of the sign of Q because c inverts $\lambda$ up to the corresponding negative unit. Thus b is positive, and the actual first class has only the negative components $m,xT_0$. In particular at the tilted places it has inertia $\xi m(I)$ for one common $\xi\ne0$, since $x(I)=0$.

### 172.3. Two lines and reduction at the tilted places

On B, (N194) and $e(b_\pm)=0$ imply $e(D_H B)=0$. Also $e\in t^{N-1}(L/\lambda)$ since it factors through either individual projected DVR. Thus $D_H^2$ has no torsion error on the actual section. As in §171.4,
\[
                       \lambda r(B)=0,\qquad r(t^s b)=0                 \tag{N205}
\]
at each tilted place, writing r for reduction on the section. On the individual line
\[
                            r(t^{D-1} b)=\pm \xi\,m(I)                 \tag{N206}
\]
with the same overall sign over the tilted places. Indeed inertia on $Q=\lambda b/t$ reads, up to the Kummer sign, the reduction of $(I-1)Q/\lambda$. It differs from $t^{D-1}b$ only by terms with zero reduction by (N194). This gives $s\ge D$. Moreover
\[
                          r(t^D b)=0
\]
because $D_H b$ is deep on the individual line and $e(b)=0$.

The same last statement applies to every translate $t^i b$. At $s\ge D$ the two head tests are $P=\lambda u/t$ and Q. Indeed $b,u$ project to a basis of $B/(t,\lambda)$, and $\lambda B\subset tB$ identifies that quotient with $(B/\lambda)[t]$ by multiplication by $\lambda/t$. Use the convention of (N193), and write $c_0=\overline{a_+-a_-}\ne0$.

For $s=D$ one obtains
\[
             r(P)=\pm c_0\xi\,m(I),\qquad
                 \pi p_F(P)=\pm c_0\xi\,\kappa_F m(I)                  \tag{N207}
\]
at the tilted places. For the first equality use (N193), (N206) and the vanishing on all the higher powers. For the second, the reduction $r(P)$ is old Frobenius fixed. In taking its Kummer Frobenius reading one must subtract the reduction of $(H-1)P/\lambda$ on the section. The latter vector is in
\[
                       t^{D-2} O_+ b+t^{N-2}B
\]
by the valuation estimate for $D_H u$, using $\sigma(t)/t=1+O(t^{N-1})$. Its reduction is killed by n, so it projects to zero by (N191). This proves (N207).

Now (N204) on P is genuine at the head by §171.3 and (N194). At q it can have inertia from the y correction but the class $hT_0$ is locally zero. At the unit places it is pure. Pairing with $hT_0$ at the tilted places gives the nonzero multiple $\pm c_0\xi\mathcal B$, contradicting global reciprocity.

### 172.4. The remaining length

For $s\ge D+1$ the tilted first Frobenii of both P and Q are pure, either by the same calculation as (N207) with zero reduction, or by (N198) with $e\in t^{N-1}$. At q both inertia readings vanish by $r_q(t^J B)=0$ and the formula for $(Y-1)/t$. Hence the w comparison on (N204) kills both components of $B_*$, as in §172.2.

If $s\ge D+2$, (N197) projected to the old coinvariants now gives $\pi p_F=0$ through $t^2$ at the tilted places. Indeed $n p_I=0$ through $t^2$ because $D\ge3$. The term $D_H\pi p_I$ is then divisible by $t^{D+2}$, and $t^D$ can be canceled through both digits. Thus the scalar test with $\Omega$ in §172.2 applies to both head functionals. It kills the w component of both classes. Their upper images therefore span at most one dimension, contradicting generation on the two-dimensional head.

This leaves precisely
\[
                                 s=D+1.                             \tag{N208}
\]
Here $P/t$ is a valid predecessor of the short test. Its reduction at a tilted place is now $\pm c_0\xi\,m(I)$ and the correction $(H-1)(P/t)/\lambda$ projects to zero as above. Hence the Frobenius derivative in the $\Omega$ test contributes the same nonzero weighted sum as in (N207), this time against an allowed w component on P. This test by itself gives no contradiction. In particular it is insufficient to have proved zero Frobenius only at the head before applying $\Omega$.


## 173. A four-line restriction and an endpoint cancellation

Assume the setup of §172 with a single c-pair (N201), $J>10D$, $N>10J$. Use $m=\chi T_0$ with $\chi$ anti and $\chi(F_q)\ne0$. Normalize $b$ on each individual line to give m with coefficient one. Use X-unit places with deck Frobenius 1 only, away from the tilted pair and q. Assume all four c-stable rational lines are available at once, indexed by
\[
             X^N=\zeta^\alpha,\qquad Y=X^{\epsilon N},
                     \qquad \alpha,\epsilon\in\{+1,-1\}.
\]
Here $\epsilon$ is the **relative** orientation. Assume the common X-equivariant section, saturation, protected compatibility and generation of §172 for all the subfamilies used. For these sign statements use the Kummer sign for which the reduction of $(g-1)P/\lambda$ is subtracted from the Kummer reading. The physical reduction at a place over the base is denoted by r, and we usually suppress $s_0$.

Use $R=\mathbb Z_3[X]/\Phi_{3N}(X)$, a DVR with uniformizer t and $3R=t^{2N}R$. The full free lattice B is R-free of rank four. Put $V=Y-1$. In each fixed $\epsilon$ cluster the two-line intersection has basis
\[
              b_\epsilon,\qquad u_\epsilon=(b_\epsilon-b'_\epsilon)/t^p,
                     \qquad p=N-D-1,                              \tag{N209}
\]
by §172. Here b and $b'$ have horizontal signs $+,-$ respectively. Units on the generators can be chosen to get the displayed expression. The normalization of the leading m coefficients agrees because $r_q(t^J B)=0$ whereas
\[
                     r_q(t^{J-1} b_\epsilon)=-\chi(F_q)T_0/u_q,
                                                               \tag{N210}
\]
where $u_q$ denotes the Frobenius unit in (N201).

### 173.1. Same horizontal sign

Consider just the two b-lines with a common $\alpha$, and write their saturated basis $b_+, c_0=t^{-n}(b_+-b_-)$ for adjusted generators. The quotient of a projection by its intersection is killed by $Y-X^{\mp N}$, so $n\le N$. Put $j=N-n$ and $\Delta=(X^N-X^{-N})/t^N$, a unit. In this calculation put $\eta_g(P)T_0=g s_0(P)-s_0(gP)$, a convention on the input rather than the output. The section is X-equivariant, so $\eta_Y(tP)=0$ and $\eta_H(tP)=\eta_Y(HP)$. At q one has
\[
       V c_0=(X^{-N}-1)c_0+\Delta t^j b_+,\qquad
                   r_q(VP)=-\eta_Y(P)T_0.
\]
By applying this to positive powers of t times $c_0$ and using (N210) one gets $j\ge J-1$. If $j\ge J$, the same equality gives $\eta_Y=0$ on this pair. The H error kills $tB$ and belongs to $t^{N-1}$ on the residual dual because $\lambda$ is a unit times $t^N$ on this whole pair.

Suppose $j\ge J$. In this paragraph B denotes the two-line lattice. Then $V B\subset t^jB$, and $D_H B\subset t^{j-1}B$ as on the projections H differs from the identity to relative order at least $N-1$. For either generator b of this pair the head test uses $P=\lambda b/t$. The genuine correction (N204) still applies.

Here is a direct way to see this without any scalar semilinearity assumption across the two different Y values. For the free Kummer class of P, $(g-1)P/\lambda$ is integral and reduces modulo t to $x(g)b$, using $[g,t]B\subset t^jB$ and the estimates above. The section error on P vanishes. When computing the defect of the Kummer cocycle by first subtracting the section of $(g-1)P/\lambda$, the remaining term is $-\eta_H(b)h(g)x(g')T_0$ in (N195)'s convention, which is removed by adding $\eta_H(b)yT_0$. The pure conditions at the tilted and unit places follow as in §172.2. For the former one can use (N197) since $X^D$ commutes with H and $X^D H^\delta-1$ is $t^D$ times an invertible additive map, as $j>D+3$.

If $j=J$, actual inertia at the central places on the $c_0$ head equals $a_q \overline\Delta\,\chi(F_q)T_0/u_q$ before correction. The ratio $\chi(F_q)/u_q$ is constant over the two mates. Thus pairing with w in (N202) forces the corrected inertia to be zero on each mate separately. Both generators can be chosen with positive head sign: on the first line this follows from m, and $n=N-J$ is even, so the second quotient has the same sign. Both corrected classes therefore lie in $W^-$, which has only one visible upper direction, a contradiction. If $j>J$, inertia is zero already. Hence the w test kills the correction, and the $\Omega$ test in §172.2 kills w on both heads, again a contradiction. For this last test inertia at q need not vanish on the second digit since $\Omega(F_q)=0$.

This proves
\[
          n=N-J+1,\qquad
          \eta_Y(c_0)=\overline\Delta\,\chi(F_q)/u_q\ne0.            \tag{N211}
\]
The argument applies just as well to the two lines of horizontal sign $-$. In particular one may choose (N209) so that $c_0$ in (N211) is already the indicated difference of the two $b_\epsilon$.

### 173.2. The next gluing length

Let $P_\epsilon=\lambda u_\epsilon/t$. The class on each $P_\epsilon$ in §172.4 has positive sign after taking c-eigenframes. Sign modulo the span of the m class suffices here, and one can normalize unit lifts to respect c by using the odd uniformizer $(X-X^{-1})/2$ and translating back to t with the same fixed unit in both clusters. The component of that class along w is nonzero and the same for both orientations. More precisely set $L_0=2\overline\Delta$. Denote the first reading at q by $w_*(F_q)$ modulo the h component, which has zero reading. Then
\[
        \sum_q a_q \beta(T_0,w_*(F_q))=-L_0\mathcal B,
        \qquad r_q(t^{J-1}u_\epsilon)=-w_*(F_q)/u_q .                \tag{N212}
\]
Indeed $\lambda u_\epsilon=2\Delta t^{D+1} b_\epsilon-\Delta t^N u_\epsilon$. Hence the Frobenius reading in coinvariants on $P_\epsilon/t$ at a tilted place is $-L_0\kappa_F m(I)$ by (N207)'s calculation. The predecessor $\psi$ in the $\Omega$ test is represented by $-P_\epsilon/t$ up to an irrelevant head multiple, since t acts contragrediently. The local contribution at the tilt is $-\delta\beta(T_0,\psi p_F)$ if the q contribution is $-a_q\beta(T_0,\phi p_F)$.

Thus the two displayed evaluations follow with the indicated sign. On each q, the two vector readings in (N210),(N212) are independent. This uses isotropy of $T_0$ and the c-pair symmetry.

Write $B_\epsilon$ for the lattice of (N209). For a general element $z\in B$, its rational plus projection $z_+$ satisfies
\[
            t^N z_+\in t^{J-1}R b_+ + t^J R u_+.                   \tag{N213}
\]
Indeed $(Y-X^{-N})z=\Delta t^N z_+$ lies in $B_+$ and its q reduction is a multiple of $T_0$, zero after any positive power of t. If the minimum of its two coefficient orders were $l<J-1$, multiplication by $t^{J-1-l}$ and (N210),(N212) would contradict independence. The surviving coefficient at $J-1$ must be along b. Likewise for the other projection.

To describe the resulting elementary divisors, quotient B by its intersection with the rational span of the two b-lines. On the remaining two projected u-coordinates the intersections are exactly the unit lattices. For instance if only the plus u-coordinate is present, subtract a multiple of $c_0$ to clear the minus b-coordinate using (N213). The result lies in $B_+$. Thus this two-coordinate quotient also has a single gluing length l. Equation (N213) yields $l\le N-J$. By (N212) the two tests $P_\epsilon$ restrict to the same class on the upper field modulo torsion Kummer. By saturation $(P_+-P_-)/\lambda=(u_+-u_-)/t$ belongs to B. It follows that
\[
                                  1\le l\le N-J.                    \tag{N214}
\]
In using (N212) one may alternatively allow an m component and first adjust each u-coordinate by a multiple of the corresponding b.

### 173.3. A surviving endpoint calculation

The following check shows why (N214) does not by itself close the argument. It is an algebraic endpoint test, not an assertion that a global point lattice or all its local division data have been realized.

Take $l=N-J=n-1$ and the model with
\[
 d=(u_+-u_-)/t^l,\quad
 B=R b_+ + R c_0 + R u_+ + R d .
\]
Use the frames of (N209) with H the pure semilinear action on the four individual generators. These rows are stable under X, Y, H and $\lambda$. In fact
\[
 \begin{split}
 Vc_0&=(X^{-N}-1)c_0+\Delta t^{J-1}b_+,\\
 Vd&=(X^{-N}-1)d+\Delta t^J u_+,\\
 \lambda d&=-\Delta t^N d+2\Delta t^{D+2}c_0 .
 \end{split}                                                       \tag{N215}
\]
For H one has $D_H c_0\in t^{J-2}B$, $D_H d\in t^{J-1}B$, by applying the two semilinear actions to the denominators. Choose section errors zero on each cluster, $\eta_Y(c_0)=\nu=\overline\Delta\,\chi(F_q)/u_q$, $\eta_H(tc_0)=\nu$, $\eta_H(c_0)=-n\nu/2$, and $\eta_Y(d)=\eta_H(d)=0$, with all higher terms on $c_0$ and positive t powers on d zero. These are compatible with the deck relations: $\eta_H(tP)=\eta_Y(HP)$, H and Y commute on the error terms, and both periods hold since they act trivially through the two digits used. The prescribed error on $c_0$ is c-compatible for the pure frames, since $c(c_0)=-X^n c_0$.

On the head $P_d=\lambda d/t$, the resulting leading local data are
\[
 \begin{array}{ll}
 \text{central }q:\qquad &p_{I_q}(P_d)=
                       a_q\,\overline\Delta\,w_*(F_q)/u_q,\\
 \text{tilt }i:\qquad &\pi p_{F_i}(P_d)=
                       -\delta_i L_0\nu\,\kappa_{F_i} T_0.
 \end{array}                                                       \tag{N216}
\]
For the first equation reduce $-(Y^{a_q}-1)d/t$ and apply (N212). For the second, $r_i(t^{D+1}c_0)=-\delta_i\nu T_0$ follows from the $t c_0$ section error and $r_i(X^DP)=g^{-\delta_i} r_i(P)$. Equation (N215) now gives the reduction of $P_d$. The Frobenius correction $(H-1)P_d/\lambda$ has zero reduction since $J>10D$ and $r_i(t^{3D})=0$. In these calculations $t^{-1}$ commuted through H only incurs the change of $t$ by $XV$, and the relevant V-orders in (N215) are at least $J-1$.

Taking the local pairing in the convention $I_p F_m-F_p I_m$, (N216) gives the sum
\[
                 \nu\left(\sum_q a_q\beta(T_0,w_*(F_q))
                                +L_0\mathcal B\right)=0
\]
by (N212). The nonzero q pairing is canceled by the contribution coming through the $t^{D+2}c_0$ term of $\lambda d$. Thus a contradiction at this endpoint requires more than the head pairing against m. No general form of the H transitions in (N214), and no exclusion of this endpoint, is claimed.


### 173.4. Convention check

In the direct input-side verification in §173.1 the scalar correction changes sign from the convention of (N195). Explicitly, if
\[
       A_g=(g-1)P/\lambda,\qquad
       p_g^{\rm in}=gD(P)-D(P)-s_0(A_g),
\]
then
\[
    p^{\rm in}_{gg'}-p_g^{\rm in}-g p_{g'}^{\rm in}
                                  =+\eta_g(A_{g'})T_0 .
\]
Thus for this direct input formula use $p^{\rm in}-\eta_H(b)yT_0$, correcting the stated sign in §173.1. The passage to (N195) also changes the scalar by the cross term from acting on the argument and by the chosen lift of the section error. On the head $(t\widehat e/\lambda)(\lambda b/t)$ has residue $-\eta_H(b)$ since the action on the dual is contragredient. No sign of this unknown scalar is used in the w test in §173.1. It is simply a common multiple of the indicated inertia vector on both mates. In (N212) and (N216) the tests used for the signed identities have zero section error on the needed local arguments.


## 174. Separate four-line calculation at a common horizontal orientation

This section concerns the alternative where the residual horizontal scalar $\lambda$ acts as a unit times $t^N$ on all the lines, and the good H places have $I=X^D,F=H$ with trivial old residual action. It is an implication for a specified residue calculation. No existence of the indicated profile is assumed elsewhere. In particular this is independent of §§171–173.

Use the odd coordinates $t=(X-X^{-1})/2$, $v=(Y-Y^{-1})/2$ over k and write $N_h=H-1$. Put $\partial=(X+X^{-1})/2=1+O(t^2)$. Then $N_h v=vN_h$ and
\[
       Ht=(t+\partial v+O(tv^2))H .
\]
Take D a power of three at least 9. Work to precision $t^{2D+3}$ on four free columns $b,u,w,d$, with $c(b)=b,\ c(u)=-u,\ c(w)=-w$, and d a c-eigenvector. The c-sign on a point head and that on its residual Kummer class are opposite. Suppose
\[
\begin{array}{ll}
 vb=N_h b=0,\qquad&
 vu=t^{D+1}b,\quad N_h u=(t^D+O(t^{D+2}))b,\\
 vw=t^{D+2}u+O(t^{D+3}),\qquad&
 N_h w=O(t^{D+2}),\\
 vd=t^D z+t^{D+1}a+O(t^{D+2}),\qquad&
 N_h d=t^D y+O(t^{D+1}).
\end{array}                                                       \tag{N217}
\]
The coefficients $z,a,y$ lie in $K=\langle b,u,w\rangle_k$. Assume all higher terms in the last line are in the span of the first three columns through the precision used. This holds for a saturated triangular basis when the scalar on the last quotient has order of vanishing greater than $2D+2$.

Let E be the array of H-site readings $r_H(t^{D-1}\cdot)$ of the first three columns and $E_1$ those of $r_H(t^{D-2}\cdot)$. Assume the reductions kill $t^D$ and the Frobenius reading for the fourth test is taken from $-(H-1)(d/t)$ in the notation for the argument of reduction. It is then
\[
                   F=E_1 z+E(a-y).                               \tag{N218}
\]
Indeed expanding the inverse of $HtH^{-1}$ gives
\[
              -(H-1)(d/t)=t^{D-2}z+t^{D-1}(a-y)\pmod {t^D}.
\]
Suppose the necessary reciprocity tests are $\langle F,E(K)\rangle=0$, for the aggregate symmetric pairing on the physical positions. Suppose the Gram matrix of E in this basis is diagonal with the b and u entries nonzero. We also require
\[
        \langle E_1 b,E u\rangle=0,\qquad
        \langle E_1 b,E w\rangle\ne0 .                            \tag{N219}
\]
These conditions specify exactly the test used here.

Taking the $t^{2D}$ coefficient of $N_h v d=v N_h d$ gives $z_u=0$. The contribution from the variation of $t^D$ vanishes to this order because D is a power of three. If d is c-positive, write
\[
            z=\alpha b,\qquad a=c_1 u+e w,\qquad y=j u+f w .
\]
The b-coordinate at $t^{2D+1}$ gives $j=2c_1$. The u-coordinate at $t^{2D+2}$ gives $f=e$. In the latter equation the only contribution on the left is the differentiation of $t^{D+1}$ on the w coefficient, since $N_hw$ starts at $t^{D+2}$.

Thus $F=\alpha E_1 b-c_1 E u$. Testing against $E u,E w$ in that order gives $c_1=\alpha=0$. In particular F vanishes. In an application where the three established columns exhaust the visible ordinary head and any fourth ordinary head would contradict generation, the c-positive d is thereby excluded.

If d is c-negative then
\[
         z=\gamma w,\qquad a=k b,\qquad y=l b,\qquad
         F=\gamma E_1w+(k-l)E b .                                \tag{N220}
\]
The test against $E b$ fixes $k-l$. The tests against $E u,E w$ can vanish without forcing $\gamma=0$. To check the precise obstruction, take the four-dimensional physical space with orthonormal basis $R,S,W,Z$ over k. Use $E b=R$, $E u=S$, $E w=W$, $E_1 b=W$, $E_1 w=Z$. Set
\[
        vu=t^{D+1}b,\quad N_hu=t^D b,\quad
        vw=t^{D+2}u,\quad N_hw=0,\quad
        vd=t^D w,\quad N_hd=0.
\]
This satisfies the commutator equations through the indicated precision. On w the coefficient in the b-coordinate of $N_h(t^{D+2}u)$ is $D+2+1=0$ in k. On d the variation of $t^D$ is of order at least $D^2$. The period $H^3=1$ holds at this precision since $N_h$ raises by at least $D-1$, and $v^3=0$ as well. The signs agree with (N217). Now $F=Z$ is nonzero, orthogonal to all three old columns. This example is a test of the truncated commutator and first reciprocity equations only. It makes no arithmetic existence claim. A use of (N217) alone to infer vanishing for both signs would require another hypothesis.


A precision distinction about (N220). As pointed out by multiscale_norm, if the triangular equations actually hold over $k[t]/(t^{3D+4})$ with the same leading orders and the full relation $v^3=0$, the path $d\to w\to u\to b$ gives
\[
                       v^3d=\gamma t^{3D+3} b\bmod t^{3D+4}.
\]
Thus this particular truncated obstruction would then disappear. The intended four distinct Y-character lines at a common horizontal orientation require Y order at least nine, not three. Their relation $v^9=0$ alone does not imply $v^3=0$. This is also why the low-precision calculation above cannot be regarded as a counterexample to a full tower statement.

A second caution concerns a longer H marker $I=X^N,F=H$ used together with a shorter one $I=X^D,F=H$. On a single line in a Hilbert 90 frame the coefficient action of $H-1$ has order at least $N-1$ relative to t. The projected tame equation at the shorter marker divides this gain by $t^D$. Thus only the digits below $N-D-1$ of its Frobenius are automatically zero. Even if reciprocity kills the coefficient at $N-D-1$, the $N-D$ coefficient involves the next inertia reading. Any transfer of ordinary short-marker equations to $N-D+3$ digits must account for those terms, even when the old X-only horizontal class itself was made strict to that precision at the longer marker.
