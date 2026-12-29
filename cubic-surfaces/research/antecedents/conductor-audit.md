> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 3207–3398*

## 51. The same long summand with the invariant exponent one

This version does not require the jet variation of §§45–50. It uses [scalar_h3 §§63.1–3](scalar_h3.md) with two moving auxiliary places and both primitive orientations. Keep §50's moving signs and depth, and set \(h(F_q)=1\). Assume [e8-parity §§106,108](e8-parity.md) with the formal primary on the three unramified moving lines, and the canonical and saturated cochain input. Assume an additional null packet of [xu_reciprocity §121.4](xu_reciprocity.md), including the old split and x-only conditions needed there. All depths at this packet tend to infinity. It is a packet of unit x-inertia, distinct from the delayed moving places. All other active places are shallow unit probes, and all remaining controls split. We use the full-lattice version here. The required moving first inputs are the three independent F detectors, the primary dual z of \(F_q\) with \(F_R(z)\ne0\), and the primary dual \(\eta\) of the other R component as in §108 there. Use strictness of the formal list at the probes modulo scalar inflations. As in §50 fix \(\nu\) first. Take arbitrarily long prefixes with their first conductor parameters fixed as Q increases.

### 51.1. Invariant linear action

Form the modules \(M_j\) as in [scalar_h3 §63.1](scalar_h3.md), using both orientations per conductor. The rational lines are stable individually under x,h and are interchanged by the adjusted \(\alpha\). Filter one at a time using saturated intersections. Thus there are \(2j\) triangular factors specializing to \(\lambda\) times a unit. The resulting limit is t-torsion-free, is killed by \(\lambda^{2j}\), and has Laurent length \(2j\). The action H is now linear, and \(H^{3^j}=1\) if the largest h-order selected is \(3^j\). For sparse indices use the corresponding larger exponent. The signs act on the whole limit, independently of the choice of filtration.

In \(M_j/\lambda\), let W be the q inertia. The tame relation gives \((H-1)W=0\). For either R inertia r the relation is instead \((x^{\nu v}H^b-1)r=0\), where b is the local h-Frobenius. Thus \(t^{\nu 3^j}r=0\), using the displayed exponent, or replace the latter by the selected h-order. Kill all three inertia readings and use [xu_reciprocity §117.1](xu_reciprocity.md) in the limit. The form used there is the formal unramified one. Thus W generates after inverting t and reducing modulo \(\lambda\). This argument only needs a bound depending on the prefix. By Nakayama and the length count the Laurent module therefore equals
\[
              ((O/\lambda^{2j})[[t]])[1/t]\,W
\]
freely. On it H is a scalar u congruent to 1 modulo \(\lambda\).

The proof of (297) of scalar_h3 applies with no new compact contribution modulo \(\lambda\). Indeed, at R the moving F displacement has order \(\nu\) modulo \(\lambda\) since \(u\equiv1\). It is invertible in the Laurent coefficient algebra. After killing F, the tame inertia equation has invertible coefficient by the same calculation, since the old moving inertia has order three and the norm is 1 modulo three. Thus the local cochain on this summand is a coboundary. The primitive in that proof using the extra factor \(\lambda\) still retains that factor here. Clearing the fixed additional poles already suffices, since the prefix and \(\nu\) are fixed. The distinguished q is unchanged, and its contribution is still a unit on reduction. Consequently \(u=1\), and H is the identity already on \(M_j\) by t-torsion-freeness.

Now take the inverse limit over j. By scalar_h3 §63.3 the result is finite over \(R=O[[t]]\), with at most \(g=3g_0\) generators for the uniform list of §50. It embeds after localization into the inverse limit of the Laurent rings with W normalized to one. The three-inertia version of (298) there gives free rank one modulo \(\lambda\), since both auxiliary inertia entries are killed by \(t^\nu\) now. Hence the module has rank one and can be identified with a finite-colength ideal I. Use a generator of the double dual on which the adjusted \(\alpha\) acts as s times conjugation of \(\lambda\) fixing t. In detail its action on a generator is by a unit, reducing to a sign at the maximal ideal. On the Laurent module modulo \(\lambda\) its sign is s from the q inertia. Hence this sign holds already on the double dual modulo \(\lambda\), by comparing its nonzero free coordinate. Averaging the generator gives the stated normalization. The same reasoning applies to the sign on the lattice dual identified by precomposition with t, since \(\alpha\) fixes t. Use (A156) as notation for K,L except that the difference \(\mu-\delta\) is now defined by those ideals.

### 51.2. Residual image and the first long column

With H trivial, [xu_reciprocity §§121.1–3](xu_reciprocity.md) applies directly and gives a full-lattice cochain Z with restrictions generating I. Indeed the proof splitting the section uses just the original mixed probe and the null packet. The old moving places are split in inertia and the arguments there do not use any other local hypothesis. The new coefficient at q has its ordinary Kummer condition by cancellation in I, since \(\zeta_q-1\) divides \(A_q-1\), and at R it retains the full tame equation in §50.2. At a unit probe the formal residual F vanishes modulo t on any cyclic quotient of length at least two. At split controls use coefficientwise Kummer conditions throughout. We give the residual verification so the extra digit in the long summand is explicit.

Project Z by the ambient reduction \(I\to t^\mu A\) followed by division by \(t^\mu\), writing \(\mathcal Z\) for the resulting residual cochain. Its first restriction reading is nonzero modulo saturated coboundaries. At both R places the residual inertia vanishes by the tame equation and t-injectivity on A. At q the F reading vanishes. Reciprocity with the q detector forces zero moving inertia in the first digit, since the other places have the formal conditions. The second digit therefore gives the formal primary comparison against the subspace of zero q reading. Strictness at the active sites suffices. Thus the first digit is a multiple of z modulo scalar inflations and coboundaries, by formal perfection. The multiple is nonzero by the restriction rows. The comparison against the whole formal space now makes the next q inertia nonzero too. In particular
\[
               {\rm ord}_t\mathcal Z(F_R)=
               {\rm ord}_t\mathcal Z(F_{R^c})=0 .
\]
Scalar inflations have zero residual F at R because \(\nu\) is divisible by three. The argument of (A158) gives \(\mu-\delta\ge\nu\). Projecting on the cyclic negative quotient \(L/K\twoheadrightarrow t^\delta A/t^\mu A\), and dividing by the leading t-power, the R inertias have order exactly \(j=\mu-\delta-\nu\). They cannot have order zero by reciprocity with the two independent F detectors. If \(j>1\), the first two digits have the formal unramified conditions, so the primary test against the whole formal space contradicts the full restriction readings. Here both q readings are zero on this opposite sign: the ordinary condition kills F, and the sign kills inertia. We conclude
\[
                       \mu-\delta=\nu+1 .                     \tag{A163}
\]

As in (A162), the first opposite class is \(\eta\) up to a unit and scalar inflations. The two R values of \(\mathcal Z\) use the \((-,+)\) functional, and the division by \(x^{\nu v}-1\) multiplies them by opposite leading scalars in the common frame. Thus the next-digit test here uses the \((+,-)\) functional.

For the residual generators write \(\mathcal W,\mathcal R,\mathcal R'\) for the three inertia readings of Z modulo \(\lambda I\). The strict full-lattice test at the end of xu_reciprocity §121.3 gives
\[
      t A_+\subset A\mathcal W,\qquad
      t A_-\subset A\mathcal R+A\mathcal R'.
\]
Here one first kills all three inertia readings. In (A159) we can now use \(\mathcal Z\) directly as the dual residual cochain. Take the scalar substitution \(x\mapsto x^{-1}\) in this second input. At the unit probes \(\mathcal Z\) has zero F, and its inertia is zero modulo t after removing the scalar inflation of its first digit. The latter is removed by the divided scalar coboundary in the residual family, which has no inertia on the moving lines. The F on the first input is killed by t. Consequently the local terms vanish at active probes without multiplying the first input by t. Both q readings on the opposite component vanish, and both R readings of the second input are now units on F. The moving summands give
\[
                 c_1\mathcal R+c_2\mathcal R'=0,
                     \qquad c_1,c_2\in A^\times .
\]
In particular \(t A_-\) is in a cyclic submodule of length at most \(\nu\). Equation (A163) gives one block of length \(\nu+1\), so this cyclic submodule is exactly \(t A_-\). All other opposite blocks have length one. Every torsion block of \(A_+\) also has length one, since \(\mathcal W\) has nonzero free coordinate.

Finally \(\mu\) is the total length of the finite blocks by the ideal calculation of §48. Hence, writing \(g(I)\) for the minimal number of R-generators of I, we have
\[
     I/\lambda I \simeq A\oplus A/t^{\nu+1}\oplus(A/t)^\delta,
       \qquad \mu=\nu+1+\delta,\quad
       \delta=g(I)-2\le g-2 .                               \tag{A164}
\]
In particular \(J_\nu/\lambda J_\nu\) of §50.3 has a quotient \(A/t^{\nu-\delta}\) beginning with the indicated first mark. The same statement holds for each lower three-power \(n\mid\nu\) with \(n>\delta\), by replacing the ambient reduction of \(R_\nu\) by that of \(R_n\). At such x-levels the two supplementary places become ordinary since \(x^\nu=1\) there, and torsion-free O coefficients allow cancellation of \(\zeta_R-1\). These projected full cochains still have full restriction rows. The extra null packet can be used with [scalar_h3 §67](scalar_h3.md) to recover ordinariness on augmentation, under its vanishing hypotheses. When a terminal height is also required, keep both its inputs and the primitive through the required precision in the protected data as in xu_reciprocity §121.4.

This reduction has no first Tate variation hypothesis and does not require twisting the old variety after selection of the scalar towers. As with (A161), the exact defect \(\delta\) is bounded for fixed old data but may grow when the old lists are enlarged. In particular (A164) alone does not force \(\delta\le1\).

## 52. The once-cleared tensor on a growing prefix

This reduction needs the moving data of §§50–51 with \(h(F_q)=h(F_R)=h(F_{R^c})=1\), opposite x delays \(\pm\nu v\) at the auxiliary pair, \(\nu=3^d\), and \(v\) a unit. Use the signed formal assumptions of [e8-parity §§106,108](e8-parity.md), including the unit probes and old controls there. Only the first row \(C_x(z,-)=F_q\), \(F_q(z)=0\), \(F_R(z)\ne0\) is needed. At all other moving and good summands use unramified comparison, and at the other old controls use splitting. Assume a uniform bound \(g\) for the number of horizontal generators as in [e8-parity §110](e8-parity.md). Fix \(\nu\) sufficiently large compared with g before passing to limits. Either use the extra packet of §51 or omit it. All cochains below are canonical cochains on the **t-multiple**.

### 52.1. Choice of levels

Fix \(k\ge1\). At \(Q=3^a\) take \(r=2\lfloor(2k+1)a/2\rfloor\) cyclotomic factors, one pair at each of the first \(r/2\) conductors above a. Assume for every one the occurrence and descent hypotheses of [exchange_deep §93](../alternative-endpoints/exchange_deep.md), with both orientations interchanged by \(\alpha\). Thus the h-order on each chosen line divides \(3^{\ell-a}\) at conductor \(3^\ell\). Use total tower order much larger than the largest conductor, as specified below. Use \(B_a\) for the saturation of this sum of lines, \(\mathcal M_a=(tB_a)^\vee\), \(R=O[[t]]\), \(t=x-1\), \(H=H_a\) semilinear by \(\sigma=\sigma_a\), \(\sigma x=x^{1+Q}\). The saturated restriction rows of the canonical cochain X span \(t\mathcal M_a\).

Take square presentations \(A_a\) of \(\mathcal M_a\) of size at most g, stabilized if necessary by unit factors. Indeed the action of t on a free O-basis gives a square presentation by t minus its matrix, since the matrix is topologically nilpotent. Eliminate unit entries. Its determinant up to a unit is the product of the r factors
\[
                     x^{3^{\ell-1}}-\zeta^{\pm1}
\]
by the rational decomposition. Take lifts \(U_a\) of H in these presentations. The action modulo \((\lambda,t)\) is unipotent by its three-power order. Work with any common converging subsequence as in §93 there, keeping the action matrices, numerical cochain entries, all fixed initial subprefixes and the tensor below. The old field, Tate module and moving places stay fixed. Varying ramification sets require only finite-quotient tests.

### 52.2. Clearing the local primitive on one factor

Apply [exchange_deep §§93–94](../alternative-endpoints/exchange_deep.md) with the first coefficient lattice shifted as in (322) and the **second unshifted**. In the common basis use \(\lambda t X\cup X^c\), pairing by \(e(v,cw)\) with the matching inverse convention for \(X^c\) as in [e8-initial §95.3](e8-initial.md). The target coefficient lattice before the Tate twist is \(\mathcal M_a\otimes_R\mathcal M_a\), with action
\[
                       (t/\sigma t)(H\otimes H).
\]
Indeed multiplication by \(\lambda t\) identifies the first input with its image in the shifted coordinates. The x-actions still cancel. All local cochains used to define this compact class are integral.

* At the mixed places \(\lambda Y\) is integral for the local rational primitive Y of X by the normalized F equation. At the horizontal-only probes \(tY\) is integral by the inertia equation, even for a null packet. Trivialize the product by \(\lambda tY\cup X^c\).
* At each old moving line use \(Y=X(I)/(\zeta_I-1)\), with \(\zeta_I\) its nontrivial scalar inertia. The tame relation gives the F equation, and \(\lambda Y\) is integral. Use the same trivialization. On the good complementary summands use the unramified primitive.
* At split controls the ordinary cup is trivialized by ordinary Kummer isotropy, then multiplied by \(\lambda t\). This can be done first on O-bases before taking the balanced tensor product. Elsewhere unramified comparison suffices.

On the target modulo \(\lambda^{r+6}\), every dual value at h inflates to a one-cocycle once the total h-order has enough spare factors of three. In fact both actions on the two factors have order dividing \(m=3^{r/2}\). For the shifted action the extra ratio after m iterations is \(t/\sigma^m t\), which is one on each selected rational line and hence acts as one on the integral lattice. Thus one may take total h-order divisible by \(m3^{r+6}\), which makes the norm zero. Compact duality as in (323) gives a tensor \(B_a\) in the indicated quotient such that
\[
        (t/\sigma t)(H\otimes H)B_a=B_a\bmod \lambda^{r+6}.
                                                               \tag{A165}
\]
We use no symmetry under exchanging these differently scaled copies. Lift the tensor entries to R in the presentation and extract simultaneous limits as before.

### 52.3. The scalar check

On each individual factor \(\Gamma_i\) use a primitive scalar projection and valuation \(v_i(t)=1\). Through any bounded number of t-digits the actions of h and the shift factor are one, by Hilbert 90 and (320). The moving auxiliary inertia has arbitrarily high t-order in this calculation. Indeed the residual F displacement on its line at h equal to one is \(x^{\pm\nu v}-1\) with order \(\nu\). Retain \(\nu\) extra digits in the tame equation. At q both \(\lambda\)-displacements have valuation tending to infinity, but the F reading vanishes to any fixed t-order as well. To see this last point use the integral tame equation
\[
               (\rho_q(F)H-1)X(I_q)=(\zeta_q-1)X(F_q).
\]
This assertion requires care, as \(Q-1\) can be smaller than \(v_i(\lambda)\). Instead, F vanishes in the fixed-prefix limit of §51.1 after passing to a \(\lambda\)-torsion-free inverse limit there. For an arbitrarily varying sequence of single factors, place the factor in question in a sequence of growing, nested paired prefixes, ordering it first. The proof of §51.1 must then use only the fixed number of factors at each step, not a bound on the h-order.

This version holds. At prefix length L the triangular filtration gives \(N^L\subset t^{Q-1}\) as an operator inclusion for \(N=H-1\), since all conductors are above a. Therefore \(N^L=0\) in the fixed-length limit, and h has bounded three-power order there, using also \(\lambda^L=0\). In particular each auxiliary inertia is killed on residual reduction by a fixed power of t. Thus the Laurent generation and (297) comparison of §51.1 imply \(H=1\) on every fixed-length limit. Passing to the inverse limit over such prefixes gives a torsion-free ideal I as in §51.1. In taking the limits the projection maps onto an earlier prefix are surjective by saturation. The relations defining ordinary cochains are only used on finite quotients and the compatible projections of the common canonical cochain, as in §93 of exchange_deep. Consequently the F reading vanishes on the residual free image by the displayed tame equation, since \(\rho_q(F)-1\) on this line is divisible by \(\lambda^2\). The primitive individual projection in the limit is exactly the free quotient of \(I/\lambda I\) up to a unit, by surjectivity and free rank one.

The same calculation as [e8-initial §88.2](e8-initial.md) gives
\[
             v_i(W)=2,\qquad v_i(X(F_R))=v_i(X(F_{R^c}))=1,
             \qquad W=X(I_q).                               \tag{A166}
\]
For clarity, the constant restriction of X is torsion by use of the t-multiple. Globally the first class is thus an old torsion Kummer plus scalar inflations, modulo coboundaries. At a mixed probe the zero normalized F and invertible first displacement remove the old torsion. At the horizontal-only probe with unit h-F the same test removes the h inflation.
Remove the remaining coboundary and divided x-inflation, which on the moving lines do not change inertia or the indicated F orders since \(\nu>2\). Divide by t. The new leading class is nonzero by the restriction rows modulo saturated coboundaries. It has zero q inertia by reciprocity with the q detector, since the other two inertias vanish. The next digit tested against \(\ker F_q\) gives the annihilator for the formal primary by strictness, so the leading class is a nonzero multiple of z modulo scalar columns and coboundaries. The test against the whole formal list then forces a nonzero next q inertia. This proves (A166) for the chosen sequence, hence uniformly by contradiction. It also applies on the ambient residual reduction divided by \(t^\mu\) in any fixed-prefix inverse limit of §51.1.

For the scalar product of two primitive projections of (A165) on the same line, \(v_i(B_a)=5\). Indeed through six t-digits only the q contribution survives. All global terms and split terms have factor \(\lambda\). At a mixed place the inertia displacement on the scalar coefficient is \(x^sH^b-1\) with s a unit, differing from \(x^s-1\) by an operator increasing valuation by at least \(Q-1\). Its inverse costs one digit, as for the horizontal-only probes, so \(\lambda tY\) vanishes to the required precision. At the supplementary pair \(\lambda tY\) vanishes by the auxiliary inertia order. At q the primitive contributes t times the q inertia up to a unit, paired with the conjugate inertia of order two. The unramified h-test has unit F there. Equivalently reduce the compact pairing through six digits with h acting trivially, using the primitive of §52.2. The only remaining local invariant is the tame inertia paired with that unramified test. This explains why no division of the global scalar product by \(\lambda\) is required.

### 52.4. Rank and nilpotence

Normalize each line by W, so the normalized tensor coordinate has valuation one. The lattice \(\mathcal M_a\) embeds in the product of the scalar fields by this normalization, contains the image S of R, and has coordinate losses at most two. The proof of [exchange_split §§77.1–5](../alternative-endpoints/exchange_split.md) applies. Here are the adjustments to its two hypotheses.

* The q tame equation gives \(NW\in\lambda\mathcal M_a\). Modulo \((\lambda,t^{Q-1},N)\) the two auxiliary inertias are killed by \(t^\nu\). Kill these and W, then use [xu_reciprocity §117.1](xu_reciprocity.md). Thus (381) holds with \(c=\nu+2\).
* Use \(B_a/t\) on the scalar product after normalizing by W, with any integral matrix lift of \(B_a\) before the divisions. Dividing by t absorbs the factor \(t/\sigma t\) in (A165). This has bounded coordinate valuations and satisfies (382) by the six spare \(\lambda\)-digits. In (384) the allowed pole bound for the tensor is increased by one, so still polynomial. The reciprocal estimate (387) and all subsequent steps use only that bound and the bounded coordinate valuations.

It follows that, in the notation of (383),
\[
        N^{k+1}\mathcal M_a\subset S,\qquad
        t^{(\nu+2)(k+1)}\mathcal M_a\subset S+\lambda\mathcal M_a .
                                                               \tag{A167}
\]
Pass to the common limit \(\mathcal M\) of the presentations, with H now R-linear. It surjects on the fixed-prefix inverse limit I. Surjectivity onto each fixed prefix follows by taking limits of the saturated restriction matrices and testing modulo the maximal ideal. Use compactness for simultaneous preimages.
Since \(S=RW\) at each stage, the second inclusion makes the residual rank over \(\mathbf F_3[[t]]\) at most one. The surjection to I therefore identifies the quotient of \(\mathcal M\) by R-torsion with I. H is the identity on this quotient. The first inclusion places \(N^{k+1}\mathcal M\) in \(RW\), which meets the torsion trivially since W survives in I. Thus
\[
                      N^{k+1}\mathcal M=0 .                  \tag{A168}
\]
These passages use compactness of R and of the finite lists of relation coefficients, without assuming that S was H-stable at any finite stage.

Use \(B_a/t\) also for [e8-initial §93](e8-initial.md). On any fixed positive Gauss radius the cost of \(t^{-1}\) is bounded. In the cofactor formula (216) the left side is unchanged and analytic since the cofactor and N-lifts are integral. The right side now uses the scalar coordinate of the limiting tensor divided by t, which is legitimate on the Gauss field. At each nonzero interior point the order of the resulting scalar is unchanged by that division. Hence each distinct nonperiodic nonzero zero costs at least k in the horizontal torsion length there. The determinant and tensor precision hypotheses hold by the choices of r and (A165).

## 53. A Newton edge at unit invariant Frobenius

Use §52, retaining the unit invariant Frobenius at the moving pair. Let \(f\in R\) be the image of the limiting tensor in the square of the free double dual of I, in the signed frame of §51.1. Put \(\mu=\operatorname{ord}_t(I\bmod\lambda R)\). By (A166) applied on the free projection, the calculation of §50.2 applies without jet programming. In particular
\[
   \nu-1\le\mu\le\nu+2+2g,\qquad
                d=\mu+1-\nu\in[0,3+2g].
\]
On the moving lines use \(w=X(I_q)\), \(r_1=X(I_R)\), \(r_2=X(I_{R^c})\) for their images in I. Write each ambient scalar in \(R^0+\lambda R^0\), \(R^0=\mathbf Z_3[[t]]\).
Then
\[
 \operatorname{ord}_t(w\bmod\lambda)=\mu+2,\qquad
                r_i\in\lambda R,\qquad
 \operatorname{ord}_t(r_i/\lambda\bmod\lambda)=d .             \tag{A169}
\]
Indeed the first identity follows from the free projection, the second from the residual tame equation and t-injectivity on that projection, and the third from (A158).

The odd coefficient of w modulo three has order at least \(\mu\). To justify using the sign on actual representatives, work in the quotient \(I/\lambda I\). The moving q line has trivial residual inertia, so the inertia evaluation is independent of all ordinary coboundaries. Equivariance under \(\alpha\) gives sign s on this reading, including the geometric factor on the inertia generator. Thus w in the quotient belongs to \(K/3L\) in the notation of (A156). Its odd coefficient lies in K before ambient reduction, giving the bound. Equivariance of the Kummer class suffices for this argument.

### 53.1. Low coefficients of the compact product

In f the global contribution and all trivializations except those on the moving lines contribute terms in
\[
               \lambda t^{2\mu}R+
               \lambda^2 t^\mu R+\lambda^3R .                 \tag{A170}
\]
Here and below these ideal assertions may be checked modulo every \((\lambda^b,t^L)\) after projecting to I. Indeed the global terms and the split choices factor through \(\lambda t\) times two rows in I. For the split choices one first makes the integral primitives on O-bases and then projects each of the two coefficient rows, as in §52.2. For clarity, if the projection onto I is specified only on the limit presentation, apply it first with target the image of I in the chosen finite quotient. The finite presentation relations and action equations hold there for all sufficiently late members. Thus every projected basis element takes value in that image. The scalar dual test has trivial action in this image after multiplication of the two coordinates, so its h-cocycle is the ordinary additive h-coordinate. This also shows that the trace and global primitive calculations respect the displayed ideal by reduction of the coefficient module.

At mixed places or horizontal-only probes project \(\lambda tY\) to I. It equals \(\lambda\) times a unit times \(X(I_v)\) there. Indeed the inertia displacement is \(x^sH^b-1\) with s a unit and H equal to one in this projection. Multiply by that displacement first, then cancel t by injectivity in I. Thus these places require only \(\lambda\) times two projected rows and satisfy (A170) as well. The unramified primitives on complementary good summands have the original factor \(\lambda t\).

The three moving terms are computed by the unramified h-test on the local one-cochain \(\lambda tY\cup X^c\). At q the result is t times a unit times the product of the two q inertias. The conjugate reading in the same place is a unit multiple of w up to \(\lambda I\). Indeed an inner change of frame adds a coboundary, contributing a multiple of \(\zeta_q-1\) there.
At the pair the terms have a common leading coefficient up to the common orientation choice. Here is the sign check. Use \(X^c(g)=X(c^{-1}gc)\), \(b(v,w)=e(v,cw)\), and a lift with cyclotomic value \(-1\) and trivial scalar coordinates as in [e8-initial §95.3](e8-initial.md). For an oriented tame generator \(\tau\) use \(\tau'=c^{-1}\tau^{-1}c\) at the mate. Their inertia scalars agree, since inversion and scalar conjugation both invert the cubic scalar. In the first term the conjugated argument reads \(-X(\tau')\) up to units congruent to one. In the second it reads \(-c^{-2}X(\tau)\) up to such units and a coboundary in \(\lambda I\). The two leading products agree by \(b(w,c^{-2}v)=b(v,w)\), and the oriented tame generators and h-values give the same local normalization. Thus the two terms add with a factor two. Both conjugate corrections in \(\lambda I\) are harmless in the coefficient of \(\lambda^2\) at order \(2d+1\), since \(\mu>d\).

It follows that f modulo \(\lambda\) has t-order \(2\mu+5\), and that the coefficient of \(\lambda^2\) has t-order exactly \(2d+1\). In this assertion one may use any fixed digit lifts with zero lifted to zero. In fact the latter coefficient of the q term has order at least \(\mu+3\) by the odd-coefficient estimate at w, and all remaining contributions outside the pair have order at least \(\mu\) there by (A170). The coefficient of \(\lambda\) has order at least \(2\mu\), using the same odd-coefficient estimate. For \(\nu\) sufficiently large compared with g these statements give an edge with endpoints
\[
                           (2d+1,2),\qquad (2\mu+5,0).          \tag{A171}
\]

Since the horizontal width is \(2\nu+2\), rescale t by an element of valuation \(1/(\nu+1)\) and divide by the common valuation of the two terms. The remaining binomial after removal of the monomial has \(2\nu+2\) simple nonzero roots in the algebraic residue field since \(3\nmid 2\nu+2\). All lift by Hensel's lemma. None is periodic, since a nonzero displacement of a three-power root of unity has valuation \(1/3^i\) for some integer \(i\ge0\). In particular the derivative estimate applies to every one of these roots without a further variation of the invariant character.

### 53.2. Consequences for growing prefixes

Let T be the R-torsion of \(\mathcal M\) modulo its O-torsion. The residual rank bound of §52.4 excludes any vertical height-one support. Thus T is finite free over O by preparation. Count lengths after passing to the coefficient field at each root of (A171), with the usual sum over conjugates. By [e8-initial §93](e8-initial.md),
\[
                      \operatorname{rank}_O T\ge (2\nu+2)k .   \tag{A172}
\]
In every \((n-1)\)-minor of the size n presentation of \(\mathcal M\), the distinguished polynomial of these \(2\nu+2\) roots therefore occurs to at least the k-th power. Indeed the local order bound is for every such minor, and distinguished division verifies divisibility in R. In particular the order in \((\lambda,t)\) of every such minor is at least k.

Consequently, if the tower hypotheses hold with a common bound g at fixed \(\nu\) for unbounded k, one can take a **further** limit with rank at least two over R. In that limit the action of h is R-linear and integral, and there is still a rank-one quotient with h acting as one by projection to compatible fixed prefixes. For the latter assertion preserve the fixed-prefix data themselves in a diagonal extraction, so the argument of §52.3 still applies. No fixed nilpotence bound for \(H-1\) passes to this further limit by (A168).

### 53.3. A limitation of the filtration argument

For fixed k, take the image \(L_j\) of \(\mathcal M\) under
\[
   N^j:\mathcal M\longrightarrow
         N^j\mathcal M[1/\lambda]/N^{j+1}\mathcal M[1/\lambda],
                     \qquad 0\le j\le k .
\]
These are O-torsion-free quotients with H acting as one. Hence the q Frobenius reading vanishes in \(L_j/\lambda\), by cancelling \(\lambda\) in the tame relation. Projection to each fixed finite quotient is legitimate by stabilization of the presentation and action matrices. In the residual quotient by W, the calculation (A159) leaves at most \(\nu+2+2g\) in length. However the W image need not be zero in \(L_j/\lambda\) for \(j>0\). Although \(N^jW\in\lambda\mathcal M\), its division is not a priori in the indicated image lattice.

Conversely, in \(N^j(\mathcal M/\lambda)/N^{j+1}(\mathcal M/\lambda)\) the W image vanishes for \(j>0\), but one cannot cancel \(\lambda\) there to remove the q Frobenius. The reciprocity calculation of (A159) then has an extra term equal to that q value times the q inertia of the free test, and does not give the stated dependence of the two auxiliary inertias. Only the top layer automatically has the missing condition if one first uses \(\mathcal M\) modulo O-torsion, since \(N^{k+1}=0\) integrally there. Thus (A172) cannot be contradicted by counting one auxiliary inertia per layer without controlling either this Frobenius term or the index loss in the image lattice.
