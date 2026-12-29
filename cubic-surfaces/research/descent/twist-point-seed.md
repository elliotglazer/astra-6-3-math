> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# A paired argument for the mixed scalar graph over a larger field

Research draft, 26 December 2026. This is a proposed conditional extension of C18/paired-family.tex, C14/branch-field.md and C23/artin.md. It needs independent review, in particular of the simultaneous local choices in §§4–8. The calculation does not prove the stated proposition aone:mixed under its original prime and field assumptions.

## 1. Goal and extra assumptions

Use the signed conventions and graph of paper/aone.tex, lines 877–925. Work over a number field $k$, with $\chi$ the nontrivial cyclotomic sign, $K=k(\zeta)$ and $\lambda=\zeta-\zeta^2$. Assume the two preliminary switches of lines 927–1048 have been carried out. Thus the old $\beta$ test vanishes, the mixed charge $\mathcal N$ is nonzero, the pure two-letter local trials for $v_*=(0,gy)$ are available, and the first groups are

$$
 A_E=\langle\alpha,\beta\rangle,\quad B_E=\langle\tau,y\rangle,\qquad
 A_P=\langle t_f,t_g,v_*,w_1,\ldots,w_j\rangle,\quad
 B_P=\langle t_e,(0,g\alpha),(h,g\beta)\rangle .
$$

Here $j\ge0$ is even. Retain the prescribed local comparisons and the middle and detection hypotheses of that proposition. Retain the actual graph digits, the duality and cochain calculations of the paper, the Grassmann realization lemma, and the final geometric descent. The intended conclusion is genuine matching on one twist over an extension $k'/k$ of degree $1\bmod 6$. In addition I use the following.

* Ordinary Schinzel for one polynomial of degree $9[k:\mathbf Q]$, and subsequently a simultaneous list of $n=\max(1,j)$ polynomials of the much larger degrees $[N_i k':\mathbf Q]$ in §3. All have positive leading coefficient, are irreducible over $\mathbf Q$ and distinct up to scaling, and their product has no fixed prime divisor.
* Finiteness of the relevant three-primary obstruction groups over the **new** field on the terminal twist. The original surface implication still requires the original working field degree prime to three.
* The split local extensions in §4, with zero comparison and common direct first conditions. At three this is a genuine geometric hypothesis. For the rational ordered configuration compare alocal:donors. The argument there for the full space over the sign field, before descent, appears to use only the splitting and depth hypotheses, extraction of the indicated roots and residue degree divisible by three. One must check admissibility after adjoining the finite data required here. Away from three use the split torsion calculation of tamebalance:indices after killing the normalized torsion action, with a uniformizer twist at bad places.

No assertion of the requisite original mixed first spaces for arbitrary surfaces is intended. The main new ingredients are a way to keep the old relaxed image over $k'$, different norm fields for different columns of an alternating matrix, and a simultaneous test for retaining the first groups for several positive prime outputs.

## 2. Old tests

Write $H,J$ for the full old additive and odd relaxed images at a sufficiently large protected set as in grassmann.tex. Put all previous auxiliary primes into the protected set. Both localization maps are injective and $J=H^\perp$. Use the same notation for global characters and their images. The middle tests $\mathcal U$ contain $\alpha,\beta$ and the middle coordinates of the $w_i$ by duality and the hypotheses. Write

$$
 \mathcal U=\langle\alpha,\beta,\mu_1,\ldots,\mu_d\rangle,\qquad
 w_i=(\mu_i,\omega_i)\quad(1\le i\le j).
$$

Choose a complement $B$ to $\tau$ in $J$ containing $y,h,\rho,b$, possible by the independence in aone:mixed. By subtracting multiples of $t_f,t_g$ make both odd entries of each $\omega_i$ lie in $B$. This changes $\mu_i$ only modulo $\alpha$. Make the indicated completion to a basis after these choices.

Choose the old cochains for aone:gauge

$$
 dz_s=\mu_s\cup\beta+a_s\cup\alpha+b_s'\cup y,\qquad
 d\Theta_s=\mu_s\cup C_0,\quad
 C_0=-\rho\cup\beta+b\cup\alpha+\alpha\cup y .
$$

Here $a_s\in H$ and $b_s'\in B$. The argument of aone.tex lines 397–406 and 475–492 gives these choices. A multiple of $\tau$ can be removed from $b_s'$ because $\tau\cup y$ is locally zero, by split scalar isotropy and nonsplit additive degree-two vanishing. For each pair of $w_i,w_l$ fix the primitive $P_{il}$ of gen:change. Its differential is a nonzero multiple of $\mu_i\cup\mu_l$ plus the metric pairing of the odd plane coordinates, using consistent conventions. Also fix the primitive $d\kappa'=-b\cup y$ for $\mathcal N$. Work with finite cochain fields and unramified choices outside the protected set. All these cochains precede the new choices.

The gauge involving $\mu_s$ compares sums of local invariants of

$$
 \Theta_s+z_s\cup\tau'
 +\mu_s\cup(m-(\tau'\beta))
 +a_s\cup(Y-(\tau'\alpha))
 +b_s'\cup(Z-(\tau'y)).
 \tag{1}
$$

At a new prime with all old factors of $dz_s$ zero, the only variable term in (1) is the reading of $z_s$ times the new valuation, up to a fixed nonzero scalar. The primary pairing changes by the corresponding reading of $P_{il}$. We will prescribe all the sums for $\mu_s$ and all entries of the alternating block on the $w_i$.

## 3. The fields and the preliminary scalar

Let $c_0=\beta$ and $c_s=\mu_s$ for $1\le s\le d$. Use indices $i=0,\ldots,n-1$ for norm factors. Let $L=k(\sqrt[3]{d_y})$ for the odd class $y$, $J_\alpha$ the cyclic cubic of $\alpha$, and $M=LJ_\alpha$. Complete $y$ to a basis of $B$ by a list $B_0$. For each $i$ take

$$
 R_i=K\big(J_{c_s}\ (s\ne i),\ \sqrt[3]{d_b}\ (b\in B_0)\big),
 \qquad N_i=MR_i .
$$

Here $J_c$ is the cyclic cubic of $c$ and $d_b$ represents the odd character $b$. All the $N_i$ are Galois and contain $K$. The independence of the two signs on restriction to $K$ and of the displayed bases gives $[N_i:M]=[R_i:k]$. On $G_{N_i}$ all the factors in $B$, together with $\alpha$ and all $c_s$ except $c_i$, vanish as cocycles. Every $z_s,P_{ab}$ therefore restricts to an additive character on **each** $N_i$. This is the reason to omit exactly one direction in each factor. One can economize on $B$ by retaining only the odd factors actually required, with the corresponding changes below.

For each $i$ prepare two pairs of fresh, large positive primes $h_i^\pm,u_i^\pm$ of good reduction by Chebotarev. At $h_i^\pm$ the old additive readings are the same functional dual to $c_i$, zero on $\alpha$ and all other $c_s$. Kill every old odd reading. At $u_i^\pm$ kill $H,B$ and read $\tau$ nontrivially. Thus $h_i^\pm,u_i^\pm$ split $N_i$. For each pair take equal additive evaluations on the full space unramified outside all previously prepared places and the original set. Give the two members opposite prescribed nonzero valuation changes. The sets can be chosen sequentially. For $i>0$ choose an odd global class $D_i$ supported for ramification only on its own pairs, with these residues and zero localization at the original and earlier places. Indeed the Poitou–Tate obstruction for each pair is the difference of the identical additive evaluations, with the unit components at the pair free. Add the two resulting classes for the two pairs. Require later pairs to kill the earlier odd sources. This is possible because their private residues ensure independence from the original odd data. Thus $D_i=0$ on all other pairs. The same construction is allowed for $i=0$ for the purpose of choosing the two local changes.

Use C18/paired-family.tex with additive character $\alpha$ and odd character $y$. Their cup vanishes by scalar local duality. The ordered local targets on the original set are those of the mixed comparison. At the prepared pairs both first characters vanish, so choose the local scalar digit $\tau_0=\tau-D_i$ with the indicated changes, using divisible points. The paired formula over $L$ is

$$
 Q_s^*=(\sigma^s q_*)a_s^3,\quad
 w_s=\lambda(Q_{s+1}^*-Q_{s+2}^*),\quad
 t_0=-N_{L/k}(w)/2 ,
$$

where here $a_s$ are the three conjugates of a variable $a\in L$, and $q_*$ is the torus representative of $\alpha$ in that construction. In C18/two-points.md this is a constant times $N_{M/k}z_0$ for $z_0$ in a fixed ternary linear space $U_3\subset M$. Its nine linear forms are pairwise nonproportional. The paired construction orders both first divisions independently, up to a common change of frame.

Use the one-polynomial interpolation of C18/paired-family.tex for the seed, keeping the old scalar at all additional controlled good places. Require just one new negative prime $q_0^{\rm seed}$, denoted $r$ below. Its sign can be chosen by multiplying the vector at an unused good negative place by a uniformizer. This changes the removed norm order by nine times the residue degree while preserving the local cubic class and both ordered targets. There is no need to preserve the first groups at the seed. The initial sign choice at this unused place costs no removable old ramification. For every $x\in H$ the pair contributions to reciprocity with $\tau_0-\tau$ cancel. Thus $x(r)=0$. All old odd characters are unramified and locally zero there. In particular each $N_i$ is locally split after the unramified quadratic extension at $r$.

## 4. One pencil with several factors

Let $V=z_0^{-1}U_3$, containing 1. In the product of the underlying $k$-spaces of the $N_i$ impose the coefficientwise conditions

$$
 \prod_i N_{N_i/M}(1+T X_i)\in V[T].
 \tag{2}
$$

Choose generators $X_i^0\in R_i$ with mutually disjoint sets of conjugates. This is a point of (2). At each embedding of $M$ the map from all roots to the coefficients has invertible differential, a combined Vandermonde. Thus (2) is smooth there. A common translation of the roots by $v\in V$ is tangent because the starting polynomial is over $k$. Choose $v$ with nine distinct values on $M$ using nonproportionality. Cut transversally to this tangent line as in C14/branch-field.md §2. The smooth marked curve has a local parameter $t$ with

$$
             X_i=X_i^0+t v+O(t^2).
 \tag{3}
$$

All geometric roots are distinct and nonzero generically. Use the following residue conditions on the generators before making this cut.

* At the two pairs for $i$, prescribe the conjugates of $X_i^0$ at the split places of $R_i$ distinct nonzero residues. For every $l\ne i$ prescribe one constant residue for all conjugates of $X_l^0$. Require all these distinct residues and their differences to be cubes. This is possible over any sufficiently large such residue field. Color unordered pairs of elements by the three cube cosets of the difference, use finite Ramsey, translate one vertex of the monochromatic clique to zero and scale the color to the cube coset.
* At $r$ choose distinct nonzero constant residues across factors in the base residue field, with all conjugates of a given factor having the same residue. In this field all nonzero elements are cubes. The prime $r$ can be taken as large as needed. All prescriptions are open, so weak approximation still allows generators with disjoint spectra.

Use a closed point of the curve with field $k'/k$ of arbitrarily large degree $N\equiv1\bmod 6$, disjoint from the fixed Galois data. At each protected finite place (including the prepared pairs) keep one original completion and fill all other degrees with copies of a fixed splitting extension $E_v/k_v$. Choose $E_v$ containing the sign and killing all old cochains, the seed coefficient and the relevant seed divisions. This includes the old relaxed characters **after** enlarging the protected set by the pairs. At bad places away from three also kill the normalized torsion action and use a uniformizer scalar on the filler. At three require the common direct first space at the trivial coefficient, as in §1. At good places use unramified conditions. Keep one real place over each original real place and take complex pairs for the rest. At $r$ take one totally ramified cubic killing the seed scalar and $(N-3)/2$ unramified quadratic copies. The original data are good there.

Here is the variation of C14/branch-field.md §1 needed for these local degrees. On the smooth projective model with marked point $P$ and genus $g$, use $|NP|$. At each completion a tuple of $g$ distinct nearby rational points can be chosen with invertible differential for the sum of the Abel maps. Its trace from any prescribed finite separable extension is a submersion over the base completion. Use tuples from $E_v$, initially with these rational entries. At $r$ use quadratic tuples. Fix any offset $N_0\equiv1\bmod 6$ exceeding 7 with $N_0-1$ divisible by all $[E_v:k_v]$ and by two. Use $N_0$ degrees of slots at $P$ with the required decompositions (including $3+(N_0-3)$ at $r$). Take $N=N_0+mD$ with $D$ a common multiple of six and all the tuple degrees. Compactness of the finite product of local Jacobians gives arbitrarily large $m$ making the repeated tuple sums arbitrarily close to zero. At each place adjust one tuple by the inverse function theorem. With several disjoint spare tuples, any one coordinate can be varied while compensating on a disjoint tuple. Avoid coincidences between conjugates and membership in proper local subfields, a finite union of proper closed conditions with empty interior in this patch. The resulting reduced local divisors have open splitting type. For $g=0$ use arbitrary sufficiently large admissible degrees directly. Weak approximation in $|NP|$, with total ramification at an extra unramified prime by the Eisenstein argument of C14, gives the claimed field. All the points can be as close to $P$ as desired and avoid any fixed proper closed subset. This also applies at the real places by trace from $\mathbf C$.

Base change all fields to $k'$ and suppress primes in notation. We have a pencil

$$
 W_i=B_1+A X_i,\quad F_i=N_{N_i/k'}W_i,\qquad
 z=z_0\prod_i N_{N_i/M}W_i\in U_3,\qquad
 t'/t_0=\prod_i F_i\pmod{\text{cubes}}.
 \tag{4}
$$

Write $\varepsilon=\pm1$ for the uniform convention under which $\tau'-\tau_0=\varepsilon\sum_i[F_i]$. The scalar multiplier in the norm identity cancels. Choose local parameters away from the finitely many exceptional values, using the nondegenerate pair at $A=0$.

## 5. Copying the old graph

Now use $H,J$ for the enlarged protected relaxed images over the original field, including the pairs. Their **constrained** groups and $\mathcal U$ have not changed, since those sites were good. Keep the original $B$ of §2 inside a complement $B^+$ of $\tau$ in this enlarged $J$. The old cochains and norm fields remain fixed.

On $k'$ take the old scalar at the original copies including the pairs. At the fillers use the choices of §4. At $r$ retain good conditions everywhere. Use a fresh positive correcting site to realize the scalar, with all $H,B^+$ readings zero. Indeed prescribe the scalar change by Poitou–Tate with the additive functional at the correcting prime equal to the negative sum of the required local pairings. This functional kills the restricted $H$ because the only nonzero prescribed changes are at fillers killing $H$. The odd evaluations can be set separately by the two signs. Include places needed to kill the class groups in the recorded set before this step. All additional good places use their direct unramified conditions. At the correcting prime and later switches, the norm fields split and we can avoid the finite set of bad reductions for the pencil.

Let $U$ be the original protected additive local sum, and $U_f$ the added local sum, with direct additive condition $D_f$ and odd annihilator $D_f^\perp$. The middle and both planes use these same conditions on the added places. This includes the nonsplit good cubic over $r$, with the ordinary unramified conditions. The scalar and threefold indices have not changed. Indeed every added split finite place away from three and every good unramified place contributes zero. Above three the split adjusted contributions vanish by the square relation. The added archimedean places are complex, so their contribution cancels the degree adjustment at three, as in tamebalance:indices.

The restricted original additive classes have images $(x,lx)$ for $x\in H$, with $lx\in D_f$. Likewise the old odd classes, using the new torsion character instead of $\tau$, have images $(z,l^*z)$ for $z\in J$, with $l^*z\in D_f^\perp$. Let $s$ be a section of $U_f\to W_f=U_f/D_f$. Choose $v:W_f\to U$ linearly with
$$
          \langle v(w),z\rangle=-\langle s(w),l^*z\rangle
                                  \quad(z\in J).
$$
Such a choice exists by the perfect local pairing. Prescribe the relaxed additive image
$$
 H'=\{(x+v(w),lx+s(w)):x\in H,\ w\in W_f\}.
 \tag{5}
$$
It has the correct dimension $\dim H+\dim W_f$ by the index equality. It contains the restricted $H$ and annihilates the indicated odd lifts, including torsion. Apply grassmann:formula retaining the whole $H,B^+$. The only line characters to kill are $\alpha,\beta$, already retained. At the new split switch places all the retained characters vanish and the common direct lines apply. Use $\tau_*$ for the resulting torsion digit.

On imposing the added direct constraints, (5) projects isomorphically to $H$ since $w=0$. Its annihilator under the dual constraints projects isomorphically to $J$. Indeed the first component must lie in $J$ and the remaining pairings against $s(W_f)$ determine the second one uniquely. This copies every original joint condition, including the middle annihilator, with literal additive characters, literal $B^+$ and moved torsion. The graph changes do not demand any control on resultants or other higher Frobenius readings at the switches.

## 6. Local choices on the pencil and the separate global corrections

We prescribe $\varepsilon\sum_i[F_i]=\tau_*-\tau_0$ at all recorded places. At the original copies, apart from the prepared pairs, take $A/B_1$ close to zero. This preserves both ordered divisions to the required precision. Use the same prescription on unchanged fillers. At changes on split fillers and graph sites use $B_1=1$ and $A$ near a root of the zeroth factor. One simple root with all other roots distinct suffices, even with poor integral separation. The valuation sufficiently deep and the unit of the selected factor allow any total cube class. At $r$ the cubic copy needs no change. On the quadratic copies every field splits and we use a root of factor zero. The other factors are cubes by the distinct constant residues of §4. At any newly recorded good coefficient places use the unchanged seed locally.

At a prepared pair for $i$ use a root from factor $i$. Index its embeddings by $(m,u)$ with $m$ an embedding of $M$ and $u$ an embedding of $R_i$, using linear disjointness. Fix $m$ and allow the selected $u$ to vary. Take $B_1=1$ and $A$ very close to $-1/X_{i,m,u}$. For every component other than the selected one the class of $W$ is the class of the corresponding difference ratio $1-X_{l,m',u'}/X_{i,m,u}$. All components of other factors and all other $R_i$ sheets are cubes by the residue choices. On this one sheet and $m'\ne m$, by (3) the class is
$$
       [t(v_m-v_{m'})/X_{i,u}^0]=[t(v_m-v_{m'})],
$$
independent of $u$. The expansion is valid for the fixed sufficiently close local point defining $k'$ in §4. Prescribe the selected component so $\varepsilon[F_i]=D_i$ there. Both its cube class and its exact sufficiently large valuation can be held fixed across all alternatives for $u$. Thus the local **total** is fixed while its distribution among the sheets varies. When prescribing a sign change keep the additive labels fixed. When prescribing an additive change keep the sign fixed.

Let $S_0$ denote the original copies including the pairs. Let $S_f$ include all extra direct places, Grassmann switches and coefficient exceptions. On $S_f$ use the direct conditions in §5. Before varying the sheets, choose global odd characters $D_i'$ for $i>0$, unramified outside $S_0\cup S_f$, satisfying
$$
 D_i'=\varepsilon[F_i]\text{ at }S_0,\qquad
 D_i'\equiv\varepsilon[F_i]\pmod{D_f^\perp}\text{ at }S_f .
$$
The dual obstruction consists exactly of the old $H$ copied in §5. At $S_0$ the prescribed components are the old $D_i$, so their sum against each $x\in H$ vanishes by original-field reciprocity. At the added places $x$ is zero on bad split fillers, at the correcting prime and on switches. At $r$ the other factors are cubes. Elsewhere use unramifiedness. This proves existence by Poitou–Tate. No simultaneous prescription of individual resultants at the switches is needed.

Put $D_0'=\tau_*-\tau_0-\sum_{i>0}D_i'$ and, after specialization,
$$
            \xi_i=\varepsilon[F_i]-D_i',\qquad
                   \tau'=\tau_*+\sum_i\xi_i .
 \tag{6}
$$
Every $\xi_i$ vanishes on $S_0$ and lies on the annihilator of the common direct additive condition at $S_f$. In particular at the pairs for $i$ we have $D_l'=0$ whenever $l\ne i$. The $D_i'$ are fixed before varying any sheet. Adding new good places for coefficients of the following fixed characters is harmless, with $A/B_1$ near zero.

## 7. Prime outputs and reciprocity

Apply the interpolation of C18/paired-family.tex simultaneously to the absolute norms of (4). Include all primes of bad separation, of ramification of fixed cochains and characters below, and all small primes up to the sum of the degrees. Use the space of pairs $(A,B_1)\in k'^2$ over $\mathbf Q$, a common lattice making all norms integral, and full fibers above controlled rational primes. Take an integral vector in the chosen local balls after clearing a common denominator. The latter scales the norms by powers divisible by three and the same denominator can be used for all alternatives. Take a line through this vector whose direction is sufficiently divisible at controlled primes that the positive-degree coefficients are divisible by one more power than each attained norm order. At other prime divisors of the product at the initial vector require the value at 1 to have unit norm in each factor, using $(0,1)$ in appropriate lattice coordinates. The direction can avoid the finitely many subspaces on which two root ratios coincide. Indeed all the linear factors over a given embedding are distinct by (3), and different embeddings of $k'$ have disjoint coordinate summands. Each norm has a transitive orbit of distinct roots. Removing the controlled integer factors gives precisely the Schinzel list in §1. One can choose the leading coefficients positive since all fields contain $\zeta$. Good choices avoid all exceptional points of the ordered construction by openness at controlled places.

For clarity the choices of sheets below are made *before* this application. In any resulting specialization there is one simple prime $Q_i$ outside the controlled set for $W_i$, above $q_i$ of absolute degree one in $k'$. The primes are distinct, and each $q_i$ splits $N_i$ because the field is Galois and $Q_i$ has relative degree one. In particular all are positive. Each $\xi_i$ is unramified away from the recorded set and $q_i$, with the same nonzero normalized valuation at $q_i$.

For any fixed character $\gamma$ of $N_i$ the reading $\gamma(\mathrm{Fr}_{Q_i})$ is minus the sum of the local Artin readings of $W_i$ at the controlled places, by reciprocity. Here we use the arithmetic Frobenius convention. The character may be one of the restricted $z_s,P_{ab}$, the restriction of the odd $\tau_*$, or a cross reading described next. For odd readings use the sign orientation specified by $Q_i$.

For $l\ne i$ the value $\xi_l(q_i)$ is also a fixed Artin reading over $N_i$. In fact $A/B_1=-1/X_i$ modulo $Q_i$ and $B_1$ is a unit there (otherwise both coordinates vanish and the valuation could not be one). Since the degree of the other norm is divisible by three, the class at $Q_i$ is represented by the fixed element
$$
             \varepsilon \left[\prod_{\sigma:N_l\to\bar k'}
                       (1-\sigma X_l/X_i)\right]- D_l'|_{N_i},
 \tag{7}
$$
where the embeddings are over $k'$. The Kummer character of (7) is a character over $N_i$ since $K\subset N_i$. Its bad primes can be included after the $D_l'$ are chosen. At a pair for $i$ all local components of (7) vanish by the distinct cube differences and $D_l'=0$ there. At a pair for another index all components of $W_i$ are cubes. Thus these cross readings are independent of all sheet choices. This step avoids any prime theorem about mutual residue symbols.

## 8. Freezing the first groups

At a sign pair $u_i^\pm$ the local unramified $\tau_*$ is nonzero. Change the sign sheet at just one member. Over the split algebra the components of the restricted odd character $\tau_*$ are the original reading with sign given by the component. All components off the selected sheet are cubes and the sum on that sheet has fixed nonzero valuation. The two choices therefore give two distinct values of $\tau_*(q_i)$. This changes no reading for a different index, no cross reading by §7, and no $z_s,P_{ab}$ reading. For the last assertion all their differential factors vanish on this local decomposition group. Additive primitives then have identical restrictions on every sheet. Varying the control pairs $h_i^\pm$ has no effect on any $\tau_*(q_l)$ since the old $\tau$ vanishes there.

For $x\in H$ in its copied form, reciprocity against each $\xi_i$ implies $x(q_i)=0$. Indeed all recorded local pairings vanish by (6) and the direct conditions. The only remaining contribution is the product of the nonzero new residue with the unramified additive reading. In particular all factors of $dz_s$ and $dP_{ab}$ vanish there, since every member of $B$ restricts to zero on $G_{N_i}$. The line action is trivial. The threefold local lines are the scalar lines since $\rho(q_i)=0$.

Conversely let $x$ be a new relaxed additive class with the old direct constraints at $S_f$, arbitrary at $S_0$, and the new annihilator conditions at the $q_i$. At $q_i$ write $x=m_i\tau'$ after identifying the signs in the chosen orientation. Pairing against each $\xi_i$ gives
$$
 m_i\left(\tau_*(q_i)+\sum_{l\ne i}\xi_l(q_i)\right)
          -\sum_{l\ne i}m_l\xi_i(q_l)=0 .
 \tag{8}
$$
Indeed the own $\xi_i$ cancels by alternation, and at the other primes $\xi_i$ is unramified. The normalized residues of the ramified $\xi_i$ are equal. Equivalently scale columns by their nonzero residues if different generators are used. Over split places use generators compatible with the local invariant. Each diagonal can take two distinct values independently, with every off-diagonal entry fixed. The determinant is multiaffine with coefficient 1 on the product of the diagonals. It cannot vanish on the full two-point grid. Choose signs making the matrix nonsingular. Consequently $x$ vanishes at all $q_i$ and belongs to the old relaxed group. This argument applies to every additive coordinate including the pure middle annihilator.

The dual image at $S_0$ is unchanged by Poitou–Tate. Its kernel remains zero by the dimension formula for complementary conditions, since each new condition replaces an unramified line by a line of the same dimension. The old $B$ and the moved torsion rows realize the odd coordinates needed here. Thus the four first groups, and all the middle tests, are precisely those asserted in §1 on the **same terminal twist**.

## 9. Paying the gauges and the primary entries

Use just one member of the control pair $h_i^\pm$ for each index. A primitive $dz=c\cup d$ of additive factors has local conjugates, on a positive representative $g$ for a sheet and local element $t$,
$$
 z(gtg^{-1})=z(t)+c(t)d(g)-c(g)d(t).
 \tag{9}
$$
This follows by expanding the inhomogeneous differential. The same formula holds on positive elements for two odd factors. One may reverse the sheet convention throughout. Because the local first readings are a single coordinate, every restriction used in (9) is locally a character. At the selected $h_i$ fix the sign and the embedding of $M$. Vary the additive labels of $R_i$ freely, keeping its odd labels fixed. For terms with an $a_s\cup\alpha$ factor one does not have to kill $a_s$ at $h_i$. Its extra term is $a_s(t)\alpha(g)$ and only the embedding of $M$ enters. The contributions on every $M$ component of the selected sheet are the same as before for that term, by the componentwise calculation in §6. The term $b_s'\cup y$ adds no variation. All other sheets have cube entries.

At $h_0$, where $\beta$ reads one and every $\mu_s$ reads zero, the change of $z_s$ from varying $\mu_s(g)$ is a unit times that variation, after taking the total local Artin reading with $W_0$. The unit is nonzero because the total valuation on the sheet is nonzero modulo three. Every other gauge can be held fixed. This pays all $d$ independent tests of (1). There is no change to the primary $w$ block at this pair. At $h_i$ for $1\le i<j$ vary $\mu_l(g)$ for $l>i$ and hold the $\beta$ label fixed. By (9) one obtains all the entries $(w_i,w_l)$ independently, since the middle has unit norm and the odd plane coordinates vanish locally. These choices preserve all $z_s$. The triangular list of available entries is the entire alternating block. Give it a nonsingular value if $j>0$.

Here are the local checks needed in interpreting these readings.

* At original copies the paired orderings preserve the prescribed $Y_v,Z_v$ through the same frame, and $W_v$ up to the allowed last torsion shift, by C18/two-points.md. In (1) a common frame changes the local expression by a multiple of $dz_s$, with zero invariant. At a nonsplit place use restriction to the sign field and normalized transfer. The prescribed $V_2$ is preserved with the corresponding frame. The $\beta$ test and $\mathcal N$ are unchanged there.
* At the prepared pairs the final scalar is the old unramified one. Both the scalar points and the ordinary threefold data are unramified. Unramified continuations supply the comparisons and give zero local invariants. In particular the temporary ramification of the seed never enters (1) separately. All copies at $r$ are likewise good on the final twist.
* At wild fillers take the zero comparison by the choice of the extension and proximity to the seed. At bad split fillers the normalized digits and the original cochains can be killed in advance. At the correcting place and the graph switches all retained first factors vanish. At these places, and the new $q_i$, the first line characters, $y,h,\rho,b$ are zero. The scalar letters over zero are on the scalar lines. Use the division of first-kernel vectors in aone.tex lines 448–457. The normalized plane digits agree through the second action digit. For a shift on $g$ starting in the second letter the extra second middle is $b=0$, and the free last middle or a pure last plane correction is allowed. In particular the pure trial of $v_*$ is available. At a good unramified site added for coefficients take unramified continuations.
* On the fresh ramified sites $\mathcal N$ gains no term since $h,\beta$ vanish. In (1) at the $q_i$ all factors except the primitive reading against $\tau'$ vanish, with the fixed unramified two-cochain contributing zero. The correcting and graph sites can have fixed primitive terms, which are included in the initial totals. The same convention applies to the primary form. Compare the original twist restricted to $k'$ with the final twist by gen:change. On a bad split filler where the scalar changes, the original first testing rows are literally zero, so zero local continuations work just as at a fresh split prime. The fixed primitive can also be killed there. On all sites except the $q_i$ the contributions are fixed before the sheet choices. The $\beta$ gauge gains no term at the new sites since its primitive reading is the pointwise square of $\beta$ up to a unit, and $\beta=0$ there.

These calculations use the global closed cochain formula (1) and the primary change formula. Merely controlling the fields of the individual points would not determine the required sums. In particular all constants for the prescription can be defined before applying the terminal prime-value assumption. Interpolation then realizes the chosen local balls simultaneously.

## 10. Terminal implication and scope

On the terminal twist $\alpha$ and $y$ are both genuine by (4), with the required ordered divisions. The torsion and $y$ exhaust $B_E$. Hence the opposite first obstruction kernel is zero. The image of $A_E$ in its first obstruction kernel has dimension at most one by the genuine nonzero $\alpha$. Since the two isogenies compose to $-3$, this kernel equals the three-torsion of its obstruction group. Under the stated finite perfect alternating pairing its dimension is even. Thus $\beta$ is genuine as well. This is precisely where a second actual point, independent of torsion on the other grade, is needed.

Use an arbitrary global middle trial of differential $C_0-\tau'\cup\beta$, available by local solubility and degree-two injection. Subtract actual reciprocity from (1) with the prescribed local comparisons. The simultaneous orderings cancel the scalar terms, so §9 pays exactly the tests against the $\mu_s$. The $\alpha$ test is automatic by the torsion row $t_f$, as in aone.tex lines 468–475. The $\beta$ test was paid before starting. Consequently middle Poitou–Tate provides the length-three threefold class $P_3$ with actual scalar letters. The original hypotheses on the middle costs cover the allowed last-letter errors.

Modulo torsion the $A_P$ primary radical is $v_*$ because the latter has the matched pure two-letter lift and the $w_i$ block is nonsingular. On the other grade the mark has a three-letter lift, so both nontorsion rows are in the radical. The secondary entry of $v_*$ against $(h,g\beta)$ is $\mathcal N\ne0$, unchanged above. Under the signed parity and adjointness argument of aone:mixed the first mark is genuine and the remaining three-letter obstruction is removed first by a multiple of $\lambda V_2$ and then by a multiple of $\lambda^2(h,g\beta)$. The plane change is available because $\beta$ is genuine on this same twist. The stipulated integral graph recombination and descent would give the surface point.

The determinant argument (8), the simultaneous character restriction by omitting one additive coordinate, and the local Artin variations (9) are the proposed improvements. The degree of the auxiliary field can be large and depends on the actual finite data. This argument assumes the initial mixed graph with its comparisons, new-field finiteness, the local filler input, the cited cochain and realization results, and two applications of a prime-values conjecture. It gives neither the original theorem from its printed assumptions nor a uniform decidability result. In particular it does not apply when $g\beta$ is locally pure everywhere and the indicated mixed first spaces cannot occur. Independent checking of the entire field-and-graph construction is warranted before using this as a proof.
