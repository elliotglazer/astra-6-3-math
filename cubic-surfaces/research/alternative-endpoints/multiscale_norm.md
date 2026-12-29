> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 1793–2113*

## 26. A unipotent old Frobenius on a second chart

This section gives a sufficient condition for an integral correction and for finiteness on the chart. It isolates a further determinant question. The exact transfer hypothesis below concerns an entire h-family, including its coefficients in characteristic zero.

Use
\[
  S=O[[t,w]],\quad X=1+t,\quad Y=1+t^2w,\quad v=Y-1,\qquad
  \sigma t=t(1+Xtw),\quad \sigma w=w/(1+Xtw)^2,\quad N=H-1 .
\]
Work with a module M over the skew power series ring
$\mathscr A=S[[N;\sigma,\sigma-1]]$, with $Ha=\sigma(a)H$. Use the finite cochain rows with the section identities of §24.3, including the evaluation identities on boundaries and a finite family of evaluations of Z equal to $\lambda m_i$ with $m_i$ generating M over $\mathscr A$. Assume M is finite over $\mathscr A$ and $t,\lambda$ act injectively, as for a submodule in a product of upper lattices supported only on physical components with X primitive. The variable w on such lattices has to be adjoined before taking the diagonal quotient. For central order d and horizontal order n with $n/d>2$, $v/t^2$ has positive valuation there.

### 26.1. The graph and the correction

Use a further good position with inertia Y and Frobenius $X^\epsilon$, $\epsilon\in\mathbf Z_3^\times$. Assume its old Frobenius is
\[
  A=\exp(\lambda^D f),\qquad
  f=u\psi+d\phi,\qquad f^2=\gamma u\phi,\qquad f^3=0 ,
\]
where $D>0$, $u,d$ are columns, $\phi,\psi$ are rows, $\phi f=0$, $\gamma$ is a unit, and u is primitive. Assume $fu=0$. For example take a null u orthogonal to d of unit norm and use their dual pairing rows $\phi,\psi$, respectively. All statements on the graph apply separately to each such position. Put $A_X=X^\epsilon$, $a=(A_X-1)/t$, and
\[
 R=w(t/a-\lambda^D A_X f/a^2),\qquad
 b=\gamma(A_X^2/a^3-t A_X/(2a^2)).
\]
The tame relation $(A_X A-1)I=t^2w F$ on an integral cochain gives
\[
                I=R F+uJ,\qquad
                tJ=\lambda^{2D} w b\,\phi F.                   \tag{92}
\]
Indeed expand the inverse over $S[1/t]$, using $f^3=0$, and then project $I-RF$ by a row taking u to 1. Injectivity of t gives both equations on M. The same computation works on the projection of the cochain in any torsion-free S-module. The function b is a unit. The graph uses no H in its two local variables.

Suppose for the moment M is finite over S. Take $C=M^{**}$ over S, with the usual map $M\to C$. The graph of Z implies $\phi Z(F)\in t C$, since the factor $\lambda^{2D}w b$ is invertible at $(t)$ and C is reflexive. If there is one torsion direction T with $\phi(T)$ a unit, reduction modulo $\lambda$ gives
\[
                        \bar e_X\in t(C/\lambda C).
\]
Indeed in the notation $Z=\lambda p+\tau\hat e$ the row of the Frobenius is $\phi(T)[\epsilon]_X\bar e_X$, with the unit $[\epsilon]_X=a$ and a unit change of coordinates permitted. For several torsion directions it suffices that the matrix of these rows have full column rank at the closed point.

The module $C/\lambda C$ is torsion-free over $k[[t,w]]$, by depth. Write $\bar e_X=t\alpha$ in it. The two deck identities in §24.3 show $\bar e_Y=v\alpha$ and $\bar e_g=(g-1)\alpha$ for all g, by cancelling first t and then v. Thus
\[
                    P=(Z-d_0(\tau\tilde\alpha))/\lambda
\]
is integral on C for any lift of $\alpha$. Transfer and boundary identities are required for this same cochain. In particular (92) applies to P and $J\in w C$, by reflexivity at $(w)$. This last divisibility on C does not automatically hold on M.

### 26.2. An h-local finiteness criterion

Here are precise additional hypotheses giving the S-finiteness just used. Let $\mathfrak m=(\lambda,t,w)\subset S$. At the closed S-fibre with N inverted assume that, after a choice of split boundary gauges, the residual ordinary cochain comparison has zero kernel. Include all retained local variables, except the J in (92), in the ordinary unknowns. Ordinary here includes inertia zero at the extra positions. At the main marker H displacement is invertible on this fibre. The stated zero-kernel hypothesis follows, for example, from acyclicity of the ordinary comparison over $k((N))$ including the end terms. Use finite matrices with coefficients in $\mathscr A$ for this comparison, allowing additional linear gauges over the completion described below. Gauge changes must preserve the original equations, and all generator evaluations must kill the boundary columns. The condition on the kernel means the ordinary equations, including gauges, have full column rank. They need not initially be square.

The second hypothesis is on the h-axis $t=w=0$ with coefficients in the completed localization
\[
                  D_h=\widehat{O[[N]]_{(\lambda)}}.
\]
For arbitrary columns $j_i$ in the extra directions, suppose the gauged ordinary comparison relaxed to $I_i=u_i j_i$ at the new positions has a solution over $D_h$, linear in the $j_i$, such that
\[
                       \phi_i F_i=0\quad\hbox{for all i}.         \tag{93}
\]
Equivalently, when solvability holds, the entire transfer matrix from these inertia columns to the indicated Frobenius rows is zero. The rows vanish on h-axis boundaries since $\phi_i(A_i-1)=0$. The hypothesis is stronger than zero reduction modulo $\lambda$.

Under these assumptions M is finite over S. Here are details of the localization and of cancellation, which matter for using (93).

The associated ring of $\mathscr A$ for the $\mathfrak m$-filtration is
$k[[N]][\Lambda,T,W]$. Indeed $\sigma-1$ raises the filtration degree on S by at least one and the commutator with N has the same property. The right and left expansions in powers of N give the displayed graded description. This is a noetherian graded ring, and the completed filtered ring is noetherian. One direct proof lifts homogeneous generators of the initial ideal and subtracts their multiples at successive orders, summing the resulting coefficients by completeness. The same argument for a submodule of a finite free module gives finite generation and closedness, and passes to finite quotients. In particular there is a constant c such that
\[
       tM\cap\mathfrak m^n M\ \subset\ t\,\mathfrak m^{\,n-c}M
                     \quad (n\ge c).                            \tag{94}
\]
Here $tM$ is a submodule since t is normal. To see (94), take generators of the associated graded submodule of initial forms in $\operatorname{gr}M$, of degrees at most c. Lift them to $tM$, subtract multiples at successive orders and use normality to put t on the left. The same holds for $\lambda M$.

At precision n invert N in $\mathscr A/\mathfrak m^n\mathscr A$ and write $\mathscr B_n$ for the result. Both Ore conditions follow by commuting a large power of N past one coefficient. In the expansion by powers of $\operatorname{ad}N$ all terms with exponent at least n vanish. Thus a sufficiently high power on either side gives any prescribed power as a factor on the other side. N is regular by the expansion in powers of N. The resulting localization on left modules is exact, also seen by clearing finitely many denominators on the left. Let
\[
    \mathscr B=\varprojlim\mathscr B_n,\qquad
    M_h=\varprojlim\mathscr B_n\otimes_{\mathscr A}
                                      (M/\mathfrak m^n M).
\]
These have the induced complete separated filtration with degree-zero ring $k((N))$. The successive grades are the localizations of the original grades by exactness. Lifting successive coefficients gives finite generation of $M_h$ by the images of the original generators. The quotient ring at $t=w=0$ is $D_h$, and at $t=0$ it is the completion with the extra central variable w. These assertions follow also from the graded description by lifting coefficients and using closedness of finitely generated ideals.

The actions of t and $\lambda$ on $M_h$ are still injective. For t, the kernel of multiplication by t on $M/\mathfrak m^n M$ lies in $\mathfrak m^{n-c}M/\mathfrak m^n M$ by (94) and original injectivity. Multiplication by t is a module map with the appropriate normal twist. Inverting N preserves this calculation since conjugation by t takes N to N plus terms of positive filtration degree, invertible after localization modulo $\mathfrak m^n$. The localized kernels consequently project to zero at any fixed earlier precision as n increases. The argument for $\lambda$ is direct without a twist.

On $M_h/\lambda$ take $\alpha=N^{-1}\bar e_H$. Commutation with Y gives $\bar e_Y=v\alpha$. The identity $HX=XYH$ gives
\[
             N\bar e_X=(XY-1)\bar e_H+X\bar e_Y=N(t\alpha).
\]
This proves the requisite coboundary relation and gives an integral corrected cochain in $M_h$ with evaluations $m_i$. The calculation needs no division by t. Here one uses the identities on the finite generating deck rows and the transferred cochain matrices. Equivalently the augmentation-ideal formula for a crossed homomorphism on the generators gives the identities on all its rows before localization. This avoids treating arbitrary N-series as convergent on a module with N now invertible.

Gauge this cochain and write the extra equations as in (92). A boundary changes $I,F$ by their actual tame boundary, and J is taken from the new readings in (92). Temporarily leave the second equations $tJ_i=\cdots$ aside. The remaining system for all ordinary unknowns with the $J_i$ specified has a left inverse on its coefficient matrix over $\mathscr B$, by the full-rank condition on the residue field and successive inversion. Use the resulting expressions of all ordinary rows as matrices on J. In taking a left inverse, any overdetermination is harmless for the actual solution.

Modulo t these expressions give $\phi_i F_i=0$ identically as matrices. To check this, the first equation of (92) at t zero is
\[
                     I_i=u_i J_i-\lambda^{D_i}w\epsilon_i^{-2}f_i F_i .
\]
Use the solution of (93) with unknown inputs $j_i$. Since $f_i F_i=u_i\psi_i F_i$ there, it suffices to solve $j_i=J_i-\lambda^{D_i}w\epsilon_i^{-2}\psi_i F_i(j)$. This matrix is invertible by w-adic convergence. It gives a solution of the remaining system modulo t for every J. Gauges may be kept fixed in this check by lifting the residual gauge rows independently of w at $t=0$. Hence the left inverse must give those same readings. It follows that the actual rows satisfy $\phi_i F_i=t\sum G_{ij}J_j$ over $\mathscr B$.

Substitute in the second equations of (92). Cancel t on $M_h$ and use invertibility of $1-\operatorname{diag}(\lambda^{2D_i}w b_i)G$ to get $J=0$. The gauged cochain is zero. Its evaluations generate $M_h$, so $M_h=0$. In particular $M/\mathfrak mM$, finite over $k[[N]]$, is N-power torsion and therefore finite over k. Lift a k-basis and use the complete $\mathfrak m$-filtration to obtain finite generation of M over S.

### 26.3. Remaining determinant issue

At $t=w=0$ the implication $J\in wC$ on the reflexive hull does not put J in $wM$. Applying the characteristic-zero origin estimate of §25.2 to M requires control over these extra rows. Applying it on C instead requires that the cochain evaluations span there. In particular (93) alone gives neither assertion. The two-chart correction and finiteness criterion should not be read as proving the determinant a unit. A singular h-axis specialization can discard ordinary classes detected by $\phi_i F_i$ while creating extra directions from their divided readings.


## 27. Two orientations and two auxiliary places

This section concerns the two-orientation variant of [quartic_centralizer §§165,168–170](quartic_centralizer.md). It gives a local test of the torsion error on the short head, in particular when the gluing length is $N-1$. The arithmetic hypotheses on the old linear image and auxiliary places are explicit.

### 27.1. Lattice conventions

Take the horizontal order $3N$, where N is a large power of three. Use $t=X-1$, $h=H-1$ and $HXH^{-1}=XY$. Assume $Y=X^e$ on the selected point lattice free of torsion, $e=3N/d$ with d a power of three at least three. Take a power of three D divisible by the orders of Y and H on the tower in use, with $3D\le e-1$. It suffices for the commutation calculations that $Y^D=1$. Require $D\ge3$.

Let $\widetilde B$ denote the actual point lattice with kernel $T=kT_0$ over its torsion-free quotient B. Assume an O-linear X-equivariant splitting s, for instance by the reduction at the shallow X-only place of §165 there. In the two-orientation setting a reduction to a $\lambda$-killed summand detecting T gives such a splitting directly by projection to T. Use the error on the input side
\[
                      Hs(b)=s(Hb)+\epsilon(b),\quad \epsilon(b)\in T .
\]
Assume Y acts on actual points as $X^e$. This holds when the word $YX^{-e}$ is inertial at a good place, since its action on B is trivial and reduction is injective on T. It ensures $\epsilon(tB)=0$ by $H X=X^{1+e}H$. Similarly write $h b=(H-1)b$ on B.

Let $S_\pm=O[X]/(X^N-\zeta^{\pm1})$, DVRs with common parameter t. Suppose B has one rational line on each orientation with the H action on scalars given by $\sigma(X)=X^{1+e}$, and each projected line has an H-fixed frame before lattice normalization. Relative to the projections its gluing is a graph of length $\ell$ with $0\le\ell\le N$. Indeed the two projection kernels in the opposite lattices are ideals, and the common quotient is killed by $\zeta-\zeta^{-1}$ up to a unit. Normalize the two lattice generators by units to identify the common quotients through $k[t]/t^\ell$. We use
\[
                 b_0=(1,1),\quad b_1=(0,t^\ell),\quad L=N-\ell
                                                               \tag{95}
\]
in these coordinates. In particular the sublattice on the second orientation alone is generated by $b_1$. The two displayed vectors generate B over $O[X]$. The H action on each projected lattice and on each single-orientation sublattice satisfies
\[
             h(t^j V)\subset t^{j+e-1} V\qquad(j\ge0).         \tag{96}
\]
To see this, start with any fractional power of t in a fixed frame, meaning $t^a$ for an integer a of either sign. The ratio $\sigma(t)/t$ belongs to $1+t^{e-1}S_\pm$, by expansion of $(1+t)^e$ and $3\in t^{2N}S_\pm$. This proves the bound on powers and then on the entire lattice. A change of generator by a unit leaves the assertion unchanged.

Two useful consequences are
\[
          h b_1\in t^{e-1} O[X] b_1,\qquad
          h^2 B\subset t^{e-1} B .                             \tag{97}
\]
For the second, subtract from $h b_0$ a multiple of $t^{e-1}b_0$ matching the first projection. The remainder belongs to the sublattice generated by $b_1$. Apply h again using (96) on that sublattice and H-stability of $t^{e-1}B$. One also has $hB\subset t^{\max(0,e-1-\ell)}B$ by the same projection argument.

Put $q=X^D-1$. On the actual lattice
\[
                 3\widetilde B=t^{2N}\widetilde B,\qquad
                 q^j\widetilde B=t^{Dj}\widetilde B
                       \quad(j\ge0).                           \tag{98}
\]
Indeed $1+X^N+X^{2N}$ kills the two free orientations and kills T, hence the X-split actual lattice. This polynomial is $3u+t^{2N}$ with $u\in O[[t]]^\times$, by the binomial theorem. For q use the same expansion and $3=-t^{2N}/u$ as operators. We use (98) on the entire lattice before taking any quotient where t need not act.

### 27.2. The two old Frobenius shapes

Assume an available residual Frobenius $A_0=1+P_0$ with $P_0^2=0$ and $\operatorname{rank}P_0=4$ on the eight-dimensional old space, fixing $T_0$. Then $\ker P_0=\operatorname{im}P_0$ contains T. One candidate on the original coefficient uses an order-three rotation g on the surface with no rational fixed vectors on the $E_6$ root space and an independent label three-cycle. Indeed
\[
 M=\{(D;a):D\cdot H_X+\textstyle\sum a_i=0\}/\langle(H_X;-\mathbf1)\rangle
\]
and the norm on the surface Picard group is $D\mapsto(D\cdot H_X)H_X$. The norm on M therefore vanishes, giving $P_0^2=0$. The image includes $H_X$ as the displacement of a label difference up to sign. On the degree-zero surface lattice the rank of $g-1$ modulo three is three since this lattice over $\mathbf Z_3$ is free of rank three over $\mathbf Z_3[\zeta]$. A degree-one line minus a single label gives one additional image with nonzero label difference modulo the diagonal. This proves the rank assertion. Availability with the required cyclotomic restriction remains a separate condition, compare [sign_realization §37.1](sign_realization.md).

Assume the old image can realize unrestricted self-adjoint first letters and skew-adjoint second letters of multiplier one, as in [sign_realization §34.1](sign_realization.md), and the residual element has a lift of multiplier one through the desired precision. The following two shapes can then be selected at separate good places. Write $P=A-1$ for the old Tate displacement.

1. The first shape has $P^2\equiv0\bmod\lambda^2$.
2. The second shape has $P^2=\lambda S$ for an invertible matrix S over O.

For the first, $P_0$ is skew-adjoint since $A_0^{-1}=1-P_0$. Its image U is a maximal null space, as $P_0^2=0$. Choose a hyperbolic basis lifting a basis of $U$ and its dual. Such a lift follows by lifting the whole residual isometry of Gram matrices one digit at a time, correcting a Hermitian error by half the error against the inverse Gram matrix since 2 is a unit. In this basis lift $P_0$ to the upper off-diagonal block J, an invertible skew matrix with entries in $\mathbf Z_3$, and put all other blocks zero. The resulting $\widetilde P$ is skew-adjoint with square zero, so $1+\widetilde P$ is an isometry. Its ratio to the available lift is congruent to one and has self-adjoint first letter. Thus the given first-letter control suffices. Precision $\lambda^3$ is also possible with the second letters, as the remaining grade is skew-adjoint.

For the second shape multiply $1+\widetilde P$ on the left by an element with first letter
$\left(\begin{smallmatrix}0&0\\1&0\end{smallmatrix}\right)$
in this basis, a self-adjoint letter. Squaring the new displacement and dividing by $\lambda$ gives modulo $\lambda$ the matrix
\[
                  \begin{pmatrix}J&J^2\\0&J\end{pmatrix}.
\]
Hence S is invertible. These are separate assignments of finite precision. Only the residual endomorphism $P_0$ is common to the descriptions. In particular the second condition is not nilpotence of the old displacement over O.

### 27.3. Excluding the torsion term in the second H difference

Take the first auxiliary place with
\[
                     I=X^D,\qquad F=H
\]
and the first shape of §27.2. Use equivariant reduction r into the local old primary points, with T detected injectively. The reduction factors through $\widetilde B/q\widetilde B$ because inertia acts trivially on the reduced points. Thus $\lambda^2 r(\widetilde B)=0$ by (98). Since $r(hb)=P r(b)$ on actual points, this gives $r(h^2 b)=0$ for all of them. By (97), the free part of $h^2s(b)$ is in $t^{e-1}B$, which is killed by r after lifting by s. Its remaining torsion part is $\epsilon(hb)$, because h kills T. Consequently
\[
                   \epsilon(hB)=0,\qquad
                   h^2\widetilde B\subset t^{e-1}\widetilde B.  \tag{99}
\]
This step applies at every gluing length. On the deepest gluings the reductions need only be killed by $\lambda^2$.

### 27.4. The tilted auxiliary place and the short head

Take the second auxiliary place with
\[
                     I=X^D H,\qquad F=H
\]
and the second shape of §27.2. Again assume an equivariant reduction r detecting T. It factors through
\[
                    Q=\widetilde B/(X^D H-1)\widetilde B .
\]
The operators q and H commute since $Y^D=1$, and both act on Q. On Q one has $h=-q/(1+q)$. Formulae (98) and (99) give
\[
                q^2 Q=h^2 Q\subset q^3Q .
\]
Nakayama, or topological nilpotence of q on a finite O-module, gives $q^2 Q=0$. In particular $t^{2D}\widetilde B$ is killed by r. As $P^2 r(\widetilde B)=r(h^2\widetilde B)=0$, the second shape implies
\[
                              \lambda r(\widetilde B)=0.         \tag{100}
\]
Here an invertible integral endomorphism acts invertibly on the divisible primary group, so cancellation of S in $P^2=\lambda S$ is valid.

In the coordinates of (95) one has
\[
                     t^L b_1\in(\lambda,t^N) B .               \tag{101}
\]
Indeed choose $a(t)\in O[[t]]^\times$ with $\lambda=a(t)t^N$ on the plus orientation. The element $(\lambda-a(t)t^N)b_0$ vanishes on that orientation. On the minus orientation its coefficient has t-valuation exactly N, because $\lambda/t^N$ has opposite nonzero residues on the two orientations. This follows from $X^N-1=t^N+3t f(t)$ and the opposite residues of $(\zeta^{\pm1}-1)/\lambda$. The resulting vector is a unit multiple of $t^L b_1$, giving (101).

For $0\le L\le D$, (98), (100) and (101) show $r(qs(b_1))=0$. Since $-q/(1+q)$ is the action of h on Q, the reduction of $h s(b_1)$ is zero too. Its free part is already killed by (97). Therefore
\[
                         \epsilon(b_1)=0\quad (L\le D).         \tag{102}
\]
For $L=1$, equivalently $\ell=N-1$, this is precisely the case where $\lambda b_0/t$ can have a nonzero component on the short head modulo t. At $L=0$ the same vector $b_1$ already belongs to $(\lambda,t^N)B$ by (101). No t-action on Q was presumed. In (101) we apply the inclusion to $\widetilde B$ by the X-equivariant section before using the quotient.

At both auxiliary places the reduction of every $t^{2D}$ multiple is zero. This observation permits checking the Frobenius comparison directly on high predecessors, without imposing a bound on an integral inverse of $H-1$.


### 27.5. A one-line class modulo torsion

Here and below suppose $e=N$ and the physical H action has order three on B. The deck can have a larger H order. We take $N$ much larger than all the fixed depths. Use the hypotheses on the actual section at the start of §27, including $Y=X^N$. Write
\[
                         u=(X^{1+N}-1)/t.
\]
On each projection $u-1$ has valuation at least $N-1$. On the glued lattice $u-1$ is divisible by $t^{N-1}$ **as an operator on B**. Indeed $u-1=X(X^N-1)/t$ and by (98) the binomial coefficients divisible by three give higher terms on B itself.

If $\epsilon(b_1)=0$, take $b=b_1$ and otherwise, provided $L\ge3$, choose $b=b_0+c_1 b_1$ with $\epsilon(b)=0$. Put
\[
              P_b=(\lambda/t)b,\qquad c_b=(u^{-1}H-1)b/t .
                                                               \tag{103}
\]
For the first choice both are integral and belong respectively to $t^{N-1}O[X]b_1$ and $t^{N-2}O[X] b_1$. This holds even when $\ell=N$, since multiplication by $t^{-1}$ is applied after $\lambda$ on the single orientation. For the second choice the bounds are $P_b\in t^{L-1}B$, $c_b\in t^{L-2}B$ by (95)–(97), using $\lambda B\subset t^L B$ and $h B\subset t^{L-1} B$. In either case $\epsilon(P_b)=0$ and $P_b\notin\lambda B$ since $b/t\notin B$. For $b_1$ this last assertion follows from the exact projection kernel $t^\ell S_-$. For the other choice use the unit first projection.

The actual lift $s(P_b)$ has $t s(P_b)=\lambda s(b)$ and $h s(P_b)=\lambda s(c_b)$, by the definition of u. The ordinary division corrections can be chosen on X and H as $s(b)$ and $s(c_b)$, respectively, and on Y as $s([N]_X b)$ where $[N]_X=(X^N-1)/(X-1)$. To check their crossed identities, use the metacyclic quotient with $Y=X^N$. In that quotient the $HX=X^{1+N}H$ test reduces to $\epsilon(b)=0$. The X period uses the full geometric sum on the two primitive components. The H period has free part zero by (103) and the period of $P_b$. Its torsion part is zero since $\epsilon(h B)=0$ and the sum of the integers $0,\ldots,d_H-1$ vanishes modulo three for the chosen H order $d_H$. In particular the section need not split H on the whole lattice.

For clarity this quotient computation refers to the crossed corrections, not a claim that the full action on actual points factors through the quotient if different deck relations were imposed. Here $Y=X^N$ on actual points is an assumption, and the resulting correction is pulled back along this quotient. Writing $Q_b$ for a division of the chosen lift by $\lambda$, subtract the crossed corrections from $g Q_b-Q_b$. The result is a genuine first cocycle, restricting to the Kummer class of $s(P_b)$ on the upper kernel. The nonzero upper conclusion requires the same saturation as §170.1 of quartic_centralizer.


### 27.6. The displaced edge at physical order three

Take $D=3$ and the second auxiliary place of §27.4. Its reduction r kills $t^6\widetilde B$ and $\lambda\widetilde B$. For the line case $b=b_1$ of §27.5, both $P_b$ and $c_b$ have zero reduction. The corrected Kummer reading at F is therefore zero in the old Frobenius coinvariants.

Consider the other case, so $\epsilon(b_1)\ne0$ and $L\ge4$ by (102). Now r kills $t^4\widetilde B$. To see this, on the free lattice $h$ raises the t-filtration by at least three, including on translates by $t^i$. On the associated two generators of (95) the degree-three term has image in the $b_1$ line and kills that line, by (96). On $t^i\widetilde B$ for $i\ge1$ the section error is zero. Thus the terms of degree three of $X^3H-1$ send the generators to themselves plus such a strictly triangular term. This is surjective from grade i to grade $i+3$. Starting at $i=2$ and then $i=1$ gives the assertion from the already known vanishing at degree six. Equivalently use $r(h\,s(t^i b_1))=0$ first, then the other generator. For the mate use $H^{-1}$ instead.

Also $P_0 r(s(c_b))=0$ since $c_b\in t^2B$ and $h(t^2B)\subset t^5B$, with no torsion error. Hence that correction lies in the image of $P_0$. For $L\ge5$ the original point $P_b$ has zero reduction and the corrected reading is again pure. For $L=4$ the main term is different. By the calculation behind (101),
\[
        P_b\equiv a\,t^3 b_1\bmod t^4B,\qquad a\in O^\times .
\]
But $r(t^3s(b_1))=-\epsilon(b_1)$ by $h=-q/(1+q)$ and (97), identifying T with its reduction. In particular $r(s(P_b))$ is a nonzero element of T. Its old Kummer Frobenius class is nonzero modulo $\operatorname{im}P_0$. In fact if it were zero this element would have a Frobenius-fixed division by $\lambda$ in the old primary group. Such a division would be killed by $P^2=\lambda S$, hence killed by $\lambda$, which is impossible. The correction by $s(c_b)$ does not alter this conclusion.

For the first auxiliary place of §27.3, $r(t^3\widetilde B)=0$, so $r(s(P_b))=0$ also at $L=4$. The correction belongs to the old image since $\lambda r(\widetilde B)=0$ for $L\ge4$ and $h(c_b)$ has zero reduction. Thus the defect just found comes specifically from the second shape. It agrees with the $s=D+1$ edge of [quartic_centralizer §171.5](quartic_centralizer.md). Equations (99)–(102) settle the short head $L=1$ without settling $L=4$.

### 27.7. Two central pairs in the same horizontal orientation

Use the different hypotheses and notation of [quartic_centralizer §§172–173](quartic_centralizer.md). In particular the individual Kummer reading is normalized to $m=\chi T_0$ modulo $xT_0$, and $x(F_q)=0$ to first order since $J>1$. At two or more c-pairs take $I=Y^{a_i},F=X^{J u_i}$ with $a_i,u_i$ units and old Frobenius trivial through $\lambda^2$. In this paragraph the horizontal eigenvalue is fixed, and $Y=X^{\pm N}$ on the respective free lines. Put $c_0=(b_+-b_-)/t^n$, $j=N-n$ and $\Delta=(X^N-X^{-N})/t^N$ as in §173 there. We use the input-side convention of §173.4.

The maps $r_i$ annihilate $t^J\widetilde B$ and take $V c_0$, for $V=Y-1$, to $-\eta_Y(c_0)T_0$. The individual normalization reads
\[
                 r_i(t^{J-1}b_+)=-\chi(F_i)T_0/u_i .
\]
No extra displacement coming from $xT_0$ occurs here. Thus at $j=J-1$ one necessarily has
\[
            \eta_Y(c_0)=\bar\Delta\,\chi(F_i)/u_i
                              \quad\hbox{for every }i.            \tag{104}
\]
Two different ratios on the distinguished representatives exclude this possibility immediately. If at least one ratio is nonzero, smaller j are already impossible by applying a positive power of t before the same reduction.

At $j=J$, however, (104) is replaced by the condition on the **corrected** inertia of the $c_0$ test
\[
       I_i=a_i\big(\bar\Delta\chi(F_i)/u_i-\eta_H(c_0)\big)T_0.
                                                                    \tag{105}
\]
Here $r_i(V c_0)=0$ already, so that $\eta_Y=0$ on this pair of lines. Formula (105) follows by subtracting $r_i((Y^{a_i}-1)c_0/t)$ and applying the scalar correction of §173.4. A single test w with $\sum_i a_i\beta(T_0,w(F_i))\ne0$ determines the one unknown in (105), but the equation alone need not make all the entries vanish. For two c-pairs one can exclude (105) if there are two independent same-sign ordinary tests $w,w'$ for which the two rows of weighted readings against $T_0$ have rank two. In that case the two ratios would again have to agree. The additional tests change the dimension argument for the other values of j, so this is a conditional exclusion of the indicated two values only.



## 28. A deep probe with the two local powers of X and H

This section records a different calculation at order three. It applies to a single physical line and makes no supposition on the other lines or their gluing. It gives a necessary condition on the H action through degree three of the X comparison. In particular there is a resonance even when the first t-derivative is transverse.

### 28.1. The H exponent and the local readings

Use the hypotheses on the actual Heisenberg quotient in [quartic_centralizer §171.1](quartic_centralizer.md), with $Y=X^{\delta N}$, $\delta=\pm1$, on actual points of the indicated line. Write $R=\mathbf Z_3[X]/\Phi_{3N}(X)$, $t=(X-X^{-1})/2$, and $u=(X+X^{-1})/2=1+O(t^2)$. Thus $c(t)=-t$ and $X=u+t$. Choose a generator b of the saturated individual line over R, in an eigenspace of c. This is possible by the two idempotents, applied to the head first. Use an X-equivariant, c-equivariant section on this line and write $\eta_H(b)T_0$ for the H error in the input convention of §173.4 there. This error vanishes on t multiples.

Set $q=X^N-1$ and assume N large. The semilinear action $\sigma X=XY$ has
\[
           \sigma(t)=t+\delta u q+O(q^2),\qquad
           H b=(1+\delta\nu t^{N-1}+O(t^{N+1})) b, \quad \nu\in k.
                                                                   \tag{106}
\]
Here $q=t^N+O(t^{2N})$ as a scalar of R. The first error estimate follows by expanding $Y=(1+q)^\delta$. For the second, in a rational H-fixed frame write $b=t^a f(t)$ times that frame with f a unit. Then $\nu=a\bmod3$ by (96). Equivalently this residue is defined by (106) and is unchanged by choice of generator since $\sigma(f)/f=1+O(t^N)$. The possible coefficient at degree N vanishes by c-equivariance, because H commutes with c and N is odd. This uses the odd coordinate.

Take a good place with
\[
                         I=X^N,\qquad F=H
\]
and old Frobenius $g\equiv1\bmod\lambda^2$. Let r denote actual reduction, suppressing the section when it is understood. On this single line $q$ is a unit multiple of $\lambda$, so $\lambda r=0$ and $r(t^N B)=0$. Thus $r((H-1)P)=0$ on actual points. Define
\[
             i_j=-r(q b/t^{j+1}),\qquad
             f_j=-r((H-1)(t^{-j-1}b)),\quad j=0,1,2,3.            \tag{107}
\]
These are the raw local readings at $P_j=\lambda t^{-j-1}b$ before any torsion correction on the descent cocycle. Indeed $P_j$ is fixed modulo $\lambda B$ and the section error on it is zero. On reduction the Kummer F term of the old point vanishes since its reduction is killed by $\lambda$ and the old Frobenius is trivial through $\lambda^2$. The chosen lifts of the free differences divided by $\lambda$ give precisely the subtracted terms. The same argument applies when the higher $P_j$ are viewed as coefficients of the finite X deformation. The expression for $f_j$ uses the difference **after** applying H to the denominator.

The first identities are
\[
  \eta_H(b)T_0=\delta\nu\, i_0,\quad
  f_0=\delta(\nu-1)i_1,\quad
  f_1=\delta(\nu-2)i_2+\gamma i_0
                        \quad\text{for some }\gamma\in k.           \tag{108}
\]
The first follows by reducing (106) on the actual section. For the second and third, expand (106) on $t^{-j-1}b$. The coefficient at $t^{N-2-j}$ in its first difference is $\delta(\nu-1-j)$. The subsequent degree vanishes by the odd coordinate and c, and only at $j=1$ can the remainder still affect the result, through $r(t^{N-1}b)$. This proves (108).

More generally, if the coefficient of H in $F$ is changed by an exponent $s\in k^\times$ and $I=X^{aN}$, the second and third leading factors in (108) acquire the common multiplier $s/a$. In particular different nonzero exponents do not move the two exceptional values of $\nu$.

### 28.2. A third-degree necessary condition

Suppose the section error is zero on this individual line. The X comparison through degree three is then ordinary away from the indicated deep places under the usual split and pure hypotheses. More precisely, suppose there is a cocycle in the $k[t]/t^4$ X deformation with the readings (107) and with zero paired local contribution away from these places against its dual obtained by replacing t with $-t$. This is the product compatible with X and its inverse. One obtains the indicated convention by using the input cochains on $P_j$ and acting diametrically on their arguments, or by replacing the variable in the contragredient cochains. On these local groups the X character is trivial modulo $t^4$, so either convention gives the same vanishing statements. Local pairings for this product are computed using the same tame generator and third-root convention.

Use $\langle\ ,\ \rangle$ for the sum of the symmetric residual pairings over the deep places, with their local weights. If $i_0=f_0=i_1=0$, reciprocity gives
\[
                    2\langle i_2,f_1\rangle=0.                    \tag{109}
\]
Indeed the local series is, up to one overall sign,
$\langle i(t),f(-t)\rangle-\langle f(t),i(-t)\rangle$.
Its third coefficient is $-2\langle i_2,f_1\rangle$. Consequently if all the probes have the literal normalization above and $\nu\ne2$, one must have $\langle f_1,f_1\rangle=0$. At $\nu=2$ the conclusion is instead $f_1=0$ and (109) gives no condition on $i_2$. This exception follows from the local formulas and is not eliminated by nondegeneracy of the pairing.

One setting in which $f_0=i_1=0$ holds is a c-inert place, old action trivial to the specified precision, with positive c action on the residual coefficient. A negative Kummer head has zero F reading there, and the opposite sign of the next coefficient gives zero inertia by tame inversion. If the section is equivariant and $\nu\ne0$, the other required vanishing $i_0=0$ follows from (108).
