> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 3647–3696*

## 86. Actual leading coefficient and the active-pole correction

Here is the coefficient check for (133). There is a significant caveat if the **active** slots themselves contribute a polar product. The correction in §86.2 can make the conditional test of §85 an identity. This issue is distinct from the tensor torsion of §79.

Work in a negative frame lifting T as in §84. Transport to the tilted parameter $w=(XH^a)^{1/a}-1$ for $a\in\mathbf Z_3^\times$, so $w=x$ on the hidden specialization. The dual transport uses $w'=(1+w)^{-1}-1$ and the odd coordinate $v'=-v$. Use the coefficient of $v w^{-2}$ in the separated hidden times hidden tensor after projection of its two matrix coordinates to $\bar P$. Coordinates are taken in a T basis adapted to $A$ and to $ke$. Suppose the ordinary regular expression is a sum of integral scalar products of actual readings with limit on ordinary classes the first pairing $C_h-a C_x$ (or a nonzero multiple). Suppose its first divided readings are of pole order at most two in T, with order-two coefficient the ordinary class $z_*$ of §85. Suppose marker inertia has zero constant term and first coefficient $J_T/x$. Then the terms in the specified coefficient are as follows.

* From the regular expression, only the pairing of the order-zero classes with the order-two pole of the first divided readings survives. The sign from $v'=-v$ and alternation give $Z+Z^{\mathsf t}$ in the convention $C_h(\text{right},\text{left})$. The $C_x$ term vanishes by opposite signs of the classes. Constant scalar derivatives and terms involving a marker inertia of first pole order have insufficient pole order. A residual normalization by $xT_{\rm tors}$ contributes a factor e and is killed by the projection.
* From the marker product $\widetilde I\beta_m\widetilde I'/v$ the result is $M$. Indeed both divided readings give $J_T/x$, and the signs from the two coordinates on the right cancel.
* In the absence of any further terms of that degree, vanishing on the hidden pair proves (133). In particular this is a direct sufficient coefficient check if there are only the marker products and the indicated regular expression. It does not require cancellation of v in the original unsaturated tensor.

### 86.1. Tilt transport at the first digit

For a constant T-basis column p and any integer n the first correction to the coefficients when rewriting $x^n p$ in the w-frame is, at its lowest possible order,
$$
        a^{-1} w^{n-2}\big(n R_T+\tbinom n2\big)p,               \tag{136}
$$
where $R_T=xL_V\bmod xT$ on $T/xT$. The formula is for the coefficient of v. For n zero there is no correction. In particular an integral column has first correction of pole order at most one, which justifies the preceding use of the regular expression and does not change the leading marker coefficient.

Indeed to first order $X=1-vL_V$, with $[L_V,H]=H$. Thus $(XH^a)^{1/a}$ acts by $H-v a^{-1}H L_V$ plus a first-order scalar multiple of H modulo $v^2$. This follows by taking the ath power using the commutator, or by continuity from unit integers a. On replacing one w in $w^n p$ its order $n-2$ term is the sum of $-a^{-1}(R_T+j)$ for $0\le j<n$. Reversing the coordinate change gives (136). The same formula for negative n follows from the recursion for multiplication by w in the Laurent space. In particular the first divided correction on a column $x^{-1}p$ can have order **minus three**, even though a single application of $L_V$ raises a pole order by at most one.

### 86.2. A polar product of the active Frobenius readings

In addition suppose there is a term
$$
                   \frac{\mu a}v\,\widetilde F\beta_{\rm pr}
                                               \widetilde F' .   \tag{137}
$$
Use the opposite-sign pairing of §53. In coordinates prior to tilt transport the physical minus readings have only even v-coefficients on the hidden space and the plus readings have only odd coefficients. For this calculation assume that the active plus reading at order v has pole at most one, with leading coefficient f of §85. Denote the P-projected coefficient of x in the minus reading by A' in this section. The constant minus reading vanishes after projection to P. By §85.2,
$$
            f\beta_{\rm pr}(A')^{\mathsf t}=-K .
$$
Indeed $D f=E_+ z_*$, and the pairing of $A'$ against $E_+ w_-$ is $-b(w_-)$. Use the transpose convention for the other physical order. The possible scalar singleton on $T/xT$ does not affect (136) on P since $R_T$ preserves that kernel.

The relevant terms after transport are
$$
 \begin{split}
    F^- &=w A'+v a^{-1}w^{-1}R A'+\cdots,\\
    F^+ &=v w^{-1} f+v^2 a^{-1}w^{-3} D f+\cdots .
 \end{split}
$$
Only the displayed terms can contribute to $v w^{-2}$ in (137). In particular the genuine second digit of $F^-$ has no available constant $F^+$ partner. The second digit shown for $F^+$ is entirely a change of coordinate. Transporting the opposite factor gives the **additional** term
$$
 \mu\big(Z+Z^{\mathsf t}-R K^{\mathsf t}-K R^{\mathsf t}\big)
                         =\mu\big(Z+Z^{\mathsf t}+M\big)         \tag{138}
$$
by (132)–(134). In detail the four products in order are $-A'\beta f^{\mathsf t}D^{\mathsf t}$, $-D f\beta(A')^{\mathsf t}$, $R A'\beta f^{\mathsf t}$ and $f\beta(A')^{\mathsf t}R^{\mathsf t}$. The coefficient of $v^0w^0$ from (137) on P is $\mu a(K-K^{\mathsf t})=-\mu a C$.

Consequently with regular term $C_h-a C_x$ and marker coefficient one, **$\mu=-1$ makes the proposed test identically zero**. In that convention the lower $v^0w^0$ term cancels as well. Dropping the active term because its residue vanishes would thus falsely exclude the exceptional case. Averaging the two tilt signs does not remove (138), since the explicit coefficient a in (137) cancels the transport coefficient $a^{-1}$. This calculation also explains why a first comparison knowing only the marker residue on the Laurent special fibre is insufficient here.


---

*Original lines 4046–4109*

## 96. A shorter variation using only the original active inertias

The following modification of §92 is stronger when the original active pair of §53 is available. It varies the **whole inverse h-pairing on the primitive space** to first order. It requires neither translation using the moving line nor seven independent marker evaluations. In particular it covers the rank-six marker with an unavoidable missing scalar projection.

Use the ordinary X-axis primitive space $\mathcal W$ over F, of dimension eight, with integral basis reducing to $\ker C_x/\langle xT\rangle$. Denote its marker evaluation by E, let $C_h$ be nonsingular on this space and use the h-lifts (148), allowing the orthogonal moving line of §93. The ordinary digit of $Z_p$ represents
$$
                   z_p=C_h^{-1}E^\sharp\beta p
$$
up to the common input normalization. Suppose $6\le r=\operatorname{rank}_F E\le7$. The ordinary primitive comparison, the h-lifts and the signed delayed changes are as in §§92,94. A rank-six E is permitted in (97) by using the estimate in §96.4. Use an old word $\omega$ with X zero, h one and trivial old **residual** action. For example use the marker Frobenius in §93. If the old residual Frobenius is an involution use an even power normalized to h one modulo three instead.

### 96.1. Ordinary contact letters

Suppose there are old words $\delta_i$ whose X and h coordinates vanish, with trivial old linear action, allowing arbitrary ordinary readings on $\mathcal W$ **into one common nonsingular line**, through any bounded precision after a fixed common loss. More explicitly it suffices to have a finite list with readings
$$
          z(\delta_i)=l_i(z)b+O(u),\qquad \beta(b,b)\ne0 ,
                                                               \tag{155}
$$
where the reduced functionals $l_i$ span the full dual of the integral primitive reduction. For the use of (155) alone, the leading terms of all the associated symmetric products span the symmetric forms, so exact projection to a line in the higher digits is not required. The letters may have **central** deck value.

There is an explicit source of (155). For each of the old split active inertia generators $I_j$ with old action trivial and unit X coordinate, start with $[\sigma,I_j]$ for any old word $\sigma$. On an ordinary primitive z the reading modulo u is
$$
                        (\rho(\sigma)-1)\,z(I_j) .              \tag{156}
$$
Indeed the other contribution is a multiple of $X^{x(I_j)}-1$. The commutator kills the full old linear action, is cyclotomically trivial and is central on the deck. Further commutators on the left give products of the operators $\rho(\sigma)-1$ in (156). One may use products and powers of the resulting letters. Thus a connected set of old reflection roots as in §93.1 gives $b\otimes d^{\flat_\beta}$ for any one of its roots b and any d in its span, by a path of rank-one reflections. This proof uses just operators in the augmentation ideal of the group algebra, not the identity on the residual representation.

Consequently (155) holds if the two active evaluations projected modulo the perpendicular of that root span jointly detect the primitive reduction. The primitive is taken with its chosen local representatives. An ambiguity by $xT$ causes no problem when the roots are perpendicular to T. Degrees beyond the constant can be adjusted by conjugation with the literal horizontal anchor, acting by X on each letter because its old action is trivial and the original letter acts trivially on the coefficients.

### 96.2. The double commutator

Use the two delayed references of §92.2 with
$$
           \gamma=[\,\delta_i,\,[\omega,\delta_j]\,] .           \tag{157}
$$
Both letters of the outer commutator are in the kernel of h and the cyclotomic multiplier, and act trivially on the full old representation. Their deck values are central and trivial respectively. Thus the upper references have untouched old action and the same signed crossed dual cancellation as in §92. The inner contact satisfies the exact equality
$$
            Z_p([\omega,\delta_j])= w\,z_p(\delta_j)
                                       \pmod{w^2}
$$
by the hypotheses on $\omega,\delta_j$. In particular its constant term is zero for **every** ordinary test. There is no marker inertia in (157). The same cup calculation (149), with the second letter now this contact, gives the variation of $\beta(Ap,p')$ as the w coefficient
$$
    \pm\big(\beta(z_p(\delta_i),\tau z_{p'}(\delta_j))
             +\beta(z_p(\delta_j),\tau z_{p'}(\delta_i))\big)   \tag{158}
$$
prior to signed averaging. If the first letter is shifted by the scalar f in X, the first summand takes f and the second takes $\tau f$. This is the adjoint symmetrization. The readings of the first h-digits of the old cochains are absent in (158). A horizontal shift of either letter does not affect its old linear action, its vanishing X and h exponents, or its being central on the tower.

### 96.3. Exactly how much freedom (158) gives

Before the triangular signed projection, (158) realizes the Hermitian forms on $\mathcal W$ over the Laurent field, with arbitrary prescribed integral tails after a fixed loss. For a direct verification, choose eight letters giving a basis of the residual functionals in (155). In their basis, at even powers of u the leading contributions of the products with $i\le j$ span all symmetric matrices. At odd powers the products with $i<j$ span all skew matrices. The common factor $\beta(b,b)$ is nonzero and two is a unit. Correct successively from low order to high order. Higher terms of the old readings enter only later digits. The diagonal at odd powers vanishes as required by the involution. Only finitely many shifts and powers are needed for any prescribed finite truncation. Equivalently the finite span is dense in the integral Hermitian lattice, and multiplying the shifts by sufficiently high even powers accommodates fixed losses.

The pullback of these forms along $p\mapsto z_p$ gives every Hermitian form on the marker input modulo its kernel. Indeed any such form extends from the image of a linear map of vector spaces over F by choosing a complement and setting the missing blocks to zero. Apply the signed projection of §92.3. The pullback commutes with the corresponding signs, or one can average on the marker space after extension. The resulting first variations of A, viewed with $g=\beta P$, are Zariski dense in
$$
      \{L:L=L^{\dagger_g},\quad L\,\ker E^\sharp\beta=0\}.       \tag{159}
$$
Here $\sharp$ includes the ordinary coefficient involution. To check the symmetry assertion explicitly, an unsymmetrized matrix B satisfies $B=\tau B^{\dagger_\beta}$. Its projected value $B+P(\tau B)P$ is self-adjoint for g. Conversely a self-adjoint signed value with $P(\tau B)P=B$ satisfies that Hermitian identity, so comes from half of itself. The kernel in (159) is stable under $P\tau$ by the signed evaluation. The even/odd fixed-field density from §90.2 applies. A sufficiently accurate finite polynomial approximation to any of these directions suffices for all open tests below.

### 96.4. Rank six suffices on the visible side

If E in (97) has rank r, the $7-s$ residual relations on I give at least $r-s$ independent relations on the eight ordinary columns modulo I. Thus
$$
                        \dim U_{\rm vis}\le8-r+2s .             \tag{160}
$$
The derivation is that of §64.1 and uses no integral generation. In both ranks six and seven the lower bound five from (95) forces $s\ge2$. Thus the same square-divisor obstruction (140) is enough. The signed involution and Hermitian self-isotropy in §87 still have to be checked after projecting the actual tensor.


---

*Original lines 4240–4389*

## 101. Projection order for the decisive defect bound

One can dispense with sign stability of the **saturated quotient itself**. This is important if the original c-operation exchanges the two tilted parameters.

Use one meromorphic tensor on a joint lattice C as in §§46–47. Suppose the separated hidden factor of §53 is absent from the signed dual source as in §47, and that the only residual eigenvalues on the target are visible and this scalar hidden axis. Form
$$
      C_B=C\cap\operatorname{im}_{\operatorname{Frac}R}B,
             \qquad Q=C/C_B .
$$
Take this quotient before any horizontal specialization. Its torsion-free property and the localization argument of §46.2 identify its generic image over the separated chart. The factor in question survives on Q by §47.1 because it cannot occur in the image. Thus the unsigned bound (79) on its free hull requires
$$
                           \dim U_{\rm vis}(Q)\ge5.             \tag{164}
$$
No assertion about the signs of that hull or about detection of individual hull generators has been used.

Now project the tensor on **only the left** to Q. It is zero as a generic tensor. In the visible times visible Laurent chart suppose its simple coefficient is the single marker pairing, with opposite full physical span $S_{\rm full}'$. The coefficient identity says
$$
                 S_Q^{\mathsf t}\beta\,\tau S_{\rm full}'=0 .
$$
Here $S_Q$ is the span of the physical columns of the projected I readings. Since the projected columns are linear combinations of the full target columns, $S_Q\subset S_{\rm full}$. It is enough that the **full** opposite physical span contain $P\tau S_{\rm full}$ in the frames of §87. This holds in particular for the same signed lattice on both sides with its original conjugation of X, after the visible projection to the original u-axis. It follows at once that
$$
                            S_Q^{\mathsf t}g S_Q=0 .
$$
There is no need for c to descend to Q or for an identification of its signed hull with the opposite hull. Likewise one may take the rank-of-E row equations (97) after projection, since they involve group actions, actual readings and the visible Laurent scalars. Nothing here cancels v in an unsaturated tensor. The full opposite comparison is used before discarding its remaining directions.

Combining this with §§96–100 gives the following numerical upper bound under their comparison and deformation hypotheses, regardless of the horizontal torsion.
* For $r\ge6$ one can force $s\le1$ by (140), hence $\dim U_{\rm vis}(Q)\le4$ by (160).
* For $r=5$ either one can first raise the rank or one has a nonsingular missing plane and $s\le1,s_0=0$ by §100, hence again $\dim U_{\rm vis}(Q)\le4$ by (162).

Both contradict (164). In particular, no cost for arbitrary horizontal torsion survives in this argument, and no version of (133) is needed. The projected coefficient is taken only on the visible pair, where a unit X inertia at an active slot makes a pure Y-Frobenius reading vanish horizontally. A restoration with unit X Frobenius likewise has a regular local primitive after Laurent localization, and a pure Y auxiliary of §98 has the graph of §99. One must still verify that the actual visible expression has only the stated simple coefficient, including any normalized scalar direction.

### 101.1. Minimal dependency list

For the most direct use, the previous calculations reduce the comparison to the following separate inputs.

1. The ordinary rank-stable interval and h-linear comparison of §§30,94 with the active reductions in §97.1, the rank bound $r\ge5$, and the old self-dual conditions for (148). The rank-raising step uses the additional ordinary affine comparison of §100.2 only in the degenerate rank-five case.
2. The arithmetic ability to take the delayed increments with their indicated protected old data. The full old linear and signed dual cancellations of (157), the optional central correction, and its width-independent local graph are given in §§96,98,99. The residual augmentation contractions needed to implement those words are in §§96.1,97.1,100.3.
3. The signed six-slot missing factor and the two-axis compact comparison, with coprimality on the separated hidden factor, the ordinary visible equations (97), and the simple visible tensor and full opposite-span conditions above.

In this route the direct proof is §§96–101 with the relative variation of §§92.1–2,94, the elementary polynomial argument of §91.1, and the projection bounds §§46–48,64,87. Sections 79–86 locate a distinct failure mode for the earlier direct marker argument. Their possible active-pole correction is not an assumption in the present bound.


## 102. Choosing a minimal ordinary rank removes the full-rank assumption

There is a more uniform version of §§94–101. It is enough to work within a family of admissible ordinary comparisons **closed under the sufficiently delayed changes being used**. No specific rank of the ordinary X-axis complex over its Laurent field need be assumed. One first chooses the ranks in the right order. This section uses the same signed paired comparisons, local-to-global test and contact hypotheses as §§96,100, including the ability to take the two kinds of reference (157) and $[\delta,I_m]$.

Let
$$
 d=\dim_F\mathcal W,\qquad
 b=\operatorname{rank}_F C_h|_{\mathcal W},\qquad
 r=\operatorname{rank}_F E,\qquad
 K=\ker E^\sharp\beta .
$$
Here the ordinary h obstruction on $\mathcal W$ is the map from ordinary cohomology to its dual given by a first h-lift. Use the ordinary normalization $d\le8$ and the fact that a saturated X-axis primitive reduction embeds into $\ker C_x/\langle xT\rangle$. This follows for the minimal complex of §30 with eleven columns and rank-two first X coefficient even if the generic X rank is larger than two. Indeed the two outside maps have rank one after inverting u. The isolated torsion from the first map lies on the $xT$ row and the saturated kernel of the middle map reduces into the kernel of its first X coefficient after dividing that map by u. The class of the primitive outside row is nonzero in this reduction. Quotienting by it gives the assertion. Consequently the inertial detection of §97.1 works on every such primitive subspace.

### 102.1. The rank-stable interval lemma

First minimize d. In that case all sufficiently delayed changes have the same d, because the rank of a matrix cannot drop under a perturbation preserving an already nonzero minor. Here and below we use the common finite-interval comparisons on the original and changed systems from §94, not continuity of dimensions of a Laurent eigenspace by itself.

More explicitly, for a bounded finite free cochain complex over $R=k[[u]]$ the dimensions of the first cohomology on intervals $R/u^n$ have the form
$$
         n\,d+\sum_i\min(n,a_i)
$$
where the $a_i$ are the nonzero torsion exponents contributing from the two adjacent cohomologies. This follows by the elementary two-term decomposition over the DVR, and the same formula works after restriction of scalars from $R[w]/w^2$ for the first h-lift. Equality on all fixed intervals eventually precludes d increasing on a convergent family. With d fixed, comparison on two adjacent large intervals bounds all the torsion exponents, since their remaining contribution to the first difference is zero. If the local finite comparisons are given only up to a bounded loss, the same conclusion follows from inequalities with bounded additive constants for the dimensions up to the retained interval length. A uniform number of scalar elementary summands is used in that version. Thus any ordinary solution modulo $u^n$ lifts through $u^{n-C}$ to a genuine integral ordinary solution up to boundaries, with fixed C. This last assertion follows from the same two-term decomposition. It is also immediate for an affine problem once the given right side is in the image over F, by multiplying by the bounded common denominator.

For rank-stable ordinary solutions, the analogous lifting bounds hold for the two-digit h-complex when b is maximal. Its first dimension over F is $2d-b$: multiplication by w identifies the subspace of w-multiples with the ordinary first space, the reduction image is the kernel of the first obstruction, and degree zero vanishes over F. A fully comparable interval of ordinary solutions through w therefore gives the same rank-stability argument by minimizing $2d-b$. The finite affine marker lift used later has its right side supported on the old marker. With b maximal and then shown equal to d, it is always solvable over F, and the denominator bound follows from the two-term decomposition provided the same complexes compute the retained local affine obstruction. These statements distinguish the necessary local interval input from a claimed automatic preservation of a full eight-dimensional primitive space.

### 102.2. Forcing the h-pairing to be nonsingular

At minimal d take maximal b. Suppose $b<d$. Choose nonzero primitive reductions from the kernel of the first h obstruction and their full homogeneous first h-lifts Z and $Z'$. Over F one may scale the kernel classes to have nonzero primitive reductions, since it is a vector subspace of $\mathcal W$. Choose the lifts with a fixed denominator. Take the delayed change using (157). At every sufficiently late choice both ranks remain fixed. The ordinary h-lift interval lemma gives a nearby **homogeneous** delayed lift of Z differing by $O(u^{n-C})$, holding the full second test fixed in advance. For clarity, the old homogeneous solution itself gives a delayed interval solution through $n-O(1)$ since at each fresh reference both h digits are local horizontal coboundaries over F with at most one denominator. The lifting lemma then gives the required nearby solution on the delayed complex.

Repeat the finite-difference cup argument §94.2 with these two homogeneous lifts. This time the entire marker term is zero, since both good marker inertias vanish. All other old contributions are zero as well. But (157) yields the scalar form (158) on the two kernel classes. The contacts detect these and supply arbitrary Hermitian forms by the proof in §96.3. In particular the signed component cannot vanish on the whole nonzero kernel. To see this directly choose the two classes in signed frames of that kernel, identified under the duality. A nonzero diagonal contact gives a nonzero norm. If a sign change of the h-testing convention is needed, first take the induced signed form condition on $\mathcal W$ and choose the compatible u parity of its coefficient. The required sign here is the one of the h variation of the ordinary first pairing. In the conventions of §§87,92 the h-pairing is skew-Hermitian and anti under $P\tau$; its derivative in the odd increment is Hermitian and even under $P\tau$. Thus a diagonal signed test survives. This contradicts the zero old contribution through arbitrarily high precision. Hence $b=d$.

The conclusion concerns generic ordinary comparison on the X-axis. Over F the minimal h-complex now has first differential w times an invertible matrix on the ordinary first space, with no degree-zero or degree-three term. The full formal differential is similarly x times an invertible matrix over $F[[x]]$. Therefore ordinary first classes at nilpotent H coefficients are killed by x. With $xI=0$ at the marker, multiplying the comparison by x puts it in the ordinary part, so $x^2=0$ on the detected visible space. This is the generic counterpart of §30 and is sufficient for (97). It gives no uniform assertion on finite u-torsion.


## 103. The rank-free visible defect bound

Continue at minimal d and $b=d$ from §102. Set $E:\mathcal W\to M$ on the visible seven-space with signed form g. In this notation $K=(\operatorname{im} E)^{\perp_g}$ by transport of the sign and star. Let $D_0=K\cap K^{\perp_g}$, $a=\dim D_0$ and $c_0=d-r$. Assume the terminal space $U_0$ of §100.2 has a perpendicular of dimension at most two containing no totally isotropic plane. Use the positive vector T only for the physical condition defining $U_0$, not for any rank on E. In particular there is no assumed nonzero horizontal lifting of its scalar marker coordinate.

### 103.1. Making the radical small

First maximize r. Then either $c_0=0$ or $K\subset U_0^\perp$. Indeed in the latter test use the ordinary affine class with marker inertia p for $p\in K$ and a nonzero ordinary class $z\in\ker E$. Formula (163) would otherwise raise r. It follows when $c_0>0$ that $\dim K\le2$. For a two-dimensional K it is the entire nonsingular plane, hence $a=0$. For a line one always has $a\le1$.

Suppose $c_0=0$. Maximize the rank of the symmetric restriction of g to $\operatorname{im} E$, so that a is minimal and retained on all sufficiently delayed changes. Then
$$
                                  D_0\subset U_0^\perp .        \tag{165}
$$
For the proof take a nonzero $y=Ez\in D_0$. In §100.2 one can test the variation of E on **any** ordinary z against an affine p in K, not merely on $\ker E$. The old local cup still vanishes because $\beta(Ez,\tau p)=0$. Old marker input on the moving line is handled as in §100.3. The pairing of the first variation $\dot E z$ with the original y by g thus has the freedom of (163), taking the affine p corresponding by star and the sign frame to y. The signed projection can again be made nonzero by choosing the parity of the scalar multiplier, if y is not perpendicular to $U_0$. One may choose y in a signed frame of $D_0$ since the condition of perpendicularity is linear and the frame spans over F. The variation of the symmetric restriction on z against itself is then
$$
                              2g(Ez,\dot E z)\ne0 .
$$
All changes of old representatives within the image are invisible to this pairing because y is in the radical. The minor with a full residual nonsingular block plus this additional row and column therefore raises the rank of the restriction, a contradiction. This proves (165), so $a\le1$ in this case also.

### 103.2. Simplifying the remaining endomorphism

Keep these rank conditions. The variation (157) supplies (159) in the present d-dimensional comparison by exactly the same extension-of-forms argument, using the restriction of the original contacts to the primitive subspace. For the ordinary marker input map its kernel is precisely K since $b=d$. Thus A can be made of rank r, by testing the full determinant of the form on $M/K$ as in §97. At that choice $\ker A=K$, $\operatorname{im} A=K^\perp$ and its nearby kernel subspaces are $K+o(\epsilon)$, by the same minor argument. The radical dimension a is fixed. Isometries $1+o(\epsilon)$ can align these subspaces: take a nonsingular block of K and align it by correcting Gram matrices. In the perpendicular to that block the remaining radical is a line, if present, and the hyperbolic-pair construction of §97 applies.

On
$$
                         V_0=K^\perp/D_0
$$
the first variations induced by (159) are now dense in all self-adjoints. Indeed split off a nonsingular complement of the radical in K, then the hyperbolic pair of the radical if present, and extend any self-adjoint on the remaining $V_0$ by zero. The first nonzero homogeneous part of the product of the determinant and discriminant on this quotient makes A there simple with no zero eigenvalue. This applies also to a one-dimensional or zero-dimensional quotient by omitting the vacuous tests.

In the orthogonal primary decomposition on M the zero primary therefore has dimension $7-r+a$. Its intersection with $\operatorname{im} E=K^\perp$ is exactly $D_0$. All nonzero primary spaces are simple and nonsingular, so the invariant totally isotropic S of §101 lies in the zero primary. In particular
$$
        s\le\left\lfloor\frac{7-r+a}{2}\right\rfloor,\qquad
        s_0=\dim(S\cap\operatorname{im}E)\le a .                 \tag{166}
$$
Use the general row count $\dim U_{\rm vis}\le c_0+s+s_0$ from (162), now with d replacing eight.
* For $c_0=0$, $s\le3$ already in the whole seven-space and $s_0\le1$.
* For $c_0>0$ and $r=5$, $a=0$, $c_0\le3$ and $s\le1$.
* For $c_0>0$ and $r=6$, $c_0\le2$, $s\le1$ and $s_0\le1$.
* For $r=7$ both s and $s_0$ vanish.

Thus **the surviving visible dimension is at most four in every rank**, contradicting (164). This proof first projects the entire tensor, uses the original opposite span in the Laurent coefficient, then bounds the projected visible dimension. There is no count of generators of the unsaturated horizontal defect and no dependence on its possible length.

### 103.3. Actual scope of the argument

The rank choices are among admissible systems and require the successive delayed changes to yield systems in the same family. One sufficient implementation is by convergent finite presentations: choose a limiting old comparison and fix the required high but finite precision of the two old cochains, their scalar primitive and the testing directions. Select the delayed pairs and the auxiliary central correction in every sufficiently late finite system after those choices. Passage to a subsequence gives the new admissible limit if the old hypotheses and the interval comparisons are uniform. All rank increases used above are witnessed by finite minors through a bounded extra number of digits after the chosen delay. One does not need an infinite ramified character at any single good prime.

The argument needs the original physical contacts, the ordinary and affine duality and interval hypotheses, and the generic upper comparison of §101. It does not independently construct the cubic-surface geometry, realize the initial six-slot model, or prove the compact comparison from a rank count alone. Its purpose is to remove the horizontal defect and the need to assume that the ordinary rank never changes during the delayed choices.


## 104. Hypothesis check and reading order

For the rank-free proof in §103 use exactly the hypothesis of §100.2: if $U_0^\perp$ has dimension two, it is **nonsingular**. The weaker wording in the first paragraph of §103 excluding a totally isotropic plane suffices for (165) but by itself would not rule out a singular plane of rank one in the $c_0>0,r=5$ case. The two concrete possibilities used in §§97.1,100.3 are a line or a nonsingular plane and meet the stronger condition. All perpendicular statements concern extension of the corresponding spaces to F. The rank-zero case for the ordinary primitive space needs no contact test: by (97) and the visible spanning condition, the mere seven-dimensional marker can leave at most three independent visible columns in that case.

The short reading order for the rank-free route is §§101,102,103,104. Its technical inputs are (97), the elementary characteristic and projection calculations in §§47–48,64,87, the finite derivative and contact calculation in §§92.1–2,94,96,100.2–3 and the restoring comparison in §§98–99. The earlier rank-specific alternatives are not required. As throughout, the old signed group data and the actual degeneration to these finite comparisons are hypotheses to verify before using the bound in a termination proof.


## 105. Applying the two projections to the finite tensors themselves

Here is the finite implementation of the order in §101. It distinguishes taking a saturated generic quotient to choose the projections from performing a division in a finite arithmetic tensor. Write $R=k[[t,v]]$, $\mathfrak m=(t,v)$. Let $M_i,M_i'$ have marked finite presentations converging on every fixed augmentation quotient to those of $M,M'$, where both limits are finite R-modules. Transport the scalars on the right by the indicated involution. Choose the two maps
$$
       f:M\longrightarrow C_Q=Q^{**},\qquad
       f':M'\longrightarrow C'=(M'/M'_{\rm tors})^{**}
$$
using the generic saturated quotient on the left and the **full** opposite lattice on the right. Both targets are free over R. For the left map begin by removing any R-torsion of M. Use marked generators coming from one fixed free cover on each side, and specify their images by f and $f'$. For every fixed N the reductions of those images define maps on the actual $M_i,M_i'$ to the two targets modulo $\mathfrak m^N$, for all sufficiently late i. This follows by the relation-space argument of §84.1. The target powers are stable under the semilinear action, so equivariance holds there too when the group matrices on the marked generators converge. One can take a diagonal sequence $N_i\to\infty$ for a finite list of these maps.

Suppose a common nonzero denominator d clears the finitely many meromorphic products in the compact presentation. It suffices to have their **cleared arrays on the marked generators** on every fixed quotient or any finite formulas with that same coefficientwise convergence. Project these finite arrays by $f_i\otimes f'_i$ first. For each fixed N their reductions eventually equal those of the projected cleared limiting tensor. If the latter is generically zero then it is identically zero, since the product of the two free targets over R is free. Therefore the projected finite arrays vanish through each prescribed fixed precision. This applies separately to any array vanishing generically, even if its original representative has a nonzero tensor torsion component. It is not necessary for one of the finite projections to be surjective onto its target.

A particularly useful case is a finite covariance error killed only after multiplication by a fixed power of v or by another fixed nonzero $a\in R$. If the projected error after multiplication is zero through precision N, the projected unmultiplied error is zero through $N-\operatorname{ord}_{\mathfrak m} a$. Indeed in a free basis one has exact additivity of initial degrees since the associated graded ring is a polynomial domain. This is a **fixed loss**, independent of the lengths and generator counts of the unsaturated defects. One must have the multiplication identity to the stated retained precision. The same inference would fail before these projections by the example of §79.2.

To extract the simple visible coefficient first use the projected identities through arbitrarily high fixed precision, hence in the joint free targets. Localize over $k((t))[[v]]$ and take the visible components and the required v-coefficient there. If only a finite witness is wanted, each finite list of those components through any fixed v-order uses fixed matrices with Laurent t entries, including the expansions of inverses of their fixed nonzero denominators. There is a bounded t-loss for that finite list, since each coefficient up to the designated v-order uses only finitely many scalar products and inversions of Laurent units at specified orders. Thus after increasing N the same projected finite identities test any prescribed t-segment there. This step is about a fixed retained order, not an interchange of an unbounded v-inverse with the compact limit.

On the x-killed marker subspace itself $t=u$ in the original $X-1$ coordinate. Hence its column span and the opposite-span comparison in §101 are unchanged by passage from the tilted chart to the original visible chart. A change to the odd u parameter transports the involution as in §87.

If no common denominator is available on the full finite presentations, the same proof works on any fixed list of cleared products with a uniform denominator for that list. A sequence of errors known only to be killed by powers whose orders consume the entire retained precision does not satisfy this input. The finite projection argument does not create a generic tensor from an unbounded-denominator formula.
