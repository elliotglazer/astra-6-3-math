> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 8228–8488*

## 116. An equality at two successive conductor transitions

Use the unit invariant-Frobenius case of [conductor-audit §§51–53,56](conductor-audit.md) and the principal parts of [multiscale_norm §7](multiscale_norm.md). The calculation is conditional on **full** cochains. Take the old residual torsion \(T=0\), or supply the full cochain, full restriction and formal two-digit tests by a separate argument. The conclusion below is an equality.

### 116.1. Normalization and hypotheses

Use \(Q=3^a,\ \nu=3^b,\ e=\nu+1\), with \(b\) fixed and \(a\to\infty\). Set
\[
                  c=2a-2b+4,\qquad L=3e+4.
\]
Here \(c\) denotes a width. The exterior involution \(\alpha\) preserves \(x,h\) and negates \(\lambda\). Use \(h(F_q)=h(F_R)=h(F_{R^c})=1,\ x(F_q)=0,\ x(F_{R,R^c})=\pm \nu v\) in additive exponent notation with \(v\) a unit. Use the unit x-inertia probes and normalized frames of §52 there. Assume a uniform bound \(g\) for the number of residual \(t=x-1\) generators, independent of the delay, and take \(\nu\) sufficiently large compared with \(g\). For the fixed-axis ideal assume \(\delta\ge6\), using \(\delta\) for the defect in (A164), so \(\mu=e+\delta\). This is an extra hypothesis to permit the removal of the preceding principal parts.

Use a common list of at least \(c+4\) levels, with complete pairs at the even endpoints, and the scalar estimates and compatible projections of multiscale_norm §7. Take the full Kummer cochain \(Z\) on the dual \(M_j\) of the saturated point lattice at width \(j\), with full restriction spanning modulo coboundaries. Use
\[
        W=Z(I_q)^+,\qquad \widehat F=NW/\lambda,\qquad
        R_i=Z(I_i)^-\quad(i=R,R^c),\qquad N=H-1.
\]
The signs are relative to the q inertia under \(\alpha\), so \(W\) is positive. Reduction of \(W\) gives the q inertia, and the \(R_i\) reduce to the moving inertias at the pair. The q Frobenius is a unit times \(\widehat F\) modulo \(\lambda\) when \(W\) is the literal q inertia. If taking the positive part changes it by a row in \(\lambda M_j\), the change in \(\widehat F\) belongs to \(NM_j\). Allow this error when testing first classes.

Take the formal assumptions of [e8-parity §§106,108](e8-parity.md), with strict representatives on the scalar probes, and in addition
\[
                       C_h(z,W_x)=0.                             \tag{289}
\]
The formal first space \(W_x\) has perfect alternating \(C_x\), with \(C_x(z,-)=F_q,\ C_x(\eta,-)=F_{R,-}\) and \(F_{R,+}(z)\ne0\). In the relative negative sign the \(C_x\)-duals of the two R readings are spanned by \(\eta\) and a row with nonzero q reading, by skewness and the value on \(z\).

Put \(S_j=O[[t]]/\prod_{i\le j}P_i\), \(D_j=M_j/S_j W\), \(C_j=D_j/\lambda D_j\) and \(d_j=\ell C_j\) over \(A=\mathbf F_3[[t]]\). At adjacent widths the projection on C has cyclic kernel of length \(d_j-d_{j-1}\) and sign \((-1)^{j-1}\), by (A191) and multiscale_norm §7.1. For odd widths project the cochain from the signed top list to the corresponding principal-part quotient, which has the induced signs. Use the bounded residual quotients on which \(N,t\) commute and \(N^2=0\) by (A186). The full tame equation gives
\[
                 N R_i=t^\nu u_i R_i,\qquad t^\nu N R_i=0           \tag{290}
\]
in \(C_j\) with \(u_i\in A^\times\). Indeed \(x^{\pm\nu v}H-1\) kills this reading.

### 116.2. Two-digit tests

On \(C_j\) the moving q inertia vanishes. We have
\[
            t C_j\subset N C_j+\sum_i A R_i,\qquad
            t^e N C_j=0,\qquad t^{2e-1}C_j=0 .                    \tag{291}
\]
For the first inclusion kill \(N\) and both \(R_i\). A length-two projection gives a first class in the formal space, by the active normalized tame relations, with zero scalar pairing against that space by the second digit. This is impossible by perfection and full restriction. Apply \(N\) and (290), then multiply the first inclusion by \(t^{2\nu}\), proving the other assertions.

In the negative space suppose \(NC_j^-\subset t^2 C_j^-\). Any projection to a cyclic module of length two has formal first coefficient. In particular the R inertias vanish in that coefficient by reciprocity against the two independent R tests. The first coefficient has scalar functional a linear combination of the two R readings, by its second digit against the strict tests. If its q Frobenius is zero it is therefore a multiple of \(\eta\). Thus if \(\widehat F\in t C_j^-\), at most one negative cyclic summand can have length two or more. Here independent projections onto first rows give independent classes by restricting to the tower field on a common late member. Ordinary coboundaries and the inflations removed in the formal comparison vanish on this restriction.

In the positive space suppose the image of \(N\) is killed by t and the cochain \(NZ\) there is a fixed multiple of \(z\), with coefficients in that image. Then
\[
                            t C_j^+=0 .                           \tag{292}
\]
Indeed in a length-two projection \(Y_0+tY_1\), the term from \(NZ\) is \(t\kappa z\). Both R inertias vanish by sign. At a scalar probe with inertia \(x^u h^w\) and normalized Frobenius \(h^v\), the coefficient of t in the residual tame equation is
\[
                 u Y_0(F)+ w\kappa z(F)=v\kappa z(I).
\]
The two z readings vanish by strictness, so \(Y_0\) is formal. Its second coefficient gives \(C_x(Y_0,-)+\kappa C_h(z,-)=0\) on \(W_x\) by the cochain differential with both scalar parameters. The unknown higher local readings contribute zero against the strict tests, and the moving entries are unramified. Apply (289) and perfection, a contradiction. Ordinary coboundaries on the z representative may equivalently be removed in the projected differential.

### 116.3. The forced lengths

Use the full normalization of multiscale_norm (16)–(18) with \(j_0=1\). In particular use the fixed-axis leading representatives \(z,\eta\) of (A174), with \(z\) strict at the probes. At width \(c-1\) they give \(NC_{c-1}=0,\ \widehat F=0\) there. Indeed the last possible positive pole for \(N\) is at most \(\nu+6\), the negative one is at most five, and the pole for \(\widehat F\) at most \(\nu+5\). All can be removed by §7.4 there since \(w=\mu+1=e+\delta+1\). Therefore by (291), with N zero, all cyclic lengths are at most e. By the two-digit tests at most one is nonsingleton. In particular
\[
                        w\le d_{c-1}\le e+g .
\]

At c let \(K=\ker(C_c\to C_{c-1})\), a cyclic negative module. The pole of \(\widehat F\) after removal of the earlier digits is L, giving a length \(L-d_{c-1}\) in K. Every \(N m\) in K has pole at most \(2e+5\) after the same removal. Thus
\[
         d_c\ge L,\qquad
         N C_c\subset t^{L-(2e+5)}K=t^{e-1}K .
\]
If \(d_c>L\), then \(\widehat F\in tK\) by cyclicity. This would give at most one nonsingleton negative summand, while the positive space remains killed by t. Equation (291) would give \(d_c\le 2e-1+g<L\). Hence
\[
                            d_c=L .                               \tag{293}
\]
The argument does not assume that the new kernel splits off before testing the first rows.

At \(c+1\) the positive image of N has length one. Indeed the largest positive pole is \(L+1\), attained on \(E_z\), and (293) applies. Moreover the coefficient of this pole on each positive row is the same nonzero scalar times its leading fixed-axis coefficient at order \(\mu\). This follows from the unique logarithmic derivative term of (16) with \(\beta=1\); if the initial coefficient vanishes, the next possible pole is at most L and gives zero in \(C_{c+1}\). Applied to the cochain, this gives exactly the z condition in (292). Consequently the new cyclic positive kernel has length at most one, and
\[
                            d_{c+1}=L+1 .                         \tag{294}
\]

At \(c+2\), (290) forces \(t^\nu N R_i=0\). Its pole after removal of the earlier tails is \(L+1\), exactly (294). In fact
\[
                t^{\nu-1} N R_i\ne0,\qquad
                  t^{2\nu}\widehat F\ne0,\qquad
                        t^\nu N E_\eta\ne0 .                     \tag{295}
\]
Each of these has last pole \(L+2\) by (16). The preceding pole has bound \(L+2-2e=e+6\le w\), so (17) gives length one. The extra levels in §116.1 ensure the last digit in the division defining \(\widehat F\). The three elements span the same one-dimensional space by cyclicity of the newest kernel.

Thus the calculation would contradict the hypotheses if one could kill the first element of (295). The extra t in (A187) does not give this for the full normalization. There the inertia is that of the t-multiple of the point lattice and the scalar denominator likewise gains a t. Even when \(R_i=t v_i\) in the full residual quotient, (290) gives only
\[
             s_i=Nv_i-t^\nu u_i v_i\in\ker t,\qquad
             N s_i=-u_i t^{\nu-1}N R_i .
\]
In particular it would suffice to show \(N\ker t=0\) on the relevant negative quotient. Neither \(N^2=0\) nor the first and second residual tests above imply that assertion by themselves.


## 117. A fourth coefficient when the supplementary h exponents have valuation one

The following is a **conditional** reduction in the full-cochain setting of §116. It gives a required new positive singleton at a specific width. It leaves open the exclusion of that singleton and the simultaneous arithmetic inputs.

Keep the notation of §116 with \(h(F_q)=1\), but set \(h(F_R)=h(F_{R^c})=3u,\ 3\nmid u\), in additive coordinates. Assume the same signed formal x comparisons, strict at every active site, and
\[
 C_h(\eta,W_x)=0 .
 \tag{296}
\]
The proof uses a uniform bound g for the dimension modulo \((\lambda,t)\), fixed before \(\nu\gg g\), and a fixed-prefix scalar ideal I as in [conductor-audit §51](conductor-audit.md). The cost of changing the h exponents at R in the dimension argument of [e8-parity §110](e8-parity.md) is bounded. There are at most three places per old R in the h-extension, and \(\det((1+D)^{3u}\rho(F)-1)\bmod 3\) has initial order at most \(3\dim M_{\rm old}\), since the new scalar variable starts in degree three with a unit. This just changes the fixed jet cutoffs in the two descents. In the fixed prefix after Laurent localization at t the R displacement is still invertible. At finite residual order the R inertia is killed by a fixed t-power for each fixed prefix, using the finite h-order as in §51 there.

### 117.1. The required initial orders

Put
\[
 e=\nu+1,\quad \mu=e+\delta,\quad w=\mu+1,\quad
 m=2a-2b+6,\quad L=2\nu+7=2e+5,\qquad \delta\ge8 .
\]
Use a common paired prefix at least through \(m+4\), with its signed principal-part projections and their full cochains as in §116.
Work in a real normalization under the involution fixing t and conjugating \(\lambda\). The scalar \(W_0\) of the full q inertia and even full height \(f_Z\) have the following required t-orders, in digits \(1,\lambda^2,\lambda^4\) respectively:
\[
\begin{array}{c|ccc}
 W_0&w&\ge\delta+1&\ge0\\
 f_Z&2w&\ge 2w-e&2w-2e-2=2\delta .
\end{array}                                                       \tag{297}
\]
Assume all remaining digits integral. The height here is the full one of (A177), so the scalar under the logarithmic derivative in the full normalization is \(f_Z/W_0^2\) up to a real unit. Assume the signed scalar images of positive rows have orders at least \(\mu,\delta,0\) in these digits, and those of negative rows after removing \(\lambda\) have order at least \(\delta\) in the first digit, with integral higher digits. For the latter leading coefficient assume (A174), namely that it detects precisely the \(\eta\) term of the cochain after fixing the gauge. Require the R inertia readings to be zero on this first coefficient. A choice of rows with these bounds is enough if they generate over \(O[[t]]\).

These hypotheses differ from a mere order bound at \(\lambda^4\). For example the geometric R contribution, which now has the extra multiplier \(3u\), begins only at \(2\delta+2\) in that digit. The term in (297) must come from elsewhere. A candidate is the second h-height of the mark.

### 117.2. The poles

Use [multiscale_norm §7](multiscale_norm.md) through fixed offsets from \(2a\). With \(V\) the full q normalization define \(\widehat F=NV/\lambda\). In the principal-part calculation we use the negative Laurent coefficients of
\[
 Q x\log x\left(\partial_t(i/W_0)-\tfrac12(i/W_0)
                        \partial_t\log(f_Z/W_0^2)\right).
\]
Here i is the fixed-axis image of the row. For \(\widehat F\) use \(i=W_0\) and divide by \(\lambda\). As in §7, after choosing the cochains on one common member, a finite list of these comparisons uses the same limiting scalar data. The R displacement after reducing at either primitive factor is still a unit times \(t^\nu\), and the R contribution in the six-digit test of (A166) still vanishes.

For the three rows \(\widehat F,\ N E_+,\ N E_-\) use \((q,\beta)=(-1,0),(0,1),(1,e+1)\), respectively. Here \(E_\pm\) denotes any source of the indicated sign. The digit \(\lambda^{2l+q}\) before multiplying by \(Q\log x\) has pole at most
\[
              1+\beta+D_l,\qquad
                     D_l=l e+2\lfloor l/2\rfloor .
\]
Indeed each additional real digit from \(i/W_0\) costs at most e, using \(w<2e\). A relative digit of \(f_Z\) costs at most e at the first, \(2e+2\) at the second and \(2w<3e\) thereafter. Differentiation costs at most one further order. At \(l=2,4\) the full pole is attained for \(\widehat F\) and for a negative source with first order exactly \(\delta\). It comes solely from differentiating the second relative digit of \(f_Z\) and multiplying by zero or one further copies of that digit from inversion. The coefficient is a unit because \(2e+2=2\nu+4\) is prime to three. Corrections to the scalar by a real unit do not affect these equalities.

At width \(r=2a-2b+2j+q+1\), the target digit has index \(r-1\). For a given l the power in the logarithm must be at least \(3^{\max(0,b+l-j)}\). Thus the maximum occurs at \(l=j\) for \(0\le j\le4\).
In fact passing from \(j-1\) to j costs \(2\nu/3\) in logarithm order and gains at least e, while the next step costs \(2\nu\) and gains at most \(e+2\). The same bounds improve farther away. When \(j<0\) the maximum gives no pole.

Consequently we have the following principal parts after removing earlier digits in \(\lambda D_r\). The entries are upper bounds except where an equality sign is shown.
\[
\begin{array}{c|ccc}
 &\widehat F& N E_-&N E_+\\ \hline
 m-2 &e+4&e+3&\\
 m-1 &&&e+5\\
 m &L-1&=L\ \text{on the mark}&\\
 m+1 &&&L
\end{array}                                                       \tag{298}
\]
For \(t^e\widehat F\) at \(m+2\) the pole is exactly \(L+1\). Indeed \(1+D_4-\nu-e=2e+6\). To justify all removals, a principal part at a preceding digit of pole at most w can be removed as in §7.4 there. The increase is at most e per two digits, by (297). The preceding positive bounds in (298) are at most w. For the final entry \(t^e\widehat F\) the preceding bound at m is \(e+4\), with still earlier bounds at most four at \(m-2\). Thus the correction reaches at most \(2e+4\) at \(m+2\). Similarly the earlier corrected bound reaches at most \(2e+3\) for \(N E_-\) at m, so it does not affect the equality in (298). All these assertions use the two spare levels for the divided column, as in §116.

### 117.3. A sharper residual bound

In the notation \(C=C_r\) of §116, through \(r=m+2\), we have
\[
          N^2 C=0,\qquad N\widehat F=0,\qquad t^\nu R_i=0 .
\]
Indeed (A186) holds with \(k=1\) and applies to \(N^2V=\lambda N\widehat F\) one width higher. By the principal-part description (A191) its divided column has zero image downstairs. For the R lines use \(H^{3u}=1\) on C in the tame equation. This is the point of the nonunit exponent. The same assertions hold at exponent zero given the uniform input separately.

Killing N and the R inertias as in (291) gives
\[
                 t C\subset NC+\sum_i A R_i,\qquad
                 t^e NC=t^{e+1} C=0 .
\]
In fact
\[
                                t^e C=0.                         \tag{299}
\]
First \(NC\) has the H-trivial comparisons with q Frobenius zero. On each projection of length at least two the initial class therefore belongs to the line of the mark modulo the allowed inflations. This uses the two-digit tests of §116.2. In particular \(t^\nu NZ\) on the cochain is a multiple of that class in every functional on C, since only length e can contribute.

Now take \(X=\ell t^e Z,\ Y=\ell t^\nu NZ\) for any functional \(\ell\). These are first classes. Their common predecessor \(\ell t^\nu Z\) has differential given by the first scalar and invariant actions on \(X,Y\). All three moving inertias on this predecessor vanish. At active probes the mixed equation is
\[
          a_v X(F_v)+b_v Y(F_v)=b'_v Y(I_v)
\]
for tower inertia \(x^{a_v}h^{b_v}\) and normalized Frobenius \(h^{b'_v}\). Using the strict representative of Y gives the formal condition on X.
Thus the first obstruction gives \(C_x(X,-)+C_h(Y,-)=0\) on \(W_x\). By (296), perfection and restriction spanning, X is zero on restriction. This proves (299) with the same full-gauge convention as in §116, in particular with no scalar inflation issue when the old torsion vanishes.

### 117.4. Two adjacent widths

We obtain
\[
                    d_m=L,\qquad d_{m+1}=L+1 .                 \tag{300}
\]
At \(m-1\) both N and the q Frobenius vanish on C by (298) and \(d_j\ge w\) at the relevant growing widths. There is only one possible nonsingleton, hence \(d_{m-1}\le e+g\). The kernel K at m is negative and cyclic. Its size is at least \(L-d_{m-1}\) by (298), and N has image there. If \(d_m>L\), then both \(NC_m\) and the q Frobenius are in \(tK\). On any length-two projection of \(C_m\) the N-action on the cochain therefore has form \(tY\), with Y a multiple of \(\eta\). Indeed the only leading coefficient that can appear comes from the top pole L of \(N E_-\) in (298), and even that coefficient disappears if the gap exceeds one. The strict representative of Y gives the usual first formal comparison. The initial Frobenius at q is zero. The initial R inertias vanish by the formal detector argument. At the second digit the extra pairing \(C_h(Y,W_x)\) vanishes by (296), so the first class belongs to the same one-dimensional span as at \(m-1\). This again bounds the total length by \(e+g<L\), impossible.

At \(m+1\) the positive N-image is zero by (298) and \(d_m=L\), and the R inertias are negative. Hence \(t C_{m+1}^+=0\). It follows that \(d_{m+1}\le L+1\).
On the other hand \(t^e\widehat F=0\) at \(m+2\) by (299), so its final pole \(L+1\) requires \(d_{m+1}\ge L+1\) by (A191). This proves (300).

In particular the new positive singleton is necessary even though the positive image of N vanishes. The conclusion does not follow just by counting the poles of N-generated rows. A proof that those rows and the stationary rows generate the positive quotient would rule it out. Without that additional conclusion (300) remains compatible with (299).



## 118. Four successive widths and the two moving Frobenius readings

Use §117 with two more levels available for the divisions. The letter \(V\) continues to denote the normalized q inertia. The following are intrinsic maps on the indicated summands of the residual modules:
\[
 \begin{aligned}
 {\cal P}\colon C_{m+2}^-&\longrightarrow C_{m+1}^+,
                     & [A]&\longmapsto [t^e A/\lambda],\\
 {\cal B}\colon C_{m+1}^+&\longrightarrow C_m^-/t C_m^-,
                     & [A]&\longmapsto [t A/\lambda].
 \end{aligned}                                                     \tag{301}
\]
The denominators mean division in principal parts. In fact \(D_{j-1}\) is identified with \(\lambda D_j\) by (A191). A change of lift in \(\lambda D_j\) changes the divided expression by the same t-power times a projected row at the lower width. This is zero in the asserted target by (299) or by passing to the indicated quotient. Similarly \({\cal B}\) is defined at \(m+3\) if \(t C_{m+3}^+=0\). Denote the column \({\cal P}\widehat F\) by v.

### 118.1. The next two widths

We have
\[
    d_{m+2}=3e+6,\qquad
    v\in\ker(C_{m+1}\to C_m)\setminus0,\qquad
    {\cal B}v\in A^\times N E_\eta\subseteq C_m^-/t C_m^- .
                                                                    \tag{302}
\]
The equality of the last two cyclic spans is meant with \(E_\eta\) any marked row attaining (298).

Use the corrected representatives of \(\widehat F\) and \(N E_\eta\) at m of §117. Lift the corrections to \(m+2\) by the same bounded scalar comparison. The pole bounds at \(m+2\) are \(3e+6\) and \(3e+5\), respectively, with the first an equality. These follow from \(D_4=4e+4,\ D_3=3e+2\), since corrections from two widths earlier cost at most e. Subtract a t-multiple of the second row from the first to cancel the entire pole at m. Indeed their respective orders there are at most \(L-1\) and exactly L. This gives a row
\[
                      F_*=\widehat F-t p(t) N E_\eta
\]
in the residual quotient with only a final principal part of pole \(3e+6\) on a suitable lift. By (299) the new kernel has length at most e and \(d_{m+1}=2e+6\). Thus \(d_{m+2}=3e+6\) and \(F_*\) generates the kernel. Since \(t C_{m+1}^+=0\), its image under \({\cal P}\) is v. The two divisions in (301) successively give final poles \(2e+6,2e+5\) in widths \(m+1,m\). This proves (302).

If additionally \(C_h(z,W_x)=0\), then
\[
             d_{m+3}=3e+7,\qquad
             t C_{m+3}^+=0,\qquad
             {\cal B} N E_z\in A^\times F_*
                              \quad\text{in }C_{m+2}/t C_{m+2} .           \tag{303}
\]
In fact \(N E_+\) at \(m+3\) has pole at most \(3e+7\), attaining equality precisely with a nonzero fixed first coefficient on z. Its preceding pole of order at most L at \(m+1\) may be cancelled by \(\lambda\) times the corrected \(N E_\eta\) with regular multiplier.
This does not alter the highest coefficient. The positive N-image is therefore exactly one-dimensional with leading cochain z. Apply (292) and use that the new positive kernel is cyclic. Multiplying a corrected \(N E_z\) by t and dividing by \(\lambda\) gives the same leading pole \(3e+6\) as \(F_*\). This proves (303).

For (302) and (303), prior to taking the final t-quotient, division of these chosen representatives gives a generator of the indicated cyclic submodule. The map \({\cal B}\) on arbitrary representatives has only the stated quotient as target. At \(m+2\) the image of \(F_*\) there is nonzero, since its length is e in a module killed by \(t^e\).
At m the image of \(N E_\eta\) is nonzero there as well. If it belonged to \(t C_m\), the whole kernel K in §117.4 would lie there. On every projection of length two the only possible invariant correction would again be \(tY\) for Y a multiple of \(\eta\), since \(tK\subset t^2 C_m\). The same argument as in §117.4 would give \(d_m\le e+g\). Hence \({\cal B}v\ne0\).

### 118.2. Detecting the singleton at R

Assume \(h(F_R)=3u\) as in §117, or zero if using the alternate uniform estimates. Then the singleton v is precisely, up to a unit, the image of the \(F_{R,-}\) column (the Frobenius of type \((+,-)\) in the table of §108.3 of e8-parity) in \(C_{m+1}\).

Here is the comparison. In \(C_{m+2}\) we have
\[
             t\widehat F\in \sum_i A R_i+t^2 C_{m+2}^-+t N C_{m+2}^- .        \tag{304}
\]
To see this, every negative N-image is a regular multiple of \(N E_\eta\) modulo \(t^2 C_{m+2}\), with constant term proportional to the fixed-axis leading coefficient of \(\eta\). Indeed, use the same corrections as for \(F_*\) to remove the pole at m with \(N E_\eta\). The resulting pole is at most \(3e+5\) in general and at most \(3e+4\) if the first coefficient is zero.
This uses the improvement by one in the bound on \(\beta\) when the order of the initial numerator increases by one, leaving room for all higher numerator terms as \(\delta+1< e\). Thus subtracting the corresponding constant multiple first proves the assertion by (302). On the level of cochains this says that the N-image is a multiple of \(\eta\) modulo \(t C_{m+2}\) with the stated coefficient.

Take a functional \(\ell\) vanishing on all terms on the right in (304). Then \(\ell NZ\) is the first multiple of the mark just described. The projection \(\ell tZ\) is formal by the tame comparisons with this strict representative. On \(\ell Z\) there are no moving inertias, so by (296) the scalar pairing of \(\ell tZ\) with z vanishes. This gives \(\ell t\widehat F=0\), including the possible change of q Frobenius in the N-image. This proves (304).

Division by \(\lambda\) after multiplying by \(t^\nu\) is well defined from the negative \(t^\nu\)-kernel in \(C_{m+2}\) into \(C_{m+1}^+\), since the ambiguity is killed by t there. Apply this operation to (304). It vanishes on \(t^2 C^-\) by (301) and \(t C_{m+1}^+=0\). It vanishes on \(t N C^-\) as well. Indeed the possible pole at \(m+2\) for a corrected \(N E_-\) is at most \(3e+5\), becoming at most L after multiplying by \(t^e\). The preceding pole at m becomes at most \(e+5\) and can be removed without exceeding L at the final digit. Thus \({\cal P}N C^-=0\).

On R inertia the same operation gives the corresponding R Frobenius on the moving line, up to a nonzero scalar. One can use the literal inertias for this computation since the opposite-sign corrections change the divided value by a multiple of \(t^\nu\) on the positive target. In the tame identity
\[
    (x^{\pm\nu v}H^{3u} A_i-1) Z(I_i)=(\zeta_i-1)Z(F_i)
\]
the stationary old displacement \(A_i-1\) is divisible by \(\lambda^2\). The pure x displacement is \(t^\nu\) times a unit modulo \(\lambda^2\). In \(H^{3u}-1\), the term linear in N has coefficient divisible by \(\lambda^2\), and terms of order at least two send the lattice into \(S V\) by (A186). Thus there is no contribution from these terms to the divided value in principal parts. This calculation works before projecting the divided relation and so does not require an action of N on \(D_{m+2}\).

It follows that v is in the span of the two R Frobenius readings. By the exterior signs it belongs to the asserted line. Explicitly the geometric sign of \(\widehat F\) is \((-,-)\), \(t^e\) preserves it at the final principal coefficient since e is even, and the division by \(\lambda\) changes the first sign. One may choose signed frames before projection, or identify the same combination from (304) by using the strict first z in the obstruction and the opposite units in the two local x displacements. This shows why the extra singleton cannot simply be deleted in a comparison using the ordinary first conditions on both R lines.
