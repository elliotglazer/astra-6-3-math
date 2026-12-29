> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 275–386*

## 7. The first conductor transition, including the last digit

Use the unit edge, the presentations and scalar tensor of [conductor-audit §§51–53,56](conductor-audit.md), with the full-section fixed-axis calculation as above. Take $t=x-1$, $\nu=3^b\ge9$, $Q=3^a$. Set
\[
           r_*=2a-2b+2,\qquad n=\nu+1,\qquad d=2n .
\]
Use a paired list ending at $r_*+4$ and shorter lists obtained from the same tower by saturated restriction, taking complete pairs at the even endpoints.

In the rational product normalize by the positive part $W^+$ of the canonical q inertia. Put $\widehat F=N W^+/\lambda$, $N=H-1$. This is integral since $NW\in\lambda M$. Also $W^+\equiv W\bmod\lambda M$. One can use $W^+$ directly in §77 of exchange_split, since (381) uses only its residual class and the low scalar bounds on the normalized tensor are identical. Use the even part of the tensor as in §1. Write $D_r=M_r/S_r W^+$ and $C_r=D_r/\lambda D_r$ as in §56, and $d_r=\ell C_r$.

Choose positive and negative elements $E_z,E_\eta$ in the top paired presentations with fixed-axis limits $i_z,i_\eta$ in $I$ such that
\[
 \operatorname{ord}_t(i_z\bmod\lambda)=\mu,\qquad
 \operatorname{ord}_t(i_\eta/\lambda\bmod\lambda)=\delta .
\]
Such choices follow by lifting generators of the two signs in the fixed-axis projection, then averaging. Put $w_0$ for the fixed-axis image of $W^+$. Its order modulo $\lambda$ is $\mu+2$ by (A169). Work on a common convergent subsequence as in §52. Then the following are **pure last-digit principal parts** on every sufficiently late member. This means that all earlier digits in the principal parts of §56.2 are zero.

\[
\begin{array}{c|c|c}
 \text{element}&\text{number of factors}&
               \text{pole order of last digit}\\ \hline
 \widehat F & r_* & \nu+5\\
 N E_\eta &r_*&6\\
 N E_z &r_*+1&\nu+7 .
\end{array}                                                       \tag{14}
\]
Take $\nu$ sufficiently large compared with the fixed bound on $\delta$. At $r_*$ every $N m$ has a pure last-digit principal part of order at most six, possibly zero. For positive $m$ it is zero at this width. Consequently $N C_{r_*}=0$. On the next list the positive residual $N$-image has length at least $\max(0,\nu+7-d_{r_*})$. In particular if this image is zero one needs $d_{r_*}\ge\nu+7$.

### 7.1. Signed increments

By (384)–(385) and (A191), in the common principal part ambient module the transitions $D_j\to D_{j-1}$ are reductions from $\lambda^j$ to $\lambda^{j-1}$. In the top signed list the action on this ambient module is coefficient conjugation on the relative signs, fixing $t$. Thus every projected principal part module inherits that involution, even if the odd list of irreducible representations is not sign stable. The kernel $\ker(C_j\to C_{j-1})$ is cyclic over $\mathbf F_3[[t]]$, of length $d_j-d_{j-1}$ and sign $(-1)^{j-1}$. Indeed it is the image of the $\lambda$-kernel in $D_j$ and is supported in the final digit of the ambient principal parts. Using $W^+$ as denominator avoids a scalar correction to the sign.

### 7.2. The principal part of $N$

For fixed $c$ take width $r=2a+c$. If a coherently selected element $m$ has fixed-axis image $i$, then the negative t-powers of $Nm$ in $D_r$ are the negative t-powers of
\[
 Q\,\mathcal L(i/w_0),\qquad
 \mathcal L(L)=x\log(x)\left(\partial_t L-
           \tfrac12 L\,\frac{\partial_t B}{B}\right),
       \qquad B=\frac{f}{t w_0^2},                              \tag{15}
\]
through $\lambda^r$. Here $f$ is the even scalar free height in the same frame. Series containing $\log x$ are expanded on a sufficiently outer annulus in the open unit disc. Only negative powers at the indicated precision are asserted to agree. For $\widehat F$ the answer is the negative part of $Q\mathcal L(1)/\lambda$ at this precision, using the comparison first at a larger paired width.

Indeed at the top width $r'=2a+O(1)$, (383) gives $t^C M_{r'}\subset S_{r'}+\lambda M_{r'}$ with $C$ fixed. Iterating through $r'$ and using $\lambda^{r'}M_{r'}\subset S_{r'}$ gives integral Laurent representatives of each normalized generator with successive digit poles at most $C(j+1)$ at $\lambda$-digit $j$. Keep the last term multiplied by $\lambda^{r'}t^{-Cr'}$. Products of two representatives and one division by t still satisfy such a bound with a larger constant. Use this also for the scalar tensor divided by t. Fix a Gauss norm $v_\lambda(t)=\epsilon>0$ with $\epsilon$ small relative to all these constants.

The normalized representatives converge on this annulus along a further subsequence to $i/w_0$, and the scalar tensor to $B$. The uniform bounds give compactness. Each limiting relation holds because its finite error, after clearing at most $C''r'$ negative powers, is divisible by the product of the primitive polynomials, of Gauss valuation $r'$ for large a. The rank-one quotient and $W^+=1$ prescribe the unique normalized row, hence also the scalar tensor. The reduction of the Laurent scalar tensor $B_a$ is a unit of $\mathbf F_3[[t]]$ for late a by the leading free coefficient and the convergence through the bounded possible poles.

In the $\lambda$-adic Laurent ring form $\widetilde u_a=(B_a/\sigma B_a)^{1/2}$ with residue reducing to one at $t=0$. The reduction of the ratio is a power series unit with constant term one, so this specifies a unique root. Its successive digits have poles bounded linearly in their index uniformly in a. Indeed $\sigma(t)/t$ is a power series unit, inversion with regular unit reduction preserves a linear bound after increasing its constant, and solving successively for the square root uses a unit at the initial digit. More explicitly allow a pole of $C_1 j$ at $j>0$ and none at zero. The earlier linear bounds are absorbed by this one.

Truncate the root through $r'+3$ digits and evaluate on the rational components. The scalar invariance (A165) after division by t and the defining square identity of the truncated series show agreement with the actual scalar multiplier $u_a=H W^+/W^+$ to at least $\lambda^{r'+1}$ on each component. The costs of $O(r')$ poles are $o(1)$ in $v_\lambda$, and the extra factor $u_a+\widetilde u_a$ is a unit by the choice of root and $v_i(u_a-1)\ge Q-1$. For the truncated identity first compute the error in the Laurent ring, where the finite truncation has pole $O(r')$, then evaluate it. No infinite negative tail is evaluated on a component. Multiplication by a normalized generator costs at most another $o(1)$. By the conductor bound $\lambda^{r'-1}\widetilde S_{r'}\subset S_{r'}$, these changes do not affect principal parts.

In the fixed Gauss norm, using §93 of e8-initial,
\[
 \frac{\widetilde u_a-1}{Q}\longrightarrow
     -\frac{x\log(x)}{2}\frac{\partial_t B}{B},\qquad
 \frac{\widetilde u_a\,\sigma(m_a)-m_a}{Q}
                    \longrightarrow\mathcal L(i/w_0).
\]
For the root use the identity of squares, dividing by $\widetilde u_a+1$, a unit for sufficiently small $\epsilon$. Gauss convergence controls the negative Laurent coefficients uniformly through every fixed $\lambda$-precision. Applying it before truncation is legitimate since omitted terms change no coefficient below the truncation $\lambda$-index. Multiplication back by $Q$ proves (15) at the top and each lower fixed offset.

For $\widehat F$ first compute $N W^+$ at the extra levels. In the principal part module this is $\lambda$ times the principal part of $\widehat F$. Division determines that of $\widehat F$ through the penultimate digit at the top. Reduction to the required smaller width gives the asserted formula. Dividing by $\lambda$ after discarding the extra levels would leave the last digit undetermined.


### 7.3. Pole calculation and the version with a full q reading

One can alternatively use a relative positive q row $V$ with $NV\in\lambda M$, primitive valuation one on the scalar factors and fixed-axis order $\mu+1$ modulo $\lambda$. For example this is the normalization by the full q reading when available. In the preceding proof replace $W^+$ by this $V$, and keep the same even tensor on the t-multiple. Now the reduction of $B$ has order two instead of zero, and the normalized scalar tensor has component valuation two in the component t-valuation. The square-root comparison is unchanged. Indeed factor $t^2$ from $B_a$ in the Laurent ring before inverting, and $\sigma(t)/t$ is a unit reducing to one at $t=0$. A further fixed component loss of two is harmless. Write $j_0=1$ in this convention and $j_0=2$ in the original convention. Denote the normalization row by $V$ in both, put $\widehat F=NV/\lambda$ and set $w=\mu+j_0$. Thus $w_0$ in (15) means the free image of $V$.

Consider the row $Nm$ with free image $i=\lambda^q i'$ for $q=0,1$ and $i'$ real. Set $\beta=w-\operatorname{ord}_t(\bar i')$, with $\beta\ge0$ for the rows used for equality below. For $\widehat F$ instead use $q=-1$, $\beta=0$, and use $L=1$ in the logarithmic derivative before dividing by $\lambda$. At digit
\[
   r-1,\qquad r=r_*+q+1+2h,\qquad h\ge-1
\]
for fixed h the maximal pole is
\[
                   \nu+5+\beta+2h n .                          \tag{16}
\]
If positive it occurs with nonzero coefficient for $E_z$ with $\beta=j_0$, $E_\eta$ with $\beta=n+j_0$, the supplementary inertia of the t-multiple with $\beta=n+j_0-2$, and $\widehat F$ with $\beta=0$. For the supplementary inertia one uses its relative negative part, with the leading term from (A169). The complementary parity digits vanish. Formula (16) is understood as a bound of zero if negative. All preceding same-parity digits have the corresponding smaller bounds, including zero for $h<-1$. For arbitrary positive and negative rows use the upper bounds with $\beta=j_0$ and $n+j_0$ respectively.

Indeed put $B=f/(t w_0^2)$ and $L=i'/w_0$. Then
\[
        x\left(\partial_t L-\tfrac12 L\,\partial_t B/B\right)
\]
has pole at most $1+\beta$ in degree zero and exactly $1+\beta+ld$ at $\lambda^{2l}$ for $l\ge1$ on the indicated rows. For the proof use real digit lifts. Inverting $w_0$ costs at most $w$ extra poles per two digits. The numerator $i'$ at the first new digit costs at most the order of its reduction, bounded by w on this list. By (A171) the relative $\lambda^2$ term of f has pole d, and the relative higher terms cost at most $2\mu+5<2d$. The leading contribution at $l\ge1$ therefore comes uniquely from the logarithmic derivative of the first two terms, with coefficient a unit since $3\nmid d$ and $2$ is invertible. More explicitly, differentiating the relative first term and inverting the denominator gives $-d$ times its leading coefficient times the $(l-1)$st power of the negative leading coefficient. Thus there is no factor of $l$ to lose in characteristic three. These estimates also follow on integral lifts by geometric series. Carries upward in the real digits cannot increase the indicated leading pole. The same formula applies to a full supplementary inertia of order $\delta+1$ after removing $\lambda$ if that row is available, with $\beta=n$ for the full q normalization.

For the term $t^m/m$ of $\log x$ to contribute to the target precision we need $v_3(m)\ge b+l-1-h$. Thus for each l the smallest possible m is $3^{\max(0,b+l-1-h)}$. For $h$ fixed and $\nu$ sufficiently large the pole bound
\[
                  1+\beta+ld-3^{b+l-1-h}
\]
is largest uniquely at $l=h+2$, $m=3\nu$. The gain from $m=\nu$ is exactly two since $d=2\nu+2$. The maximum occurs in the final digit with a unit coefficient after removing the relevant power of three. For $h<-1$ the maximum is nonpositive on this list. For an arbitrary row the same estimates apply with upper bounds for the orders of the ratios, by taking the minimal numerator orders in $K,L$ from (A156) and bounding later digits by integrality. This proves (16) and (14). The order-six principal parts at $r_*$ vanish in $C_{r_*}$ by (A191), since the lower width already surjects onto the fixed-axis reduction with length $w$. One may check this last lower bound by choosing arbitrarily long fixed subprefixes first, using saturation, then passing to their inverse limit. Equivalently use the lifting argument below.

### 7.4. Removing the earlier tails

At any fixed offset, suppose a digit at index $j=2a+O(1)$ is the first remaining principal part, of pole $l\le w$. Then it can be removed by subtracting an element of $\lambda D_r$, changing subsequent same-parity pole bounds by at most $w$ per two digits and leaving the opposite parity unchanged. Indeed choose $A$ fixed with $\lambda^A\in I$ by finite colength and choose a lift $m_A$ with that fixed-axis image. Multiply by $\lambda^{j-A}$ times a real regular series chosen to cancel the desired principal part in $\lambda^j/w_0$. This is possible since $\bar w_0$ has order w. Choose the numerator starting at order at least $w-l$. The effect on the subsequent same-parity digits therefore has poles bounded by $l+hw$ after $2h$ further digits. The negative powers through the fixed remaining precision agree with those of the limiting ratio by the Gauss convergence before differentiation in §7.2. This argument also shows $d_r\ge w$ for these widths by taking $j=r-1$ and arbitrary leading parts through w in $D_r[\lambda]$.

In particular if all preceding positive bounds (16) are at most w, they can be removed without affecting the highest pole in the last digit, since $w<2n$. The residual length of that element in $C_r$ is then exactly
\[
                 \max(0,\nu+5+\beta+2hn-d_{r-1}) .              \tag{17}
\]
This follows from (A191) on the resulting pure last digit. Multiplication by any fixed $t$-power subtracts that power from each pole before applying the same test.

For example take the full q normalization, $\delta\ge6$, $c=r_*+2$, $L_*=3n+4$. The top pole at each listed width, after removal of all earlier tails, is
\[
\begin{array}{c|c|c}
     \text{element}&\text{width}&\text{pole}\\ \hline
      \widehat F&c&L_*\\
      N E_\eta&c&2n+5\\
      N E_z&c+1&L_*+1\\
      t^\nu N R_{\rm full}&c+2&L_*+1 .
\end{array}                                                       \tag{18}
\]
Here the last row requires the full supplementary row just specified. Its preceding bound is $\nu+6$, and the corresponding preceding bounds of the other rows are $\nu+5,6,\nu+6$. These are all at most $w=n+\delta+1$. The estimates concern principal parts at the indicated widths. For each residual length one must subtract the actual preceding $d_{r-1}$, which need not equal the stationary lower bound w.


---

*Original lines 637–854*

## 11. A forced tangent of the nonzero N-spectrum in the second limit

Use §§3–5 with $\nu$ fixed for every k, a common bound on the sizes of the square presentations, and the same moving data. Let k tend to infinity **after** a. Require the uniform first comparisons and strictness of §3 and assume $C_h(W_x,W_x)=0$ as in (24). For clarity take zero old residual torsion. The restriction span on the t-multiple suffices. Here s denotes the scalar eigenvalue of $N=H-1$ without the rescaling in §5.

Take a converging subsequence in k of the limit presentations and action matrices, with resulting finite $R=O[[t]]$-module $M_\infty$ and R-linear N. Form the characteristic polynomial
\[
                    G(t,s)\in\mathbf Z_3[[t]][s]
\]
on the rational free rank after removing all identically zero eigenvalues. Then $G(t,0)\ne0$, the limiting Eisenstein factor P divides $G(t,0)$ and the initial homogeneous part of its reduction satisfies
\[
              t^2s^2\ \bigm|\ \operatorname{in}(\bar G).         \tag{33}
\]
More precisely, for every rational $1\le u<\nu$ the weighted initial form with weights
\[
                 \operatorname{wt}(t,s,3)=(1,u,2+2u)
\]
has a factor $t^2s^2-C\,\mathbf{3}$ for a nonzero residual constant C. Here $\mathbf{3}$ denotes the initial form of three. At $u=\nu$ the corresponding factor is $t^2(s^2-\bar v^2 t^{2\nu})-C\,\mathbf{3}$. These are factors of initial forms. They need not lift separately over the entire local ring.

In particular in characteristic three some of the eigenvalue branches in this polynomial have $0<v_t(s)<1$. There are at least two t powers in the initial homogeneous form irrespective of how many other roots occur in $G(t,0)$ besides the orbit P.

### 11.1. A formal arc through the orbit

If the Eisenstein factors $P_k$ were not fixed, take $P_k\to P$ by compactness of the coefficients. The limiting polynomial is still Eisenstein since the constant terms have valuation exactly one. For a root $\pi$ of P, choose roots $\pi_k$ in the same fixed field $\mathbf Q_3(\pi)$ with $\pi_k\to\pi$ for all large k, using simple-root lifting at $\pi$. Include $\lambda$ in the fixed coefficient field as in §3.

By §5 pass to a coefficientwise subsequence in the integral expansions $U_k(w)$ there, obtaining $U\in O_L[[w]]$ with $U(0)=1$ and nonzero quadratic term. Then the second limiting support contains the arc
\[
                   t=\pi U(w),\qquad s=\pi^\nu w .              \tag{34}
\]
Indeed append the relations for $N-\pi_k^\nu w$ to the presentation at order k after substituting $t=\pi_k U_k(w)$. The local cyclic torsion chain of §4 gives a quotient free of rank one over $L[w]/w^k$. Send the free lift e to 1 and $N^j e$ to $(\pi_k^\nu w)^j$ for $1\le j\le k$. This respects the N and t actions by the chain relation, including the final zero. The other torsion is discarded by localization. Thus the full size minors vanish modulo $w^k$. The entries on the left are integral series converging in each fixed degree, so the minors vanish identically in the limit.

The substitution (34) is injective on R since a nonzero series has finite vanishing order at the interior point $\pi$ and $U-1$ has order two. Thus the generic point of the arc factors through the rational free rank. Its characteristic polynomial has integral coefficients by finiteness and integral closedness of R. The adjusted involution gives real coefficients as it fixes t and N and conjugates $\lambda$. Retain its matrices in taking both limits. Removing the identically zero factors leaves G with
\[
                          G(\pi U(w),\pi^\nu w)=0 .
\]
Evaluation at zero gives the assertion about P.

The eigenvalue test works at any interior specialization satisfying $G(t,s)=0$. Indeed the annihilator of $M_\infty$ over $R[s]$ lies in the principal ideal of every irreducible factor of G, by passage to the rational free rank and monic division. Hence all these specializations belong to the support and give a nonzero projection to the scalar module after coefficient extension.

### 11.2. The scalar comparison

Write $u=A/B$ positive in lowest terms, $1\le u\le\nu$. Take the specialization $t=T^B,\ s=cT^A$ where c is a Teichmüller lift of a generic nonzero algebraic residue value. Generic means outside a finite exceptional set for the comparisons in question. For $u=\nu$ avoid also $c=\pm\bar v$. At any root of $G(T^B,cT^A)$ in the open disc other than zero we have
\[
             v_3(T)\ \ge\ \frac{1}{2(A+B)} .                   \tag{35}
\]
If equality holds, the leading residue $z_3=3/T^{2(A+B)}$ is
\[
 z_3=\begin{cases}
           C^{-1}\bar c^2 & u<\nu ,\\
           C^{-1}(\bar c^2-\bar v^2) & u=\nu .
      \end{cases}                                               \tag{36}
\]

To see this, assume $v_T(\lambda)\ge A+B$ with $v_T(T)=1$. Use the scalar projection of §11.1 and the gauge of §3.1 to obtain a nonzero initial class y. Although the coefficient field can be more ramified than the T-valuation here, the same finite-precision comparisons apply. More explicitly, take a scalar projection nonzero on the t-multiples of the limiting generators, clear denominators and gauge the ordinary boundary columns by their residual minor. The upper restriction identities bound the common divisibility of the resulting evaluations. Both choices of limiting parameters can be made sufficiently late for every fixed requested precision, first k and then a. Dividing by the minimum valuation therefore gives a nonzero first class, with the ordinary conditions at the old split places. Work in the residue extension through order B in $v_T$. Since $v_T(3)>B$, this truncation has characteristic three and the residual comparison is coefficientwise. The only new scalar term through order B is the horizontal first term, with the additional $\bar c$ times the invariant first term when $u=1$. If $T^B$ is not a pure power of a uniformizer in the field this just multiplies that entire comparison by the same residue unit.

When $u>1$, the first normalized active F readings vanish by the unit x exponent in the inertia displacement and the greater order of the normalized F displacement. At $u=1$ the mixed inertias are still nonzero to first order outside the finitely many cancellation values. At the x-only probes the residual equation changes to the graph
\[
         a(I) y(F)=\bar c\,h(F)y(I)
\]
with the x exponent of F normalized to zero. The formal unramified first space at the moving lines, subject to these graph conditions, is still exactly $W_x$ for generic $\bar c$. Indeed it is a kernel of linear conditions polynomial in $\bar c$ on the old space relaxed at the probes, it contains every strict row of $W_x$, and it is $W_x$ at zero. Nonvanishing of one rank minor suffices. In varying the active places there is a uniform finite exceptional set after a subsequence. The relaxed dimensions and numbers of conditions are uniformly bounded by the fixed old space and the bounded local list, and the first matrices over the finite field can be retained in both limits.

At q and the two supplementary places the F displacements divided by $T^A$ reduce respectively to
\[
                     \bar c,\quad\bar c+v_0,\quad\bar c-v_0,
\]
where $v_0=0$ for $u<\nu$ and $v_0=\bar v$ at $\nu$. The old displacement is of higher order. The three inertia readings are divisible by $T^B$ by the tame relations. Their coefficients at this order are the first F readings times the respective units divided by the displayed denominators and multiplied by $z_\lambda=\overline{\lambda/T^{A+B}}$. Thus $y\in W_x$. The scalar comparison at order B against the whole strict space gives
\[
 C_x(y,-)=z_\lambda\left(
     \frac{b_0 F_q(y) F_q}{\bar c}
    +\frac{b_1 F_1(y) F_1}{\bar c+v_0}
    +\frac{b_2 F_2(y) F_2}{\bar c-v_0}\right),                 \tag{37}
\]
with nonzero constants $b_i$ independent of the specialization, in the numerical test convention of §5. The possible h term on the left vanishes by (24). Any intervening coefficients strictly below order B have no contribution to this comparison, because the first displacement begins at order B and the tests are strict. In particular one need not assume the active F entries vanish through order B. If $z_\lambda=0$ perfection gives a contradiction, proving (35).

For (36) use $C_x(z,-)=F_q$ and set $y_i=F_i(z)\ne0$. The supplementary functionals pair to zero with one another under the inverse scalar form by their common sign. Hence (37) gives $F_i(y)=z_\lambda b_0 F_q(y)y_i/\bar c$ and
\[
       1=z_3\,\frac{b_0}{\bar c}
            \left(\frac{b_1 y_1^2}{\bar c+v_0}
                   +\frac{b_2 y_2^2}{\bar c-v_0}\right).
\]
Here $F_q(y)\ne0$ follows from (37) and the two preceding identities, and $z_3=-z_\lambda^2$. The equality $b_1 y_1^2=b_2 y_2^2$ is the same free-axis relation as in §5.3. Equivalently apply the scalar comparison at $s=0,t=\pi$ against z as in §3.2. Its nonzero free solution has zero q value and supplementary values proportional to $y_i$, giving the equality with opposite denominators. Thus (36) holds for $C=2b_0 b_1 y_1^2$.

### 11.3. Propagating the edge to equal weights

Expand $G=\sum_{j\ge0}3^j G_j$ in fixed digit lifts, and let
\[
        a_j(u)=\min\{i+u l:[t^i s^l]G_j\ne0\} .
\]
Use infinity for an empty support. For rational u the inequality (35) implies
\[
                       a_0(u)\le a_j(u)+(2+2u)j              \tag{38}
\]
for all j. Indeed after the substitution only finitely many digits need be considered up to the weight $B a_0(u)$, and each leading coefficient is nonzero for generic c. If (38) fails, the lower Newton edge issuing from $(B a_0(u),0)$ has slope of absolute value strictly smaller than $1/(2(A+B))$, giving a forbidden root. This is the ordinary one-variable Newton polygon, or equivalently the prepared polynomial of the series after the substitution. Only finitely many j can affect (38) even uniformly over $[1,\nu]$, since the leading s power of the monic polynomial gives a uniform bound for $a_0$. Continuity gives (38) for every real u in the interval.

Call a weight an equality weight when some $j>0$ gives equality. The endpoint $\nu$ is such a weight. Otherwise substituting (34) and dividing by the unique minimal power of $\pi$ gives on reduction
\[
                  \bar U^{a_0(\nu)} P_0(w/\bar U^\nu)=0
\]
for a nonzero polynomial $P_0$. This is impossible since $w/\bar U^\nu$ has order one.

At a rational equality weight let h be the largest index of equality. Write $P_j(c)$ for the sum of the coefficients on the initial face of $G_j$ weighted by $c^l$ for the s powers l, using zero when (38) is strict. The residue polynomial for the triggering Newton edge is $\sum_{j=0}^h P_j(\bar c) Z^j$. All its roots coincide by (36), including in the inseparable case. To see that no root is missed, one may factor the prepared one-variable polynomial over an algebraic closure and scale T by a uniformizer of valuation $1/(2(A+B))$. Its nonzero roots reduce onto the nonzero roots of the rescaled face with multiplicities, giving all the indicated values of $3/T^{2(A+B)}$. Consequently as polynomial identities
\[
              P_0(c)=P_h(c)(-C^{-1})^h
           \begin{cases}
                  c^{2h}& u<\nu,\\
                 (c^2-\bar v^2)^h & u=\nu .
            \end{cases}                                         \tag{39}
\]
These identities hold over the algebraic closure by the generic-c assertion. The full face polynomial has the corresponding single root with multiplicity h.

Every rational equality weight is contained in a relative neighborhood of equality weights. For $u<\nu$, select a monomial of $G_0$ which attains its minimum for a nearby weight. It can be taken on the original face since only finitely many monomials compete. By (39) there is a matching monomial of $G_h$ whose t and s powers are both lower by $2h$. Thus equality persists by (38). At $\nu$ one only needs the highest s power of $G_0$ on its face for the neighboring weights to the left. The highest power of $P_h$ gives the same match by the second identity of (39). The equality set is closed and a finite union of intervals or points with rational endpoints by the finite piecewise-linear description. Starting at $\nu$ proves equality down to one. Homogenizing the full face polynomial in the t powers proves the asserted factors, and in particular (33).

If $\bar G(t,0)\ne0$, the branches with $0<v_t(s)<1$ follow directly by counting the initial t power in the face of weight one, using that $\bar G(0,s)$ is a monomial since N is nilpotent at the closed point. If $\bar G$ has a factor $s^j$, remove this factor first. The t power of its weight-one face is unchanged, so the conclusion on these branches still holds. The other roots of $G(t,0)$ and the degrees of the h-dominant branches have not been bounded by this argument.


## 12. The second obstruction of the local graph and a sharp ramification count

The count here is conditional on two further arithmetic inputs beyond §11. First let $H=W_h$ be the formal invariant first space with unramified comparison on the x-only active probes and the three moving lines. Use the same normalized comparison as before at mixed sites. Require
\[
        X=W_x\subset H,\qquad X=X^{\perp_{C_h}},\qquad
          C_h\text{ perfect on }H .
\]
Write $p=\dim X$, and take $p=4a_0$ with all four signed dimensions equal to $a_0$ for $X$ in the $c,\delta$ table of e8-parity §106. The $X$ rows are strict on all active probes and H rows strict at mixed probes. Continue for simplicity with zero old residual torsion.

### 12.1. The graph

Write $D_i=x(I_i)/h(F_i)$ in additive residual coordinates on an x-only active probe i, with $x(F_i)=0$. On the old residual scalar problem, keep all other conditions and use the graph
\[
                          Y(I_i)=r D_iY(F_i)                    \tag{40}
\]
at these probes. Use numerical local pairings including their tame orientation factors. For $y,y'\in H$ the first obstruction is
\[
                      B_1(y,y')=\sum_i D_i\beta_i(y(F_i),y'(F_i)).
\]
Suppose $B_1=0$. This gives, by the ordinary first reciprocity test, a correction $y^{[1]}$ in the old problem relaxed at the x-only probes with $y^{[1]}(I_i)=D_i y(F_i)$. Equivalently one may assume the availability of these corrections. The unramified comparison at the three moving places is retained. Define
\[
               B_2(y,y')=\sum_i D_i\beta_i(y^{[1]}(F_i),y'(F_i)).
\]
Both pairings are symmetric. For the second use reciprocity on $y^{[1]},(y')^{[1]}$. A change in the lift pairs through $B_1$ and gives zero. Both pairings kill X by strictness. With the two exterior signs the first pairs sign product $\delta$, the second $\epsilon$ where $\epsilon$ denotes the first sign character. Indeed the local numeric invariant has sign $\epsilon$, and the graph variable has sign $\epsilon\delta$. Thus two graph substitutions restore the invariant sign. The second arithmetic hypothesis is that $B_2$ is perfect on $U=H/X$, with a choice of its entries specified below. It gives a symmetric nondegenerate form S on X by eliminating U from the $C_h$ cross entries:
\[
 S(y,x')=- C_h\!\left((B_2|_U)^{-1} C_h(y,-),x'\right)
                    \qquad(y,x'\in X).                         \tag{41}
\]
Here inverse forms use their first argument as the vector, and for $C_h$ the value on the mixed arguments is independent of lifts since $C_h(X,X)=0$. A common nonzero sign from the local comparison can equally be absorbed in $B_2$. The pairing S has sign product $\epsilon$.

### 12.2. Continuing to $u=3/4$

Use $s=c T^A,\ t=T^B$ as in §11, now with $3/4\le u=A/B<1$. Put $b=B-A>0$, so $A\ge3b$. To avoid confusion c in this substitution is a scalar unit and not the exterior involution. In the comparison for $v_T(\lambda)\ge A+B$, the leading term y belongs to X. The moving inertias start no earlier than degree B. The order-B equation, with $z_\lambda=\overline{\lambda/T^{A+B}}$, becomes
\[
 M_c(y,-)=\frac{z_\lambda}{\bar c}
       \left(b_0 F_q(y)F_q+\sum_{i=1}^2 b_i F_i(y)F_i\right),
\quad
 M_c=\begin{cases}
          C_x& A>3b,\\
          C_x+\bar c^4 S& A=3b.
      \end{cases}                                               \tag{42}
\]
The constants agree with (37).

Here are details of the lower coefficients. The mixed F values vanish below order B, since the mixed inertia is h-active and the old F displacement is divisible by $\lambda$. At the x-only places the tame equation through order A is (40) with $r=\bar c^{-1}T^b$. Indeed the corrections to the inertia and Frobenius displacement ratio relative to its leading term have order at least A, so do not enter that comparison. On the old coefficient module the first nontrivial character is the h term at A and the next is x at B. Quadratic terms in the h displacement have order greater than B. If working in a ramified extension use actual uniformizer orders multiplied by the common ramification factor, with all intermediate degrees included. In this characteristic-three truncation the old coefficient spaces are obtained by extension of scalars. For a leading term in the graph comparison the lift of its first step is multiplied by the actual series $T^b/\bar c$. Hence the second obstruction is multiplied by $T^{2b}/\bar c^2$ at its leading degree, irrespective of higher terms of T in a uniformizer. In the h term at B the contributions of higher terms of $T^A$ multiply earlier X coefficients and pair to zero against X. The relevant initial factors at $A=3b$ combine as $T^{2A-2b}=T^B$.

Successively through degree $A-2b-1$ the coefficients are in X. In fact at an initial remaining degree $i<A-2b$ the class is in H and obstruction against H two graph steps later gives $B_2$ of that class zero. To see the induction, subtract the already known X terms, which are strict and contribute no graph corrections. Between the current degree and the first step the coefficients are unramified at the x-only probes. At the first step one uses $y^{[1]}$ plus an arbitrary H term, with its contribution one step later independent of the latter by $B_1=0$. Thus all such initial coefficients lie in X. The coefficient $y_*$ at $A-2b$ is in H, and the comparison at A gives on H
\[
                    \bar c\, C_h(y,-)+\bar c^{-2}B_2(y_*,-)=0 .
\]
Only the part modulo X matters. At B test against the strict X rows. The h term pairs the coefficient at b against X. For $A>3b$ this is zero and for $A=3b$ it is the class just calculated. The moving comparison is as in (37) with all three denominators $\bar c$. This proves (42).

Thus for $3/4<u<1$ the entire propagation argument of §11.3 is unchanged. At the endpoint $3/4$ the inequalities (38) and equality for some $j>0$ hold by continuity. The generic invertibility of $M_c$ follows by evaluation at $c=0$. In particular the right hand multiplier in (42) is nonzero on the endpoint Newton edge.

### 12.3. Programming S and counting residual branches

Use $X^+=X_1\oplus X_2$ with signs $(s_0,+),(-s_0,-)$ and $X^-=X_3\oplus X_4$ with signs $(s_0,-),(-s_0,+)$, where $s_0$ is the c sign of z. Use dual bases for $C_x$ between the two pairs $1,3$ and $2,4$. Let $q\ne0$ be the coordinate column of $F_q$ on $X_3$, and take the two supplementary functionals on $X^+$ in their two signed combinations $r_1,r_2$, supported on $X_1,X_2$ respectively. In particular $r_1(q)\ne0$. The sum of the two supplementary terms of (42) is of the form
\[
                     b_+ r_1\otimes r_1+b_- r_2\otimes r_2
\]
with $b_\pm\ne0$. The signed exchange of the places gives diagonalization, or use $b_1 y_1^2=b_2 y_2^2$ of §11.2 after scaling the two readings to agree on z. The scalars are in $\mathbf F_3$.

In coordinates for the map $y\mapsto M_c(y,-)$ the block from $X^+$ to the dual of $X^-$ is
\[
       P(c)=\begin{pmatrix}1&c^4 A_1\\ c^4 A_2&1\end{pmatrix}
\]
and the reverse block is minus its transpose with $c^4$ negated. This uses skew symmetry for $C_x$ and symmetry for S. The sign rule in (41) allows arbitrary invertible $A_1,A_2$. Let $D=A_1 A_2$ and
\[
      P_*(z)=\det(1-zD),\qquad
             u(z)=\operatorname{adj}(1-zD)q .
\]
Solving the two blocks of (42) gives, up to nonzero constants, the residue equation
\[
        z_3=\frac{\bar c^2 P_*(\bar c^8)^2}
                     {b_0\left(b_+ r_1(u(\bar c^8))^2
                               - b_- \bar c^8 r_2(A_2u(\bar c^8))^2\right)} .
                                                                    \tag{43}
\]
Indeed the forward inverse on the q vector has blocks $u(z),-c^4 A_2 u(z)$ divided by $P_*(z)$, and negating $c^4$ reverses the sign of the second block. The first block cannot be zero for a nonzero solution, since the forward equation forces all of $X^+$ to vanish if the q evaluation is zero, after which the other block also vanishes.

Choose D so that $P_*$ is irreducible of degree $a_0$ and for any root $\gamma$, $(b_-/b_+)\gamma$ is a nonsquare of $\mathbf F_{3^{a_0}}$. For example choose this product to be a generator of the multiplicative group and take multiplication by $\gamma^{-1}$ for D. One may take $A_2=1$. Since $r_1(u(z))$ has degree less than $a_0$ and nonzero constant term, it is nonzero at all these roots. The nonsquare condition proves that the denominator in (43) is coprime to $P_*(\bar c^8)$.

As in §11.3, for generic c every root of the residue polynomial is given by (43). Thus its constant term as a polynomial in $z_3$ is divisible in $\overline{\mathbf F}_3[c]$ by $P_*(c^8)^2$, even without knowing the multiplicity of the root in $z_3$. This constant term is exactly the evaluation at $t=1,\ s=c$ of the weight-$(4,3)$ face of $\bar G$. Since $P_*(c^8)$ has nonzero constant term, its square forces a difference between the largest and smallest s exponents at least $16a_0=4p$. Consequently the reduction of the spectral polynomial has at least $4p$ roots counted with multiplicity having $v_t(s)=3/4$. Their total contribution to
\[
                  \sum_{0<v_t(s)<1} (1-v_t(s))
\]
is at least p. This step counts multiplicity in the characteristic polynomial, without assuming distinct roots or scalar saturation of the integral lattice.

### 12.4. The rank upper bound on those branches

Work over $A=\mathbf F_3[[t]]$ and its field of fractions. The nonzero spectrum of the reduction of G occurs with at least these multiplicities on $(M_\infty/\lambda)[1/t]$. Indeed localize first at the prime $(\lambda)$ in R, remove the torsion there and reduce the resulting free lattice. The free quotient has this characteristic polynomial including the earlier removed zero factors. Project onto the spectral summand with valuation $3/4$ and take its A-lattice L generated by the images of the original generators. N acts integrally. This projection is legitimate on finite jets by stabilization of the presentations. If using the t-multiple cochain, span its evaluations in L after a residual ordinary gauge, rather than assuming that those evaluations span the full L. The resulting lattice J contains $t L$ by restriction, is stable under N by the cocycle law, and has the same rational spectrum. To be precise, take the limit of the spans along the two subsequences in the compact lattice as in §5.1, with each finite quotient tested using a sufficiently late member. An ordinary gauge killing the residual boundary columns can be imposed on all coefficients with the same zero evaluations by the unit minor. Its transformed span is still stable by the cocycle identity. These gauge columns are independent since old residual torsion is zero.

On $J_0=J/tJ$ the operator $N_0$ satisfies $N_0^2=0$. Indeed at all moving places and at the mixed places the displacements with orders incompatible with $3/4$ are invertible after inverting t. Thus the moving inertias and the normalized mixed Frobenius readings are zero on J. At x-only places the inertia is killed by $N_0$. If a projection onto a cyclic $N_0$-block of length at least three were possible, its first two coefficients would be unramified at the x-only places, yielding the invariant first radical, which is zero. The leading class on any such quotient is nonzero by the gauge and spanning. For a block of length two its leading class belongs to H. The second comparison against the strict X tests gives zero $C_h$ against X even if the second x-only inertia is nonzero. Thus the leading class belongs to X. These classes are independent by the same gauge and spanning. Therefore
\[
                           \operatorname{rank}N_0\le p .
\]
On the other hand, if $d_J=\operatorname{rank}_A J$, then $\operatorname{ord}_t\det N=3d_J/4$ is at least $d_J-\operatorname{rank}N_0$ by the elementary divisors over A. The preceding lower bound forces
\[
    d_J=4p,\qquad \operatorname{rank}N_0=p,\qquad
                 tN^{-1}J\subset J.                             \tag{44}
\]
Indeed all nonunit elementary divisors must have order one. The same argument after adjoining any further branch with $0<v_t(s)<1$ precludes that branch, provided the mixed and moving comparisons remain nonresonant, which they do for these slopes. Equality here uses the arithmetic hypotheses on X and (41). It is not a contradiction.
