> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Further audit, 28 December 2026

This note assumes the relevant Selmer stops and the signed source controls when invoking them.

## 1. The ordinary reading after a five-step cycle

Use the notation of [xu_reciprocity §§67–68](xu_reciprocity.md), with $H^2=-I$, $J=HN+NH$, so $HJ=JH$. The relative operator on $(u,v,a,h)$ with delayed part $v+wa+w^2h$ is
$$
  \mathcal H(u,v,a,h)=(Bv,Hv,Ha+Nv,Hh+Na+A u).
$$
The choice $w=(g-g^{-1})/2$ rescales $N$ by two. Write $G_*=G+BHA$ for ordinary elimination. In testing a necessary condition by formal readings take all unrestricted errors to be zero.

For $2,3,2,3,3$, start with $x=(u,0,E,F)$. The first shortened generator has $\mathcal H x=w y$, so $y$ can have first three components $(BE, HE, H F+NE+A u)$. Write $v_2=\mathcal H y$. Its delayed top is $-E$ and its middle is $-F+H A u+J E$. Thus $x+w v_2$ reads $(u,0,0,HAu+JE)$. Its ordinary derivative supplies the next generator $a$ with first two components $(G_*u+BJE,HJE)$. The remaining two steps take the relative images $b=\mathcal H a$, $c=\mathcal H b$ with first two components
$$
               (BHJE,-J E),\qquad (-BJE,-HJE).
$$
The normalized new long representative $x'=a+c$ has
$$
                   u'=G_*u,\qquad E'=HJ^2E .
$$
This follows from the middle of $I+\mathcal H^2$ being $J$ applied to the top. The delayed contribution cancels in $u'$. Thus a degree bound on $V$ alone need not bound the degree of $u$. See the independent integral realizations in [mixed-tower-audit §13](mixed-tower-audit.md) and [decision-signed-profile §§7–12](decision-signed-profile.md). These verify lattice compatibility only.

## 2. A degree-nine chart for the second relation

This variant of [e8-stop §45](e8-stop.md) locates the numerical gap. Use active indices only and let $T$ be strictly upper triangular with entries one above the diagonal. Use three ordinary inert coordinates $U_1,U_2,U_3$ and three delayed pairs $\Omega,I,\alpha$, each with
$$
             H_0=\begin{pmatrix}1&T\\0&-1\end{pmatrix}.
$$
Use $H=\operatorname{diag}(H_0,H_0,H_0)$ and the following maps on one physical sector, with transposed array on the other sector.
$$
    C y=(-T y_3,y_2,y_3),\quad
    A_I y=(T y_1,T y_3),\quad A_\alpha y=(0,T y_2),
    \quad A_\Omega y=0,\quad
    B z=(0,Tz_{I,1},Tz_{\Omega,1}).
$$
The ordinary effective matrix is
$$
 C-BHA=I-v w^\top,\qquad
 v=(1,T^2,0)^\top,\quad w^\top=(1,0,T).
$$
Indeed $BH A y=(0,T^2 y_1+T^3 y_3,0)$ and $w^\top v=1$. It is idempotent. The two first kernels have inert columns $v,w$ with pairing one. Their delayed coordinates are respectively $-HAv$ and $-H^\top B^\top w$. On the first side these give $(-T,0)$ at $I$ and $(-T^4,T^3)$ at $\alpha$. On the second side the row at $\Omega$ is $(-T^2,-T^3)$. All powers 0 through 4 occur on the first side and 0 through 3 on the second, with the correct transpositions. For the dense old Schur choices of §45.5 one has also $\mathbf1^\top L_4^{-1}\mathbf1=-1$. Indeed $(I-N^\top)^4\mathbf1$ begins $(1,0,0,-1)$ with the rest zero and the inverse middle form has diagonal zero and third off-diagonal $-1$ by the anticyclic formula there. Here $N$ is the nonwrapping shift and the active cardinality is $3^j$ with $j$ odd. Paired-channel growth is $10+8=18$ in two steps. The odd selector loses one on each single channel as in §45.7.

### The price in the relative calculation

Use $z=g-g^{-1}$ on the three local conjugates and the relative first response
$$
 \widehat H(u,y)=(B\operatorname{aug}y, Hy+z^2 A u).
$$
It satisfies $(\widehat H^3-\widehat H)^2=0$, since the first power is supported on the delayed socle and equals $z^2(HAB+ABH)\operatorname{aug}y$ there. Let $P_s=(I+sH)/2$ for $s=\pm1$, and put $L_s=P_s AB P_s$. For top $v\in P_s V$ the relative eigenvector equation requires $u=Bv/s$, the middle in $P_s V$, and $L_s v=0$. Indeed the bottom equation is $(H-s)h=-ABv/s$. The operator $L_s$ sends $\Omega$ to $I$, then $I$ to $\alpha$, then zero. Thus $L_s^3=0$, reversing the order on the transpose. Its rank on a stable subspace of dimension $b_s$ is at most $2b_s/3$.

In the setting of exchange_deep §52 take a stable image $J$ under $\widehat H$ of bounded codimension, using the displayed bounded-degree annihilator. Its delayed top projection is $H$-stable. The delayed socles in $J$ differ from the norms of this projection by bounded dimension under the assumed singleton and triple counts. Consequently $z^2 L_s$ of these tops lies in the norm space up to bounded dimension, by applying $\widehat H^3-\widehat H$. Thus $L_s V_s\subset V_s$ up to bounded-dimensional excess. Intersecting with $L_s^{-1}V_s$ and $L_s^{-2}V_s$ removes that excess at bounded cost. The projected eigenvector count is at least $3b_s-\operatorname{rank}(L_s|_{V_s})-O(1)$, by restricting $\widehat H^3-\widehat H$ to the generalized spectral subspace.

Assume the other hypotheses of [twist_sieve (179)–(181)](../alternative-endpoints/twist_sieve.md), including bounded conductor-nine rank. Write $r$ for the one possible excess cubic rank and $s_2$ for the second-domain dimension up to bounded error. Without second Selmer tests in the relative system, the two determinant bounds together give
$$
 u+\tfrac{25}6 b\le6j+r+O(1).
$$
Together with $u+b=d+r-s_2+O(1)$ and $u\le2s_2+r+(2j-d)+O(1)$ this forces $s_2\ge2j/9-O(1)$ when $2j-d$ stays bounded. This meets the ideal degree-nine bound at equality.

The intermediate socle $z^2 I$ is not automatically in the second Selmer image. Pairing against $z\Omega$ sees $L_s$ by (158) of exchange_deep. No eigenlift of the top of $\Omega$ is needed to make this middle class. In characteristic three $z^3=t\lambda$ on the two-layer primitive test. The grade-two inert term survives division when the external grades sum to three. The terminal socle in $\alpha$ avoids this particular defect, but the same delayed coefficients that prescribe the ordinary high-degree form can affect its pairing against the top kernel.

## 3. Limitation of a universal identity reference

This concerns only the sufficient normalization [level_nine_points §48, (124)](../alternative-endpoints/level_nine_points.md). Take a line subgroup generated by the product of $(123)(456)$ and the two reflections in $h-e_1-e_2-e_3,h-e_4-e_5-e_6$. The two reflections compose to a rotation on the third $A_2$ perpendicular to the permutation-root pairs. Thus the product has order three with rational fixed line generated by the hyperplane class $H$. No line is fixed and the sum of each three-line orbit is $H$ by degree. Take the negative involution trivial on surface lines.

Modulo three, $T=P_0^J$ has dimension at least two since blocks on $P$ have length at most three and $\dim P=7$. If $B=I$ in (124), then $p_j$ must belong to $T$ for every orbit. Its component in $P$ is a multiple of $H$ plus $\sum_{i=0}^2 t_i\ell_i$ with $\ell_i$ a cyclic enumeration of the orbit. The $t_i$ sum to zero by degree. In the group algebra of the cyclic three-group such a combination is $(g-1)(a+b(g-1))\ell_0$. Applying $g-1$ gives $aH$ since $(g-1)^2\ell_0=H$. Invariance forces $a=0$. Hence $p_j\in\langle H\rangle$ on every orbit. Label-difference tangencies have roots in $\langle H,u\rangle$ and vanish on $T$, so cannot help. The restriction of $B$ to $T$ would have image in $\langle H\rangle$, a contradiction. This does not obstruct detecting each unwanted first class somewhere in the affine fibre $f=I$, as in twist_sieve after (174).
