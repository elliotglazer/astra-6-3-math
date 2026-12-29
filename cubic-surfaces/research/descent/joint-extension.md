> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Joint extension of the two reciprocal-twist tests

Addendum to [the tower calculation](xu-tower.md), §§2–10, and [the third-form calculation](xu-reciprocity.md), §§1–5. The labels (T) and (R) below refer to their equations. All densities in the conclusions are among rational primes. They measure sufficient tests and give lower bounds for the associated rank events.

## Statement

Fix $p=1783$ and write $\mathcal P$ for the primes
$$
 r\equiv4,7\pmod9,\qquad r\in\mathbf F_p^{\times3},\qquad
 p\in\mathbf F_r^{\times3}.
$$
For $s=1,2$ put $n=3-s$, $d_s=p^s r$, $D_s=p^n r^2$, $E_m:y(y+m)=x^3$. Keep $k=\mathbf Q(\zeta_3)$, $\theta=\zeta_3-\zeta_3^2$ and the spaces $W_j$ of the tower. For either fixed $s$ there is a Chebotarev set in $\mathcal P$ of density **$8/243$** on which $W_5(d_s),W_5(D_s)$ cannot both be full. At least one of the two rational ranks is at most one. A joint test of density **$128/6561$** gives at least three rational ranks at most one among the four curves. No finiteness conjecture is needed.

## The two conditions for each pair

Use the tower's cochains and signs, including the chosen decomposition at $p$ with $\sqrt[3]3\equiv457$, and at $\lambda$ with $w\equiv46\bmod81$. In particular
$$
\begin{gathered}
 P=\chi_p,\quad Q=\chi_r,\quad x=nP-Q,\quad a=\chi_\zeta,\quad
 \delta=c\chi_3,\quad c\ne0,\quad \alpha|_p=uP,\\
 \partial H_0=-\delta\cup\alpha,\qquad \partial K=P\cup\delta,\qquad
 \partial L=a\cup\alpha,\qquad \partial J=-P\cup H_0+K\cup\alpha .
\end{gathered}
$$
Here $K,L,J$ denote cochains and $\ell$ is the unit logarithm modulo $9$ with $\ell(-1)=0,\ell(4)=1$. The fixed cochains are supported over $3p$, $K,L,J$ even and $H_0$ odd, with $K|_p=H_0|_p=0$, $H_0|_\lambda$ locally Kummer. Their construction (T6)–(T8) does not use $r$. Write $z$ for an arithmetic Frobenius above $r$, $T_r=T(z)$, and $T_p=T(\phi_p)$ with $P(\phi_p)=0$. Set
$$
\begin{aligned}
 A&=a(z)=(r-1)/3\bmod3=\ell(r)\ne0,\qquad
 A_T=\frac{\operatorname{inv}_\lambda(x\cup T)}{2\epsilon}\quad(T=L,J),\\
 t_s&=\frac{nL_p+A_L-L_r}{A},\qquad
 C_s=\frac{u}{n}d_p+nJ_p+A_J,\qquad
 d_p=\frac{(\psi-\bar\psi)(\phi_p)}{\theta^5}\bmod\theta .
\end{aligned}
$$
Use the invariant convention (T3). The constants $A_T$ depend only on $A$ since $x_\lambda=-Q_\lambda$. For simultaneous fullness of the fifth spaces, the necessary tests in order are
$$
 \boxed{H_0(z)=t_s\delta(z)},\qquad
 \boxed{J_r+t_sK_r=C_s}.                                                    \tag{1}
$$
Only evaluate the second equality after the first holds. Failure means failure of the first or passage of the first followed by failure of the second.

**Local comparison.** The first spaces are $V=\langle P,Q,\alpha,\beta\rangle$ by (R6), including when the conductor-$r$ character $\beta$ at $\lambda$ is nonzero unramified. Suppose both fifth spaces are full, and take $F=\bar f$ as in (T9) for a level-five Selmer lift of $\alpha$ on $d_s$. At $\lambda$ the normalization $F=0\bmod\theta^2$ still uses only $\alpha|_\lambda=0$ and the torsion unit line. Thus $F=\alpha+\theta F_1\bmod\theta^2$, $F_1$ odd, $\partial F_1=-x\cup\alpha$. At $r$, $F=\mu\kappa'$ with $\mu=\theta t\bmod\theta^2$, so $F_1=t x$ there. At $p$, $\mu\bmod\theta=u/n$ in the corresponding local expression.

For $Z_L$ of (T15) reciprocity gives the first row below. Its sum vanishes, so $t=t_s$. Entries are local invariants divided by $2\epsilon$, with both conjugate places included in each tame column.
$$
\begin{array}{c|ccc}
 &p&r&\lambda\\ \hline
 Z_L &-nL_p & At+L_r & -A_L\\
 Z_J &(u/n)d_p+nJ_p & -tK_r-J_r & A_J
\end{array}                                                                \tag{2}
$$
Form $G_4=F+\theta^3H_0\bmod\theta^4$. At $r$,
$$
 G_4-\mu\kappa=\theta^3(H_0-t\delta)\bmod\theta^4 .
$$
The minus sign comes from $\kappa-\kappa'=\theta^2\delta\bmod\theta^3$. The last character is unramified, whereas the first point line has nonzero valuation. At $p$ the old comparison holds since $\delta|_p=0$ gives $\rho-\rho'\in\theta^5\mathcal R$ there. At $\lambda$ use (T9) and the level-two comparison. Thus if the first test fails, no global correction repairs $G_4$, as any correcting character supported on $3pr$ and locally in the first condition at $\lambda$ lies in $V$. This contradicts surjectivity onto level three from fullness of $W_4(D_s)$.

After passage of the first test, $G_4$ is Selmer and lifts as in (T11) to $G_5$. The derivatives (T12) and both cocycles (T15) are unchanged. In (T13) the inertia calculation now gives $H_1(\phi_p)=(u/n)d_p$. At $r$ even if $\delta(z)\ne0$, $P=\alpha=0$ kills all terms of $Z_J$ except $-K\cup F_1+x\cup J$. Since $x=-Q$ their invariants have the signs in (2). At $\lambda$ only $x\cup J$ survives. This proves the second row and the second test. An odd two-cocycle has equal invariants at conjugate primes because conjugation also inverts $\zeta$. Both rows use this fact. The rank conclusion from a failed lift is precisely the cyclic-module argument of the tower, §10.

**Identification with the third-form test.** Write $b(v)=\sigma^2v/\sigma v$ as in (R3), and $a_0(v)=\ell(\iota b(v))$ to distinguish this logarithm from the cochain $a$. For a rational $3$-adic unit $v$,
$$
 \operatorname{inv}_\lambda(a\cup\chi_v)/(2\epsilon)=\ell(v).
$$
Indeed $31$ generates the unit quotient and at both places over $31$, (T3) gives $-\epsilon$ for $a\cup\chi_{31}$. Apply the closed formula for $Z_L$ first with $(x,F_1)=(P,h_U)$, then with $(Q,h_{z_P})$, where $(z_P)=P_r^h$ for the prime $P_r$ of the cyclic cubic below the selected Frobenius, as in (R4). These substitutions satisfy $\partial F_1=-x\cup\alpha$ without any lifting assumption. The first gives $-L_p+a_0(U)=0$. In the second the conjugate factors of $z_P$ are units at $P_r$, so $h_{z_P}$ is unramified there and the row sum gives $-L_r+a_0(z_P)+A_L=0$. Hence
$$
 L_p=2,\qquad t_s=-\frac{s a_0(U)+a_0(z_P)}{\ell(r)},\qquad
 H_0(z)-t_s\delta(z)=c\,\Omega_s .
$$
This also proves $t_1-t_2=L_p/A\ne0$.

## Frobenius choices and joint count

The relevant fixed field is cut out over $k$ by the following three unitriangular representations. In $U_3(v,w;q)$ the consecutive superdiagonal entries are $v,w$ and the top right entry is $q$.
$$
 \begin{pmatrix}
 1&P&-K&J\\0&1&\delta&H_0\\0&0&1&\alpha\\0&0&0&1
 \end{pmatrix},\qquad
 U_3(a,\alpha;-L),\qquad U_3(P,\alpha;h_U).
$$
They are homomorphisms by their displayed differentials and (R5). Their common kernel is stable under complex conjugation, using real cube roots in $h_U$. The four first characters $P,\delta,\alpha,a$ are independent. The two odd characters are independent by the valuations at $p$ and $3$, and the two even characters by their conductors. The family is exactly $P(z)=\alpha(z)=0$, $A\ne0$ among primes split in $k$, of density $(1/2)(1/9)(2/3)=1/27$.

Write $d=\delta(z)$, $h=H_0(z)$ and $H=h_U(z)$ here. For $g\in G_k$ put $v=P(g)$ and $w=\alpha(g)$. The matrices give under $z\mapsto gzg^{-1}$
$$
\begin{aligned}
 L_r&\mapsto L_r+Aw,& t_s&\mapsto t_s-w,& K_r&\mapsto K_r-vd,\\
 h&\mapsto h-dw,& J_r&\mapsto J_r+vh+(K_r-vd)w,& H&\mapsto H .
\end{aligned}
$$
Thus $h-t_sd$ is unchanged, and $J_r+t_sK_r$ changes by $v(h-t_sd)$. The latter is invariant exactly where needed. Complex conjugation negates $d,h,H$ and fixes $t_s,K_r,J_r$. At the conjugate prime over $p$, $u,d_p$ both negate, leaving their product fixed.

The even primitive choices introduce no additional condition. The even characters supported on $3p$ are spanned by $a,\alpha$. Adding $q a+q'\alpha$ to $L$ or $J$ adds $qA$ to both its $r$ reading and its $A_T$, and zero at $\phi_p$. This uses $\operatorname{inv}_\lambda(x\cup a)/(2\epsilon)=A$. Changing $K$ compatibly with $K|_p=0$ adds $q a$, with $J$ then changed by $qL$ up to the preceding ambiguity. The second residual changes by $q(L_r+t_sA-nL_p-A_L)=0$.

Take lifts $g_P,g_\delta,g_\alpha,g_a$ dual to all four first characters. With $[g,h]=ghg^{-1}h^{-1}$,
$$
 [g_P,[g_\delta,g_\alpha]]
$$
adds one to $J$ alone, as its first matrix is $I+E_{14}$ and both size-three matrices are trivial. The extra upper-right entries of the chosen lifts cannot contribute to this double commutator. The commutators $[g_\delta,g_\alpha]$, $[g_P,g_\delta]$, $[g_P,g_\alpha]$ respectively shift $h,K_r,H$ by $1,-1,1$, leaving the other two and $L_r$ fixed. Any change in $J_r$ is removable by the central element. These actions by multiplication are bijections, so conditional on the first characters and any attained $L_r$, the four readings $h,K_r,J_r,H$ are independent uniform. In particular $H$ is independent of the tests. No distribution assumption about Selmer groups enters.

For fixed $s$ passage of both equalities has probability $1/9$, giving failure density $(1/27)(8/9)=8/243$. For both $s$ to pass, one must have $d=h=0$ because $t_1\ne t_2$. Then the two second equalities prescribe a unique $(K_r,J_r)$. The probability is $(1/3)(1/3)(1/9)=1/81$, using that $d$ is uniform in the family. Thus both pairs fail with probability $1-2/9+1/81=64/81$.

Finally (R12) gives the first pairing on $d_s$ up to its nonzero common factor as $sH+J_{\rm mov}$, with the same moving term $J_{\rm mov}=[b(z_P)]_{\mathfrak r}$ for both $s$. This term is distinct from $J_r$ above and requires no independence assumption. If $H\ne0$, at least one first pairing is nonzero, and then so is its reciprocal by (R8). That pair supplies two low ranks. When neither pair passes both equalities of (1), the other pair supplies at least one more low rank. The indicated joint set has density
$$
             \frac1{27}\frac{64}{81}\frac23=\frac{128}{6561}.
$$
Chebotarev applies to these sets by the conditional conjugacy invariance just proved. This argument reaches level five. It makes no assertion about a level-six test when $3$ is a noncube at $r$.
