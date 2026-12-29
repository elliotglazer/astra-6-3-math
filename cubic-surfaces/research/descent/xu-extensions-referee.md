> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Independent referee note on the two reciprocal-twist extensions

Working note, 26 December 2026. I read the 191-line reciprocity note and the 566-line tower note, including its new numerical example. I found no material gap in either stated exclusion density. These are exact densities of sufficient tests. They give lower bounds for the rank conclusions.

| Test | Prime family | Relative density | Absolute density |
|---|---|---:|---:|
| Reciprocity (4), either fixed $s$ | $r\equiv4,7\bmod9$, $p$ a cube mod $r$, $r$ a cube mod $p$ | $2/3$ | $2/81$ |
| Tower through (17), $s=2$ | $r\equiv31\bmod9p$, $p,3$ cubes mod $r$ | $8/9$ | $2/216513$ |
| Both stages with the modifications below, either fixed $s$ | The first row's family | $8/9$ | $8/243$ |

## Checks on the drafts

* In the reciprocity note the conductor-$r$ character at three may be nonzero. It is unramified and belongs to the depth-three line. The first-space bound is still attained. The normalized lift is zero through level two at three, so local comparison cancels the two last-digit differences there even against this character. At $r$, $\mu=-\theta A_s\bmod\theta^2$ gives **plus** $A_s\delta$ after conjugation. Both conjugate tame contributions have the same sign. The class group argument, unit ambiguity and odd/even independence in the ray-field proof work. The four-curve sufficient density $8/729$ follows as stated.
* The tower's simultaneous support of (8), sign projection in (9), derivatives in (12) and (15), and the local invariant table check out. At $p$ the additional digit follows from $(\psi-\bar\psi)/\theta^3\in\mathbf Z_3$. The matricial commutator shifts $J$ with the lower data fixed. The fourth-pairing test is necessary for simultaneous full lifting. The example $32158219$ separates the tests without proving prior fullness of both fourth spaces. I checked (21)–(22) and the substitution into (17), and ran the embedded verifier successfully. The level-six observation has no density consequence here.

## Why the tower extends to the broad family

Use the tower's notation, $n=3-s\in\{1,2\}$, $x=nP-Q$ and $A=a(\phi_r)=(r-1)/3\bmod3=\ell(r)\ne0$. Keep the same fixed cochains. The constants $A_L,A_J$ in (16) now depend on $A$ because $x_\lambda=-Q_\lambda$. Define
$$
 t=\frac{nL_p+A_L-L_r}{A},\qquad C_J=\frac{u}{n}d_p+nJ_p+A_J .
$$
The necessary conditions for simultaneous full $W_5$ are successively
$$
 H_0(\phi_r)=t\delta(\phi_r),\qquad J_r+tK_r=C_J. \tag{*}
$$

Indeed, (9) uses only $\alpha_\lambda=0$ and the torsion line. For a normalized source lift, $F_1|_r=tx$ as before. The $Z_L$ row now has entries $-nL_p,At+L_r,-A_L$, giving this $t$ before constructing $G_5$. At $r$, $F=\mu\kappa'$ with $\mu=\theta t\bmod\theta^2$. Therefore
$$
 G_4-\mu\kappa=\theta^3(H_0-t\delta)\bmod\theta^4.
$$
This last character is unramified. The first local point line has nonzero valuation, and no global correction repairs a nonzero difference by the same first-space argument. If the first equation holds then $G_4$ is Selmer. At $p$, (13) becomes $H_1(\phi_p)=(u/n)d_p$. At $r$, $P=\alpha=0$ kills every term of $Z_J$ except $-K\cup F_1+x\cup J$, regardless of $H_0,\delta$. The row is now $(u/n)d_p+nJ_p,-tK_r-J_r,A_J$. This proves the second equation. The cyclic-module rank argument in §10 needs no change.

To identify the first equation with reciprocity (4) even without any Selmer-lift assumption, use $Z_L$ twice, with $(x,F_1)=(P,h_U)$ and $(Q,h_z)$ in the reciprocity notation. For a rational 3-adic unit $v$,
$\operatorname{inv}_\lambda(a\cup\chi_v)/(2\epsilon)=\ell(v)$, by reciprocity on the generator $31$ of the unit classes. The first substitution gives $L_p=a(U)=2$. In the second, $h_z$ is unramified at the chosen prime over $r$ and its conjugate. This gives $L_r=a(z)+A_L$. Thus $t=-A_s$ and $H_0-t\delta$ reads $c\Omega_s$.

## Counting the tests

The four characters $P,\delta,\alpha,a$ are independent by parity and ramification. Over split primes of $k$ the broad family imposes $P=\alpha=0$, $a\ne0$, giving absolute density $1/27$. For a Frobenius element $z$ on this set write $d=\delta(z)$ and $h=H_0(z)$. Conjugation by $g\in G_k$ sends
$$
 (t,K,h,J+tK)\ \longmapsto\
 (t-\alpha(g),K-P(g)d,h-d\alpha(g),J+tK+P(g)(h-td)).
$$
Consequently the first test is invariant, and the second is invariant on the first test's zero set. Complex conjugation negates $h,d$ and preserves $t,K,J$. This conditional invariance is essential when $3$ is a noncube.

Take elements dual to the four characters. In the two matrix representations of the tower, $[g_\delta,g_\alpha]$ shifts $h$ by one fixing $K,L$ and all four first characters. Its commutator with $g_P$ shifts $J$ alone. Hence each stage passes on exactly one third of the previous set. This proves the last row of the table without assuming independence from the Selmer ranks.

For the two pairs jointly, $t_1-t_2\ne0$ since $L_p=2$. Both pairs passing requires $d=h=0$ and then unique $K,J$. The commutator $[g_P,g_\delta]$ varies $K$ while preserving $h,L$ and the first characters, with any change in $J$ correctable separately. Joint passage therefore has probability $1/81$, and both pairs fail with probability $64/81$. The digit $H$ from reciprocity (12) is independent via $[g_P,g_\alpha]$ in the additional Heisenberg representation for $h_U$, again allowing a central adjustment of $J$. Thus requiring both failures and $H\ne0$ guarantees at least three of the four ranks are at most one on a set of absolute density $128/6561$. I cross-checked the finite conjugation laws and counts for both residue classes and all choices of the constant terms over $\mathbf F_3$.

The broad extension above is a further deduction for review. It does not carry the tower's level-six normalization to primes with $\delta|_r\ne0$, and it does not produce a point on a prescribed specialization.
