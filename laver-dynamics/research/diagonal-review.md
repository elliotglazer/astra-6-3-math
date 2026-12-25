# Reviewing the carry, next bit and backward products

20 December 2026 · Edited extracts of three AI-assisted author checks of [Column fifteen, version 0.1.0](https://github.com/cameronfreer/astra-6-3-math/blob/3dd7073fb8ad3906026628acec1450526e0a7c82/laver-dynamics/manuscript/laver-fifteen.tex). Line numbers refer to that file. The initials A, T and F denote the three companions in the [audit](../verification/DIAGONAL.md). These notes use the paper's notation. The reviewers checked different steps with earlier lemmas as inputs. The checks share sources and computational routines and provide no independent referee report.

The revision adopts the shorter width-one argument in the second note and expands the last calculation in the third. The subsequent [Lean proof](../formal/Midpoint.lean) checks the passage from one lifted entry and the old period to the full doubled row.

## F18 — one level with arbitrary higher bits

**Verdict.** I found no invalid lift or cap inference in F18 (F §8, lines 973–1106), conditional on the finite inputs in §§2, 5–7. The hypothesis about the entire old prefix is used in the proof. The conclusion concerns the low lift of $A$. The two descents bound ranks of both lifts of the auxiliary labels, without determining which lift a product chooses. The argument accommodates $t=pw$, $t=T$, and $w=1$ with its extra rank hypothesis.

### Checks and suggested clarifications

1. **Old fill.** Divisibility and size give $D'\le 2^t-2^{pw}$, even for the highest possible block. At $l+w$ the row is $E_l$ of rank $w$ by translation and the zero count. Write $q_i=2^{R_t(Y_i)}$. The least residue of $A+1$ modulo $q_i$ is congruent to $E_w$ modulo $2^w$, so it lies in $[E_w,q_i-1]$. Thus comparison really is within the first period. Both products in the displayed inequality project to the same residue at $pw$, and lie strictly between $D'$ and $D'+2^{pw}$. Equality follows. From $Y_i+1=H+2^l$ to $Y_{i+1}=H+2^l E_w$ there are exactly $E_w$ positive multiples of $2^l$, counting endpoints. This proves the fill with no sparsity condition on the high bits.

2. **Precision in descent.** For any lift $C'$, projection gives $J_{C'}(\beta )\ge J_C(\beta )$ as ordinary integers. The value $J_b(\beta )=u$ must be visible below its certifying cap. In the outer descent $u=p<T$, and in the inner descent $u=w<pw$. Both outputs persist at $t+1$. The product only has to be known modulo $2^t$, because either lift of its value has the required rank bound. This remains valid when the old inequality is saturated.

3. **Outer descent.** Since $r=R_t(A)\le t\le T$, the long bound applies to $i\le g$. In the equality case $R_r(i)=p$, monotonicity and the same bound imply $R_T(i)=p$, as required by F16. For $w\ge p$, the $r$ visible hits start at zero and have gaps at least $w$, giving $(r-1)w<t$. The geometric inequality in the *proof* of the single-product corollary uses only $J_g(0)=1,J_g(1)=p$, hence excludes $i=g$ without the diagonal. For $w=1$ use the stated rank assumption. The exact hit $J_{U_w}(p)=pw$ follows by projection from repetition at $wp^2>pw$ (the identity for $w=1$). The weaker $J_A(p)\ge pw$ would not suffice in that position. Strictness $z<P$ prevents invoking an unproved bound on $Y_P$.

4. **Inner descent.** Since $R_t(Y)\le pw$, equality of arguments at $pw$ suffices inside $L_Y$. Projection to $l+w$ gives $J_Y(w)\ge l+w$. For either lift of $V_x$, adding $E_l$ produces a lift of $C_x$, with no carry beyond the cleared low bits. Thus insertion with $w\mid l$ applies separately to both lifts when $l>0$. If $l=0$ the labels coincide.

5. **Exceptional digit.** In the strict-rank case $J_i(p-1)\ge r$, so $J_Y(w(p-1))=t$. At $pw=ap^2$, interpolation gives $J_x(a(p-1))=w(p-1)$, below the cap. Hence $J_{C_x}(w-1)=t$ and one rank increment is harmless. In the equality case project the strict transition from $T$ to $p^2$ **before** repeating by $a$. This keeps the hit $p<p^2$ exact. The products $x*b=F_w(b')$ and $A*b'=D'+F_w(b')$ need only agree modulo $2^{pw}$ inside $L_Y$. The resulting target $Y_{z'}$ is covered by the completed outer descent. No ordering of the exceptional target relative to the inner digit is needed.

6. **Low lifts.** At $t+1$, the rank bound on $V_x$ removes $H$ from the argument, and insertion gives the next integer entry. All prescribed entries are below $2^t$. When $w=1$, $E_w=1$ and the fill consists solely of the successor. The outer bound removes $D'$ from $A+1$, completing ordinary recursion. At no point is a long bound through $T+1$ assumed.

### Dependency boundary

F16 uses the finite short-row certificate, exclusions and products, including exact short hits checked above $p$. In F17 the shifted jump uses displacement $e-p$ divisible by $p$, relative valuation $p-1$, and $pe\le T$. In the wide repetition argument each square factor $d=p^f$ receives at most $p^{r+2}\le d^2$ input bits because $r<f$. T6 is used after projection to $d^3$, where its high correction disappears. T7 then interpolates on the indicated source. These inputs do not require a hit of $g$ at $T$. I found no invocation of I3 or of the conditional upstream endpoint theorem in this chain. This is a local mathematical review, conditional on those finite results and their certificates. It does not independently certify all of A, T, or the numerical scans.

## F19 — the next bit of the diagonal

**Verdict.** The midpoint and next-bit deduction follows from the finite carry lemma F18 and its stated inputs. No step needs an I3 hypothesis. The earlier numerical and imported lemmas require their own checks.

### Which cap gives the hit?

Write $J^c$ for computation at cap $c$. In the induction on the diagonal (F lines 1107–1150), let $p^{h-1}=u<t\le p^h$. The visible blocks give $R_t(g)=h$. In particular at $t=T$, $J^T_g(p)=T$ follows from the period alone and does **not** distinguish a hit from saturation. For the induction step put $Z=g*2^{h-1}$ in $A_{t+1}$. Projection fixes $v(Z)=u$. Left distributivity with $J^{t+1}_{2^{h-1}}(h-1)=h$ gives
$$
J^{t+1}_Z(u)=J^{t+1}_g(h).
$$
For $t<p^h$, the geometric lower bound saturates at $t+1$, so the successor rule forces $Z=2^{t+1}-2^u$ and the rank remains $h$. The low prefix before $2^{h-1}$ and strict increase then extend exactly the last visible block.

For $t=p^h$, the extra column in the safe prefix is essential. It gives the **integer** $Z=2^t-2^u$. The first zero bit of $Z$ at or above $u$ is now $t$, strictly below the new cap. Thus $J^{t+1}_g(h)=t$, whence $g*2^h=2^t$ and the new period is $2^{h+1}$. The column $2^{h-1}$ tests the lift, whereas $2^h$ is the midpoint of the doubled period. Strict increase **up to that midpoint** puts every column $1,\ldots,2^h-1$ below $2^t$, even those beyond the safe prefix. All remaining nonzero columns in the period are above it. Projection and old periodicity now give the asserted low and high representatives, including the zero residue at the midpoint. This applies verbatim to $h=p$, $t=T$. The hit is for the low lift of $g$ only.

### Why the safe prefix survives at T+1

In F lines 1115–1136 and 1168–1181 take $j\le 2^{p-1}$, $r=j-1$. The base $j=1$ is immediate. For odd $r$ put $s=v_2(j)$, $w=p^s$, $D'=\Pi(r-E_s)$. Then $1\le s\le p-1$, $pw\le T$, and $2^{pw}\mid D'$. At $j=2^{p-1}$ one has $pw=T$ and $D'=0$, allowed in F18. At the old cap $A=\Pi(r)=D'+U_w$ has $A*P=\Pi(j)=D'+F_w(P)<2^T$ by recursion. Its period is at least $2^p$ by projection to $pw$. All entries through $P$ lie strictly above $D'$ and below $D'+2^{pw}$ by increase. Projection therefore fixes each entry to $D'+F_w(i)$, giving exactly the F18 hypothesis.

For even $r>0$, $D'=\Pi(r)$ is divisible by $M$. The consecutive prefix $D'*i=D'+i$ through $P$ uses the long bound only at $T$. Each intervening row $D'+i$, $1\le i<P$, has rank at most $p$, so acts on $D'+1$ as on $1$. F18 with $w=1$ carries the prefix to $T+1$. The manuscript's rank estimate via the one-point criterion suffices, but the following shorter proof removes that dependency. Since $0<r<2^p$, counting zero bits gives $R_p(r)\le p-1$, so $J^T_r(p-1)\ge p$. By the old diagonal,
$$
J^T_{D'}(T/p)=J^T_{g*r}(J^T_g(p-1))
 =J^T_g(J^T_r(p-1))=T.
$$
This is exactly $R_T(D')\le T/p$. It uses saturation alone.

### Dependency checks

F18 uses F16 transitions at $T$ and F17 transitions at $pw$. Their hit outputs $p$ and $w$ are strictly below the respective certification caps, so they persist at $T+1$. The separate identity $J^{T+1}_{U_w}(p)=pw$ is supplied by full repetition through $wp^2>pw$, even at $pw=T$. Projection only to $pw$ would be insufficient. The arbitrary-high-bit rank bounds of A §3 enter the old-level proof, with no extension of the unshifted long estimate to $T+1$. In particular the first descent excludes $i=g$ using the geometric **lower bound** and $R_T(A)\le T/p$, so there is no circular assumption of the hit.

The upstream theorem 'finite_table_reading_of_I3' is explicitly conditional. F19 does not invoke it. The argument uses finite projections, the finite descents, rank bounds and repetition. The Lean theorem 'g23' in NextBit.lean takes the exact next-bit equality as an input and supplies no independent proof of F19. F20's claims about which lifts of products occur are downstream.

## F20 — backward transport of products

I found no counterexample or missing implication in F20 (laver-fifteen.tex, lines 1197–1324), conditional on the earlier finite results. Two details worth spelling out are the strengthened rank estimate at the width-four endpoint and the last use of reduction in row 13.

**Starting the descent.** At cap T+1 the needed new input is the exact hit J_g(p)=T from F19. The old cap only gives saturation. The successor identity gives J_Q(4)=J_g(J_Q(2))=T, so Q has rank five. Columns 12 and 13 of rows X and 12 are within the first period already at T. A low column 13 forces column 12 low by monotonicity. For X this would identify Q\*(X+1) with Q\*1, impossible since v(X)=4. For 12 it would give the just-excluded low X\*13. Thus both products at column 13 are the upper lift of g. Its rank is p, so LD at input 4 with multiplier 13 bounds the new ranks of X and 12 by p. Both lifts of X are now bounded, which suffices for 13\*14 to bound the rank of 13 by 16 without yet knowing its lift.

**Order of the endpoint checks.** For a consecutive prefix, the old row S+i equals S∘i and the product with b is S+z because R_T(S)=p. Interior z have both new ranks at most d+1. For a repetition prefix, descend on i, using Z_i=A∘i=Y_i∘U_d. Bounds on both lifts of Y_z give the bound d on both lifts of Z_i by (descent). For either lift Y′, the composite Y′∘U_d therefore sends d to the new cap, so J_Y′(d²) is the cap. In the inner descent C_{U_d}=Z_i supplies the base, and each smaller digit uses a transition at d² when its old composite rank is d. The hypothesis R_T(Y_i)≤d² makes that precision sufficient. Insertion gives the needed step even for the last V_{U_d}, with the zero-shift case following directly from the rank bound.

The endpoints in order are X for H, H for W, W for c, c for 14, then Q for X. After the first two prefixes, multiplier 14 at input 16 bounds the ranks of H and W by p. For the next two, the sole transition ending at 14 is 13\*1 with β=2. The ordinary estimate 16 would be insufficient for the endpoint rank p. The actual estimate is J_S(J_13(2))=J_S(16)=256 for S=c and 14, respectively. Between these two applications LD with c\*14=W at input 16 bounds the rank of c by p. Upper lifts always retain their old ranks. The final endpoint Q has rank five, below J_X(4)=p.

**Recovering the low products.** From 13\*2=c and 13\*3=W, transport 3\*3=12 and 12\*2=14 from level 16 to get 13\*12=H and 13\*14=X. Then 13\*13=H+14. Transport 1\*2=12 from level p by row 12 to get 12\*12=13\*(13\*13)=13\*(H+14)=13\*14=X, since 2^16 divides H and the rank of 13 is at most 16. Consequently 11\*3=X\*12=Q and LD gives J_11(3)=J_Q(4)=T.

**Checks and limits.** I recomputed the rank-d transition candidates at (d,cap)=(4,16),(4,256),(16,256) using the supplied table and square_product routines, checking all interior rank bounds and the prefix endpoint restrictions. There are 6, 7 and 13 relevant digits respectively. I also checked the three small transport products. This reuses the supplied arithmetic implementation. The argument uses finite LD, projection, rank, insertion, the old prefixes and finite action values, plus F19. I found no invocation of I3 or of finite_table_reading_of_I3 in this step. This local review does not independently establish the full earlier diagonal induction or verify the external source proofs.
