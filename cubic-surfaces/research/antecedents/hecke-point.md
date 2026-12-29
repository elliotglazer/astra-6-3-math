> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Balanced Hecke descent on the eight-sheeted pencil

Proof for audit, 28 December 2026. The notation for the pencil and its marked class is from [§20 of conductor_three.md](conductor_three.md). Sections below give the field calculation, the Gersten argument, the boundary calculation and the input from the Prym. The unramified-norm calculation in §§1–2 is independent of the application.

**Target statement, open at (3).** Let $k$ be a number field containing $\mu_3$, $X/k$ a smooth cubic surface, and use an ordinary pencil of planes as in §20. Thus the base line intersects $X$ in three distinct points off its lines and the twelve singular members are irreducible nodal cubics. Let $A$ be the anti-invariant Prym of the nonzero Jacobian three-torsion cover $D\to B=\mathbf P^1$, $U$ its skew Hecke operator with $U^2=-3$, $h=(U-1)/2$, and $j\eta\in H^1(k,A[U])$ the mark (53). For the twist of $A$ with descent by $h^{\chi}$, where $\chi$ is any cubic character of $k$, suppose that the same mark, under the natural identification of the first kernels, is in the actual $U$-Kummer image. Then $X$ has a zero-cycle of degree prime to three. In particular for a surface from $\mathbf Q$ and $[k:\mathbf Q]$ prime to three, [Alexeev–Schreieder, Theorem 1.2](https://arxiv.org/pdf/2609.15930#page=2) gives a rational point. No assumption about adelic points is used in this implication.

Throughout we work over $\mathbf Z_{(3)}$ for divisors, functions (written additively after tensoring), intersection degrees and cycle classes. For functions in symbols, residues and Gersten groups we reduce modulo three. All denominators used below are powers of two. For a cubic twist one may use $h$ as a localized isogeny operator, or realize it integrally as explained at the end. The zero character case follows from §20, or one can take $L/k$ any cyclic cubic in that case and use the untwisted Euler argument over $k$.

## 1. The balanced equations

Let $S=\operatorname{Bl}_{X\cap L_{\rm base}}X$ be the pencil surface, and $Y=S\times_B D$. It is normal. The only singular points are over the nodes with ramification three on the base, with local equation $xy=w^3$. The projection $Y\to S$ is finite. On functions and Weil divisors use the anti-part for $\iota:T\mapsto-T$, the covering involution on labels. The correspondence $U$ uses pullback by the second map and pushforward by the first on the normalized correspondence of pairs $(T,S')$ satisfying $e_3(T,S')=\zeta_3$. One may use finite normal base changes of the pencil for these operations, with Weil pullback at codimension one given by ramification indices. On anti-functions and anti-divisors
\[
              U^\dagger=-U,\qquad U^2=-3,\qquad h^2+h+1=0,\qquad h^\dagger=h^{-1}.
\]
The square is the fibrewise count of §20.2 over the smooth open, valid also on functions of the total space by field norms. For divisors the identities follow directly by taking valuations of functions: one may prescribe arbitrary finite valuation data at primes above any given prime of $S$ by weak approximation, and anti-project. This also verifies compatibility with principal divisors. The transpose is the adjoint by the projection formula.

Write $L/k$ for the cyclic cubic field of the nonzero twist, $s$ the generator with $\chi(s)=1$ acting on the $L$-defined objects, and $t=hs$. In particular $s$ commutes with $h$ and $t^3=1$. The balanced input is an anti Weil divisor $P$ over $L$ on $Y$, horizontal, with
\[
             tP-P=\operatorname{div}(m),\qquad
             sP-P=\operatorname{div}(\psi)+V,                      \tag{1}
\]
where $m,\psi$ are anti functions over $L$ and $V$ is vertical. The generic fibre class of $P$ on the plane over $L(D)$ is $2T$. Put
\[
  \phi=m-h\psi,\quad u=h-1,\quad c=(1+s+s^2)\psi,\quad
  d=(s-1)\phi-u\psi,\quad N_t=1+t+t^2 .
\]
Then
\[
   \operatorname{div}(\phi)=uP+hV,\quad
   \operatorname{div}(c)=-(1+s+s^2)V,\quad
   \operatorname{div}(d)=(t-1)V,\quad N_t m=0 .                      \tag{2}
\]
Indeed the last function is constant by (1), hence zero in additive notation by anti-invariance. Both $c,d$ come from functions on $D$, since their generic fibre divisors are zero. In (1)–(2) the equations are on the normal model, before any exceptional components are introduced.

## 2. The symbol calculation

Write $R=K_2^M(\bar k(S))/3$. Define the alternating pairing
\[
 [x,y]=\operatorname{Cor}_{\bar k(Y)/\bar k(S)}\{x,y\}\in R.
\]
By the projection formula, $h$ has adjoint $h^{-1}$ for this pairing. Simultaneous application of $s$ to the two entries applies $s$ to the result. All symbols below are taken on $L$-defined functions and hence belong to $R^{G_L}$. Work first in the coinvariants $R^{G_L}/(s-1)R^{G_L}$, where $s$ has adjoint $s^{-1}$ as well. Products of two vertical functions vanish in $R$ by Tsen over $\bar k(D)$ and the norm-residue description of $K_2/3$.

**Missing step.** Show that there is $w\in R^{G_L}$ such that
\[
                             [m,tm]=(s-1)w .                       \tag{3}
\]
For a partial reduction put $N=1+s+s^2$, $a=s+h$ and $b=s-s^2+u(1+s)$. The first step is
\[
             [m,tm]\equiv [\phi,a\phi]+[\psi,a\psi]+[\psi,b\phi]
                            \pmod{(s-1)R^{G_L}} .                  \tag{4}
\]
Indeed $u^2=0$ and $u^\dagger=-u$ modulo three. Expanding $m=\phi+h\psi$ gives the two diagonal terms with $t$ in place of $a$, and the mixed term $[\psi,(s-hs^2)\phi]$. Since $t-a=u(s-1)-1$, the diagonal differences are $\frac12[x,uNx]$ by alternation. The mixed difference is $-[\psi,uN\phi]$. Thus the whole difference is
$\frac12[\phi-\psi,uN(\phi-\psi)]$. Now $uN(\phi+\psi)=uN_t m=0$. The displayed difference becomes $2[\psi,uN\psi]$. This is zero since
\[
    [\psi,uN\psi]=-[u\psi,c]= -[(s-1)\phi-d,c]=0.
\]
Here $sc=c$, and $[d,c]=0$ is the vertical-vertical assertion. This proves (4).

**Caution.** The right side of (4) need not vanish in $R$ itself. One cannot further move $s$ across a single residue while treating the residue as fixed. That movement shifts the underlying prime and hence only gives another coinvariant calculation. A countercheck suggested independently by the author of exchange_deep.md is to vary $P$ by a principal divisor of $r$, sending $\phi,\psi$ to $\phi+u r,\psi+(s-1)r$. The quadratic change for a local valuation and angular tuple concentrated in one anti direction includes the contribution $[(s-1)r,s(s-1)r]$. Its individual residue need not vanish, even though the whole quadratic change dies in coinvariants. In fact for a perturbation by $(t-1)r$ of $m$, the quadratic change in $[m,tm]$ is zero modulo coinvariants by $t^3=1$ and $t^\dagger=t^{-1}$. What is required in (3) is a primitive invariant under $G_L$. Over $\bar k$ one can change origin using a surface line, but the cochains in that change are not generally $G_L$-invariant.

## 3. The balanced input from a genuine twisted mark

The operator $h$ is integral even before localization, as pointed out by the author of opposite_selmer.md. For $\pi:D\to D_+$, the three partners of $T$ pick exactly one point above each other pair of the fibre over $B$. Thus $U\pi^*=-\pi^*$ on the Jacobian since the full fibre factors through $\operatorname{Jac} B=0$. Every geometric two-torsion point of $A$ is fixed by $\iota$, hence descends by rescaling a linearization by a square root. Consequently $U-1$ kills $A[2]$ and factors through two.

On the geometric resolution $\widetilde Y$ take for origin $O$ any pencil basepoint section and write $M=(O+T)-(O-T)$. Its Galois coboundary in the Picard group of the resolution is the pullback of $\pm 2j\eta$ by §20.3 of conductor_three.md. On normal $Y$ we have $hM=M$ in $\operatorname{Cl}(\bar Y)_{(3)}$. Indeed this holds on the generic fibre since the sum of the three partners is zero. Every vertical Weil divisor on the normal surface is a sum of fibres. Restrict the difference to $O$. All the summands of $U M$ avoid $O$ just as $M$ does. At a node nonzero torsion specializes either to nonidentity cube roots in the smooth group or to the node in the normal model. Thus the base difference is trivial.

If the twisted mark is genuine choose $Q\in A(\bar k)$ with $h^{\chi(g)}gQ-Q=\mp2j(\eta_g)$ cancelling the coboundary of $M$. Via pullback from $D$ the class $M+Q$ on $\widetilde Y$ is $G_L$-invariant, and its class on $\bar Y$ is $t$-invariant since $h$ fixes $j(\eta_g)$.

The invariant class on the resolution over $L$ is represented by an actual line bundle after inverting two. The descent obstruction lies in $\operatorname{Br}(L)$ and $\iota$ negates the class but fixes constants. Choose a representative of twice the class as a difference of two general sufficiently ample divisors. Divide by two and project by $(1-\iota)/2$. Call the resulting divisor on $\widetilde Y$ and its Weil pushdown to $Y$ by the name $P$. It may be taken horizontal by incidence dimension. For the first equation of (1) use descent of rational principal divisors. For the second use the same fact over the generic fibre, then take the remaining vertical part. Functions may be anti-projected.

## 4. Intersection degree and the Gersten chain

Let $P_i=t^iP,\ m_i=t^im$ with indices modulo three. Use the strict transforms of the indicated Weil divisors on the resolution. Write $\operatorname{tr}$ for pushforward to $S$. Form
\[
                   z=\operatorname{tr}(P_0\cdot P_1),\qquad
                   J=\operatorname{tr}\big(m_2|_{P_1}\big).
                                                                    \tag{5}
\]
For $J$ take restriction componentwise with the indicated coefficients, then norm to the underlying curves of $S$, modulo cubes. Horizontal components in distinct $P_i$ do not coincide, since the three conjugate coefficient choices can be varied independently over $\bar k$. We claim
\[
                \deg z=8,\qquad
                \operatorname{div}J=(1-s)z,\qquad
                NJ=\partial [m,tm].                               \tag{6}
\]
The last assertion uses the convention $\partial\{a,b\}=(-1)^{v(a)v(b)}a^{v(b)}b^{-v(a)}$. By $h^\dagger h=1$ simultaneous transport of the entries of $J$ by $t$ applies $s$ after trace, by the projection formula at the generic points of the horizontal curves. Thus $NJ$ traces the three terms $m_2|_{P_1}$, $m_0|_{P_2}$ and $m_1|_{P_0}$. These are the tame symbols by $\operatorname{div}m_i=P_{i+1}-P_i$ and $m_0+m_1+m_2=0$. Vertically all the $m_i$ have order zero on the normal model. Norm compatibility proves the last equality.

### 4.1. Multidegrees and nodes

Each of the twelve nodes has two unramified labels and two ramification-three labels on $D$. At a ramified label the resolved fibre is $I_3$ with identity component $C_0$ and exceptional components $C_1,C_2$. Label the latter so that $O+T$ meets $C_1$. Then the multidegrees of $P_0$ are $(0,1,-1)$. Indeed the nonfixed torsion labels are the Tate parameters $\zeta^i q^{1/3},\zeta^i q^{2/3}$, specializing to opposite nonidentity components for opposite signs. Equivalently the identity group has only three geometric points killed by three and the unramified labels already give the two nonzero elements. Specialization to the smooth group is injective on torsion in residue characteristic zero.

The strict transforms of $P_1,P_2$ have multidegrees $-\tfrac12(0,1,-1)$. The partners of a nonfixed label are one fixed label and two labels from opposite triples. A horizontal branch from the fixed label avoids the node. The other two contributions cancel in multidegree, because their local maps after cubic ramification differ by deck transformations and label negation. In parameters $xy=w^3$ the deck transformations preserve both exceptional components, whereas anti-invariance gives the minus sign. Thus $U$ gives zero multidegree. Both $h=(-1+U)/2$ and $h^2=(-1-U)/2$ give the stated result.

Write $Q_*=\sum_{I_3}(C_1-C_2)/2$. Since $\operatorname{div}m_0=P_1-P_0$ on the normal model, the only corrections on the resolution are exceptional. Using the component squares $-2$ and mutual intersection one gives
\[
      P_1-P_0\sim Q_*,\qquad
      \operatorname{div}_{\widetilde Y}m_2=P_0-P_2+Q_* .           \tag{7}
\]
Now $3M$ is vertical up to linear equivalence. Its degrees give $3M\sim -2Q_*$ up to whole fibres, so $P_0^2=M^2=-2\cdot24/3=-16$ since $P_0\cdot Q_*=24$. By (7) we get $\deg z=-16+24=8$.

By (7),
\[
     \operatorname{div} J=z-\operatorname{tr}(P_1\cdot P_2)
                               +\operatorname{tr}(Q_*\cdot P_1).
\]
Off the nodal fibres the middle trace equals $s z$ by $h^\dagger h=1$. On each nodal fibre the last term at the node is $-1/2$ from each of the two ramified labels. For the middle trace there are unavoidable intersections at the two **unramified** labels. At such a label both $U sP$ and $U s^2P$ are pushed from a ramified orbit. In $xy=w^3$ the map to the unramified model is $(x,y,w)\mapsto(x,y)$ with base parameter $xy$. A branch transverse to $C_1$ at a general point maps to $y=a x^2+\cdots$ or the analogous expression with axes exchanged. A branch at $C_2$ has the opposite tangent. This follows in the central blowup chart $x=wX$, $y=wY$, $XY=w$. For distinct generic leading coefficients the same-component intersection length is two and the opposite-component length is one. Signed branch counts are $1,-1$ up to a common sign for the label, the same for both coefficient conjugates. Thus the two pushed $U$-terms have total local intersection $2+2-1-1=2$. Their factors $1/2,-1/2$ give a contribution $-1/2$ from each unramified label. The trace $z$ has no forced node contribution since $P_0$ avoids the unramified node. This gives the required cancellation, also checked by the author of twist_point_seed.md.

For the remaining avoidance conditions take the ample representatives transverse to components, missing their intersections and the singular points of the resolved fibres. At the finitely many bad fibres require disjoint intersection sets between distinct coefficient conjugates under the label correspondences, except the forced contracted branches just counted. The leading coefficients vary nontrivially along the exceptional curves. For example in the chart above $y=x^2/X^3$ where $X$ is a unit. Thus the conditions of distinct leading coefficients are also nonempty opens, by restriction of sufficiently ample systems. Over $L$ use the Weil restriction to $k$ of affine coefficient spaces. The three conjugate coefficient choices become independent over $\bar k$, so the nonempty open contains a $k$-point.

### 4.2. Concluding from (3)

If (3) holds, the tuple $(s-1)J-\partial w$ is invariant. It is fixed by $G_L$ and application of $s-1$ gives zero since $(s-1)^2=N$ modulo three. Its divisor modulo three is $-Nz$. Apply the degree test (2) of [exchange_deep.md](../alternative-endpoints/exchange_deep.md) on the blowup $S$. To recall the argument, on a negative input every closed point of $S$ has degree divisible by three. For a geometric curve orbit choose an invariant integral lift $W$ on its normalization of the divisor modulo three of the corresponding function $f$ over the definition field of the component. Write $W-\operatorname{div}f=3D_0$. Then $[D_0]$ is invariant since $f$ is invariant modulo cubes. Its descent obstruction is killed by three. If the orbit has degree prime to three then the genus is one modulo three by the canonical divisor and the assumed index. If also $\deg D_0$ is prime to three, after a possible sign and a large power congruent to one modulo three the space of sections has dimension prime to three by Riemann–Roch. Determinant descent kills the obstruction, giving an actual divisor of degree prime to three, a contradiction. Hence $9\mid\deg W$ in this case. For the other orbits the transferred degree is already divisible by nine since $\deg W$ is divisible by three. Push down and sum. The difference from $-Nz$ is three times a rational cycle whose degree is divisible by three before multiplication. Clearing powers of two gives $9\mid\deg Nz$, impossible since $\deg Nz=24$.

This proves the implication conditional on (3). Neither the projective descent of §3 nor the local calculation of §4 supplies the primitive in (3).
