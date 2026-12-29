> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Lifting Fourier divisibility from a smaller layer

29 December UTC. Conditional algebra for the delayed inert probe of xu_reciprocity. Write $O=\mathbf Z_3[\zeta_3]$, $v_\lambda(3)=2$, $D=g-1$, $D_a=(1+D)^{3^a}-1$, $t=3^s$, $u=3^{s-v}$, $j=s+c$ with $v\ge2$ and $s$ sufficiently large. Put $R=O[[D]]$ and $N_{j/s}=D_j/D_s$. The letters $c,v$ here are positive integer parameters. No limit transition is used in the ideal calculation.

## 1. Integral cancellation of the high norm

For any ideal $I$ of $R$ of finite colength, suppose
$$
            D^d(I:\lambda)\subset I,\qquad 3d\le 3^s,\quad 1\le d.
$$
Then
$$
                  (I:N_{j/s})=(I:3^c).                         \tag{1}
$$
In fact write $L=R/I$ and let $b(w)$ be the least nonnegative integer with $\lambda^{b(w)} w=0$. Multiplication by $D^d$ lowers every positive $b$ by at least one because it kills $L[\lambda]$. Every $D_a$ with $a\ge s$ lowers $b(w)$ by at least three, down to zero. For $D_s$, the leading term $D^t$ does so. For $0<i<t$ one has $v_3\binom ti=s-v_3(i)$, as $\binom{t-1}{i-1}$ is a unit. Terms with coefficient divisible by nine already lower by four. For coefficient valuation one we have $i\ge t/3\ge d$. The higher $D_a$ are multiples of $D_s$.

Each factor $D_{a+1}/D_a=3+3D_a+D_a^2$ takes an element of length $b$ to one of length exactly $\max(0,b-2)$. Indeed $3w$ has this length and both error terms have strictly smaller length whenever it is positive. Iterating gives (1). In particular one need not expand a normalized group-ring norm with unbounded denominators.

## 2. Application to the active cyclic lattice

Use the invariant-plus-high Fourier lattice of [xu_reciprocity §83](xu_reciprocity.md) at levels $s,j$, using the same low cut $\ell_0<s$. Assume the high multiplicity-one and saturation hypotheses there, a common reading on the upper lattice and its restriction on the lower lattice, a unit on the old marked point and nonzero Fourier projections on all the retained rational components. Denote by $I_a\subset R$ the preimage of its Fourier image after dividing by $P_{\rm low}=D_{\ell_0}/D$. Then $N_{j/s}I_s\subset I_j$, since the readings of a lower point on all $3^j$ conjugates repeat in identical blocks of length $3^s$. The killed relation $D D_s/D_{\ell_0}$ maps to $D D_j/D_{\ell_0}$.

Assume on the upper lattice that every invariant in $D^d(\mathcal J_j/\lambda)$ is a multiple of the marked reduction. If $\lambda f\in I_j$, the associated residual vector has identically zero Fourier reading. This kernel is stable, and its intersection with the marked line is zero since the divided polynomial of the mark reduces to a unit times the last surviving power of $D$. Hence $D^d$ kills that vector by nilpotence. It follows $D^d\lambda f\in\lambda I_j+(D D_j/D_{\ell_0})$. The coefficient of the last relation is divisible by $\lambda$ on reduction in the power series ring, so $D^d f\in I_j$. This proves the hypothesis of (1). For the intended delayed slot $d=u+1$ suffices and $3d\le t$.

At level $s$ assume the ordinary one-socle assertion of §83 holds, with $r_s=2(s-\ell_0)$. By that section $\lambda^{r_s-1-i}D^i\in I_s$ for $0\le i\le r_s-1$. Equation (1) gives
$$
        \lambda^{2(j-\ell_0)-1-i}D^i\in I_j
                    \qquad (0\le i\le 2(s-\ell_0)-1).           \tag{2}
$$
This is the exact polynomial for every active mask. After restoring $P_{\rm low}$ and a common unit it has constant value $3^j/\lambda$ at $i=0$, and coefficient divisibility $2c$ even at the final index. Choosing $c$ sufficiently large in advance permits any prescribed fixed precision. Choosing $v$ sufficiently larger than $\ell_0$ leaves arbitrarily many fixed extra powers beyond $2(s-v)$. All hypotheses concerning the local first conditions, one-socle assertions, realization and transfer of the active lattices are separate.

## 3. Delayed probes after the relative norm

Read [xu_reciprocity §104](xu_reciprocity.md). Let $B_s\subset B_j$ be the ordinary torsion-split point groups at the two levels, and $B^0=\ker N$. If the identical dual reading is used on both, the transferred high vectors with divided-polynomial index $i$ have
$$
 N_{j/s}Y_{i,j}=3^c Y_{i,s}.
$$
This is direct on the primitive coordinates. Thus $Y_{i,j}-Y_{i,s}$ has primary reduction killed by $3^c$ at the delayed places, since the relative Galois group there acts by inertia. At growing local lengths this permits replacing $Y_{i,j}$ by $Y_{i,s}$ in every fixed-precision primary reading, including for varying $i$ through $r_s-1$ when (2) applies.

There is a useful way to prescribe the lower detector before the delayed pairs are chosen. Let $C'$ be the 3-primary Weil–Châtelet classes locally zero off the original total supports. A strict Selmer test of length $h=b+2$ as in [exchange_split §58](../alternative-endpoints/exchange_split.md) gives a functional on $\Sha[3^\infty]$ annihilating its intersection with $\lambda^h C'$ by the global-division formula. Extend to $C'/\lambda^h C'$. Pull back to $C_s=B_s^0/DB_s$, lift as $Q_s$ modulo $\lambda^h$, set $\ell_s=Q_s D/\lambda^h$. For the enlarged support the new $C_j$ has $\lambda^{2c}C_j\subset C'$ since the delayed inertia order is $3^c$ and unramified local WC at good primes vanishes. Extend the original functional from $C'$ to $C'+C_j$ by divisibility, now with denominator at most $\lambda^{h+2c}$. This gives $Q_j$ modulo that denominator restricting to $\lambda^{2c}Q_s$ (up to common sign) on $B_s^0$. By saturation choose lifts agreeing there integrally. Consequently $\ell_j|_{B_s}=\ell_s$. The old restriction is sufficient even though $Q_j$ itself need not be determined on all the old free points.

One may combine finitely many probes with different Kummer rows to get a scalar test of a leading genuine companion. If the rows are those of elements in $G_{L_s}$ acting trivially on the linear field and fixed first tests, and a central $\zeta I$ exists in the latter joint image, the annihilator on $B_s\otimes E/O$ is killed by $\lambda$ by the central scalar argument, so only the first digit is an issue. See xu_reciprocity's separate arithmetic work.

**Obstruction 06:22 UTC.** A tempting choice is a linear combination of Kummer rows realizing $Q_s$, detecting $R$. If only one representative above the base were needed, $Q_s(g^l D^aY_{r_s-1,s})=\lambda^h\ell_s(g^l D^{a-1}Y_{r_s-1,s})$ for $a\ge1$ would vanish away from the support of the Fourier polynomial. But $F=I_0^u\delta$ raises to $F^m$ for the actual residue-field Kummer, $m=3^v$, and the sum of conjugates at spacing $u$ covers the whole group. In particular $S_{m,u}D^{u-1}\equiv D^{t-1}\bmod\lambda$, $S_{m,u}=\sum_{k<m}g^{ku}$. Equivalently at fixed $i$ the actual scalar reading is $mQ_s(Y_{i,s})$ up to growing precision, since all $\ell_s$ readings on these early vectors tend to zero uniformly. For $i=1$ this is exactly the order required by the possible surviving $R$-direction after its prescribed division. Thus these probes alone do not supply strictness. This catch was found by xu_reciprocity.
