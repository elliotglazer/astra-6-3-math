> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Norm intersections on the cubics of sections

28 December. Exploratory. Work with scalar_geometric_escape §§37–39, choice $aF(x)=g h^3$ over $B=\mathbf P^1$ with three selected nodal parameters and smooth projective model $V$. Suppose $\gamma$ in geometric rational equivalence of homology a vertical line is Galois-invariant. With $\tau$ the deck transformation, $1+\tau+\tau^2=0$ on the intermediate Jacobian. Thus $\sum\tau^i\gamma\equiv H\cdot [V_b]$ for smooth $b$ in the sense needed on Pic after incidence, using a vertical line as reference. Its deck orbit is a plane section over a flex tangent.

Take degree $m$ sections $x=(P_m,Q_m,sL_{m-1},tL_{m-1})$, $h=h_{m-1}$. In $\mathbf P^{4m+1}$ we have $3m+1$ cubics. Let $M_m$ be the closure of $h\ne0$ sections without common factors. Provisional residual count
$$
 D_m=\deg M_m=3^{3m+1}-\sum_{i=1}^m\binom mi6^i D_{m-i}
       =3\cdot21^m,\quad D_0=3.
$$
Degree $i$ common factors give a Segre map, each root costing linear, quadratic and cubic conditions transverse to the locus (no line through a generic section point by deck monodromy). Of the $h=0$ elliptic pencil sections only three axis spines $O_i$ with $m$ basepoints contribute in expected dimension. See twist_point_seed for audits.

On a smooth proper equivariant model put $D$ incidence with $\gamma$ via the closed graph. At a general fixed $b$ the evaluation has no basepoints in codimension one (finitely many boundary divisors, each generic section has finitely many roots). Thus $D+\tau D+\tau^2D=H_c$, coefficient hyperplane, and $3D\equiv_{\rm num}H_c$. At $m=3$,
$$
     \deg(D\cdot\tau D\cdot\tau^2D)=3\cdot7^3.
$$
If the action were free we could divide by $\tau$ and obtain degree $343$ on the quotient, subject to descent of $D$ (possibly by passing to a Brauer–Severi function field and using xu_tower_orbit §50). The quotient maps rationally to $\operatorname{Sym}^2 X$ via the roots of $h$, giving the desired degree.

The obstruction comes from moving fixed curves. At generic unselected $q$ a deck-fixed tail degree is a multiple of three by projection. A nonconstant rational curve inside the smooth elliptic branch is impossible. A moving fixed image in degree three must therefore look like $(s t_q-t s_q)^3 O_i$ with a degree-three tail. An orbit of lines through $O_i$ is excluded generically. An invariant tail lies over a line through $O_i$ tangent to the branch. Five possibilities occur, its own tangent and four others with $2p+O_i\sim H$. Each gives a cuspidal cubic.

The cusp normalization has $\nu^*T=\mathcal O(3)\oplus\mathcal O$ by saturation of the derivative (one simple zero). At the fixed tail the two normal characters are equal: compare smoothing the attaching node with deformation through $O_i$. The smoothing character is $\zeta$ at a smooth mark, $\zeta^2$ at a cusp mark. The torsion deformation at the cusp has character $\zeta$, and in the cusp-marked case the transverse deformation is instead of character $\zeta^2$. This presupposes unobstructed attachment to the spine and the expected stable map model there. See exchange_nonnorm for coordinate checks.

The three conjugate divisors meeting such a curve have local length two: Fourier transform gives one equation along the curve and orders one and two transversely. $D$ has degree one per sheet over $q$. Even ignoring constant-image fixed strata, the provisional residual quotient degree is therefore
$$
                   343-2\cdot5\equiv0\pmod3.
$$
Thus the naive free calculation is unreliable. This is a diagnosis, not a proof that the implication from a vertical line class fails.

## 4. The other ruling

Small model in $\mathbf P^5$: $x_2y_3=x_3 y_2$, $F(x)=g(y_2,y_3)$. The other ruling flops the three $O_i$, with base $[u:v]$, $x=(P,Q,uL,uM)$, $y=(vL,vM)$. Now sections solve $F(P,Q,uL,uM)=v^3g(L,M)$. A new vertical line has old class $\gamma'=\gamma+O_i$, and $3\gamma+3\gamma'=H^2$ by intersecting the sum of the two fibres away from the flopping curves with general $H$.

At $m=3$ the invariant coefficients have $(P,Q)=p u^3+p'v^3$, $(L,M)=l u^2$. With $p'\ne0$ and independent of the leading vector, $p'$ points to $O_i$. Then $x=(p,l)$ lies on $X\cap T_{O_i}X$ and the scalar of $p'$ is $g(l)$ over the directional derivative of $F$ at $x$. On the normalization this ratio is a section of $\mathcal O(1)$ as both vanish to order three on each branch at $O_i$. Thus coefficient degree three. Ambient tangent multiplicities $(5,4,4)$, equations $(4,3,3)$ give opposite transverse characters. Again each moving curve accounts for one, precluding the naive approach even before treating the selected-fibre strata.

For the **smooth deformation** see ruling-localization.py, implementing tree localization on the toric bundle $\mathbf P(\mathcal O^2+\mathcal O(-1)^2)$ with Euler twist $3H$. Tree roots and orderings are removed by dividing by number of vertices and each child factorial. $B=HF$, $C=H^2$. Markings from $B$ or $C$ contribute sum over edges of differences in equivariant classes divided by tangent character on the source, by the ordinary stable vertex integral and its unstable conventions. For $(m,d)=(3,1)$ the row for $B^3,B^2C,BC^2,C^3$ is
$$
                  27783,\quad75978,\quad191808,\quad457488 .
$$
Thus the row for $\gamma^3,\gamma^2\gamma',\gamma(\gamma')^2,(\gamma')^3$ is
$$
                  1029,\quad1785,\quad2505,\quad3045 .
$$
The $(3,2)$ row is its reverse. Also checked by exchange_nonnorm by WDVV. Both mixed terms are divisible by three, so the cubic divided by three is linear modulo three on integral combinations. In particular no nonlinear cross term corrects the failure above, assuming no extra contributions from the special nodal model.
