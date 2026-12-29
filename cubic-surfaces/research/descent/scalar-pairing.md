> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# A small reciprocal pair with two genuine odd spaces and a mixed local comparison

Working note, 26 December 2026. Use the conventions of ../xu-descent.tex and the C14, C23 and C29 continuation notes. All arithmetic below was checked in memory with exact integer, rational, polynomial and finite field calculations. PARI/GP independently reported the ranks 3 and 1. No analytic rank or BSD input is needed.

## Scope

The elliptic curves, rational points, characters and higher scalar obstruction are global. The label constructions are **local** at the listed places. I have no common rational pair of labels, no verification of a simultaneous threefold Selmer graph or its remaining global gauges, and no counterexample surface. The calculation distinguishes the geometric fourth linking symbol from the reciprocal scalar correction and illustrates how an actual local second letter can select the obstructed twist.

## 1. The scalar pair

Use $K=\mathbf Q(\zeta)$, $\theta=\zeta-\zeta^2$, $\theta^2=-3$, $\mathcal R=\mathbf Z_3[\zeta]$, $E_m:y(y+m)=x^3$, $T_m=(0,0)$. Write $[a]$ for the cubic Kummer character of $a$. Put
$$
 r=61,\quad p=613,\quad d=r^2p=2\,280\,973,\quad D=rp^2=22\,921\,909 .
$$
Here $d,D\equiv4,7\bmod9$ respectively, $r\equiv7,\ p\equiv1\bmod9$, and $3^{20}=p^{20}=1\bmod r$, $3^{204}=r^{204}=1\bmod p$. Thus $3$ is cubic at **both** coupled primes. Let $S_j$ denote the $\theta^j$-Selmer group over $K$ and $W_j$ its image at level one.

| Curve | Rational rank | Rational three-primary Sha | Dimensions of $W_1,W_2,W_3,W_4$ |
|---|---:|---|---|
| $E_d$ | 3 | 0 | 4, 4, 4, 4 |
| $E_D$ | 1 | $(\mathbf Z/9)^2$ | 4, 4, 4, 2 |

The local and sign arguments on pages 2–7 of the Xu note apply with the following substitutions. The conductor of the character used for the norm cochains is $r$ and the failing prime is $p$.

At three the first condition is $U_2/U_4$ on both twists, with $U_i=1+(1-\zeta)^i\mathcal O_{K_3}$. The torsion gives the depth-two unit and $x=1-\zeta$ in the equation gives the depth-three direction. At the primes over $rp$ it is the torsion line $[m]$, and elsewhere away from three it is unramified. The space $V$ of characters unramified off $3rp$ and in $U_2/U_4$ at three has dimension four by the Eisenstein class number one calculation. Both twists attain it. The two ordinary Dirichlet characters $A,B$ of conductors $61,613$ have the required local lines and vanish at three and at the other conductor, by the cube tests above and cyclotomic reciprocity. The two rational radicals $[61],[613]$ give the other sign.

Three independent points on $E_d$ are
$$
 \left(-\frac{513498}{121},-\frac{45273407}{1331}\right),\quad
 \left(\frac{1521466}{9},\frac{1846153097}{27}\right),\quad
 \left(-\frac{3997223686202}{378964089},-\frac{5782433012431978456}{7377293920563}\right).
$$
For the two-descent test on page 2 the rows $(\ell,a,(x_i-a)_i,\text{nonsquare bits})$ are
$$
 (23,17,(6,18,20),001),\quad
 (41,4,(3,23,3),101),\quad
 (137,119,(105,27,79),011).
$$
Here $4a^3+d^2=0$ in the residue field. These bits have full rank and the curve has no rational two-torsion. Consequently all of $V$ is genuine on $E_d$, by the rank and torsion dimension count. On $E_D$ take
$$
 P=\left(-\frac{178866044}{5625},-\frac{9036949847104}{421875}\right).
$$
Its ordinate is $613^4(-4/75)^3$. Since $T_D$ maps to $[1/D]$ in the ordinate convention, $P-T_D$ maps to $[61]$. On $E_d$ take
$$
 G=\left(\frac{1629798}{289},\frac{373837707}{4913}\right),
$$
whose ordinate is $61^4(3/17)^3$. Hence both odd first spaces are exhausted by points.

## 2. Why the fourth lift fails

Use the real cyclic cubic
$$
 w^3+w^2-20w-9=0,\qquad \sigma w=(w^2-w-15)/3 .
$$
The polynomial is irreducible mod two and has discriminant $(3\cdot61)^2$. The simple root at three verifies splitting there. Write $A$ for the character given by the exponent of $\sigma$, up to orientation. Set
$$
 R=(w^2-4w)/3,\quad Q=1+3w,\quad U=-5-7w-w^2,\quad
 Z=Q^2U=-545-1318w-208w^2.
$$
The triples $(\operatorname{Tr},s_2,N)$ for $R,Q,U$ are $(15,14,3),(0,-183,61),(-49,-196,613)$, so these are integral and $N(Z)=d$. The local readings are
$$
\begin{array}{c|c|c|c|c}
 &w&(\sigma w,\sigma^2w)&(\sigma Z,\sigma^2 Z)&(\sigma R,\sigma^2R)\\ \hline
 3&198\bmod243&(37,7)\bmod81&(8,8)\bmod9&(2,7)\bmod9\\
 613&143&(225,244)&(324,26)&(24,517)
\end{array}
$$
Thus $26/324=19\bmod613$ is a cube. In contrast $517/24=-4\bmod613$ and $(-4)^{204}=547\bmod613$.

For $C=R,Z$ choose cube roots $\nu_i$ of $\sigma^i C$ and write $g\nu_i=\zeta^{k_i(g)}\nu_{i+A(g)}$. Then $h_C=-\sum i k_i$ satisfies $\partial h_C=-[N(C)]\cup A$. Where $A=0$ it is the character of $\sigma^2C/\sigma C$. In particular $A+\theta h_Z$ vanishes at three and over $613$. This level-two cocycle on $E_d$ differs from an actual lift of $A$ by $\theta$ times a character in $V$ by the local preimage property at three and unramifiedness outside $3rp$. It therefore lifts to a point cocycle $f$ at level four.

Write $\psi_0$ for the reference elliptic Tate character and $\delta=(\psi_0-\bar\psi_0)/\theta^3\bmod\theta=c[3]$ with $c\ne0$, as on page 3. The transferred cocycle $\bar f+\theta^3 c h_R$ is Selmer at level three. At three and over $613$ its uncorrected part is Kummer by dividing by $\theta^2$ and using the common level-two local images. At $61$ the vanishing of $\delta$ gives torsion transport through level three. The correction is Kummer at three but fails at $613$, since the noncube unit $-4$ is outside the ramified first line. Any putative Selmer lift of this level-three class differs from the displayed cocycle by $\theta^3$ times a character in $V$, which cannot repair that place.

For clarity, let $N=\Sha(E_D/K)[3^\infty]=X\oplus Y$ by signs. The two odd genuine classes imply $N[\theta]\subset X$ of dimension at most two, and $\theta$ injects $Y$ into $X$. The nonlifting gives $z\in N[\theta^3]\setminus\theta N$. If $X$ were divisible then $\theta Y=X=\theta^2 X$ and $Y=\theta X$, a contradiction. The finite quotient of $X$ by its divisible part has perfect alternating pairing. Its nonzero part uses both dimensions, so $X=(\mathbf Z/3^e)^2$ and $Y$ is finite. Skew adjointness gives $\theta Y=3X$, hence $N=(\mathcal R/\theta^{2e-1})^2$ by generation and order. The nonlifting forces $e\le2$. The point image in $V$ now equals the odd plane, so the nonzero additive class $A$ has $\theta^2z\ne0$. This forces $e=2$, proves the table, and makes the additive primary pairing zero on both curves.

## 3. The slopes and the two linking symbols

Take $\alpha=A+B,\ \beta=A$. Orientations will be fixed at the active prime below. Take $b=0$ and
$$
 \tau_D=[D],\quad y_D=[61],\qquad
 \tau_d=[d],\quad y_d=2[61],\qquad
 \rho=[(281\cdot1559)^2],\quad h=[281/1559].
$$
The last two primes are $2\bmod9$ and cubic modulo both $61$ and $613$. The four odd characters $\tau,y,\rho,h$ are independent on each twist. At $61,613$ the slopes $\beta/\alpha$ are respectively $1,0$, and $y=(\beta/\alpha)\tau-b$ on both curves. These $y$ are genuine by §1.

For the formal global character data $\psi=0$ the C29/four symbol $T(\beta,\psi,\alpha)$ is zero. The Xu replacement $T(\beta,[3],\alpha)$ is nonzero. In fact the alternating primitive
$$
 K_{\beta,[3]}=2h_R-(\beta[3])
$$
has differential $\beta\cup[3]-[3]\cup\beta$ with the orientation of §2. Reverse the primitive if reversing $A$. At $613$ its pairing with $\alpha$ is nonzero by the residue $-4$, and the two sign-field places contribute equally. At $61$ the unit $R$ has conjugates with equal residue, so $h_R$ kills a Frobenius fixing the cubic field and is proportional to $A$ locally. At three $\alpha=0$. All remaining terms are unramified. The cyclic correction of C23/triple §5 vanishes as some argument is zero at every ramified site. Thus the cycled Xu symbol is alternating in the two additive slots here. Changing their basis multiplies it by a determinant and cannot turn it into zero.

These are assertions about the specified linking symbols. Application of the fourth-test formula to a particular comparison still requires its hypotheses, including the local comparison choice at exceptional places.

## 4. Local label realizations

In this section $u,s$ refer to C29/generic and the rational cross-ratio cube root is unrelated to the field generator $w$ of §2. At each split coupled prime $\ell=61,613$ choose a representative $z$ of the local $\alpha$ with valuation one or two and let $r_v$ be its prescribed slope. Solve
$$
 U_0-S_0=2\ell^3/z,\qquad U_0 S_0-1=2z
$$
near $(1,1)$ by Hensel, whose determinant is 2 there. Put $u=\zeta^{-r_v}\sqrt[3]{U_0},\ s=\sqrt[3]{S_0}$ with roots near one, extending $u$ at the conjugate component by inversion. The cross-ratio is a cube and the label formulas give $\alpha=[z]$, $\beta=r_v\alpha$, $\rho=b=\psi=0$ by C29/integral (4).

At three take $s=9,\ u=-(1+\theta^7)/(1-\theta^7)$. Then $\rho=[2]$ as $1+u^3=2\theta^9(1-\theta^{12})/(1-\theta^7)^3$, and $\alpha=\beta=b=\psi=0$. At the inert supplementary primes $\ell=281,1559$ take $s=\ell,\ u=-(1+\theta\ell^2)/(1-\theta\ell^2)$. The leading term of $1+u^3$ is $-6\theta\ell^2$, giving the desired $\rho$ since $-6\theta=2\theta^3$ and 2 is cubic there. Again $\alpha=\beta=b=\psi=0$, and $h$ lies on the pure middle line $\rho$. The cross-ratio at these three places is a cube by its leading term and the depth of the unit error.

## 5. An active place distinguishing the two signed second lifts

Let $q=10267$, take $\zeta=175$ in the chosen residue field, and orient $A(Q_q)=2,\ B(Q_q)=1$ on arithmetic Frobenius. Indeed $q^{20}=13\bmod61$ and $q^{204}=65\bmod613$. The $3422$nd powers modulo $q$ of $3,61,613,281,1559$ are $1,1,1,10091,175$ respectively and $175^2=10091$. Hence $\alpha=0$, $\beta(Q_q)=a(Q_q)=2$ for $a=[\zeta]$, $\tau=y=\rho=b=0$ and $h(Q_q)=1$. The actual ordered $Z$ can be zero on both twists since in the two reductions
$$
 3(2187,285)=(6434,1788)=P-T_D,\qquad
 3(2753,4932)=(2300,6189)=G .
$$
Good reduction lifts this divisibility locally.

The signed second letter $Y$ above $\alpha$ has $Y(Q_q)=\beta(Q_q)$ on $D$ in the $\theta$-convention. On $d$ it is the negative. Here are details of the computation. In the conductor-$61$ field set $Z_{61}=QU^2$ with §2's elements. For conductor $613$ use
$$
 v^3+v^2-204v+999=0,\quad
 Q'=635-30v-4v^2,\quad U'=(-213+173v-16v^2)/3,\quad
 Z_{613}=Q'(U')^2 .
$$
The polynomial is irreducible mod two with discriminant $(3\cdot613)^2$ and splits at three by a simple root and cyclicity. The characteristic triples of $Q',U'$ are $(299,4463,61),(-2452,-202903,613)$. Thus both $Z_i$ have norm $D$. Both defining polynomials are irreducible mod $q$. Computing in the two residue fields gives
$$
 V_i=Z_i^{(q^2+q+1)/3},\qquad (V_{61},V_{613})=(8601,5740),\qquad V_{61}/V_{613}=175 .
$$

Each norm cochain gives a signed level-two lift on $D$. Use real cube roots for the sign convention. The difference from a Selmer lift known to exist by §2 is $\theta$ times a character unramified off $3rp$ and in the first local condition at three, because the split norm ratios there are rational units. Hence it lies in $V$ and the norm lift is itself Selmer. At $q$ start with Frobenius-cyclic cube roots of the conjugates of each $Z_i$. Their product is $V_i$. Normalize the products to the same cube root of $D$. A change of roots by exponents with sum $t$ changes $h_{Z_i}(Q_q)$ by $-A_i(Q_q)t$ for $A_i=A,B$. Since $A+B=0$ locally this gives
$$
 (h_{Z_{61}}+h_{Z_{613}})(Q_q)=A(Q_q)\log_\zeta(V_{61}/V_{613})=A(Q_q).
$$
The signed ambiguity lies in $\langle\tau,y\rangle$, zero at $q$. Coefficient conjugation transports at level two here and reverses this reading.

Take $s=q^3,\ u=q^{-4}$ in the local toric chart. The cross-ratio is a cube, $\beta=a$, $\alpha=\rho=b=\psi=0$, and the reduced toric vector is $z=(1,-1,1)$ by C23/triple. Under the toric local description in C29/exceptional §1, $h=-\beta$ makes $(h,g\beta)$ admissible although neither component separately is. With $y=0$ the actual unramified comparison requires $Y=(z_e/z_g)\beta=\beta$. This selects $D$, whose additive first directions fail at level four. If the signed convention reverses the second coefficient, invert $u$ and negate $h$ together. This calculation concerns the local ordered comparison, with no assertion that these separate label choices globalize or that the remaining conditions of aone:mixed follow.
