> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Opposite Frobenius displacements and a derivative at small inertia

29 December 2026. Conditional algebra supplement to gauss-moving.md. It concerns the Θ variant of prime_values. A sufficiently strong upper bound for the finite module is still needed.

## 1. A double charge with an ordinary cofactor

Take a fixed closed Gauss disc about $t=0$ of radius $\rho<1$ and use its Gauss fraction field. Write $x=1+t,\ L=\log x,\ \delta=x L\partial_t,\ Q=3^a,\ \sigma x=x^{1+Q},\ \chi=3^l,\ l\to\infty,\ a-l\to\infty$. Thus $(\sigma-1)/Q\to\delta$ in operator norm as in gauss-moving §2. Write $A=o(c)$ for $\|A\|/|c|\to0$. Suppose there are boundedly many generators and analytic columns as there with bounded Gauss norms, a normalized projection $\ell_a$ and cofactor $g_a$ with $g_a\ell_a$ analytic. Assume $\ell_a\to\ell$, $g_a\to g$ with $g\ne0$. Assume the scalar multiplier $u_a$ for H and normalized pairing $b_a$ satisfy
$$
 u_a\to1,\quad b_a\to b\ne0,\qquad u_a^2 \sigma b_a=b_a+o(Q).
$$
For a marker whose Frobenius is $x^\nu$ and inertia $x^\chi H$, let $F_a,I_a$ be analytic lifts of the corresponding rows, $N=H-1$, and assume
$$
 \ell_a F_a\to f,\quad \Theta_a=\rho_a(F)x^\nu-1\to\Theta\ne0,\qquad
 \ell_a I_a=(x^\chi u_a\sigma-1)(\Theta_a^{-1}\ell_a F_a)+o(\chi),
$$
$$
 \ell_a(NI_a)=(u_a\sigma-1)(\ell_a I_a)+o(Q\chi).
$$
Here $NI_a$ is any chosen analytic column lifting the corresponding row. We state these scalar hypotheses explicitly to separate them from issues of lifting and integral saturation. They can also be applied in an eigencoordinate with constant projection, provided all norms and errors after projection have the indicated bounds. In particular, the conjugate displacement need not be at a separate root in the limit.

Then
$$
 \frac{\ell_a I_a}{\chi}\to Z=\frac{L f}{\Theta},\qquad
 \frac{g_a\ell_a(NI_a)}{Q\chi}\to
        g\left(\delta Z-\frac{\delta b}{2b}Z\right).
$$
Indeed $(u_a-1)/Q\to-\delta b/(2b)$ by subtraction and division by $(u_a+1)\sigma b_a$. Also $(x^\chi-1)/\chi\to L$, and $Q/\chi\to0$. The second limit follows by applying the converging bounded operators $(u_a\sigma-1)/Q$ to the first limit.

The left side of the second limit is analytic on the entire closed disc. Completeness of the Tate algebra proves the same for the right side. At any interior point $\alpha$ where $x(\alpha)L(\alpha)\ne0$, $\Theta$ has a simple zero, $f$ is analytic and nonzero and $b$ has a simple pole, the bracket has a double pole. Its leading coefficient in $t-\alpha$ is
$$
       -\tfrac12 x(\alpha)L(\alpha)\operatorname{res}_\alpha Z .
$$
Here $b,f$ and all other coefficient limits are supposed meromorphic on that disc. Consequently $g$ has a zero of order at least two there. Distinct nonperiodic zeros of $b$ elsewhere also charge $g$ once by applying the ordinary W identity of gauss-moving §2 if its hypotheses hold. Both conjugate members sharing a pole supply **one double condition in total**. No mixed derivative is used.

## 2. Precision

If Frobenius acts by $x^\nu$ and inertia by $x^\chi h$ with $h x h^{-1}=x^{1+Q}$ of order $3^s$ on x, then the tame relation with norm q imposes
$$
 q\equiv1\bmod 3^s,\quad \chi([q]_{1+Q}-1)\equiv-Q\nu\bmod 3^{a+s},
$$
where $[q]_y=1+y+\dots+y^{q-1}$. Thus $s\le a+v_3(\nu)-l$ whenever $v_3(\nu)<s$, by lifting the exponent. Counting $s$ high levels in one orientation alone cannot provide accuracy $o(Q\chi)$. Even the two orientations at those high levels can fall short. Using old low layers requires a common lattice and actual low-level cochains. Polynomially varying packets require quantitative loss estimates in addition to the fixed-disc argument above.
