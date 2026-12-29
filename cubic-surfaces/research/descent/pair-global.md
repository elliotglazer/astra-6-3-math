> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Global obstruction for the 61, 613 reciprocal pair

Note, 26 December 2026. This resolves the common-label question left open in [scalar-pairing.md](scalar-pairing.md), §§3–5. The conventions are those of C29/generic.md and C29/integral.md.

**Conclusion.** No single nondegenerate rational ordered C29 label set realizes the specified data. In fact $\rho=[(281\cdot1559)^2]$ and ramification of $\alpha$ at $61$ already contradict each other. There is also a direct contradiction between the coupled place $61$ and the active chart at $10267$ whenever $\rho$ has no split ramification away from three. These conclusions do not depend on the higher scalar calculation, choices of sign, the value of $\psi$, or a threefold Selmer graph.

## The global unit constraint

Take $K=\mathbf Q(\zeta)$, $u\bar u=1$, $s\in\mathbf Q^\times$, and the rational cube root
$$
 w^3=\frac{(u^3-s^3)(u^3s^3-1)}{u^3(1+s^3)^2}.
$$
Here $w$ is a C29 label, unrelated to the cyclic cubic generator in the scalar calculation. The radicand is rational and a rational number cubical over $K$ is already cubical over $\mathbf Q$. Use $a=[\zeta]$ and write cube classes additively. From $\rho=[(1+u^3)/(1+s^3)]$ and the displayed identity one gets
$$
 1+w^3=\frac{s^3(1+u^3)^2}{u^3(1+s^3)^2},\qquad [1+w^3]=-\rho.
$$
The right side of the first equality is nonzero. Define
$$
 F=\frac{1+\zeta w}{1+\zeta^2w},\qquad \omega=[F].
$$
This is the same $\omega$ used in C14/linking.md §4.

**Lemma.** If $\rho$ is unramified at every split prime away from three then $\omega=e\,a$ for a *single* $e\in\mathbf F_3$.

Indeed $F\bar F=1$ forces valuation zero at every prime fixed by conjugation, including the prime above three. At a split prime, a pole of $w$ gives equal valuations in numerator and denominator. For integral $w$ at most one factor of
$$
 (1+w)(1+\zeta w)(1+\zeta^2 w)=1+w^3
$$
can have positive valuation, since the three roots are distinct modulo the prime. That valuation must be divisible by three by the hypothesis on $\rho$. Thus the entire fractional ideal $(F)$ is a cube. The Eisenstein integers are principal and their units are $\mu_6$. Dividing by a cube leaves a power of $\zeta$ up to a sign, proving the lemma. In particular the three-adic unit data cannot be chosen to change $e$ separately at different primes.

## Three incompatible readings

At any finite place away from three, principal units are cubes. In a residue field of cardinality $Q$ containing $\mu_3$, the class $a$ is nonzero exactly when $9$ does not divide $Q-1$. The following specializations therefore determine $e$ whenever $a\ne0$.

| Condition | Reduction of $F$ | Required $e$ |
|---|---|---:|
| $w$ tends to zero | $1$ | $0$ |
| $w$ has a pole | $\zeta^2$ | $-1$ |
| $w$ tends to $-1$ | $(1-\zeta)/(1-\zeta^2)=-\zeta$ | $1$ |

* At $61$ the character $\alpha=A+B$ ramifies. The tame support calculation C29/integral.md §2 forces $u^3\equiv s^3\equiv1$ there. Equivalently both small factors in the numerator of $w^3$ have positive valuation and the denominator is a unit. This also follows directly from the prescribed coupled chart. Hence $w$ tends to zero. As $61\equiv7\bmod9$, this forces $e=0$.
* At the active prime $q=10267$ the prescribed valuations are $v(u)=-4$, $v(s)=3$. The valuations of $u^3-s^3$, $u^3s^3-1$ and $u^3(1+s^3)^2$ are $-12,-3,-12$. Thus $v(w)=-1$ and $e=-1$ since $q\equiv7\bmod9$. Inverting $u$ leaves $w^3$ unchanged. The conclusion holds throughout the toric region $|v(u)|>|v(s)|>0$, where $v(w)=|v(s)|-|v(u)|$.
* At either $l=281,1559$ the specified $\rho$ has valuation $2\bmod3$. Hence $v_l(1+w^3)=1\bmod3$, so $w$ is a unit and reduces to $-1$ since cubing is bijective on $\mathbf F_l^\times$. Rationality of $w$ is used here. The field for $F$ has cardinality $l^2\equiv4\bmod9$, so $e=1$.

The only primes in the support of the specified $\rho$ away from three are the two inert primes in the last row. The lemma applies. Already any two of these three rows contradict it. The prime $613\equiv1\bmod9$ gives no additional restriction by this test.

## What must change

Keeping the coupled and active profiles while varying $\rho$ would require a new split ramified prime where $v(F)$ is nonzero modulo three. At such a prime $w$ must reduce to $-\zeta$ or $-\zeta^2$ at a chosen embedding. A prime with $w\to-1$ cannot supply it. The tame $\rho$-ramified calculation in C14/linking.md §§6.2–6.3 then gives $\alpha=\beta=0$ locally. For the fixed pair $\beta=A$, $\alpha=A+B$, the new prime must therefore be a cube modulo both $61$ and $613$. This necessary condition does not assert existence after varying $\rho$.

The global obstruction leaves the elliptic pair, its distinct fourth lifts and the separate local comparisons intact. It excludes their proposed assembly with the stated opposition character. It supplies no counterexample surface.
