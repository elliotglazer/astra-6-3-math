> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Why inverting the deck twist fails at 7

Issue 3, 26 December 2026. Keep $F$ as in conductor_three.md. To avoid a clash of parameters write
$$
 S_d:\quad F(b,x,y)+3d z^3=0.
$$
Thus $X_r=S_{r^2}$ and $X_{r^2}=S_{r^4}\simeq S_r$. The parameter $d$ is taken modulo cubes.

**Conclusion.** For every $r\equiv2\bmod7$, $X_r$ has points over $\mathbf Q_7$ while its inverse twist $X_{r^2}$ has index three over $\mathbf Q_7$. In particular no rational map or correspondence of multiplicity prime to three from $X_r$ to $X_{r^2}$ exists over $\mathbf Q$, even after an extension of degree prime to three. No constant correction $c/d$ to inversion works uniformly, in either direction. This obstruction is unconditional and independent of the splitting of $r$ in the auxiliary cubic field.

## The exact local test

Use $K=\mathbf Q_7$ and additive notation for $K^\times/K^{\times3}$. The cyclic field in conductor_three.md §2 is locally $K(\tau)$ with $\tau^3-21\tau+35=0$. It is totally ramified of degree three by Eisenstein, and $K$ contains $\mu_3$. There is a uniformizer $\pi$ with $\pi^3=q=7u$ for a unit $u$. Indeed take a nontrivial Kummer generator, invert if necessary and rescale by $K^\times$ to have valuation $1/3$ in the base normalization. A Kummer generator of unit valuation zero would give a split or unramified extension. Since $N\tau=-35$ and $N\pi=7u$, the unit $u/(-5)$ is the norm of a unit and reduces to a cube by total ramification. Thus $[u]=[-5]$ by Hensel.

With $\eta=-14b+x\tau-y\sigma\tau$ in the orientation of conductor_three.md §2, the trace and norm identity gives
$$
                 N\eta+(\operatorname{Tr}\eta/6)^3=21d z^3 .
$$
The three input coordinates give a basis of the field. Write $\eta=A+B\pi+C\pi^2$. This changes the equation to
$$
        \frac98 A^3+qB^3+q^2 C^3-3qABC=21d z^3.                 \tag{1}
$$
Indeed the trace is $3A$ and the norm is the usual three-variable cubic product.

Over any finite $K'/K$ of degree prime to three, let $e$ be the ramification index. The finite valuations of the first three terms on the left of (1) are distinct modulo three, being $0,e,2e$ modulo three respectively. The valuation of the fourth term, if nonzero, is their mean and strictly exceeds the minimum. Thus a nontrivial solution must have $z\ne0$, and the cube class of the left side is the class of its unique lowest term. Here principal units are cubes. Conversely each one-term choice realizes the corresponding class. Restriction on cube classes is injective by the field norm. It follows for every $d\in K^\times$ that
$$
 S_d(K')\ne\varnothing
 \quad\Longleftrightarrow\quad
          [21d]\in\{[9/8],[q],[q^2]\}\subset K^\times/K^{\times3}.       \tag{2}
$$
When the test fails, all closed point degrees over $K$ are divisible by three. A line section gives a zero-cycle of degree three, so the index is exactly three.

In particular for a unit $d$ only $[q]$ can occur, giving the criterion that $3d/(-5)$ reduce to a cube. At $r\equiv2\bmod7$ these residues for $d=r^2,r$ are $6,3$, respectively. The two nonzero cubes modulo seven are $1,6$. This proves the asserted distinction for the fixed twists.

A rational map to the inverse twist would give a point on it by evaluating on the dense open of definition over $K$. More generally a zero-cycle of degree prime to three over the function field of the source spreads to a sum of finite flat families of closed points after shrinking that open. Evaluation at a $K$-point would give a zero-cycle of the same degree on the target. The required density follows from smoothness and the local implicit function theorem. Smoothness is also immediate after splitting the norm: a singularity requires $z=0$, and the three partial derivatives in the norm coordinates force either all coordinates equal and nonzero (impossible since $1+9/72\ne0$), or all zero. The same contradiction persists over an extension of number fields of degree prime to three by taking a place over seven of local degree prime to three.

## Even a fixed multiplier cannot repair inversion

Let $D$ be the set of allowed $[d]$ in (2). The three elements are distinct by valuation, with sum
$$
              \sum_{v\in D} v=[9/8]+[q]+[q^2]-3[21]=[9]\ne0 .
$$
The last assertion uses $9\equiv2\bmod7$. For any $c\in K^\times$, the set $[c]-D$ has sum $-[9]$, different from $[9]$. Consequently the affine inversion $[d]\mapsto[c]-[d]$ cannot preserve $D$. There is an open cube class of locally soluble inputs with insoluble outputs, for every $c$.

This excludes any correspondence of multiplicity prime to three from $S_d$ to $S_{c/d}$ over the rational function field with parameter $d$. Indeed specialize the correspondence on a dense open as above, choosing the parameter in the class just found and avoiding the finitely many exceptional fibres. It also excludes such a correspondence after any fixed extension of degree prime to three, by (2). The transformation $d\mapsto c/d$ is its own inverse, so the generic exclusion works in either direction.

In particular an anti-equivariant map from $S_1$ to $S_c$ intertwining the deck action with its inverse would twist to this forbidden family. The same applies to a deck-stable correspondence under the action $(\sigma,\sigma^{-1})$ on the product, where $\sigma$ multiplies $z$ by $\zeta$. For instance, after adjoining $\delta$ with $\delta^3=d$, identify $S_d$ with $S_1$ by multiplying $z$ by $\delta$ and $S_{c/d}$ with $S_c$ by multiplying it by $\delta^{-1}$. The two descent actions are inverse, so the anti-equivariant correspondence descends with its original multiplicity. This argument also rules out tangent formulas or CM/isogeny constructions that produce such a transfer. An identity $F(P(x))=aF(x)^2H(x)^3$ giving a rational map with fixed nonzero $a$ and $H$ would give an output parameter $-3a d^2$, hence the same contradiction.

The obstruction concerns point transfers over the ground field and extensions of degree prime to three. It does not prohibit correspondences after cubic base change, nor does it prevent an auxiliary curve from supplying information without transferring a point between these surfaces. For a single fixed $r$ the inverse twist itself lacks local points, so it cannot provide an input point for the opposite direction.
