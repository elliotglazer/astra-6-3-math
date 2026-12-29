> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# The symmetric cross class on the Fano quotient

Calculation, 22 December 2026, complementing fano-definite-pair §5 and the two-pencil argument. Let the positive line group be
\[
     A=\{r_{(a,b,c)}:a+b+c=0\}.
\]
Pass to a prime-to-three extension containing $\mu_3$ with this precise line image. Suppose two genuine CM elliptic homomorphisms from the same elliptic curve $E$ to $J$ over this field commute with the deck and a common first-kernel generator maps to the two vectors
\[
                          z,\qquad u=e_1+e_2+e_3
\]
in the model of fano-definite-pair §4. This holds in the repeated homogeneous case after the Sylow restriction, since $D=Z+\mathbf F_3u$ is the full fixed plane there. Write $f:J\to E^2$ for their pair of adjoints and $H=ff^\dagger$ for the Hermitian Gram matrix. Let $\lambda_E$ be the difference of the two deck powers on $E$. Assume
\[
                  H/\lambda_E\ne0 \pmod{\lambda_E}.
\]
The entries are divisible by $\lambda_E$ since $D$ is totally isotropic and the adjoints are adjoints for the induced first-kernel forms. The calculation below identifies the obstruction to extending the quotient trick from $I$ to $A$ even with these hypotheses. It gives no such extension.

## 1. Corrected Galois class

Use $S$ for the Fano surface of the cyclic cubic threefold. Take any geometric line $L_0$ on $X$ with label $(e_1-e_2)/\lambda_d$ in the notation of Weyl-prime-to-three, and form the corresponding based Abel map $a:S\to J$. Its Galois transform is $a-\eta(g)$, with $\eta(g)$ the geometric line mark. The map is deck-equivariant.

Let
\[
                         B=\begin{pmatrix}0&1\\1&0\end{pmatrix},
               \qquad R=f^\dagger B f .
\]
Take the Poincaré line bundle on $E\times E$ for its principal polarization. It is defined over the ground field, invariant by the diagonal deck, with polarization homomorphism $B$ under the product identification. The pullback along $fa$ is a geometric line bundle $\mathcal L$ on $S$. Its Galois transforms differ by the degree-zero line bundle corresponding to $-R\eta(g)$ under $a^*:J^\vee\cong\operatorname{Pic}^0(S)$ and the principal polarization.

Now $\eta(r_{(a,b,c)})=(-a,b,0)\bmod Z$ in $E_{\rm mid}=\mathbf F_3^3$ without $h$-component. Thus its pairings with $z,u$ are proportional with the same fixed multiplier to $0,a-b$, respectively. Applying $R$ gives
\[
                      R\eta(r)=d(a-b)z\quad(d\ne0).
\]
On the other hand $(r-1)(e_1-e_2)=-(a-b)z$. Hence $R\eta(g)=(g-1)v$ with $v=-d(e_1-e_2)\in J[\lambda]$. Adding the degree-zero class corresponding to $v$ gives a deck-invariant, Galois-invariant geometric line-bundle class $\mathcal L'$ on $S$. This correction is important: merely taking Galois-invariant divisors on the target $E^2$ would not give this class.

## 2. Intersection and descent on the quotient

Blow up the 27 deck-fixed points of $S$ and write $Y$ for the blowup, $\pi:Y\to Q=Y/\mu_3$ for the quotient. The fixed tangent action at each such line is scalar and nontrivial. Indeed first-order changes of the graph in the extra deck coordinate are arbitrary linear forms on that line, giving two independent tangent directions, hence all of the tangent space. Consequently $Q$ is smooth and the only fixed divisors upstairs are the disjoint exceptional curves $D_i$, fixed pointwise. A fixed line on the threefold cannot be the span of the deck centre and a point of $X$, since the centre is not on the threefold. Thus these are all the fixed points before blowing up.

A deck linearization over the algebraic closure exists because the bundle class is fixed and the scalar by which the cube of a chosen isomorphism acts has a cube root. Two choices differ by a character. Galois acts on these choices by a character shift, constant across all fixed points. To see the shift is zero, one needs more than Galois invariance of the underlying class. We check the weights explicitly next.

## 3. The residual weight obstructs the proposed quotient argument

The character shift is **nonzero**. It suffices to compare the weights at the two points of $S$ labelled by $L_0$ and $gL_0$ for $g=r_{(1,1,1)}$. The projection $f\eta(g)$ vanishes, so the two weights for $\mathcal L$ are the same. For the Picard correction by $v$ the quotient of weights is the value of the nontrivial three-torsion character defined by $v$ on $\eta(g)$, namely $\zeta^{c\beta(v,\eta(g))}$ with $c=\pm1$ depending on conventions.

Here is a direct justification of the last assertion. The degree-zero line on $J$ corresponding to $v$ pulls back trivially under the isogeny $\lambda$ because its adjoint sends $v$ to zero. The deck action on that trivialization is scalar. A point $m\in J[\lambda]$ lifts to $\tilde m$ with $\lambda\tilde m=m$. Thus $\sigma\tilde m-\tilde m$ is a fixed nonzero scalar multiple of $m$ in the kernel of $\lambda$. The torsion character giving descent from the trivialization is the perfect Weil pairing for $\lambda$ against $v$, which is the pairing $\beta$ up to the fixed scalar. This also follows by factoring $[3]=-\lambda^2$ in the definition of the Weil pairing. Pull back along $a$ to get the asserted ratio.

In this example $v$ is a nonzero multiple of $e_1-e_2$, while $\eta(g)$ is a nonzero multiple of the same vector modulo $Z$. Their pairing is nonzero. Any other first-kernel correction differs by a member of $M^A=Z+\mathbf F_3u$, whose pairing with this $\eta(g)$ vanishes. Thus no linearization on any of these corrected bundles is Galois-invariant. In particular the exceptional coefficients required modulo three to descend the blowup class cannot be selected constant on the three orbits of size nine. One cannot use intersection on $Q$ to divide its square by three and infer a point.

The same problem holds for any symmetric matrix $\begin{pmatrix}x&y\\y&w\end{pmatrix}$ on the two residual axes with invertible reduction. The equation $R\eta(r)=(r-1)v$ along $A$ first forces $w=0$, because a nonzero $h$-component of $v$ produces a rank-two image in $E_{\rm mid}$ while the left side has image of dimension at most one in $E_{\rm mid}$. The remaining correction is the previous one multiplied by the nonzero coefficient $y$. For $H$ one cannot even solve this first equation with an invertible symmetric matrix. Indeed $(p-1)(e_1-e_2)=-u$ while $\eta(p)$ has $h$-component $-1$ in the chosen coordinates. The two off-diagonal entries required to match the rotations and the permutation are opposite. This is precisely a skew obstruction.
