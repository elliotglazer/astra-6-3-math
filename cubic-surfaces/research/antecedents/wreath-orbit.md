> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# A single orbit with a bounded-degree inverse

Working note, 28 December 2026. Builds on the wreath idea of opposite_selmer and the point-lattice method in [twist_point_seed §§47–48](twist_point_seed.md). The arithmetic construction in §4 is **open**. This result does not resolve termination.

## 1. A ternary subtree of a five-branch tree

Use $k=\mathbf F_3$ and the leaves $\mathcal L$ of the rooted tree with five children at every internal vertex and height $d$. At every internal vertex allow the affine group $\operatorname{AGL}_1(5)$ independently on its children. The resulting iterated wreath group $\Gamma$ is transitive with order prime to three. Take the orbit $\mathcal I$ of the indicator $a$ of a rooted ternary subtree of full height, obtained by choosing three children at each active internal vertex. Every ternary subtree is in the orbit since the complements are pairs and the local group is doubly transitive. Each orbit index has $3^d$ active leaves. In particular the five activity bits under any bottom parent have sum zero in $k$.

For every polynomial $p$ of degree below $3^d$ over $k$ in the leaf bits,
\[
               |\mathcal I|^{-1}\sum_{a\in\mathcal I}p(a)=p(0).       \tag{1}
\]
For a nonconstant monomial take the subtree of its occupied leaves. It must have an internal vertex with one or two occupied children, unless its support contains at least $3^d$ leaves. Any vertex with more than three occupied children already makes the term zero. At a vertex with one or two occupied children the fraction of legal choices is $3/5$ or $3/10$, both zero in $k$. Choices inside different active subtrees are independent. This proves (1).

## 2. Linear statement

Let $E$ be a $k[\Gamma]$-module, and $D$ any finite-dimensional $k$-space. Neither dimension need be bounded. Suppose
\[
 U,V:E\to k^{\mathcal L}\otimes D
\]
are equivariant, with action on the leaf index alone on the right. Write $P_a=U+\operatorname{diag}(a)V$. Suppose $b=\dim\ker P_a$ on **one** index in $\mathcal I$. For $b<2\cdot3^{d-1}$ we have
\[
                  e=\dim\ker U\le 4b+\dim(\ker U)^\Gamma.       \tag{2}
\]
There is a fixed linear map $J:E\to k^e$ and, for $a$ in the orbit **and at zero**, a left inverse to $(P_a,J)$ with entries polynomial of degree at most two in $a$. Neither bound involves the packet dimension $\dim D$.

### 2.1. Proof of the dimension bound

The permutation space decomposes into constants and the layers $L_j$ for $1\le j\le d$. A layer is constant on depth-$j$ cells and has sum zero on each set of five such siblings. These are absolutely irreducible and mutually inequivalent. Indeed the commutant dimension after algebraic closure is $d+1$ by counting the ordered pair orbits by common-prefix length, and the module is semisimple. Thus every submodule of the doubled output space decomposes into these layers tensored with multiplicity spaces inside $D^2$. This last assertion also follows from the matrix algebra on each absolutely irreducible constituent.

The common kernel of $U,V$ is already in $\ker P_a$. On each copy of $L_j$ in its complement within $\ker U$, at every parent of depth $j-1$ at least two children have no active descendants. The vector supported on this pair with coefficients $1,-1$ contributes independently to $\ker P_a$. These vectors exhaust at least one quarter of that copy's dimension. The trivial summands account for the last term in (2).

### 2.2. An inverse using just one level

Let $W\subset D^2$ be the bottom multiplicity space of the image of $(U,V)$. The maps $A_t:W\to D$, $A_t(u,v)=u+t v$ for $t=0,1$, are both injective. A nonzero kernel for $A_1$ gives at least $2\cdot3^{d-1}$ independent vectors in $\ker P_a$ from the zero-sum vectors on the three active siblings at each active parent. A kernel at zero gives even more via the inactive siblings (for $d=1$ it gives at least one, so we use $d\ge2$ here and below). Choose left inverses $B_0,B_1$.

At any bottom parent, write the five input pairs as $(u,v)+z_\ell$, with $u,v$ the means and $z_\ell\in W$ of sum zero. Let $p_\ell$ be the five outputs of $P_a$. The identities
\[
 \frac15\sum_\ell B_{a_\ell}p_\ell=B_0u,\qquad
 \frac15\sum_\ell (1-A_{a_\ell} B_{a_\ell})p_\ell=(1-A_0 B_0)u
\]
hold since the bottom bits sum to zero. Therefore the entire array of means $u$ is known linearly in the outputs, with coefficient degree at most one in the bits.

Each upper irreducible summand of $E$ has output constant across the bottom siblings. The bottom isotypic summand has mean zero and maps injectively under $U$ except for vectors in the common kernel. Choose $J$ to be coordinates of an equivariant projection onto $\ker U$. This first recovers the whole upper part of the input from the recovered means and $J$, by a fixed linear inverse for the restriction of $(U,J)$. In particular $v$ is known. Now recover
\[
                   z_\ell=B_{a_\ell}(p_\ell-u-a_\ell v).
\]
This gives the bottom part by a fixed inverse together with $J$. All expressions are linear in $(p,J)$ with coefficient degree at most two on the Boolean cube, as claimed.

### 2.3. One doubly transitive level

The same argument applies to a single doubly transitive action of order prime to three on $m$ labels, whenever $a$ is Boolean with $r\equiv0\pmod3$ active labels. Here assume $b<\min(r-1,m-r-1)$. The role of the five siblings is played by all $m$ labels. The bottom multiplicity maps are still injective. The upper part now consists only of constants, so
\[
                   \dim\ker U\le b+\dim(\ker U)^\Gamma .
\]
More sharply, if all common-kernel vectors are removed as separate parameters, the remaining bottom kernel is zero. If $E$ contains no common-kernel nontrivial constituents of dimension below $\min(r-1,m-r-1)$, the entire kernel of $U$ lies in the trivial component.

Here is the particularly convenient orbit communicated by twist_point_seed. Take $d$ odd, $n=(3^d-1)/2$, $p$ prime equal to $1\bmod n$ and $2\bmod3$, and $\Gamma=\operatorname{AGL}_1(p)$. These congruences are compatible by the Chinese remainder theorem, with arbitrarily large primes by Dirichlet. Let $\psi:\mathbf F_p^\times\to\mu_n(\mathbf F_{3^d})$ be onto, extended by zero. Take
\[
                   a(x)=\operatorname{Tr}(\psi(x))^2 .
\]
The trace is to $k$. The squares in $\mathbf F_{3^d}^\times$ represent the nonzero elements modulo sign once since $d$ is odd. Thus
\[
             r=(p-1)3^{d-1}/n
\]
labels are active. Formula (1) holds in degrees below $d/2$ merely by averaging over dilations. A monomial of degree $b$ after dilation is a sum of characters with exponents that are sums of $2b$ powers of three. A positive sum of less than $d$ such powers cannot be zero modulo $n$. Reduce the exponents cyclically using $3^d=1\bmod n$, then carry triples cyclically until all digit counts are at most two. The digit sum decreases but remains positive. The only possible nonzero multiples of $n$ are then $n$ and $2n$, of digit sums $d,2d$. Thus the dilation mean is zero. This works also after any fixed affine relabelling. The full affine orbit therefore has the desired vanishing, with a cyclic point stabilizer of order $p-1$ on the labels. This last feature is useful for unramified decomposition groups.

## 3. Consequence for a point lattice

Here are details including redundant inertias. Use $H$ elementary abelian of exponent three with an action of $\Gamma$, generated by $g_j$ indexed equivariantly by the labels $j$. Relations among them are allowed. Each selector in $\mathcal I$ defines a character $g_j\mapsto\zeta^{a_j}$ of $H$, with $\zeta$ a primitive cube root. Put $O=\mathbf Z_3[\zeta]$, $K_0=\operatorname{Frac}(O)$, $\lambda=\zeta-\zeta^{-1}$, $R=O[H]$, and let $\mathfrak m$ be its maximal ideal. Let $P$ be a finite $O$-module in the sense of finite generation, with $O$-linear action of $H\rtimes\Gamma$, torsion $T$ killed by $\lambda$ and fixed by this group, and free quotient $\Lambda$.

Suppose we have the following.

* For each selector there is an actual eigenpoint $P_a\in P$ with that character and the same reduction $w$ in $P/\lambda P$, invariant under $\Gamma$ and nonzero modulo $T$.
* There is a packet of linear readings $\ell_{j,l}:P\to k$ at every label, invariant under $g_j$ and permuted by $\Gamma$ on the index $j$ alone. At each label their restrictions span $T^*$. All kill $w$.
* Write $P(a)$ for twisting the $H$-action by the inverse character. Define $b_a+1$ to be the $O$-rank of the character space plus the $k$-dimension of the $\lambda$-torsion of
\[
 \ker\Big(H^1(H,P(a))\longrightarrow\bigoplus_{j,l} k,\quad
               c\longmapsto(\ell_{j,l}(c(g_j)))_{j,l}\Big).
\]

Use a family with moment threshold $m\to\infty$ in (1), satisfying (2) or its one-level version, with $b_a=o(m)$ on one selector. Assume the analogous dimension at zero **in $\Gamma$-invariants** is bounded. Then for each fixed $n$ and all sufficiently large members there is a point $P_*$ lifting $w$ and invariant under $H$ modulo $\lambda^n P$.

### 3.1. Residual rows

Use [twist_point_seed §47.2](twist_point_seed.md). For clarity choose a $\Gamma$-equivariant retraction $\ell_0:P\to T$ killing $w$ by averaging. Embed $P$ in
\[
  \mathcal V=(\Lambda\otimes K_0)\oplus\operatorname{Map}(H,T)
\]
via its free image and $h\mapsto\ell_0(h^{-1}p)$. Put $D'=\operatorname{Hom}_O(\mathcal V/P,K_0/O)$. The first summand gives the subgroup $\Lambda^*$ of $D'$ with quotient $I(k[H])\otimes T^*$. Indeed a functional on the function summand must vanish on constants to be adjustable by the rational part, and any such adjustment is possible on the free lattice. For a reading $\ell=\ell_{j,l}$ lift $\ell-\ell|_T\ell_0$ to $x\in\Lambda^*$, doing this equivariantly by averaging. On $\mathcal V$ combine $x/\lambda$ on the first part with the identity-coordinate evaluation followed by $\ell|_T/\lambda$ on the second. Precomposition with $g_j-1$ gives $y\in D'$ by invariance of the reading.

These $y$ and $\Lambda^*$ generate $D'$ over $R$ by the augmentation-ideal description even with redundant $g_j$. Evaluate on $P_a$ using the rational part. This is integral on the generators since
\[
             y(P_a)=\phi(a_j)x(P_a),\qquad
               \phi(t)=(\zeta^t-1)/\lambda .
\]
Here a functional on the rational module modulo $O$ has its unique rational linear representative by completeness of $O$. Reduction gives a $\Gamma$-fixed functional $\widetilde w$ on $D'/\mathfrak mD'$ independent of $a$: all the $x$ just constructed and all the $y$ evaluate to zero modulo $\lambda$, since the readings and the retraction kill $w$.

Set $E=(D'/\mathfrak mD')^*/k\widetilde w$. The equations for evaluation on $y-\phi(a_j)x$, reduced modulo $\mathfrak m$, are exactly of the form $P_a=U+\operatorname{diag}(a)V$ of §2 (we retain $P_a$ as point notation when there is no ambiguity). Their kernel in $E$ has dimension $b_a$. Indeed $\mathcal V$ with the twist has zero positive cohomology. Thus the twisted invariants of $\mathcal V/P$ map onto $H^1(H,P(a))$ with kernel a divisible module of corank the rational character rank, since constants in the function module are covered by $T$. Taking $\lambda$-torsion is still surjective on that kernel sequence. On this torsion the twisted invariance condition is just invariance, and this invariant torsion space identifies with $(D'/\mathfrak mD')^*$ by double duality. The reading on the connecting cocycle is the row given by precomposition with $\zeta^{-a_j}g_j-1$, namely $\zeta^{-a_j}(y-\phi(a_j)x)$.

Removing the line of $\widetilde w$ proves the dimension formula. At zero the computation is $\Gamma$-equivariant and taking its invariants is exact. In particular $e=\dim\ker U=o(m)$ by §2.

### 3.2. Lift of the equations

Here are details to avoid a precision assumption on any of the lifts. Choose generators of $D'$ over $R$ lifting a basis modulo $\mathfrak m$, starting with $u_0$ evaluating to one on $\widetilde w$ and all others to zero. Normalize the actual eigenpoints so $u_0(P_a)=1$ by a unit congruent to one. Denote the column of the remaining evaluations by $z_a$, all zero modulo $\lambda$. Express the reading equations in these generators over $R$. Evaluation of the ring coefficients modulo $\lambda^n$ is polynomial of degree at most $n-1$ in the bits: a group monomial is a product of factors $1+(\zeta^b-1)a_j$ with $b$ integral. This holds also with redundant generators of $H$ by fixing words. The additional factor $\phi(a_j)$ is linear. The resulting matrix on $z_a$ reduces to the matrix in §2. Its constant column is zero modulo $\lambda$ and need not vanish integrally at zero.

Adjoin the $e$ rows $J$ from §2 and lift the polynomial left inverse arbitrarily. Correct it using a length-$n$ geometric series in the error, divisible by $\lambda$ at the tested inputs and at zero. Thus for fixed $n$
\[
              z_a=L(a)+M(a)t_a\pmod{\lambda^n},\qquad
              t_a=J z_a\equiv0\bmod\lambda ,
\]
with $L,M$ of degree bounded in terms of $n$ alone, $L(0)\equiv0\bmod\lambda$. The last assertion follows from the reduction of the constant column.

If $\widetilde w$ fails to lift as a functional $D'_H\to O/\lambda^n$, in a Smith basis there is an element of $D'_H$ of exponent $\lambda^b$ with $1\le b<n$ having nonzero reading by $\widetilde w$. Lift the resulting relation at augmentation to an actual relation on the generators over $R$, by right exactness. Its coefficient row $(C_0,C)$ at zero is divisible by $\lambda^b$ and the leading coefficient $C_0(0)$ has valuation $b$. Use the same symbols for the polynomial evaluation of this row. It gives
\[
      C_0(a)+C(a)L(a)+C(a)M(a)t_a=0\pmod{\lambda^n}.
\]
The row $(C_0+CL,CM)$ cannot take its value at zero at any tested selector, by reducing this equality modulo $\lambda^{b+1}$.

This contradicts (1). Indeed testing equality of each entry to its value at zero has a $k$-valued indicator of degree bounded solely in terms of $n$. For a polynomial vanishing at zero take the group algebra over $k$ of the additive group of $O/\lambda^n$. A group symbol for a Boolean monomial $c a^u$ is $1+([c]-1)a^u$. Multiply the symbols and take the coefficient of the identity. The augmentation ideal is nilpotent of index bounded in terms of $n$, proving the degree bound. The product over $e+1$ entries has degree $o(m)$ and value one at zero.

Restrict the lifted functional to $\Lambda^*$ to obtain an invariant lift in $\Lambda/\lambda^n$. Choose its representative in $P$ matching $w$ in $P/\lambda P$. A discrepancy $(g_j-1)P_*$ modulo $\lambda^nP$ belongs to $T$. All readings at $j$ kill this discrepancy and detect $T$, so it vanishes. This proves the assertion in §3.

## 4. Scope and missing step

Under the local hypotheses of [twist_point_seed §47.5](twist_point_seed.md), take the completion of the Mordell–Weil group and the readings at generating inertias. The missing condition is a small enough bound on rank plus the dimension of the old first Tate–Shafarevich classes on the selected twist killed over the single splitting field. This is always at most the dimension of the first Selmer group of that twist. It need be tested at one selector only, since all others are conjugate. The invariant zero-index bound comes from the untwisted old arithmetic over the fixed number field by restriction and corestriction. Descending $P_*$ gives untwisted Kummer lifts through arbitrarily many digits by the argument at the end of that section, so finiteness of the old primary group suffices. No uniformity in this finiteness theorem is needed.

In the wreath version the packet condition on the frame is a substantive extra hypothesis. It does not follow merely by taking every conjugate of a split prime. The one-level construction of [twist_point_seed §49](twist_point_seed.md) instead uses a cyclic label stabilizer and projected inertia generators. The latter are allowed in §3. Neither a method to force the marked class to be a point on the indicated twist with the stated upper bound, nor an unconditional arithmetic conclusion, is claimed here.
