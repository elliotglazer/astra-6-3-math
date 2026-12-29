> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# The rank forced by a soluble cubic, with one simultaneous three-adic specialization

27 December 2026. Working argument. The implication starts from solubility. The missing reverse step for a search is stated below. No claim of general termination is made.

Let $X\subset\mathbb P^3_k$ be a smooth cubic surface over a number field, $Y$ the cyclic cubic threefold $F=z^3$, $S$ the smooth Fano surface of lines of $Y$ and $J=\operatorname{Alb}(S)$. Work over $k'=k(\zeta_3)$ with deck generator $\sigma$. Write $\pi=1-\sigma$. On $J$, $1+\sigma+\sigma^2=0$, so $\pi^2=-3\sigma$. Fix any finite list of abelian varieties $B_i/k'$ and $R_i=\operatorname{Hom}_{k'}(J,B_i)$. Precomposition by $\sigma$ makes $R_i$ free over $\mathbb Z[\zeta_3]$ of rank $r_i$. The list may include $J$ itself.

## Claim

If $X(k)$ is nonempty, there exist a degree-two extension $K/k'$ and a cyclic cubic $L/K$ with generator $\tau$ such that all of the following hold.

1. There is a point $s\in S(L)$ with $\tau s=\sigma s$. The corresponding twist has an actual line over $K$ and therefore trivial Albanese torsor. One may require $L$ linearly disjoint over $k'$ from any prescribed finite extension.
2. Write $a:S\to\operatorname{Alb}^1(S)$ and $P=a(s)-a(\sigma s)\in J(L)$. For each $i$ the map
$$
             f\mapsto f(P)\bmod\mathrm{torsion}
             \quad\text{from }R_i\text{ to }B_i(L)_{\rm free}
$$
is injective, intertwining precomposition by $\sigma$ with $\tau$. Its saturation quotient at 3 has exponent at most three. In particular, for **each** nontrivial character $\chi$ of the same cubic field extension,
$$
 \operatorname{ord}_{s'=1} L(B_i/K,\chi,s')\ \ge r_i
$$
using OpenAI's [Artin twist theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L183-L193). That theorem supplies the analytic interpretation. The point statement does not require BSD.

3. Let $D/k'$ be finite Galois, chosen in advance to contain the line field, all geometric homomorphisms in the finite list and any additional prescribed finite data. Write $G=\operatorname{Gal}(D/k')$. Choose a geometric branch line $s_0$, set $u=a(s)-a(s_0)\in J(DL)$, and put $\eta_g=g a(s_0)-a(s_0)$. Inside $B_i(DL)_{\rm free}$ the saturation at 3 of the image in item 2 is the image via $f\mapsto f(u)$ of $R_i$, upon tensoring with $\mathbb Z_3$. Inside the smaller $B_i(L)_{\rm free}$ the saturation corresponds instead to
$$
    \ker\bigl(R_i\otimes\mathbb Z_3
          \xrightarrow{f\mapsto[f\eta]} H^1(G,B_i(D)[3^\infty])\bigr).
$$
Thus the analytic dimension can be attained while still needing an integral condition. This calculation concerns the lattice of the displayed orbit, without any assumption that it accounts for every point.

## Specialization

The map $S\dashrightarrow X$ intersects a line with $z=0$. It has generic degree six. At a general point $x$ off the lines there are two distinct asymptotic directions from the binary second fundamental form on the projective tangent plane. Its nondegeneracy at a general point follows from separability of the Gauss map, which is finite since its defining system pulls back the hyperplane bundle to $\mathcal O_X(2)$. For a representative $v$ of either direction, $F(ax+bv)=b^3 F(v)$ with $F(v)\ne0$. Choosing the third root gives exactly three lines in $Y$, permuted by $\sigma$. Hence over a nonempty open the six sheets are a pair of free three-cycles. We use smoothness and geometric integrality of $S$, as in [Clemens and Griffiths](https://math.ucsd.edu/~eizadi/207A-2016/ClemensGriffiths.pdf), and the [project notation](../reductions/mastergeo.tex).

Put $D_\infty=D(J[3^\infty],B_i[3^\infty]\text{ for all }i)$. Over $D$ use the map $u(s)=a(s)-a(s_0)$. The cover adjoining a $3^n$-division of $u$ is geometrically connected for all $n$. Indeed, after complex embedding, the map to the Albanese induces a surjection on first integral homology by construction of its period lattice. The monodromy on divisions is the full translation group $J[3^n]$. Over $D(S)$ the joint Galois image of constants and all divisions is therefore
$$
            U=T_3J\rtimes\operatorname{Gal}(D_\infty/D).
$$
It surjects to the second factor because $S$ is geometrically integral. The first factor is already provided by the geometric image.

The compact linear 3-adic group $U$ has an open, normal, finitely generated pro-3 subgroup $V$ by the closed subgroup theorem for compact 3-adic Lie groups. Its Frattini subgroup $\Phi(V)$ is characteristic and open in $V$. A closed subgroup mapping onto $U/\Phi(V)$ intersects $V$ in a group mapping onto $V/\Phi(V)$, so contains $V$ and equals $U$. Use the connected finite Galois cover over $D(S)$ belonging to $U/\Phi(V)$, shrinking opens as necessary. Its composite with $S_D\to X_{k'}$, regarded as a finite cover over $k'$, is integral. The Hilbert property for smooth cubic surfaces with a point over a Hilbertian field of characteristic zero, [Demeio, Streeter and Winter, §3.1](https://doi.org/10.1112/plms.12601), provides a $k'$-point of $X$ with integral fibre of this composite. Indeed in a connected Galois closure one avoids the images from its finitely many proper subgroups. This argument on $k'$ does not require the chosen point to be over $k$.

The fibre on $S$ has residue field $L/k'$ of degree six. The deck action gives $\tau$ as stated, with $K=L^{\langle\tau\rangle}$. The intermediate fibre on $S_D$ gives linear disjointness from $D$. The remaining specialization image over $DL$ is all of $U$ by the Frattini argument. In particular $DL\cap D_\infty=D$ and the Kummer image of $u$ over $D_\infty L$ contains every translation. Thus $B_i(DL)[3^\infty]=B_i(D)[3^\infty]$.

## Integral calculation

Suppress the index $i$ and set $\widetilde R=\operatorname{Hom}_D(J,B)$. Suppose $f(u)\in 3B(DL)+B(DL)_{\rm tors}$ for $f\in\widetilde R$. Over $D_\infty L$ all torsion in this expression is divisible by three. For a third part $w$ of $u$, $f(w)$ differs from a rational third part by an element of $B[3]$, also rational over that field. Taking Galois differences gives $f(J[3])=0$. Descent through $[3]$ yields $f\in3\widetilde R$. Thus evaluation of $u$ embeds the entire free group $\widetilde R$ into the point lattice over $DL$ with 3-saturated image. This also holds on the direct summand of abelian groups $R=\widetilde R^G$, since it is primitive. Now $P=\pi u$ since $\sigma s_0=s_0$. The image of $f\mapsto f(P)$ corresponds to $R\pi$. Since $3R\subseteq R\pi$, this proves the saturation claim over $DL$.

The action of $g\in G$ on $DL$ fixing $L$ gives $g u-u=-\eta_g$. A representative of the free class of $f(u)$ descends to $L$ precisely if the cocycle $f\eta$ is a coboundary in torsion. It suffices to use the 3-primary part because the cocycle is killed by three. This proves item 3 integrally, and tensoring with $\mathbb Z_3$ gives the stated completion. The intertwining in item 2 follows from $\tau P=\sigma P$. Each copy of $\mathbb Z[\zeta_3]$ yields both nontrivial characters, giving the analytic conclusion.

In particular this result forces simultaneous central zeros, with multiplicities counting repeated copies, for all the chosen nonzero Hom spaces on a single cubic extension. If $B$ is an elliptic quotient of multiplicity $m$ with its Eisenstein multiplications defined over $k'$, then the lower bound is at least $m$.

## A rank test in the other direction

For a specified working field $K$ of degree prime to three over $k$ containing $\mu_3$, choose a cubic scalar and compute the first isogeny Selmer group of $J_t$. Assume $\eta$ belongs to it. Put
$$
 s_t=\dim_{\mathbf F_3}\operatorname{Sel}_\pi(J_t/K)
              -\dim_{\mathbf F_3}J_t(K)[\pi].
$$
Since the point lattice is free over the Eisenstein ring, the [number-field BSD rank identity](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L155-L173) gives
$$
 2s_t-\operatorname{ord}_{s=1}L(J_t/K,s)
                  =2\dim_{\mathbf F_3}\Sha(J_t/K)[\pi].
$$

If the left side is zero every first Selmer class is genuine, including the mark. In the case $s_t=1$ and $\eta$ outside the torsion Kummer image, finding a central zero is equivalent to realizing the mark. Indeed, any central zero forces rank at least two, so the left side vanishes. Conversely a genuine class outside the torsion image forces positive rank. For a general $s_t$, positive rank by itself need not put the mark in the free Kummer image.

## Quantifier boundary

A soluble input forces one cubic field with the entire collection of rank lower bounds, even after imposing independence from arbitrary fixed auxiliary fields. The construction uses the Hilbert property under the very solubility hypothesis one wants to decide. It gives no bound on the discriminant of the first successful specialization. Also, nonvanishing for every nontrivial character in [Theorem 14.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L7069-L7084) would force every such new rank to be zero. That theorem uses sufficiently large auxiliary primes. Direct use in the cubic rank-forcing direction is therefore impossible. The simultaneous extension and the integral index condition above are separate requirements.
