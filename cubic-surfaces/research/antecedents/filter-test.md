> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# A stress test for the filtered dual-column argument

29 December 2026. This is a module calculation, not an arithmetic example. It tests conclusions using only the transferred chains and the first and higher forms of the empty mask.

Let D=g−1 for g of order n=3^j, T=D/λ, N=Σg^i. Fix d≥2, H≥1, M=H+d, a∈O and R≥0. Use old coordinates x (the mark), y (terminal dual) and p (genuine), old matrix diag(λ^d,λ^d,0), targets of x,y dual to y,x up to units. The old finite obstruction has a hyperbolic pair of length d and x is not an old point. Use equations
\[
 \lambda^d x+Ty=0,\quad \lambda^d y=s,\quad T p=a\lambda^H t_R,\quad
 (1+T)t_i=t_{i-1},\quad t_0=s,\quad \ell=x+\lambda^H p .
\]
Clear T-equations by λ. Take local coordinates y,p, q_y=−λ^d x, q_p=aλ^H t_R with D(y,p)=λ(q_y,q_p). At the ordinary component q_y=q_p=0. The retained W is the mark, the first readings on its complement are (y,p), and the local form is diagonal and perfect. The ordinary augmented object with ℓ=0 after eliminating x,s has off-diagonal entries λ^{H+d} and aλ^{H+d} and zero diagonal on y,p, exactly the desired terminal pair. Primitive integral solutions have y=p=s=t_i=0 modulo π, x free.

For each high primitive u of order >3^{l₀}, l₀≥1, use
\[
 x={1\over 1-a\lambda^{2M}T^{-2}(1+T)^{-R}},\quad
 y=-\lambda^d T^{-1}x,\quad s=-\lambda^{2d}T^{-1}x,\quad
 t_i=(1+T)^{-i}s,\quad p=-a\lambda^{H+2d}T^{-2}(1+T)^{-R}x .
\]
Here v_λ(T)≤1/e−1, e=3^{l₀}. These normalized solutions converge and have the predicted parameter-degree gain. Their integral series in T^{-1} have nonconstant coefficients divisible by λ^d, and the x constant is one. Other constants vanish except q_y.

Let P_l=((1+D)^{3^{l₀}}−1)/D, P=N/P_l. Define A_k to equal P_l P(0) T^{-k} on all high components and zero elsewhere. Then
\[
 A_0=P_l(P(0)-P),\qquad A_{-i}=P_lP(0)D^i/\lambda^i\quad(i>0).
\]
For k≥1 take C_k the Taylor polynomial through degree k of P(0)/P(D). Then
\[
 A_k=\lambda^k P_l {P(0)-P(D) C_k(D)\over D^k}.
\]
The numerator vanishes to order k+1, giving zero at augmentation. Roots of P have valuation at most 1/e, hence coefficients of C_k have valuation ≥−k/e. Thus A_k belongs to λ^{⌈k(1−1/e)⌉}Ω.

For a row F=Σ c_k T^{-k}, the S-coordinate is Σ c_k A_k. The Y_i-coordinate is λ^{-1} Σ c_k A_{k−i}, ignoring constant signs. These converge and are integral through i≤2(j−l₀)−1, including k=i since c_i divisible by λ^d. They give
\[
 S\equiv-N\eta\bmod\lambda,\quad D S=\lambda^2 Y_1,\quad
 DY_i=\lambda Y_{i+1},\quad \ell(Y_i)=A_{-i}/\lambda .
\]
Each fixed list of the last readings vanishes to arbitrary precision with j large. For fixed i the parameter terms vanish to arbitrary precision as R grows, since for a^k in x the inverse degree is at least k(R+2), with coefficient divisible by λ^{2Mk}. All equations hold on the integral norm-zero rows as they do on their rational components.

**Limitation.** The shift that removes all the unit modes cannot be assumed both inexpensive in degree and low-degree in a through the later divisions. This issue occurs even for the two-coordinate terminal pair. A proof must use some additional property. The model has no signed skew constraint on the unaugmented primitive problem, no genuine Galois cochains, and asserts nothing about constructing active masks.
