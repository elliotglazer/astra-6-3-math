> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Finite cofactor test on a moving Gauss disc

29 December 2026. Conditional note for the balanced-depth proposal in e8-initial, following §93 there.

## 1. Setup and two minors

Let O be the Eisenstein DVR, $v(\lambda)=1$, $v(3)=2$, $R=O[[t]]$, $x=1+t$, $Q=3^a$, $\sigma x=x^{1+Q}$. Let $J=3^d$ grow polynomially in a and take Gauss valuation $w(t)=c/J$ for fixed $c>0$. Work in the completed Gauss fraction field. Take $s=3a$ distinct high primitive levels as in e8-initial §102, P the product of their irreducible polynomials. Then $w(P)=s$ as each factor is $x^{Q3^{i-1}}-\zeta^{\pm1}$ and $w(x^{Q3^{i-1}}-1)\ge2a-O(\log a)$.

Use a presentation on b generators of a module M with nonzero fibre at each chosen primitive factor. Write $W=e_1$ and assume H descends as $U\sigma$ with U integral and $U+1$ invertible over R. Choose b−1 relation columns A such that
$$
     g=\det[W,A],\quad {\rm ord}_t(g\bmod\lambda)=O(J).
$$
This is the **first minor**, without H columns. Write $\ell W=1,\ \ell A=0$ over the Gauss field. Then $w(g)=O(1)$ and $\ell$ has valuation bounded below.

This first minor exists if the preliminary estimates (235a,b,g) and the nilpotence in §102 hold on the indicated jets. Indeed after (235g) repeat (235a,b) with $N^2=0$, giving $t^{O(J)}M\subset RW+\lambda M$ by Nakayama. Here $N=H-1$. If b is bounded, the length of $M/(\lambda,W)$ is $O(J)$. Smith over the residual DVR gives the claimed minor. For delayed unit powers, fixing B and replacing r by 2 here only concerns **residual** nilpotence, not the number of selected levels.

## 2. The quantitative derivative

Write $O_w(h)$ for an error of valuation at least h. For any genuine relation C, $g\ell C$ is divisible by P since it is the determinant with W replaced by C. This uses distinct prime factors, not pairwise comaximality. Thus
$$
    \ell U=u\sigma\ell+O_w(s-O(1)),\qquad u=\ell U W .
$$
Indeed both sides annihilate $\sigma A$ to this accuracy and agree on W. Inverting $[W,\sigma A]$ has bounded cost. Assume an integral tensor representative B with invariance $U\sigma(B)U^t=B$ up to the relation columns in either factor and $O_w(s-O(\log a))$ integral error. A known scalar unit gauge can first be undone.

Suppose $b_*=\ell B\ell^t$ has valuation at most $O(\log a)$. Then
$$
    u^2\sigma b_*=b_*+O_w(s-O(\log a)).
$$
On this Gauss field $\delta=x\log(x)\partial_t$ loses $O(\log a)$ digits and $\sigma=1+Q\delta+O_w(4a-O(\log a))$ in operator valuation. Indeed $\min_n(c n/J-2v_3(n))\ge -2d-O(1)$ and the higher binomial substitution terms on a monomial are bounded by the square of the relative change. Apply the quotient rule and then complete. It follows $u$ or $-u$ is $1+O_w(2a-O(\log a))$. The latter sign is impossible by multiplying $\ell(U+1)$ by the integral inverse.

Subtract $\sigma b_*$ and divide by $Q(u+1)\sigma b_*$. With $D=U-1$ we get
$$
 \ell D/Q=\delta\ell-\frac{\delta b_*}{2 b_*}\ell
                     + O_w(a-O(\log a)).                     \tag{1}
$$
Thus $g\ell DW/Q$ is analytic and approximates $-g\delta b_*/(2b_*)$ to the same accuracy. This gives an **A-only** bound.

## 3. Counting distinct interior roots with finite precision

Write $b_*$ as $P_0/P_1$ with both factors analytic of valuation $O(\log a)$ and Gauss error $O_w(a-O(\log a))$ if needed. By (1) the analytic function
$$
 2(g\ell DW/Q) P_0P_1+g(P_1\delta P_0-P_0\delta P_1)
$$
has valuation at least $a-O(\log a)$. Thus for any list of n distinct roots $\alpha_i$ of either factor in this closed disc, if
$$
 \max_i v((P_1\delta P_0-P_0\delta P_1)(\alpha_i))=o(a),
 \quad \max_i\sum_{j\ne i} v(\alpha_i-\alpha_j)=o(a)
$$
then $\operatorname{ord}_t(\bar g)\ge n$.

Indeed $v(g(\alpha_i))\ge a-o(a)$ uniformly. Interpolate its values by a polynomial of degree less than n over a finite splitting field. By the second hypothesis and integrality of the roots this polynomial has all coefficients of positive valuation. Its subtraction from g is divisible by $\prod_i(t-\alpha_i)$ over the integral power series ring, successively dividing by each distinguished linear factor. Reduce modulo the maximal ideal.

For a fixed number of disjoint packets $x^J=b_i$ with $b_i$ units close to one, the separation sum for the full union equals $2d+\sum_{j\ne i}v(b_i-b_j)$ by differentiation, hence is $O(\log a)$ if the individual differences have such valuation. For more general packets it suffices to estimate the derivative of their distinguished product. If $P_0/P_1$ involves nontrivial fixed powers, replace the logarithmic derivative by the weighted sum before clearing denominators, so a packet of multiple zeros is counted only once.

## 4. Why a mixed minor has a different count

Use $C(u)=C-uY$ with columns of C either actual relations or $D v$, and columns of Y zero or v respectively. Then
$$
 \det C/Q=(\delta\ell)Y\,\operatorname{adj}(C)W
       +\frac{\delta b_*}{2b_*}\Delta'(0)+O_w(a-O(\log a))
$$
where $\Delta=\det C(u)$. Indeed $\ell C/Q$ is given by (1) times Y. The columns of $\operatorname{adj} C$ are multiples of $\operatorname{adj}(C)W$ by the entries of $\ell$, up to $O_w(2a-O(\log a))$: replace the first row of C by $\ell C$, then all cofactors deleting any other row have large valuation. Apply the determinant derivative.

At ordinary zeros of $b_*$ away from the poles of $\ell$ this charges the mixed derivative. At a pole of $\ell$ the other term can also have a pole. In the abstract limiting two-generator example
$$
 e=W,\quad \ell=(1,1/p),\quad D=\binom{-1}{p}(\lambda,1),
 \qquad p=t-\lambda,\qquad C=D,\quad Y=1_2 ,
$$
the minor $\det[W,De_2]=p$ has a zero at $p=0$, whereas $-\Delta'(0)=p-\lambda$ does not. This is just an obstruction to an algebraic inference, not a Kummer construction. It persists with $DW$ divisible by $\lambda$ and $D^2=0$ modulo $(\lambda,t)$. Thus one cannot simply add the W-frame denominator count to the mixed intrinsic numerator count.
