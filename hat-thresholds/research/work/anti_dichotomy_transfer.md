# A dimension-free transfer for weighted visibility products

These notes give the analytic lemma used in the auxiliary-request approach. All spaces may be finite. The proof uses normalized expectations.

## Setting

Primitive independent variables have at most \(r\) viewers each among \(d\) actors, where \(r\) is constant. At actor \(i\) the enlarged observation is denoted by \((x_i,z_i)\). The \(x_i\) are the ordinary inputs. The \(z_i=(Z_{i,v}:v\in V_i)\) are independent, centered, variance-one, real Bernoulli scores, bounded in absolute value by \(B\). They are independent of \(x_i\), and may be part of other actors' ordinary inputs. Each actor gets a color in a fixed set of \(b\ge2\) colors.

Write \(M_i\) for the portion of the enlarged observation seen by another actor of its own color. For each other color \(\ell\), let \(D_{i,\ell}\) be \(M_i\) together with the portion of the observation seen by anyone of color \(\ell\). A cylinder test is a product of one function of absolute value at most one on each \(D_{i,\ell}\). Its ordinary version omits all the \(z_i\)'s. The cut norm is the supremum of the absolute correlation with such tests.

Let \(G_i(x_i)\ge0\) have uniformly bounded moments of each fixed order. Suppose the ordinary cut norm of \(G_i-1\) is \(o(1)\), uniformly in \(i\). For any nonnegative functions \(H_{i,v}(x_i)\) with \(\sum_v H_{i,v}\le G_i\) and any fixed tolerance \(\delta>0\), there are \(h_{i,v}\ge0\) with \(\sum_v h_{i,v}\le1\) and
\[
 \sup_{|c_v|\le1}
 \left\|\sum_v c_v(H_{i,v}-h_{i,v})Z_{i,v}\right\|_{\rm cut}
 \le\delta .
\]
Here the coefficients and tests may be complex by splitting into real and imaginary parts and decreasing the initial tolerance.

## Proof of the vector transfer

Fix one actor and omit its index. If the approximation fails, finite-dimensional separation or minimax gives a convex combination of real tests with coefficients
\[
 a_v(x)=\mathbb E_\lambda c_v^\lambda
            \mathbb E_z g^\lambda(x,z) Z_v
\]
such that
\[
   \mathbb E\sum_v H_v a_v >
       \mathbb E\max(0,\max_v a_v)+\delta .
\]
Signs may be incorporated into the tests. Bessel's inequality and convexity give
\(\sum_v a_v(x)^2\le1\). The displayed gap therefore implies a correlation exceeding \(\delta\) between \(G-1\) and \(m(a)=\max(0,\max_v a_v)\).

For every fixed integer \(p\ge2\), the power sum \(\sum_v a_v^p\) is uniformly approximable by a linear combination of ordinary cylinder tests with bounded sum of absolute coefficients, independently of the number of labels. To see this, first fix \(p\) independent choices of the tests in the convex combination. For each \(v\) take \(p\) independent copies of its score with joint density tilted by
\[
      1+\rho\left(\prod_{q=1}^p c_v^{\lambda_q}\right)
                          \prod_{q=1}^p Z_v^q
\]
relative to the original product, independently over \(v\). This is a probability density for \(0\le\rho\le B^{-p}\). The expectation \(F(\rho)\) of \(\prod_q g^{\lambda_q}(x,z^q)\) under this law is a convex average of ordinary cylinder tests, since the scores can be fixed before evaluating them. The coefficient of \(\rho\) in \(F\) is the desired power sum before averaging over \(\lambda_q\). The sum of absolute values of all coefficients of \(F\) is at most one. Indeed each coefficient of degree \(s\) sums over \(s\)-subsets \(U\) of labels, and its summand is bounded by \(\prod_q|\widehat g_q(U)|\) where the Fourier functions are \(\prod_{v\in U}Z_v\). Apply Cauchy--Schwarz to two copies, Bessel to each, and the unit bound to the remaining copies. Consequently \((F(\rho)-F(0))/\rho\) has uniform error at most \(\rho\) as an approximation to the coefficient of \(\rho\).

Finally, for \(p>2\),
\[
 m(a)\le \left(\sum_v(a_v)_+^p\right)^{1/p}
                 \le m(a)^{1-2/p}.
\]
The endpoints are uniformly close for large \(p\). Approximate the continuous function \(s\mapsto(s_+)^p/s^2\) (value zero at zero) by a polynomial on \([-1,1]\), then use \(\sum a_v^2\le1\). Approximate the final root by a polynomial on a fixed compact interval, extending it continuously to negative inputs by the positive part. Products of cylinder tests remain cylinder tests. This uniformly approximates \(m(a)\) by combinations as above. Since \(\mathbb E|G-1|\) is bounded, the claimed correlation contradicts ordinary cut pseudorandomness. This proves the transfer.

## Many residuals can be discarded at exponential accuracy

For each \(i\) use any factor with uniformly bounded moments of all fixed orders. If a positive fraction of the factors have enlarged cut norm at most \(\delta\), their joint product has expectation at most \(\exp(-Cd)\) in absolute value for any prescribed \(C\), by choosing \(\delta\) sufficiently small depending on the fraction, \(C,b,r\), and the moment constants.

Indeed choose one color with a linear number \(A\) of such actors, and hold fixed all variables except the coordinates private to a single member of \(A\) among its whole color. These private blocks are disjoint. Other actors of the chosen color are now constant. Remove the remaining colors one at a time by Cauchy--Schwarz, duplicating all unfixed coordinates not seen by the color being removed, with earlier copies treated together. Each removed factor and its copies costs \(\exp(O(d))\) altogether by moment bounds and read-\(r\) Hölder. In a version with unbounded factors this can be done first for uniformly clipped factors, or by Hölder on the conditional cost factors, as detailed below.

The surviving \(2^{b-1}\)-vertex box factors at \(A\) integrate independently over their private blocks. The conditional box expectation \(Q_i\) is nonnegative by the iterated square identity. In the unconditional expectation of \(Q_i\), freeze every variable in copies other than the first except coordinates shared with the first copy. Each other vertex is then a function of a subset of some \(D_{i,\ell}\), as there is a duplication step at which the two copies differ. With original factors bounded by \(K\), the enlarged cut test gives \(\mathbb E Q_i\le K^{2^{b-1}-1}\delta\). For general factors, clipping at a sufficiently large fixed \(K\) **only at the other vertices of this single box** costs \(o_K(1)\) by Hölder, uniformly in \(d\), and leaves the first factor unchanged. All fixed moments of \(Q_i\) are bounded uniformly.

For clarity, conditional Cauchy--Schwarz bounds the absolute conditional product by
\[
  \left(\prod_{i\in A} Q_i\right)^{1/2^{b-1}}
              \prod_{\ell} C_\ell ,
\]
where the \(C_\ell\)'s are the bounded-number-of-copies conditional square costs of the removed color factors, with their appropriate positive root powers, together with the absolute values of the frozen same-color factors. Their product has bounded fixed moments of size \(\exp(O(d))\) by Jensen and Hölder, since each original primitive (all its copies grouped together) is used by at most \(r\) actors. Apply Cauchy--Schwarz to separate these costs from the \(Q_i\)'s. Each \(Q_i\) uses only the frozen coordinates of its actor, so ordinary read-\(r\) Hölder bounds the remaining product by the corresponding product of powers of \(\mathbb E Q_i^{2r/2^{b-1}}\). Each such expectation can be made arbitrarily small by interpolation with the fixed moment bounds and the estimate for \(\mathbb E Q_i\).

## Preserving conditional prediction bounds

Suppose actor \(i\) can name a target \(v\) of at most \(k\) viewers, each of whom sees \(Z_{i,v}\), and \(W_{ij}\) denotes the intersection of the ordinary input sets of \(i,j\). Suppose
\[
 \mathbb E[H_{i,v}\mid W_{ij}]\le a\qquad (j\in v)
\]
for some fixed \(a>0\). For one \(j\), list all \(v\ni j\) for which \(\mathbb E[h_{i,v}\mid W_{ij}]>2a\). Its length is at most \(1/(2a)\), and the sum of the expected lengths over all \(j\) is at most \(k/(2a)\). These lengths have uniformly bounded exponential moments after summing, by read-\(r\) Hölder over \(j\). Group the lists by color \(j\); use \(M_i\) for \(j\) of \(i\)'s color. A sum of \(Z_{i,v}\) over the lists in one group, trimmed to a sufficiently large constant number of entries, is a bounded cylinder function. The \(Z_{i,v}\)'s are orthonormal independently of \(x_i\). Pairing with the vector discrepancy above proves that the total mass of \(h\) on listed entries can be made arbitrarily small, by first choosing the trim level and then \(\delta\). Deleting all listed entries gives the conditional bound \(2a\) and costs arbitrarily little in any fixed \(L^p\) norm for the linear score sum, since the removed masses are bounded by one.

For the same-color group, \(M_i\) in this argument includes all ordinary coordinates of \(i\) individually shared with any other actor of its color and the corresponding shared score entries. It is included in every cylinder sigma algebra.
