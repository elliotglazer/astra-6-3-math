# Closed elementary submodels with several prescribed cofinalities

Let \(\rho\) be an infinite cardinal, \(c=2^\rho\), and let \(m\ge1\) be finite. Let \(\lambda_i\), \(i<m\), be distinct regular cardinals above \(c^{+(m+1)}\), in any order. Set \(\theta_i=c^{+(i+1)}\), so \(\theta_i^\rho=\theta_i\) by finite induction. Any prescribed parameters in sufficiently large \(H_\chi\) belong to some
\[
 S\prec H_\chi,\qquad |S|=c^{+m},\qquad {}^\rho S\subseteq S,\qquad
 \operatorname{cf}(\sup(S\cap\lambda_i))=\theta_i\quad(i<m).
\]
Here and below one may prescribe a set of at most \(c^{+m}\) parameters, asking that each be a member.

**Proof.** We use Shelah's theorem that if \(\theta,\lambda\) are regular and \(\theta^+<\lambda\), then some stationary subset of \(\lambda\cap\operatorname{cof}(\theta)\) belongs to the approachability ideal. See [Jakob and Poveda, *On Shelah's Approachability Ideal*, Fact 2.21(1)](https://alejandropovedaruzafa.com/wp-content/uploads/2025/08/ShelahsApproachabilitywebsite.pdf#page=8), citing Cummings, Theorem 9.2. Thus we can fix a list \(\langle a^i_\xi:\xi<\lambda_i\rangle\) of subsets of \(\lambda_i\) of size less than \(\theta_i\) and stationarily many \(\delta<\lambda_i\) of cofinality \(\theta_i\) having an unbounded \(A\subseteq\delta\) of order type \(\theta_i\) whose proper initial segments all occur on this list before \(\delta\). Discarding oversized entries does not affect these witnesses.

Write \(D=c^{+m}\). For each regular ambient size \(\gamma\) used, fix finitary Skolem functions for \(H_\gamma\). Let \(L_\gamma(B)\) be the least subset of \(H_\gamma\) containing \(B\) and closed under these functions and the operation sending a \(\rho\)-tuple to the tuple itself. Use this operator on sets \(B\) of size at most \(D\). It produces an elementary submodel of size at most \(D\) by \(D^\rho=D\), iterating through \(\rho^+\) stages. Every member is obtained already from a subset of at most \(\rho\) of the generators, by induction on those stages.

Choose regular \(\chi=\gamma_0<\cdots<\gamma_m\) so large that \(H_{\gamma_{l+1}}\) contains \(H_{\gamma_l}\) and the operator \(L_{\gamma_l}\) as sets. Start in \(H_{\gamma_m}\) with a \(\rho\)-closed elementary submodel \(H\) of size \(D\) containing all the parameters, lists, cardinals and lower operators, and containing \(D\) as a subset. At each step go from \(H\prec H_{\gamma_{l+1}}\) to a model in \(H_{\gamma_l}\), treating the \(\lambda_i\)'s in **decreasing cardinal order**. Put \(H_0=H\cap H_{\gamma_l}\), \(L=L_{\gamma_l}\), and let the current index be \(i\).

Choose an approachable \(\delta\) from the specified stationary set which is closed under
\[
 \xi\longmapsto \sup\{\zeta+1:\zeta\in L(H_0\cup a^i_\xi)\cap\lambda_i\}.
\]
These are ordinals below \(\lambda_i\) by regularity. Let \(A\) witness approachability, and replace the model by \(H'=L(H_0\cup A)\). Every element of \(H'\) uses at most \(\rho\) members of \(A\), hence only a proper initial segment of \(A\). Closure of \(\delta\) gives \(\sup(H'\cap\lambda_i)=\delta\).

For each already treated \(\lambda_j>\lambda_i\), any ordinal of \(H'\cap\lambda_j\) belongs to \(L(B\cup a^i_\xi)\) for some \(B\subseteq H_0\) of size at most \(\rho\) and some \(\xi<\lambda_i\). Such \(B\) belongs to \(H\) by \(\rho\)-closure. The ordinal
\[
 \sup\{\zeta+1:\xi<\lambda_i,\ \zeta\in L(B\cup a^i_\xi)\cap\lambda_j\}
\]
is below \(\lambda_j\) by regularity, and belongs to \(H\) by elementarity with parameters \(B,L,\lambda_i,\lambda_j,\vec a^i\). Therefore the supremum at \(\lambda_j\) is unchanged. All lower operators and initial parameters remain available. After \(m\) steps this gives the asserted model. In particular no hypothesis \(\lambda_i^\rho<\lambda_j\) for the pair of lengths has been used.

## Passing to coordinate cofinalities

Suppose that \(\rho\) is regular and \(T_{\xi,i}\), \(\xi<\rho\), are regular cardinals eventually exceeding \(D\), and for each \(i\) the product \(\prod_{\xi<\rho}T_{\xi,i}\) has a strictly increasing cofinal scale \(\langle f^i_\alpha:\alpha<\lambda_i\rangle\) modulo the bounded ideal. Choose \(S\) as above containing these objects and \(\rho\) as a subset. Then for all sufficiently large \(\xi\),
\[
 \operatorname{cf}\bigl(\sup(S\cap T_{\xi,i})\bigr)=\theta_i\quad(i<m).
\]

Indeed fix \(i\). On a tail put \(\gamma_\xi=\sup(S\cap T_{\xi,i})<T_{\xi,i}\). Choose a cofinal strictly increasing \(\theta_i\)-sequence in \(S\cap\lambda_i\). The associated scale terms lie pointwise below \(\gamma_\xi\) there and are cofinal in \(\prod\gamma_\xi\) modulo bounded sets. Given \(g\) in that product choose pointwise larger members of the corresponding \(S\cap T_{\xi,i}\); the whole tuple (padded by zeros) is in \(S\) by closure. By elementarity some index in \(S\cap\lambda_i\) dominates it, and a larger chosen index works. On **every unbounded subset of the tail** the same restricted sequence is still strictly increasing and cofinal, since partial tuples can be padded.

If the coordinate cofinalities are larger than \(\theta_i\) on an unbounded set, the chosen terms there have a pointwise strict bound below the \(\gamma_\xi\), a contradiction. If smaller on an unbounded set, choosing pointwise cofinal subsets there yields a cofinal family of size at most \((\theta_i^-)^\rho=\theta_i^-<\theta_i\), contradicting strict increase and regularity of the scale length. This proves the claim without any extra goodness hypothesis on the scales.
