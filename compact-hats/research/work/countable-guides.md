# Countably many eventual-difference factors

This note extends the quotient and preservation calculation to all finite exponents \(2\le e<\omega\). Write
\[
 \tau_e=B^{+e},\qquad L=B^{+\omega}=\sup_{e<\omega}\tau_e,\qquad
 \Theta=B^{+\omega+4}.
\]
At a projected ceiling use the analogous lower-case parameters. The convention is the full support product, including across the countably many exponents. Assume ground GCH and the same extender hypotheses at this longer length.

## Product bounds

At exponent \(e\) allow any \(\le B\) many factors \(D_{\tau_e}(X_h)\) on arbitrary row sets, with full support. In particular one can combine the vector of top guides and one independently indexed block of active rectangles. The product at this exponent is \(<\tau_e\)-closed and \(\tau_e^+\)-Knaster by a delta system on tagged rows of total size \(<\tau_e\), matching all heights and the root arrays. This uses \(\tau_e^{<\tau_e}=\tau_e\).

The whole product is \(<\tau_2\)-closed and \(L^{++}\)-Knaster. Indeed the tagged supports have size \(\le L\) and there are at most \(L^L=2^L=L^+\) height and root patterns. Use \((L^+)^{<L^+}=L^+\) for the delta system. The stronger \(L^+\)-cc is false even for one fixed nonempty row set at each exponent. Use a single row and one column at each exponent and vary the color sequence. This gives \(\prod_{e\ge2}\tau_e=L^+\) pairwise incompatible conditions. The lower bound follows from König's theorem and the upper from GCH.

For each finite \(e\ge2\), force the factors at exponents \(\ge e\) first. They are \(<\tau_e\)-closed. If \(e>2\), the finite group of smaller exponents is \(\tau_e\)-Knaster there, by the delta-system argument at \(\beta=\tau_{e-1}\) with \(\beta^{<\beta}=\beta\). The empty lower group at \(e=2\) causes no exception. In particular \(\tau_e\) is preserved, and so is \(L\), the singular supremum of these cardinals.

**The successor of the singular supremum.** In the high extension \(\operatorname{cf}((L^+)^V)\ge\tau_e\), by closure. The low forcing preserves that lower bound by its chain condition. Concretely a name for a sequence of length \(\delta<\tau_e\) is covered by a set of \(<\tau_e\) possible values in the high extension. This applies for every finite \(e\). Thus the final cofinality is at least \(L\). It cannot equal \(L\), since \(L\) is singular, so it is \((L^+)^V\). This proves preservation of its regularity without any \(L^+\)-cc claim. The same argument applies to any ground ordinal of cofinality \(L^+\). Above this, the \(L^{++}\)-cc handles preservation directly. Below \(\tau_2\) use closure. Thus the full product preserves cardinals and cofinalities.

## The forcing and the quotient

In each ultrapower the internal antichains of the new rectangle product use at most \(L^+\) rows. This is strictly below \(\Theta\), so using an internal enumeration and \(H_\Theta\subseteq M\) still makes the restriction of any exterior condition to those rows internal. All the codes of earlier vectors, including their row representatives, have size \(<\Theta\). The antichain sweep at a normal value has at most \(b^{+\omega+1}\) recorded rectangles per lower choice, with \(\le b^{+\omega}\) rows per rectangle. Thus the total still fits in the normal address bound \(T=b^{+\omega+4}\). In the height induction, a pulled-back rectangle product on an \(i\)-domain has at most \(\kappa_i^{b^{+\omega}}=\kappa_i\) possibilities because \(\kappa_i\) is inaccessible. Projection to any designated subrows works componentwise. Countability of the exponent set changes none of the direct closure estimates.

Let \(\lambda\) be the supremum of the critical points of a segment with top parameter \(B\). After projecting all its permanent top guides, the quotient has the \(\lambda^{++}\)-cc by the same argument as in the finite case. Each nonroot amalgam uses the restriction to the two seed row sets, now of combined size at most \(L\). Over the guide exponents \(\ge e>2\) only, the quotient has the \(\tau_e\)-cc by including the smaller exponents in the delta system at \(\beta=\tau_{e-1}\). With no guide projection at all use \(L^+\) for the delta-system parameter and obtain the \(L^{++}\)-cc.

## At adjacent active cuts

Take \(i,i+1\) active, with parameter \(b_i\), \(T_i=b_i^{+\omega+4}\), \(\lambda_i=\bar\kappa_i<b_i\). Use the upper factor at \(i+1\), the active \(f_i\), and the address forcing \(C_i\) first. As in the finite argument the first two keep the short codes of length \(\le\kappa_i\) in \(T_{i+1}\) unchanged. The address factor then keeps codes of length \(\le T_i\) unchanged. The remaining factors are the projected system \(P_{<i}\) of ground size at most \(T_i\) and the independent active rectangle product \(R_i\) on rows \(T_{i+1}\). All ordinal codes for \(P_{<i}\) and its order may be taken below \(T_i\).

Project the permanent top guides \(U\) of \(P_{<i}\) and force \(U\times R_i\) first. This is exactly the product calculation above at \(B=b_i\), and all short arithmetic used there holds by the unchanged codes. The remaining quotient \(P_{<i}/U\) still has the \(\lambda_i^{++}\)-cc. Its delta-system calculation needs only the arithmetic at \(\lambda_i^+\), preserved since \(U\times R_i\) is \(<b_i^{++}\)-closed. Consequently all cardinals from \(\lambda_i^{++}\) through the endpoint, including \((b_i^{+\omega})^+\), are preserved.

For the smaller-cardinal conclusions one can also force \(U\) first and then interchange \(P_{<i}/U\) and \(R_i\). The active \(R_i\) remains \(<b_i^{++}\)-closed after \(U\), so Easton's lemma makes it \(\lambda_i^{++}\)-distributive after \(P_{<i}/U\). Equivalently every proposed small collapse name over \(U\times R_i\) using the quotient has a nice code of length \(\le\lambda_i^+\) already over \(U\). Hence all conclusions below \(\lambda_i^{++}\), including the separate singular-successor proof for \(\lambda_i^+\), follow from the stand-alone calculation for \(P_{<i}\). This avoids assuming that large dense families or the Prikry property are absolute after the active rectangles have been added.

For these size and preservation arguments a shorter endpoint \(B^{+\omega+2}\) would also suffice, since \(L^+<B^{+\omega+2}\). This observation concerns the forcing bounds only.
