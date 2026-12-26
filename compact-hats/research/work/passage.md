# Passage to the rank segment and simultaneous finite games

This check assumes the ground data, activation and factorization, strong Prikry property, permanent-guide projections, and scale conclusions of the other lemmas. It uses no collapses. It covers a countably infinite set of scales.

## Local estimates

Write \(\eta\) for the first inaccessible limit of supercompacts in the GCH ground model. Assume the ground construction gives the increasing cofinal sequence \(\langle\kappa_i:i<\eta\rangle\), with \(\lambda_i=\bar\kappa_i\) and \(\lambda_0=\omega\). Write
\[
 T_{i,e}=b_i^{+e}\quad(2\le e<\omega),\qquad
 \Omega_i=\sup_{2\le e<\omega}T_{i,e},\qquad
 \Theta_i=\Omega_i^{+4}.
\]
At active levels the displayed ordinals and \(\lambda_i<b_i<\kappa_i\) are fixed by the condition, with \(b_i,\kappa_i\) inaccessible in the ground. Future assertions use these ground ordinals. No claim that the whole interval of cardinals at a cut is unchanged is needed.

Fix \(i<\eta\), and pass to a cone on which \(0,i,i+1\) are active. Write \(T=\Theta_i\), \(L=\Theta_{i+1}\), \(\gamma=T^+\). Include the final finite binary Cohen forcing \(F\) on \(\Theta_0\). Since level 0 is active its domain is fixed, so it is an independent factor on this cone. By active-cut factorization the forcing is equivalent to cones in the product
\[
 A_{i+1}\times H_i\times Q_i\times R_i,
\qquad
 \begin{aligned}
 H_i&=\operatorname{Fn}_{<\kappa_i^+}(L,\kappa_i),\\
 Q_i&=\operatorname{Fn}_{<\gamma}(L,T),\\
 R_i&=P_i^{T}\times D_i(L)\times F.
 \end{aligned}
\]
Here \(A_{i+1}\) retains the active \(f,c,r\) at \(i+1\) and all higher data, including all permanent vectors on its side of the cut. The lower projected \(P_i^T\) contains the vector \(U^i\). The factor \(D_i(L)=\prod_{2\le e<\omega}D_{T_{i,e}}(L)\) uses full support. The active \(f_i\) extends a fixed initial function. In particular its normal value is already assigned. Requiring all address and rectangle rows to lie in its domain gives a dense subset of the displayed product. Their union has size at most \(T<\kappa_i\). This does not require any division of a limit-length \(P_i^T\) at a last lower point.

There is a convention concerning \(U^{i+1}\). In the ordinary split at \(i+1\) it is in the part below the cut. Since \(i\) is also active there are no inactive levels between these two cuts. This vector has no obligations and can be treated as a separate independent factor on the upper side. In the following first apply the tree argument to the usual upper factor, then force with this vector before \(H_i\). The vector forcing has a ground enumeration of length at most \(L\), by guide coding at its ceiling. The tree argument gives no new sequences of length \(\le\kappa_i\) in \(L\), so the vector forcing retains its closure for chains of length \(\le\kappa_i\) and preserves both conclusions of that argument.

The first factor adds no sequences of length \(\le\kappa_i\) of ordinals below \(L\). Indeed one application of the strong Prikry property gives a finite tree deciding a single entry on its leaves. Homogenize the \(L\) colors, fewer than the critical point of every new activation, and use predensity for a direct decision. Direct closure \(<b_{i+1}^{++}\) suffices to repeat for \(\kappa_i\) entries. Thus every proposed sequence of at most \(\kappa_i\) conditions of \(H_i\) is old, by coding its domains and values with at most \(\kappa_i\) ordinals below \(L\). Hence \(H_i\) is still \(<\kappa_i^+\)-closed there. After both factors, call the intermediate model \(M\). It still has no new such short codes. In particular all cardinals and cofinalities at most \(\kappa_i\) have their old values.

The element counts used below are bounds by ground ordinals. All conditions of \(P_i^T\) have codes in \(T\) by the guide representation lemma, including at limit \(i\). Every condition of \(D_i(L)\), \(Q_i\), \(F\) has a code of length at most \(T\) in \(L\). The ground GCH estimate \(L^{\kappa_i}=L\) bounds the size of \(Q_i\times R_i\) by \(L\). The old \(Q_i\) is still the full displayed partial-function forcing in \(M\). It is \(<\gamma\)-closed and \(\gamma^+\)-Knaster by \(\gamma^{<\gamma}=\gamma\) and the delta-system argument.

### Countably many rectangle factors

At any cut with parameters \(b,\Omega,\Theta\) as above, the product of all rectangle factors with fewer than or equal to \(b\) tagged copies per scale is \(\Omega^{++}\)-Knaster. At each scale \(e\) each condition has fewer than \(b^{+e}\) rows in total at that scale. Overall there are at most \(\Omega\) tagged rows. Let \(\zeta=\Omega^+\). Ground GCH gives
\[
 \zeta^{<\zeta}=\zeta,\qquad \Omega^\Omega=\zeta .
\]
In a family of size \(\zeta^+\), obtain a delta system of tagged rows of that size. Heights in every factor and all data on the root have at most \(\zeta\) possible values altogether. Matching them leaves coordinatewise unions as common extensions. This applies to \(D_i(L)\) and to the product of that forcing with the entire top guide \(U^i\). All estimates hold in \(M\) and after \(Q_i\) since no sequences of length \(\le T\) of the relevant small ordinals have changed.

For each **fixed** finite \(e\ge2\), the product of factors with indices at least \(e\) is \(<T_{i,e}\)-closed. Its complement has finitely many scales, each strictly smaller than \(T_{i,e}\). This split avoids any inference from downward iteration through all the infinitely many scales. For the integration lemma the same count over an internal maximal antichain uses at most \(\Omega^+\) tagged rows, still below \(\Theta\), so the \(H_\Theta\) coding proof of regular subforcing applies to all scales jointly.

In \(M\), \(R_i\) is \(\gamma\)-cc since \(P_i^T\times F\) has size at most \(T\) and \(D_i(L)\) is \(\Omega_i^{++}\)-Knaster. Thus \(Q_i\times R_i\) is \(\gamma^+\)-cc. In particular \(\kappa_i\) remains regular and a cardinal. This holds for every \(i\), by density of the cuts.

### Precise preservation below \(\kappa_i\)

Force over \(M\) first with \(Q_i\), adding no sequences of length \(\le T\) of ordinals. For each \(e\), project the remaining forcing to the high components \(U^i_{\ge e}\times D_{i,\ge e}(L)\). This projection is legitimate because the permanent-vector inequalities persist when only the top guide is strengthened. The projected forcing is \(<T_{i,e}\)-closed and the quotient is \(T_{i,e}\)-cc. For the latter apply the permanent-guide quotient proof including the low active factors as separately tagged extra rows in the same delta system, and the finite Cohen factor by its Knaster property. At \(e=2\) the quotient has the stronger \((\lambda_i^{++})^V\)-chain condition. This proof works over the joint high forcing by the same ground-code argument as for a single guide projection. At each finite \(e\) it uses the preserved arithmetic below \(T_{i,e}\), and it amalgamates two ground conditions at a common upper guide in the generic. The additional ED factors with indices \(\ge e\) impose no new constraint on a witness to that amalgamation. Hence every \(T_{i,e}\) remains regular.

At \(e=2\) the full projected product is moreover \(\Omega_i^{++}\)-Knaster by the preceding count. It preserves \(T\), as does its \((\lambda_i^{++})^V\)-cc quotient. In the quotient each name for a map \(\lambda_i\to T\) can be coded by a sequence of at most \((\lambda_i^+)^V\) ordinals below \(T\) using deciding antichains. Conditions in this quotient are elements of the old \(P_i^T\times F\), of ground size at most \(T\). If the projection is implemented using the entire old product, use its dense presentation with the independent \(D_i\) component removed in the quotient. The projection added no such codes by \(<b_i^{++}\)-closure, and neither did \(Q_i\), \(H_i\) or \(A_{i+1}\). In the ground \(T^{\lambda_i^+}=T\). Consequently in the final model
\[
                 \Theta_i^{\lambda_i}=\Theta_i.
\]
This proves the packing inequality even with equality in the exponent. At a nonzero limit \(i\), it also gives \(2^{\lambda_i}\le\Theta_i\). If the scale construction supplies \(\Theta_i\) strictly eventually increasing columns with values in the positions below \(i\), the opposite inequality follows by counting. Only the injection \(\Theta_i\hookrightarrow2^{\lambda_i}\) is needed for the limit encoding.

## The top cardinal and the smaller limits

Fix a ground ordinal \(\delta<\eta\) and \(i\) with \(\delta<\kappa_i\). In \(A_{i+1}\) a name for an ordinal below \(\eta\) need not be directly decided. Nevertheless a direct strengthening confines it to a ground set of cardinality \(<\eta\). Use the strong Prikry property for its decision set. The resulting finite tree has \(<\eta\) leaves. At the root one fixed level \(h<\eta\) gives at most \(\kappa_h<\eta\) objects, and at each successive depth regularity of \(\eta\) bounds the union of fewer than \(\eta\) such sets. Predensity supplies the claimed bound. Repeat for \(\kappa_i\) entries by direct closure, taking the union of the ground bounds. Therefore \(A_{i+1}\) forces \(\operatorname{cf}(\eta)>\kappa_i\). The closure of \(H_i\) preserves this inequality.

In \(M\), any \(\delta\)-sequence of ordinals below \(\eta\) named in \(Q_i\times R_i\) has its range covered by a set of cardinality at most \(\kappa_i\) from \(M\), by the \(\gamma^+\)-cc with \(\gamma^+<\kappa_i\). This set is bounded in \(\eta\) by the preceding paragraph. Thus no ground \(\delta<\eta\) can witness singularity or collapse of \(\eta\). This proves regularity.

A nice name for a subset of \(\delta\) over \(M\) has a code of at most \(\kappa_i\) ordinals below \(L\), again by the chain condition and the condition codes. All these codes are old. The ground count \(L^{\kappa_i}=L\) therefore gives
\[
                    2^{|\delta|}\le |\Theta_{i+1}|<\eta .
\]
One may assign the default empty set to any old code which no longer represents a nice name. Thus \(\eta\) remains strong limit. The same bound, choosing \(i+1<\alpha\), proves that at every nonzero limit \(\alpha<\eta\) the cardinal \(\lambda_\alpha\) is strong limit. It is a cardinal since the cofinal \(\kappa_i\)'s remain cardinals. It stays singular because its ground cofinal sequence had length below it by minimality of \(\eta\). The current \(\operatorname{cf}(\alpha)=\operatorname{cf}(\lambda_\alpha)\) is all the combinatorial argument needs. Neither the survival of the old \(\operatorname{cf}(\alpha)\) nor the survival of \((\lambda_\alpha^+)^V\) is necessary here.

## Stack families

For each positive finite \(n,m\) set \(c=n/2^m\). Work in the final extension in the induction on \(i\). Seek \(W_i\subseteq2^{\Theta_i}\) with cardinality at most \(\Theta_i\) and the finite-list score bound \(c\) for \(n\) roles making \(m\) distinct binary announcements per role. The stronger size bound \(|W_i|<T_{i,2}\) is required only at successors and at zero.

At zero force the finite Cohen factor last. The initial proof uses \(\aleph_n\) labels with forbidden sets countable and gives \(|W_0|\le\aleph_n\). This is below \(T_{0,2}\). For example, the upper system beginning with 0 active and retaining all active factors adds no sequences of length below \(b_0^{++}\) of ordinals below \(\Theta_0\), while finite Cohen forcing is ccc. Alternatively use the high projection at zero with a trivial lower quotient before the finite Cohen forcing.

At a successor work over the actual \(M\) at this cut. The known \(W_i\) belongs already to the intermediate \(R_i\)-extension, since \(Q_i\) adds no subsets of \(T\) over it. Code an enumeration padded to length \(T\) by a subset of \(T\times T\). The finite-list property descends for this fixed family since finite deals are unchanged. Equivalently choose some \(R_i\)-name below a condition forcing the required property. The transfer lemma can then be applied to this product cone. This is valid even when the lower family was obtained by the limit argument involving scales in the full model. There is no requirement of an absolute choice of the scales or of the witnesses to that argument. The \((n-1)\)-ary free-set lemma uses \(\gamma^{+n}=T^{+(n+1)}\) labels. The mask averaging error \(nm/N\) is made less than \(1/(2^m l)\) for a list of length \(l\). With this choice rounding forces some tuple to meet the bound \(c\). Therefore
\[
        |W_{i+1}|\le |(T^{+(n+1)})^V|<\kappa_i<T_{i+1,2}.
\]
Only the displayed inequality uses the finite gap in the labels. Ground inaccessibility of \(\kappa_i\) above \(T\) supplies all finite gaps at once.

At every nonzero limit \(\alpha<\eta\), use the cofinal set of earlier successors and the \(n\) distinct regular scales indexed by \(2,\ldots,n+1\) in the finite-plan lemma. Every earlier contributing \(W_i\) has size below all these hash targets. Packing holds at every needed level by \(\Theta_i^{\lambda_i}=\Theta_i\). The family produced has size \(\le\Theta_\alpha\). The total number of plans, available ladder systems, and all other choices need only be bounded in the final universe. In particular no claim about survival of a ground-model stationary set is implicit. Finite Cohen forcing added last cannot spoil an existing scale of regular uncountable factors, since a ccc name for a function in the product has a pointwise earlier bound by countable deciding antichains. Eventual difference of individual pairs of rows is absolute, and taking suprema over sets of size below a target still yields bounds by its preserved regularity.

Now \(\eta\) is inaccessible in the extension, so its rank segment \(V_\eta\) satisfies ZFC. The cardinals \(\Theta_i\) are cofinal in \(\eta\). For any allowed position set of cardinality below \(\eta\), inject it into some \(\Theta_i\). Restrict visible stacks to that image, apply the proposed strategy, and translate the resulting positions back into \(\Theta_i\). This gives the same scores on the restricted deals. Every deal, strategy, and finite list at such a fixed ordinal has rank \(<\eta\). The finite-list statement is therefore absolute between \(V_\eta\) and the full extension at that ordinal. In particular \(n<2^m\) precludes any strategy guaranteeing one correct announcement there. No cofinal family of witnesses indexed by the whole of \(\eta\) is required to be an element of \(V_\eta\).
