# Specific checks on the integrated extender system

[Sections 14–16 of compactness.tex](v0/compactness.tex#L2189-L2903), SHA-256 AC66E34840F5B2DB83EAFFAE9E9FB55FD419D5942036B8094102E21334E5909B. The following checks concern only the indicated local implications.

## Decoding earlier seed calculations

At lines 2267–79 a single subset of \(V_{\kappa+\omega+2}\) suffices. Start with disjoint finite-tuple tags in \(A=V_{\kappa+\omega}\). A tuple of subsets of \(A\) can be encoded by a subset of \(A\) by tagging each element with its coordinate and reserving one extra tag to record the arity, even for empty sets. Iterate this coding twice. The relation, underlying domain and distinguished point of a collapse code all fit through the same coding. The target contains the code and the ranks used to decode it. Well-foundedness of the ground relation implies internal well-foundedness, and the resulting collapse agrees by uniqueness. Thus each object of hereditary size at most \(Z_\kappa\), together with an enumeration witnessing that size, belongs to the target.

At lines 2353–69 the factor has every ordinal below \(Z\) in its range. If the ordinals below \(\alpha\) are already fixed and \(k(\beta)=\alpha\), then \(\beta\le\alpha\) and strict inequality contradicts those fixed points. In particular \(\kappa\) is fixed. The definition of \(Z\) from \(\kappa\) in the target then puts \(Z\) itself in the range and fixes it. To see why no closure under \(Z\)-sequences is required, take an *internal* enumeration of the transitive closure by an ordinal at most \(Z\). Its image has the same domain and lists exactly the images of the original entries. Membership induction on that closure proves pointwise fixation. Elementarity gives the necessary internal size bound for a preimage of \(w_\xi\) or \(h_\kappa\).

At lines 2371–84, the set ultrapower of \(H_Z\) suffices even though an ordinal it represents can exceed \(Z\). Every representative into \(H_Z\) has domain of size \(\mu\), so regularity of \(Z\) puts the representative itself in \(H_Z\). The earlier extenders belong to \(M_\xi\) as entries of \(w_\xi\). Thus the two models use the same set of representatives, perform the same tests and have the identical transitive collapse. Its ordinal height is \(j_\zeta(Z)\), which is recovered as the supremum of the ordinals of the collapse. It need not be an element of that collapse. The ordinary domains, sets of objects and ordinary terms belong to \(H_Z\) because the outer labels are below \(Z\), there are at most \(\mu\) objects and all smaller outputs have size below \(\mu\). The earlier seed \(m_\zeta(d)\) is obtained from the smaller prefix and the standard images of the rows of \(d\). This gives the seed tests used at lines 2667–79. External earlier guide rows can be recorded by representatives into \(Z\) with finite supports and decoded in that same collapse. No such argument has been applied to the current external vector component.

## Assembly at a seed

At lines 2632–79 a lower candidate in the image has a normal datum in \(V_\mu\), a map of size below \(\mu\) on standard image rows, and all outputs below \(\mu\). Undoing those row labels gives an object \(v\) with image exactly the candidate. Its address may extend beyond its map. Nevertheless \(|D_v|\le Z_{t_v}<\mu\), so the whole of \(j_\xi(D_v)=j_\xi''D_v\) lies in the seed domain. The comparison with the seed becomes
\[
 o_v<\xi,\qquad
 \alpha\in\operatorname{dom}v,\quad\alpha\ge\xi\ \Longrightarrow\ v(\alpha)>o_v .
\]
Here the antecedent uses the *output* of the seed at \(j_\xi(\alpha)\), which is \(\alpha\). In the distinct calculation of largeness of this prefix for \(\zeta<\xi\), the input comparison is \(j_\zeta(\alpha)\ge j_\zeta(\xi)\), hence \(\alpha\ge\xi>\zeta\). This distinction resolves the apparent discrepancy for moving indices. The prefix condition is downward closed under the predecessor relation. Simultaneous transport maps \(D_v\) to \(u[D_v]\) and preserves every output comparison. Thus every retained candidate in the prefix sees the same earlier candidates in its own hereditary test. For an arbitrary further full subset this conclusion cannot be inferred merely from fullness. The renewed hereditary thinning at lines 2681–87 is necessary.

## Exact projection, normal form and overwrite

For \(d\subseteq d'\), write \(u=u'\restriction d\) with exact domain intersection. If \(C'\supseteq C\) are the addresses for that datum, then \(C'\oplus u'\) extends \(C\oplus u\) when the right summand has priority. On \(\operatorname{dom}u\) the old map is preserved. An old \(C\)-row outside \(\operatorname{dom}u\) cannot suddenly become a row of \(u'\). Without exact intersection there would be a counterexample at a single such row carrying two different values. For \(v'\prec u'\) injectivity gives
\[
 u'[\operatorname{dom}v']\cap\operatorname{ran}u
      =u[\operatorname{dom}v].
\]
Thus projection below the insertion is exact as well. This verifies the direct comparison at lines 2712–26.

For the interchange at lines 2728–45, the middle candidates in original labels are precisely \(x\prec u\) with \(t_x>t_v\) and \(D_v\subseteq\operatorname{dom}x\). The lower candidates are all \(x\prec v\), by transitivity, and transport is composition of the two relabellings. The upper block only needs coverage of \(D_u\) since \(D_v\subseteq D_u\). This proves the interchange in the required direction. Arbitrary increasing insertions need not admit a reversal. The product assertion applies below a fixed condition, because subsequent operations are confined to one existing block, with new full boundaries introduced only inside it.

## Integration and auxiliary boundary tests

In the single-index integration at lines 2860–2902, the additional row \(\xi\) for \(\xi\ge\mu\) ensures that every object in the resulting prefix is on the side \(o_u<u(\xi)\). At \(m_\zeta\) the comparison is \(\zeta<\xi\). The equality side occurs at \(m_\xi\). Thus different requirements can be met on one full set without intersecting \(\ell\) independent large sets. Every datum appearing in the stronger prefix has an occurrence projecting to the old prefix, so its new shared address extends the old one across every side of the split. The new prospective value at each index \(\zeta\) is the actual strengthened vector restricted to \(\zeta\), which discharges both cross-index seed inequalities. At \(\xi=0\) the stronger prefix changes only the boundary.

For the auxiliary tests at lines 3157–99 the provisional point need not remain an allowed point after the cutoff. The object is used only to define the provisional boundary. A tested address \(\widehat g\supseteq c\oplus u\) gives a new shared partial address
\[
          c'=c\cup(\widehat g\restriction
             (\operatorname{dom}\widehat g\setminus\operatorname{dom}u)).
\]
Then \(c'\supseteq c\) and \(c'\oplus u=\widehat g\). Every later enlargement of \(c'\) preserves the tested boundary after overwriting by this same \(u\). This also works on a row originally undefined in \(c\). The boundary-free order retains all upper direct changes. The insertion resulting from the final diagonal construction compares to the completed upper trial because each later surviving \(z\) has \(w(u)\in V_{t_z}\) and hence \(\beta_{w(u)}<t_z\). This comparison is only on the upper side after the provisional point. The lower choice in a negative test must remain the originally specified choice.
