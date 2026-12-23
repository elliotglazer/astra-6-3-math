# Mathematical recheck of *Semantic tightness for countable sequential theories*

23 December 2026. I compared both source changes from D0 through D1 to D2. I rechecked the changed mathematical arguments, the three qualifications in the D0 audit, and the final remark on separate parameter tuples. I relied on the earlier audit for the unchanged arguments. The D2 TeX source has SHA-256 `b4d58761e0421909176748d7b99a519ed418fd3fcc0a1984a655352e04753b92`. Line references below are to D2.

## Earlier findings

All three are resolved.

- Lines 906–917 give independent parameter tuples and allow repeated formulas. This enforces simultaneous signs at distinct instances, as needed for the complete type.
- Lines 944–954 derive downward closure of internal finiteness and exclude a finite whole domain by diagonal comprehension. The application at lines 1022–1027 therefore gives the lower cardinal bound on both sides.
- Lines 653–656 and 682–698 reserve the expansion by the proposed graph for closure and state the prediction result in the fixed padded language. The nondefinability scheme thus covers every candidate definition used there.

The revised padding distinguishes relation symbols from parameter constants. The quotient map requirements at lines 881–884 identify the interpreted sort without choosing a section. At lines 964–975 the finite generator diagrams involve countable Skolem hulls with an element in every sort. The added observations about the constructible hierarchy and restriction of an ordinal-definable well-order code at lines 808–812 and 1072–1084 are valid.

## Separate parameter tuples in ZF

The remark at lines 1180–1214 survives the case where a countable family of quotient parameters has no simultaneous choice of representatives. The following details give the check.

Fix the actual domains, congruences, induced relations and two return maps of the witness. A relation on a quotient has a specific pullback on valid representatives. The least formula code admitting parameters defining that pullback can be selected by minimization in the fixed syntax. This selects formulas only. Index fresh constant slots by translation, symbol and tuple position, including the finite coordinates needed for representatives.

For a finite list of requirements also include the data for the fixed finite reduct. Expanding each composition has finite depth. Each formula uses finitely many symbols, so only finitely many witness tuples and quotient classes occur. Choose actual defining parameters for those symbols and representatives for the finitely many classes, reusing them at repeated occurrences. The remaining constants may all denote a single home point. For a parameter of the forward translation its transported value in the double interpretation is its image under the fixed return isomorphism. The graph of that isomorphism determines the class. Changing a representative leaves the induced relation unchanged by congruence. Replacing a defining tuple by another defining the same relation also preserves its transported relation, by the isomorphism. This addresses the dependence between the two translations.

Any candidate graph in this finite test uses finitely many constants. Substituting their actual values would give a parameter-definable graph on the original finite reduct, which the witness excludes. Countable compactness now gives a model with simultaneous interpretations of the constant slots. Only the finite translations and recursive syntax enter the fixed scheme used in the constructible universe. The completed theory can vary outside that scheme.

**Conclusion.** I found no unresolved objection or additional conjectural input in the changes checked. The remark retains the requirement that the resulting isomorphism use a single first-order definition with finitely many parameters.
