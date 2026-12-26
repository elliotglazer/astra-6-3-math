# Partition and label selection audit

I checked the 8,152-line version of `work/run_coding_K2.tex`. The argument at lines 7229–7273 is valid. The two witness colors use only finitely many natural numbers. The proof needs no homogeneity of elementary types and no maps between different elementary submodels.

## Integration

Include `partition.tex` before the forcing application. It proves the full relation in Lemma `part:er`, the label selection in Lemma `part:labels`, and records the intersection identities in `part:tags`. Keep the parameter choices at 7217–7227. Replace 7229–7273 by the following passage, and change the later references to `eq:tags` at 7325 and 7776 to `part:tags`.

> Apply Lemma~\ref{part:labels} to these parameters, including \(\lambda\), and write \(r_i=r_{\alpha_i}\) for the designated Cohen stacks. By \eqref{part:tags}, the support of \(p_*\) lies below \(\alpha_1\). Indeed the finite record and every stage of its support belong to \(M_\varnothing\).

For the strong endpoint use \(d=4q+3\) in \(\lambda=\beth_{d-1}(\aleph_0)^+\). The permission at 7890–7891 to reuse \(4q+2\) concerns the finite estimates. The partition argument uses the full number of lower-game players. The weaker endpoint uses \(d=4q+2\).

## Checks

- **Tree count.** At the induction step each predecessor chain has cardinal at most \(\kappa\) below level \(\kappa^+\). A sequence of child indices determines a node even at a limit, since that node is an intersection. Thus the number of selected points is at most \(2^\kappa\). Every unselected point follows a branch through all levels. Including the current minimum in \(P\) ensures that all later values agree as soon as the last member of a test set has been selected.
- **Enumeration positions.** Fix each \(e_u\) once, externally. For the first bad color, from \(d+1\) homogeneous labels omit the \(i\)-th or \((i+1)\)-st. The resulting tuples differ only at \(i\). For the second color, the right-to-left moves between the two blocks preserve increasing order. At the change of entry \(i\), both \(a-i\) and \(p_i\) are unchanged. At each tuple all \(d\) recorded positions give the same ordinal. This propagates the common value through every move. It is essential that the witness be a stage ordinal **below** \(\lambda\) as specified in the new lemma. The same proof only needs \(2d\) homogeneous labels.
- **Models and antichains, 7217–7318.** Choose \(\Theta\) above the hereditary sizes of the iteration, the strategy name, \(p_*\), and both families of decisions. A family is a single function parameter, regardless of its size. For an allowed vertex \(v\), its rank and each pair \((v,n)\) belong to the same model, so its chosen bit antichain at that rank belongs to the model. For player \(i\), the ordered tuple of all visible labels and the player index belong to \(M_{I\setminus\{i\}}\). Thus the chosen announcement antichain below \(p_*\) belongs there. The ccc makes each antichain countable. Every member of such an antichain, then every stage and vertex of its finite record, belongs to the same model. No closure under arbitrary countable sequences is invoked.
- **Tags and slots, 7320–7343 and 7775–7784.** Finite intersections give least supporting sets for a stage and for a stage with a symbol. In particular \(S_{\alpha_i}=\{i\}\), and every stage at or above \(\alpha_1\) has nonempty support. The initial condition uses only stages and symbols in \(M_\varnothing\). Slot copies repeat records on the same label sets. No additional transport of elementary submodels is needed.
- **Length and ranks, 7120–7126 and 7187–7206.** Regularity of the successor cardinal suffices for thinning and bounds the countable union of supports of the antichains deciding a stack. For \(\rho<\lambda\) and finite \(j\), \(|\omega\cdot\rho+j|<\lambda\). The intervals \([\omega\cdot\rho,\omega\cdot\rho+\omega)\) for different \(\rho\) are disjoint, so the seat offsets distinguish even repeated stacks.

The local Tectonic cache lacked `amsart.cls`. A single-pass syntax check with `article`, `amsmath`, `amssymb` and `amsthm` succeeded. The two internal references target declared labels. I used no external sources.
