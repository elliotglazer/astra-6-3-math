# Research handoff · Defining the power set from the first uncountable ordinal

**Coverage** · [power-set-omega-one-v1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/power-set-omega-one-v1.0.0/power-set-omega-one) · [PDF](manuscript/power-set-omega-one.pdf) · [TeX](manuscript/power-set-omega-one.tex) · [Scope](PROJECT.md) · [Sources](verification/SOURCES.md) · [Findings](verification/FINDINGS.md)

The question is whether it can be as easy to verify the correctness of a proposed power set as to exhibit a subset it missed. For an arbitrary set $y$, the latter needs one unbounded witness. Under Choice even an arbitrary fixed set parameter does not give the former. The manuscript obtains both positive and negative tests in a model of ZF, uniformly from the singleton of its true first uncountable ordinal. It also obtains them for the whole hierarchy $a\mapsto V_a$. The consistency assumption is exactly consistency of ZF. The lower bound on ordinal parameters is a separate consequence of ZF.

## Read the original development

The [origins table](research/ORIGINS.tsv) identifies all eight records by exact path, type and hashes. The labels W2 and W1 refer to the **parameter**, so W2 comes first.

| Record | What to inspect | Status |
| --- | --- | --- |
| [N0 · linear orbits](research/history/linear-orbits.md) | The original mathematical notebook. §§2–3 give the projected-tree and linear idea, §§5–7 the exhaustion, evaluation and singular-height tests. The opening notice records a later simplification. | Superseded. Its attempted branch-name sealing is unnecessary. |
| [W2 · second uncountable ordinal](research/history/main.tex) | The first assembled proof. Look at the tree quotient argument, the hybrid comparison and the use of the given initial cardinal in the height induction. | Earlier, weaker parameter result. Its symbols for the starting ordinal differ from R1. |
| [W1 · first uncountable ordinal](research/history/omega-one.tex) | The strengthened draft. It adds the stationary sequence, the club array and high trees, and a new orbit test for the initial factor. | Primary mathematical predecessor. Use R1 for the checked version. |
| [H1 · heights](research/working/heights.md) | Why the continuum is a false starting signal, the last-column failure at successor heights and the singular comparison. | Release-stage argument. |
| [H2 · orbits](research/working/orbits.md) | Inverse actions, the fixed graph, early-row counterexamples, selected bits and simultaneous tuple evaluation. | Release-stage argument. |
| [H3 · quotients](research/working/quotients.md) | Nonstandard grounds, internal joins, end extension, the class truth lemma and the bound used for Collection. | Release-stage argument. |
| [H4 · definitions](research/working/definitions.md) | The bounded checks, the singleton formula and the countable diagram proof without a collapse forcing. | Release-stage argument. |
| [E1 · exact reverse edits](research/working/revisions.json) | Edits from R1 to D2, then D2 to D1. The hashes of both intermediate source files are checked by [the replay code](scripts/verify.py). | Lossless encoding of the intermediate TeX revisions. |

## The two tasks in the construction

First make an existential certificate that cannot be accepted below a sufficiently large level of $L$. Then use the entire finite orbits of supported names to identify the rank in the actual symmetric extension. Knowing that the height is large enough does not tell us which generics are present.

### Reaching a large enough level

1. In W2 the parameter is already above the continuum of the comparison model. A product of ordinary binary rows shows why replacing this parameter by $\omega_1$ directly fails. W1 introduced a separate witness, a sequence of nonempty sets of clubs missing prescribed stationary sets. The rows must each inject into the proposed starting height. The proof uses a different comparison for each potential counterexample, with no sequence of injections in the symmetric model. See [Proposition 9.1](manuscript/power-set-omega-one.tex#L1412) and F02.
2. The later witness is a family of paths through countable rows mapping onto the previous ordinal. Each individual row has a square presentation with constructible proper initial squares. At a limit the cofinality of the proposed height either gives a single earlier prefix for all presentations or forces the codes into $L$. This is the place to check for an illicit simultaneous choice. See [Proposition 9.5](manuscript/power-set-omega-one.tex#L1569), H1 and F03.
3. The sequence of certified heights need only dominate the true one. [Lemma 12.1](manuscript/power-set-omega-one.tex#L2108) then supplies correct ground tables even for overshoots, with a finite margin of power-set operations beyond the rank recursion. The actual starting cardinals and the scale are computed in those tables.

### Recovering all values

1. A projected branch must differ from the actual projected generic by a ground word. The key observation replacing the initial branch-name construction is that successive disagreements would contradict stabilization at a level of the prescribed cofinality. See [Lemma 3.2](manuscript/power-set-omega-one.tex#L418).
2. One row at a time does not identify a path. The adjacent spaces force a supported section to follow the same vector eventually. Closure under finite coherent changes and addition, together with arbitrarily long independent tuples, recovers every section. The action used in the proof includes finite translations. Dropping them leaves the early observations uncontrolled. See [§8](manuscript/power-set-omega-one.tex#L1238) and H2.
3. At the initial factor each low club bit selects one of two high binary coordinates. The omitted one can be flipped conditional on the low generic. This forces an admissible partial array to have precisely the true selected set up to a permutation. Splicing recovers the whole orbit without looking up any missing bit. See [§10](manuscript/power-set-omega-one.tex#L1673), F07 and H2.
4. Read a Boolean value at a support tuple by testing raw conditions of the supported shape. At a joint tuple the two restrictions represent the same translate. Recursing over names gives exactly the true rank. [Proposition 11.3](manuscript/power-set-omega-one.tex#L2059) is the last step before [the definition](manuscript/power-set-omega-one.tex#L2217).

## Review boundaries and continuation

The historical sources are byte copies of the recovered Markdown and TeX files. The parallel archive held identical versions. The two rendered predecessors are omitted as redundant. Their SHA-256 digests are `62823e77c58f817e84dc895f14cc233f8fbfc11abfccc63bf00fd73953809f2b` for W2 and `afdb71b323eee45c2f0b9a75523b09f19f20f60b59e82514cad880cc65a38ee9` for W1. There were no cuts or reconstructions in the three historical texts. The date in N0 is retained as written. The four H notes were written during preparation of the release. No separate earlier pre-notebook scratch versions or independent reports were located. This inventory covers the recovered mathematical files and does not claim to include unsaved work. No conversations, private links or third-party PDFs are included.

The [release record](verification/RELEASE.md) gives the commands to rebuild and check the archive. To recover the text at D2 or D1, split R1 on LF with the terminal empty entry retained. For each edit in the given order, start at the one-based line, remove the indicated number of entries and insert the listed strings. Rejoin with LF. The file [E1](research/working/revisions.json) includes the expected hashes.

The next useful independent checks would be to reconstruct the conditional-word calculation of Lemma 11.2 and to formalize the certificate of §12 as a literal bounded formula. For the latter, H4 specifies the required tuple domains and quantifiers, and C18 gives the size bounds. These are possible extensions of the verification. The manuscript gives a proof in ordinary mathematical prose and makes no machine-verification claim. In particular it does not establish a corresponding result under Dependent Choice. The countable family in Corollary 8.4 precludes a simultaneous enumeration of its rows in this model.
