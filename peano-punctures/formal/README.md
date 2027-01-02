# Lean proof guide

[Main declaration](PeanoPunctures/Assembly.lean#L19) · [Module imports](PeanoPunctures.lean) · [Audit](Audit.lean) · [Recorded output](../verification/axioms.txt) · [Paper comparison](../verification/PROOF-MAP.md)

Use Lean 4.35.0-rc3 via elan and mathlib at `6b7abb3c7686292736be2955bd3eb9ebf63b456a`. The [manifest](lake-manifest.json) pins the transitive packages. Run here on a fresh checkout with network access for the initial package downloads.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The [snapshot checker](../verification/check.py) can rebuild the local modules from source using the installed dependency cache, compare all 64 reports and replay the 30 proof modules. The reports list axiom dependencies. They do not enumerate mathematical hypotheses passed as arguments.

## Reading Theorem 13

Start with `PeanoPunctures.Grid.spectrum_of_crossings`. The ambient metric space is compact and carries its Borel structure. The injection j is only an injection. The intertwining homeomorphism g, its endpoint tests and its labels are hypotheses. Color values away from marked pairs are irrelevant. The formal relation E may live on a second-countable metric space. The paper uses a Polish target. The input is a finite list of measurable maps to that space, with countability imposed on fibers of the joint quotient-valued record.

| Files in [the library](PeanoPunctures.lean) | What to inspect |
| --- | --- |
| Extension, Orbits, Spectrum | Good points, unique extension and the proof that orderings of the same deletion cannot inflate the upper bound. |
| Square, Descent, Split | The two relations generate each product fiber. Marked lines and labels force one increasing coordinate action. |
| Embedding, Gaps, CantorAxis, Rectangles, Recognition, Segments | Concrete grid, local connectedness locus and components. The ambient recognition hypothesis is still needed. |
| Records, Analytic, Avoidance, Category, Refinement | Cardinal bounds, analytic Baire property, Cantor avoidance, residual sections and finite homogeneous refinements. |
| Assembly | Both counts, thinness on all tuples and thinness of complement types on ranges of tuples. The chart comparison is informal. |
| Attachments, Boundary | Finite-deletion connectivity from data on the pieces, and identity extension of an already controlled homeomorphism. |
| BackForth, Colors, Branches | Countable completion, finite matches of densely colored orders, stabilization and eventual separation of paths. |
| Configurations, Cut, Survivors, Paths, Simultaneous, Enlargement, Stabilized | Closed embeddings, a single finite cut, eventual equality of tracks, shared ancestors and one source request. |

## Reading Lemma 12

[The main step](PeanoPunctures/Stabilized.lean#L155) takes an existing match, a family of distinct source paths, corresponding targets and class prescriptions fixing the dead class. It requires local finite closure, the rank rules, finite extension and lifts of the prescribed maps on individual stable ideals. It constructs an enlarged match containing a requested node and a finite set of representatives, including the empty request there. Its conclusion preserves the full old match and the prescribed classes on every path.

The code does not construct the decorated tree from the infinitary sentence, prove those hypotheses for it, or complete the inverse and limiting automorphism arguments. There is no imported AFK proof in this Lake build. The geometric realization, ambient lifting and Borel classification of the specific tuples are also outside the formal theorem. The [open items](../verification/FINDINGS.md) distinguish these mathematical obligations from the replay checks.
