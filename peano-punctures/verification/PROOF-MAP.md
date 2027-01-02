# Proof locations and Lean coverage

[Claims](CLAIMS.md) records the applications. [Sources](SOURCES.md) distinguishes inputs from results proved here. Page and line links refer to version 0.1.0. The TeX SHA-256 is `afa15a2d5cdfd5337037b7783c7b4deb3cf70409e360d7ce483f267491be17fb`.

| No. | Subject | Page | TeX | Closest Lean declaration | Scope |
| ---: | --- | ---: | ---: | --- | --- |
| 1 | Planar realization | [1](../manuscript/peano-punctures.pdf#page=1) | [82](../manuscript/peano-punctures.tex#L82) | [`spectrum_of_crossings`](../formal/PeanoPunctures/Assembly.lean#L19) | Proposed. The Lean theorem has explicit premises. |
| 2 | Extension | [2](../manuscript/peano-punctures.pdf#page=2) | [126](../manuscript/peano-punctures.tex#L126) | [`existsUnique_extension`](../formal/PeanoPunctures/Extension.lean#L105) | Compact Hausdorff spaces and good finite sets. |
| 3 | Finite deletion transfer | [2](../manuscript/peano-punctures.pdf#page=2) | [151](../manuscript/peano-punctures.tex#L151) | [`complement_count_eq_aleph_one`](../formal/PeanoPunctures/Spectrum.lean#L85), [`complement_thin`](../formal/PeanoPunctures/Spectrum.lean#L76) | Vietoris charts on paper. |
| 4 | Grid rigidity | [3](../manuscript/peano-punctures.pdf#page=3) | [216](../manuscript/peano-punctures.tex#L216) | [`rational_rigidity`](../formal/PeanoPunctures/Split.lean#L100), [`segment_classification`](../formal/PeanoPunctures/Segments.lean#L76) | PP2 enters at the endpoint relations. The geometric recognition and converse lift go further. |
| 5 | Peano continuum and local cuts | [5](../manuscript/peano-punctures.pdf#page=5) | [384](../manuscript/peano-punctures.tex#L384) | [`connected_attachments_sdiff`](../formal/PeanoPunctures/Attachments.lean#L44) | Requires hypotheses on pieces and seams. |
| 6 | Recovery | [5](../manuscript/peano-punctures.pdf#page=5) | [440](../manuscript/peano-punctures.tex#L440) | [`preserves_crossings`](../formal/PeanoPunctures/Recognition.lean#L143) | For a homeomorphism already acting on the grid. |
| 7 | Local disk matching | [6](../manuscript/peano-punctures.pdf#page=6) | [466](../manuscript/peano-punctures.tex#L466) | — | Ambient motions and interpolation on paper. |
| 8 | Uniform extensions | [6](../manuscript/peano-punctures.pdf#page=6) | [517](../manuscript/peano-punctures.tex#L517) | — | Long rectangles and crosscuts on paper. |
| 9 | Dense disks | [7](../manuscript/peano-punctures.pdf#page=7) | [564](../manuscript/peano-punctures.tex#L564) | [`extend`](../formal/PeanoPunctures/Boundary.lean#L119) | Extension by identity given star control. |
| 10 | Countable refinement | [8](../manuscript/peano-punctures.pdf#page=8) | [650](../manuscript/peano-punctures.tex#L650) | [`thin_of_countable_refinement`](../formal/PeanoPunctures/Refinement.lean#L83), [`Thin.finite_power`](../formal/PeanoPunctures/Refinement.lean#L98) | Checked for compatible complete separable metrics. |
| 11 | Branches to colors | [10](../manuscript/peano-punctures.pdf#page=10) | [754](../manuscript/peano-punctures.tex#L754) | [`extend`](../formal/PeanoPunctures/Colors.lean#L70) | Finite matches of children. Cut and incidence coding on paper. |
| 12 | Simultaneous branches | [12](../manuscript/peano-punctures.pdf#page=12) | [892](../manuscript/peano-punctures.tex#L892) | [`extend_request`](../formal/PeanoPunctures/Stabilized.lean#L155) | Conditional one-request extension. See [formal inputs](../formal/README.md). |
| 13 | Conditional transfer | [13](../manuscript/peano-punctures.pdf#page=13) | [996](../manuscript/peano-punctures.tex#L996) | [`spectrum_of_crossings`](../formal/PeanoPunctures/Assembly.lean#L19) | PP2. Exact counts for both relations, thinness on codes and the chart step of Proposition 3. |

The unnumbered [order lemma](../manuscript/peano-punctures.tex#L103) depends on 10–12 and S4–S5. The [geometric tuple count](../manuscript/peano-punctures.tex#L689) needs 4–10. Neither is used to establish the implication in 13. The [earlier ledger](HISTORY.md) gives finer-grained units E1–E20.
