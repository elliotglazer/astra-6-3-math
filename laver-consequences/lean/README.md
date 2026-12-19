# Lean proof guide

Lean 4.36.0, Std only. Run `lake build` and `lake env lean Check.lean` here. The [root module](Consequences.lean) imports all local proofs. The [axiom report](../verification/axioms.txt) concerns the declarations listed in [Check.lean](Check.lean). Mathematical hypotheses appear as parameters and must be read in the statements.

## Graphs · §6

| File | Main declarations | Scope |
| --- | --- | --- |
| [Graph](Consequences/Graph.lean) | `Model.comp`, `Minor.order_le`, `reflect_pad` | Branch-set minor relation, order monotonicity, Lemma 19 with isolates allowed on both sides |
| [Compactness](Consequences/Compactness.lean) | `tagged_pair`, `diagonal`, `longest_exists` | Finite tags, finite branching, existence of a greatest controlled length |
| [Obstructions](Consequences/Obstructions.lean) | `graph_sandwich`, `theorem20`, `compose_gaps` | Minor-closed classes, worst first gap with attainment, all three inequalities and the composition bound |
| [Runs](Consequences/Runs.lean) | `run_lower`, `block_growth`, `corollary21` | Consecutive obstruction orders and exponential growth |
| [Basic](Consequences/Basic.lean) | `upperOfSize`, `lower`, `sandwich` | Underlying order argument, including the strictly larger starting order |

A graph of order n uses the labels 0 through n−1. Symmetry and the endpoint condition rule out edges outside this range and loops. Connectedness of a branch set means every predicate closed along its internal edges spreads from any one vertex to the rest. Taking reachability from a chosen vertex as the predicate recovers the usual path characterization. Composing models replaces each branch vertex with its whole branch set. The cone uses label n for its apex. In the reflection proof, an ordinary branch containing the host apex receives the source apex branch. The proof handles an empty source separately.

`MinorClosed.obstruction` uses minimality in a preorder. Several labelled representatives of one graph may be obstructions. A comparison between them forces equal orders, which suffices because the intervals are disjoint. Conversely, forbidding a tagged antichain makes each selected entry a minimal nonmember. This direction only needs inclusion. Every isomorphic copy admits singleton branch sets in both directions, so membership in a downset is invariant under relabelling. No quotient or canonical labelling is needed.

`GraphMinorTheorem` is the sole external mathematical premise of `theorem20` and `corollary21` apart from the growth conditions on g in Theorem 20. Its statement is that every sequence of finite graphs has an earlier graph that is a minor of a later one. Lean handles tags and the passage to a uniform finite bound. Each column of an array of longer and longer sequences is stabilized by its tag, vertex count and finitely many adjacency bits. The diagonal argument needs a common row only for each pair of positions. Neither the deep graph minor theorem itself nor an executable enumeration algorithm is included.

## Laver consequences · §§1–3

| File | Main declarations | Scope |
| --- | --- | --- |
| [Basic](Consequences/Basic.lean) | `period_transfer`, `Lines.iterated` | General transfer to table orders and the path argument with retained prefix |
| [Rows](Consequences/Rows.lean) | `Rows.rules`, `Rows.four` | Derive the transport rules and Lemma 4 from the row identities |
| [Scaling](Consequences/Scaling.lean) | `Orbit.scales`, `Orbit.scaled_line`, `proposition6` | Translation, composition of square scales, recursive lines, removal of the initial segment |
| [Columns](Consequences/Columns.lean) | `Edge.trans`, `height_to_length`, `Chain.usable` | Definition 7, the chain after Lemma 8, and numerical availability |
| [Budget](Consequences/Budget.lean) | `tower_index`, `budget`, `game_chain` | Tower height, explicit edge costs and the initial usable chain |
| [Game](Consequences/Game.lean) | `Interpretation.play`, `adaptive` | Adaptive replies with arbitrary finite tuples, early stopping and simultaneous terminal tests |
| [InsertionData](Consequences/InsertionData.lean), [Headroom](Consequences/Headroom.lean) | `Extra.room`, `Supplement.transport` | Cutoff congruences, strict reading and transport of the rest of (5) |
| [Insertion](Consequences/Insertion.lean) | `rebuild`, `Stage.update`, `insertion` | Lemma 8, including the auxiliary low row and thinning to even positions |
| [Projection](Consequences/Projection.lean) | `projected`, `adaptive_of_rows` | Cap reduction and composition with the game |
| [Conditional](Consequences/Conditional.lean) | `Local.select`, `Local.move`, `adaptive` | Proposition 11 with sign choices and finite counterexamples |
| [Intervals](Consequences/Intervals.lean), [Envelope](Consequences/Envelope.lean), [Schedule](Consequences/Schedule.lean) | `common_interval`, `costs_exist`, `theorem12`, `schedule_cost` | Theorem 12 for a finite schedule, least evidence bounds and iteration |

The [additional build](../bridge/README.md) instantiates the row laws in a binary family from the pinned repository. It identifies threshold hits, derives the small configuration and translation, applies insertion and passes to the actual smaller table. Theorem `q5_edge` needs only the first-hit hypothesis given the family. For general k the remaining scale condition is a single finite nonvanishing for each relevant E. The square proof then forces every gap to be E. Existence of q(k) is always a separate condition.

For `q_adaptive` supply the local interpretation for each possible base in the smaller table. This includes arities, the peak bound, shortening, bounded correctness, simulation, cut, the single-variable abstraction rules and initialization on usable chains. The base may determine the interpretation. Lean derives the tuple moves, cost bounds and game. `Win` quantifies over future inputs after the current output and allows stopping at each history.

For `q_interval` use the corresponding rules with premises, a successor request, a list of simple requests with least evidence costs, and a legal batch of tail tests satisfying the stated length and meaning conditions. `costs_exist` derives least costs from soundness for requests with true premises. The tag and padding of a reply preserve its maximum. The batch can include proofs whose additional premises are false. Only genuine requests contribute to the conclusion. Enumeration of actual proofs, soundness for that calculus and executable strategy extraction remain outside this development.

## Coloring and simultaneous intervals · §§5–7

* [Hindman](Consequences/Hindman.lean) uses positive terms in decreasing order, so nonempty sublists encode nonempty subsets. `finiteInterval` obtains a least length from `Bare`, the ordinary assertion for colorings of the positive integers. `finiteReduction` starts with a finite length M and uses exactly $r b(R+1)(3D+2)$ colors and $\max(d,2)$ terms. It preserves M with no compactness argument.
* [Joint](Consequences/Joint.lean) gives the first empty level and simultaneous intervals from the graph minor theorem and eventual truth of finitely many tests. Each good interval of a node requires a graph. A failed test lets that interval pass without a graph. Strictly increasing orders preclude backward comparisons. The two presentations have the same nonempty levels by [level_iff](Consequences/Concordance.lean). No labels for the classes or stabilization times enter the search.
* [Diagonal](Consequences/Diagonal.lean) computes the increasing control from lists of total functions. `simultaneous` uses these lists and finite arrays of eventual tests as the data produced by reflection. The list of programs at k acts on all inputs through n for the bound at n. The number of classes is the value at k.
* [Eventual](Consequences/Eventual.lean) names the two output bounds precisely. `corollary17` needs only the estimate for an ordinary coloring search in the unbounded case. The concrete `period_color` uses the first zero of the actual first row. For `theorem22`, `Search` specifies one plus the maximum of the first empty level's endpoint and any optional threshold. `BoundedOutput` requires the eventual witness estimate for that very search. The least level is unique. The common endpoint works for all families at each k.

* [Concordance](Consequences/Concordance.lean) also defines Φ as a game request. Theorem `of_win` uses a single reply with no tests. The bound on the scale gives $2^k\le X$ in `diagonal_of_win`. The alternative `period_of_games` uses these games above a cutoff, with ordinary existence handling every smaller exponent. The bridge supplies the concrete version `period_color_of_phi`. Its hypotheses include the local interpretation for Φ, the necessary square entries and `Bare`. A uniform PA proof supplies ordinary existence on paper.

## What remains external

| Input family | Exact role and limit |
| --- | --- |
| [Robertson–Seymour](../verification/SOURCES.md) | The sequence form of the graph minor theorem. No further graph theorem is assumed. |
| [Hu](../verification/SOURCES.md) | Square nonvanishing for larger scales and the eventual bounds on the specified searches play different roles. Applying Hu to these searches still requires their arithmetic coding and proofs of totality. The fixed-trial results of §4 need additional interpretation and comparison arguments. |
| Ordinary sums and products | The assertion `Bare` is an input. Using it in ZFC and providing a uniform PA proof for the effective cutoff are distinct requirements. |
| Quantitative interpretation | Realization and initialization for the actual calculus, with sign selection for conditional proofs. The local hypotheses specify what to implement. |
| Optional applications | Friedman's finite functions and the real-tower computation are separate external results. Neither is needed for the core graph or adaptive proofs. |

These five groups organize dependencies. There are more than five independent assumptions across the paper. The Lean developments do not verify the coded proof systems, Theorems 13–14, Proposition 15, the specific proof length at $q(5)$, or the optional applications.
