# Lean guide

Lean 4.36.0. The last forty-seven modules in the table use Mathlib. The others use no external library. Run `bash check.sh`. It builds the others in a temporary directory with warnings as errors and compares 43 reports with [axioms.txt](axioms.txt). With `MATHLIB_PATH` set it also checks those forty-seven, as described in [Reproduction](../verification/RELEASE.md). Only the standard axioms occur.

| Module | Contents |
| --- | --- |
| [Tables](Tables.lean) | Samples, visible integer tables, restriction and truncation at one in five stages |
| [Sections](Sections.lean) | The conditions `Rule`, first occurrence, and the first two members of a row |
| [TwoSteps](TwoSteps.lean) | `expose`, the argument with one failure table. `pair_code` and `two_steps` are the two parts of Lemma 2 |
| [Chains](Chains.lean) | Infinite chains, composition and codes for ordered pairs |
| [Definable](Definable.lean) | First-order formulas, `definable_avail`, `definable_least` and `definable_row` |
| [Rules](Rules.lean) | The clauses of the papers imply `Rule`. A chain with hereditarily finite rows |
| [FiniteLists](FiniteLists.lean) | Finite samples satisfying `OneLabel` at every depth |
| [Classes](Classes.lean) | Definability with constants, and the tactic `dfn` |
| [Strong](Strong.lean) | `SetChain`, the two principles used by the interpretation, and late rows |
| [Clauses](Clauses.lean) | The cycle argument (`Sixes`). The six-vertex clauses give a `SetChain` |
| [Edges](Edges.lean) | The diameter-edge condition gives a `SetChain` |
| [Bounds](Bounds.lean) | Definable functions on initial segments are bounded, the first limit, canonical labels |
| [Subsets](Subsets.lean) | Canonical labels of subsets of an initial segment are bounded |
| [SetTheory](SetTheory.lean) | The axioms of ZF and ZFC, with and without Power Set |
| [Interpretation](Interpretation.lean) | The interpreted sets, comprehension, Collection and pairs |
| [Axioms](Axioms.lean) | `zfcMinus` and `zfc` |
| [Cycle](Cycle.lean) | A certificate gives the relation space of clause (b) on finite samples |
| [Model](Model.lean) | A chain with the six-vertex clauses, built from a long well-order |
| [Lists](Lists.lean) | The finite lists of the papers, `Choice.Passes`, and ultraproducts for both rules |
| [Squares](Squares.lean) | One motion. Squares, blocks, and the zero test between blocks |
| [Codes](Codes.lean) | Pair codes from different blocks, composition and `six_steps` |
| [Motion](Motion.lean) | `MotionChain`, every sixth sample as a `Chain`, `fast`, and the resulting `SetChain` |
| [Levels](Levels.lean) | Nested samples of labels of any type with tables, and their ultraproducts |
| [Origin](Origin.lean) | Removal of the origin for one motion, and `Levels.motionChain` |
| [OneMotion](OneMotion.lean) | Finite lists with an origin, `Choice.OneMotion`, and their ultraproduct |
| [Ordinals](Ordinals.lean) | The small ordinals are such an order |
| [Compactness](Compactness.lean) | `zfcMinus_of_lists` and `zfc_of_lists` |
| [Existence](Existence.lean) | `exists_list`, passing lists of every length |
| [Simplex](Simplex.lean) | The diameter-edge condition in Euclidean space, `Edge.Passes`, and the resulting models |
| [EdgeExistence](EdgeExistence.lean) | Simplices with the two lengths, and lists satisfying the condition |
| [MotionExistence](MotionExistence.lean) | Lists for one motion, and the resulting models |
| [Isometry](Isometry.lean) | Any table on a simplex as distances to its image under a motion of order three |
| [Motions](Motions.lean) | The Euclidean rule `Motions.Passes`, `path_iff`, and the resulting models |
| [MotionLists](MotionLists.lean) | Simplices with the prescribed Gram matrix, and lists satisfying the Euclidean rule |
| [Sizes](Sizes.lean) | Sizes of passing lists. `Tests.grow`, and `three_sizes`, the exact criterion for three samples |
| [Arithmetic](Arithmetic.lean) | Models of PA (`Peano`), definability with parameters and the tactic `ar`, leastness and collection |
| [Sums](Sums.lean) | Sums inside a model of PA, and the relation space of clause (b) for a certified cycle |
| [Internal](Internal.lean) | The six-vertex rule inside a model of PA, `IList.Passes`, and its reduction to integer tables |
| [Stages](Stages.lean) | The ultraproducts for the six-vertex and diameter-edge rules, for labels of any type |
| [Omega](Omega.lean) | Truth of an arithmetic sentence at the natural numbers of a universe, `ZFCProves`, `exists_translation` |
| [Match](Match.lean) | The interpreted natural numbers are a cut in the ultrapower, with the same addition and multiplication. `omega_iff` |
| [Coding](Coding.lean) | Codes for finite definable sets, and the iterates of a definable function |
| [ArithmeticStrength](ArithmeticStrength.lean) | The selection and eventual schemes, `zfc_arithmetic` and `zfcMinus_arithmetic` |
| [ArithmeticStandard](ArithmeticStandard.lean) | `selection`, the scheme in the standard model |
| [Projection](Projection.lean) | Projection of simplices inside a model of PA, by the Gram matrix |
| [EdgeArithmetic](EdgeArithmetic.lean) | The diameter-edge rule inside a model of PA, `EdgePasses`, and the lower bounds on arithmetic |
| [EdgeStandard](EdgeStandard.lean) | `preserves_iff_preserved`, and the scheme for diameter edges in the standard model |
| [Universe](Universe.lean) | Definable classes in a model of ZF without Power Set with the tactic `cl`, the schemas for them, and induction on membership |
| [Ords](Ords.lean) | Ordinals in such a model. Least members, bounds, the pigeonhole principle, closure points and recursion |
| [Rows](Rows.lean) | `exists_rows`, definable rows with late rows, and `twins`, two labels with the same row on a set |
| [OmegaModel](OmegaModel.lean) | The natural numbers of such a model are a model of PA, with the same truths |
| [Shadow](Shadow.lean) | Lists that number samples of an order with rows pass the rule, inside any model of PA |
| [FiniteSets](FiniteSets.lean) | Finite sets inside the model, their sizes and enumerations, and the set of finite subsets |
| [Answers](Answers.lean) | Answers to finitely many requests, with bounds on their number |
| [Samples](Samples.lean) | Samples of exact size, `St.next`, and the lists that number them, `exists_ilist` |
| [UpperBound](UpperBound.lean) | With Power Set. `eventual_omega`, `selection_iff_zfc` and `zf_iff_zfc` |
| [Reserve](Reserve.lean) | Without Power Set. The reservation argument `St.plan`, `eventual_omega_minus`, `selection_iff_zfcMinus` and `zfMinus_iff_zfcMinus` |
| [EdgeThreshold](EdgeThreshold.lean) | The lists satisfy the diameter-edge rule, `edge_iff_zfc`, `edge_sampled_iff_zfc` and `edge_sampled_iff_zfcMinus` |
| [MotionArithmetic](MotionArithmetic.lean) | The rule with one motion inside a model of PA, `IList.OneMotion`, and the lower bounds on arithmetic |
| [MotionThreshold](MotionThreshold.lean) | The lists satisfy that rule, `motion_iff_zfc` and `motion_iff_zfcMinus` |
| [Standard](Standard.lean) | In the standard model the rules inside PA are those for finite lists. `motion_selection` |
| [Domination](Domination.lean) | Sizes of passing lists outgrow the provably total functions, `zfc_sizes` and `zfc_no_bound`. `strict_of_lists`, a condition for strictness |
| [Growth](Growth.lean) | Distances from products, and growth of the sizes by doubly exponential factors, `Passes.fast` |
| [Certificate](Certificate.lean) | `Cert`, a finite certificate that quantifies over labels only, in any model of arithmetic. `Cert.exists_choice` gives a passing list |
| [BoundedFormulas](BoundedFormulas.lean) | The tactic `bf`, one bounded formula for certificates in all models, and `Cert.has`, codes for definable certificates |
| [Independence](Independence.lean) | `certSentence`, a true sentence. `certSentence_not_zfc` and `certSentence_not_zfcMinus` |
| [Countable](Countable.lean) | Countable sets in a model of ZFC, countable unions, and the first uncountable ordinal `κ` with its bounds and closure points |
| [InnerTypes](InnerTypes.lean) | Equality of types of pairs, `Ty`, for ranks that are numbers of the model. There are finitely many types of each rank, `ty_reps` |
| [InnerRows](InnerRows.lean) | Rows below `κ` for types of any such rank, `Fst.exists_rows` |
| [InnerSamples](InnerSamples.lean) | Finite samples below `κ` and the reservation argument, `Sys.plan` |
| [InnerChains](InnerChains.lean) | Sequences of samples of every length of the model, `Sys.chain` |
| [Strictness](Strictness.lean) | `exists_hasCert_zfc`, `certSentence_strict`, and strictness for the three rules, `selection_strict`, `motion_strict` and `edge_strict` |

## Reading the main theorems

The three rules have parallel statements, for the six-vertex rule in `Compactness` and `Existence`, for diameter edges in `Simplex` and `EdgeExistence`, and for one motion in `MotionExistence`. For motions in Euclidean space see `Motions` and `MotionLists`.

`zfc_of_lists` assumes that for each `m` some list of length at least `m` passes with delay `s ≥ 1`, and gives a model of ZFC. `Choice.Passes` states clauses (i), (a) and (b) for all tables generated from constants, order and nonincidence over the integers. A list that passes with the rational spaces of the papers also passes here, because there are fewer faces to test. The statement does not mention PA or definable classes. `exists_list` proves the hypothesis, and Lean can prove the conclusion directly, so the substance is the construction `Lists.chain` followed by `SetChain.zfc`.

`zfc_arithmetic` concerns a model `N` of PA. `Selection N s` says that for every standard `d` each unbounded class of positive numbers, definable with parameters, contains the sizes of a passing list of length `d+1`. If `1 ≤ s`, then `N` satisfies every sentence `σ` with `ZFCProves σ`, that is, true at the natural numbers of every model of ZFC. By `exists_translation` this is truth of one sentence of set theory, so by completeness it means that ZFC proves `σ`. Completeness is not formalized, and neither is a syntactic derivation from PA. `zfcMinus_arithmetic` is the version for every `s` without Power Set, and both have versions for the eventual scheme.

`selection_iff_zfc` is the converse direction as well. `SelectionProves s σ` says that `σ` holds in every model of PA with `Selection N s`, and for `1 ≤ s` this is equivalent to `ZFCProves σ`. The new part is `selection_omega`. Given any model of ZF, `exists_rows` defines rows on its ordinals and `St.next` builds samples that are finite in the sense of the model, one for each standard stage. `Shadow.passes` then checks the tests. Every existence claim is made inside the given model, using its own axioms.

`selection_iff_zfcMinus` is the same for `s = 0` and `ZFCminusProves σ`. Here two labels need agree only on the next sample, and `St.plan` arranges this. For the samples so far it fixes a finite set `C`. After the next size is known, a sample can be chosen in which each unbounded class has two members that agree on any given finite set, while all ordinary requests of its members below the old maximum lie in `C`. `Pl.next` turns this into a threshold for each size in turn.

`zf_iff_zfc` and `zfMinus_iff_zfcMinus` compare theories with and without choice. A sentence proved with choice holds in every model of the scheme by the lower bound, and so at the natural numbers of every model without choice by the upper bound.

`IList` requires as many upper labels as lower ones in each sample, by a definable bijection. `IList.Passes` states the tests for the least spaces `Tab`, given by their nonnegative members with entries in `N`. Rational tables have the same faces after a constant is added and denominators are cleared. The constructor `Tab.sum` admits the sum of any definable family of tables with a number of terms in `N`, so linear combinations are those of the model. By `passes_iff` the rule is the same as asking for any spaces with these closure properties that pass the tests. Clause (b) states its hypothesis through relations with entries in `N`, given as differences.

`edge_iff_zfc` is the comparison for diameter edges. `IList.EdgePasses` asks for one test on three samples. `LFace A b l` is the face maximizing `A(x, b) - l * x`, where a rational tilt is made integral by scaling `A`. `Preserved` says that the projection keeps the dimension, meaning that no nonzero affine relation among the vertices of the face is orthogonal to the target. It uses only the Gram matrix `gram`, since the points need not exist outside `N`. For `N = ℕ` and points with the two lengths, `preserves_iff_preserved` identifies it with `Edge.Preserves`. In `EdgeTests r (sampled r m)` dimension is tested on sample `i+r` and the target lies in sample `i+r+m`.

`three_sizes` concerns finite lists only. For $0<a<b<e$ a passing list with these sizes exists if and only if $b-a\ge4a+1$, where each sample has as many upper labels as lower ones. The delay plays no role with three samples. `Tests.grow` proves the necessity at every sample followed by two others, so sizes grow at least like powers of five up to the sample before the last. `Passes.fast` improves this for the rule with three tests when more samples follow. If $r+2$ samples follow sample `i`, then $n_{i+1}\ge(1+2^{2^r-1})n_i$. Products measure distances up to $2^r$, so every pattern of labels just above an old label is a face.

`zfc_sizes` concerns finite lists over the usual natural numbers. `ArFml.Bounded` describes formulas whose quantifiers are bounded by variables, and `θ.total` is the sentence that every `x` has some `y` with `θ`. If ZFC proves this sentence, then there is one `r` such that in every passing list with more than `r` samples each `x ≤ n 0` has such a `y ≤ n r`. `zfc_no_bound` concludes that no such `θ` gives, for every `d`, only bounds for the last size of some passing list with `d+1` samples and `n 0 ≥ d`. The proof takes counterexamples of growing length and uses their ultraproduct. There all lower labels are natural numbers of the interpreted universe, so the witness found in it lies below a standard size. Bounded formulas keep their truth value. `ILists0.pairs` shows that sizes grow fast enough for multiplication, since pairs have different codes two samples later.

`motion_iff_zfc` and `motion_iff_zfcMinus` are the comparisons for one motion. `IList.OneMotion` states the same tests for the least spaces `Sq`, which contain the Gram table with a vertex at the origin and are closed under squares $S(x,y)=\min_z(A(x,z)+A(z,y))$ in place of products. Labels and the origin `0` occur as entries, and only labels are tested. For the lower bounds `Origin` removes the origin, for the finite lists and inside PA by the same proof. For the upper bounds `Shadow.typed_sq` shows that tables still depend only on types, where the row and column of the origin depend on the type of one label.

For `N = ℕ` the theorems `passes_iff_choice` and `oneMotion_iff_choice` say that these rules are `Choice.Passes` and `Choice.OneMotion`. So clearing denominators and adding constants, used to state the rules with entries in `N`, changes nothing there.

The proofs of `zfc_of_lists` and `zfcMinus_of_lists` go through `SetChain`, with an ultraproduct in place of a nonstandard list. `SetChain.zfc` takes a `SetChain U s` with `1 ≤ s` and proves the ZFC axioms for a relation on part of `U`. For `s = 0`, `SetChain.zfcMinus` gives all of them except Power Set. The number `s` is the delay in the papers, so `s = 0` stops at the third sample.

`ClauseChain` adds to `Chain` a limit label, a greatest label in each sample, rows above the old maximum, the empty row and clause (b). It gives a `SetChain`. Clause (b) is assumed for faces that carry an explicit six-cycle, called a `Certificate`. `Cycle.relations` shows that on finite samples such a face satisfies the hypothesis in the papers.

`Rule.two_steps` concerns a list with last sample `S.d`. The relations and their transposes are visible on sample `l+1`, where `l+13 ≤ S.d`. A common solution in `D l` for parameters in `D j`, `j ≥ 3`, gives one in `D (j+2)`. The spare samples pay for truncation. `OneLabel.two_steps` starts from the nonincidence matrix used in the papers and needs five more.

`Rule` assumes no finiteness. A `Chain` satisfies the conditions at every natural stage and is meant for the standard stages of a nonstandard list. `Lists.base` obtains one from finite lists by an ultraproduct.

`DiameterEdge` states what the geometric condition gives for singletons and for faces bounded by their anchor. `Edge.Passes` is the full condition, and `PassesFor` the same for any class of tables. Its parameter `K i b` is the set of vertices spanning the target. `full` takes all labels up to `b`, and `sampled` those in one later sample. The projection is given by its linear part on differences of points, which has the same dimensions.

`Motions.Passes` is the rule of the one-motion paper in Euclidean space. A table is visible if it is an affine function of the points `p i x y`. The simplex `u` has the Gram matrix given by the rows. Clause `six` projects vertices onto the span of the earlier ones and states its hypothesis through affine relations, as in the papers, without recognizing the polytope. The tests use the faces of one column `A · a`. The papers allow sums over several `a`, so they test more faces.
