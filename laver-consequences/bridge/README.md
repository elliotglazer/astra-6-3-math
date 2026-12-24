# Finite tables, bounded arithmetic and proof costs

The main Lean package uses only Std. This separate check combines it with
[the finite-table and arithmetic proofs in hzyhhzy/laver-table-results](https://github.com/hzyhhzy/laver-table-results/tree/d736642700645d84b608f9cf264a91f80889d543).
No copy of the upstream source is distributed here.

From this directory with Python 3, Git and Lean 4.36.0 available through elan, run

```sh
work=$(mktemp -d)
git clone https://github.com/hzyhhzy/laver-table-results "$work/tables"
git -C "$work/tables" checkout --detach d736642700645d84b608f9cf264a91f80889d543
python3 build.py "$work/tables"
```

An existing clean checkout at that revision also works. The script checks the
revision, runs Lean from the sibling `lean/` directory to select its toolchain,
and builds the imported sources in a fresh temporary directory. It checks the
printed axiom lists against `propext`, `Classical.choice` and `Quot.sound`.
The upstream proof-length instructions use Lean 4.33.1. The imported subset
also compiles here with 4.36.0. The check takes several minutes.

## What Lean proves

The finite-table declarations live in `Consequences.Tables`. A binary family `F`
supplies a finite table at each order. Upstream `LaverConstruction.family`
provides one unconditionally. Rows use natural-number indices, reduced by
the finite operations. Point actions fix inputs above the cap.

* [Tables.lean](Tables.lean) constructs `rows` and `cutoff`. Its `low` theorem
  derives both `Low` and `Supplement` from the unsaturated first-row image
  of 4, using upstream `higherData` and `ProofSize.makeBridge`.
* `translation` proves the two images of row `2^i - 1` used here. At order
  `i+2`, rows strictly between `2^i` and `2^(i+1)` have bit i set, excluding
  i from their images. This bounds their periods and gives the required
  two entries by the row recurrence.
* `QAt F m k` means m is the first order reaching period at least `2^k`.
  We use positive k, where order zero fails automatically. The lemma
  `q_exact` proves the first such period is exactly `2^k`. The theorems
  `reaches_iff`, `orbit_top` and `q_index` identify the nonzero test and
  show that the first such order for exponent `i+1` equals `j(i)+1` whenever
  `j(i)` is below the cap. `q_inputs` constructs the orbit and low data.
* [Concrete.lean](Concrete.lean) checks that the clipped action agrees with
  the action of the genuinely smaller table. Given `QAt F m k`, `4^r * 4 < k`
  and `Squares F m r`, `q_edge` produces the required edge at order `m-1`.
  The theorem `q_adaptive` then proves the game conclusion given the local
  interpretation and starting rules in that table. At k = 5 the theorem
  `q5_adaptive` uses r = 0 and requires no square-scaling premise.
  The intermediate `q5_edge` needs no interpretation hypothesis.
* `q_interval` applies the version with premise decisions and a schedule of
  tail assertions. `period_color` transfers the ordinary interval bound
  to the actual period. The [proof guide](../lean/README.md) describes
  the logical and growth hypotheses for these applications.

## Remaining scale premise

For each `E = 4^(2^i)` with `E ≤ 4^r` and `E*E < m`, **Squares F m r** asks
that the entry in row `2^E - 2`, column `2^E` be nonzero at order `E*E + 1`.
This follows on paper from Hu's Lemma 11.1 at that order. The bridge does not prove
these nonvanishings. Its theorem `square` derives all E+1 images needed for
scaling from that one entry. The nonzero test bounds the last image by
E squared. The row's bits bound its first positive image below by E,
and translation gives the same lower bound for each subsequent gap.
Thus every gap is E.

The replay is conditional on the stated hypotheses. It establishes neither
existence of a witnessing order for arbitrary k nor the local interpretation.

The [concordance proof](../lean/Consequences/Concordance.lean) supplies an alternative for the coloring application. In Concrete, `firstHit_iff` identifies the two conventions for a least order at every positive exponent, since order zero cannot reach those thresholds. Theorem `period_color_of_phi` uses the local interpretation of the single uniform request at sufficiently large indices. It needs no eventual growth premise. It does not derive the local interpretation or bound the length of a PA translation.

## TREE at an actual crossing

[Theorem A](Concrete.lean#L152) uses the first-row period exponent of the given family. `q_theoremA` assumes hits at all indices. `period_A` requires only the ordinary coloring input and the specialized growth hypothesis. Its conclusion includes the interval coloring property.

[Theorem C](Concrete.lean#L171) uses one first hit, square entries for its scale and the local interpretation when both charges fit. Both requests share one interpretation. The [specialization at 5](Concrete.lean#L180) needs no square entries. The generic statements accept any sound verifier. The concrete verifier below removes that parameter.

[The uniform version](Concrete.lean#L197) fixes the charges and takes every start through $2^k$ and every count with $3j\le X(k)$. The [period deduction](Concrete.lean#L203) uses this for one iteration and assumes finite diagonal existence for the remaining cases. See the [proof guide](../lean/README.md) for the alternative premises.

## Arithmetic history check

[Concrete](Concrete.lean#L227) instantiates the game with the two [executable tests](../lean/Consequences/CheckedSearch.lean). The game bounds every component of a reply, including the history. For $j>0$, the final answer $y$ therefore satisfies $(2(y+2))^{y+1}<q(k)-1$. The [version at five](Concrete.lean#L235) again needs no square entry. The local interpretation for these specific requests is still a hypothesis.

[TraceFormula](TraceFormula.lean) imports the upstream bounded arithmetic fragment via `TableSemantics`. A trial formula has two variables, candidate and input. Inside the bounded check, renaming keeps the candidate and skips the code and answer before reaching the input. The formula checks the high digit, each recorded trial and success exactly at the last index. The flag is $1-(y-i)$ with truncated subtraction, valid for $i\le y$.

Given a bounded trial formula, `bounded` verifies boundedness of the resulting matrix in the upstream language. Given a correct representation of the trial, `correct` proves agreement with the executable verifier in the standard model. `tree_total` and `colors_total` prove standard truth given the respective representations, with the latter also using the ordinary coloring theorem. Both trial representations are now proved below.

For a trial with $s$ syntax nodes the matrix has $2s+71$ and its universal closure with two existential outputs has $2s+76$. The count treats each relation, variable occurrence, constant, function symbol, connective and binder as one node, expanding the biconditional and universal quantifiers. It excludes the derivation and its bookkeeping. These equations alone give no upper bound on the proof charges.

## Two complete trial formulas

The last step in each proof identifies satisfaction in the standard model with exactly the Boolean test in the Std package. [Digits](Digits.lean) encodes finite arrays and bit tables by bounded integers. All quantifiers used by the trials are bounded in the sense of the pinned upstream language.

* [ColorArithmetic](ColorArithmetic.lean) represents all nonempty subset sums and products by two tables indexed by suffix and value. Any pair of tables closed under the stated steps forces the desired colors. Conversely actual sums and products give such tables. [ColorFormula](ColorFormula.lean#L66) proves the equivalence for every input and length, including zero.
* [TreeRecords](TreeRecords.lean) indexes vertices by numbers and proves that adjoining a first child preserves the numbering, labels and meet equations. [TreeCoding](TreeCoding.lean) encodes every tree of the permitted size. [TreeMaps](TreeMaps.lean) checks the exact embedding condition without imposing root preservation. [TreeLevel](TreeLevel.lean#L60) verifies both directions for the registry of records and the bounded bad sequence. [TreeFormula](TreeFormula.lean#L127) negates that level test at the next length.

The [equality of requests](Wrapper.lean#L174) identifies the standard interpretations with the executable checkers used by [q_checked](Concrete.lean#L227). The TREE statement holds in the standard model unconditionally. Coloring uses the ordinary infinite assertion for standard totality. Neither equivalence of tests requires that assertion.

## From any success to the first success

Write P for the trial, U for the statement that each input has some successful trial, and V for the full history statement. Given a successful trial z, the [transfer premise E](Transfer.lean) says that the first success and its history exist within bounds determined by z and the first successful index. Its universal truth follows by finite minimization. This works even if the search fails to halt on other inputs.

| Search | P nodes | U nodes | History matrix | V nodes | E nodes | Added charge |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Coloring | 600 | 604 | 1,271 | 1,276 | 1,904 | 293,760 |
| TREE | 1,466 | 1,470 | 3,003 | 3,008 | 4,502 | 695,584 |

[Wrapper](Wrapper.lean#L86) formalizes the deduction in the pinned tableau. Each new inference counts all formulas in the conclusion sequent, one unit per formula and three for the rule and its variable or sort. The cut formula is charged again. For a trial of size s the branch with U, E and the negation of V costs 452s + 14,978. Cut and thinning bring the overhead to 464s + 15,360. This counts the added steps only and uses E as an allowed true universal premise. The [pure version](Wrapper.lean#L119) needs a separate proof of E.

The charges of proofs of U remain unknown. [Theorem five](Wrapper.lean#L183) checks that starting charges through the tower of height 249 leave room for these additions at index 5, subject to the separate input and round limits. It does not supply proofs with those charges.

## Pure deduction with a predecessor

[Crossing](Crossing.lean#L44) proves in the upstream tableau that a success entails either success at zero or success immediately following failure. The induction formula is failure at the current index. The [next deduction](Crossing.lean#L94) names an arbitrary number term. Each cut formula, induction formula and evaluated term is counted once beyond the conclusion sequent. The [total addition](Crossing.lean#L131) for trial size $s$ and term size $d$ is $591s+59d+4937$.

[History](History.lean) gives an arithmetic expression for the entire history $C(y)$ at a first success $y$. Write $T_h$ for $h$ iterations of $u\mapsto 2^u$. [RecordTerm](RecordTerm.lean) turns $T_h(C(y))$ into a term of size $91+4h$. The three outputs are $y$, its predecessor $v$ when positive, and this term. At $y=0$ any $v$ works. At $h=0$ projecting away $v$ gives exactly the original arithmetic relation in the standard model.

[PureGame](PureGame.lean#L125) keeps the actual peak of all three replies. For starting charges $a,b$ in TREE, coloring order, set $A_h=\max(a+876712,b+364906)+236h$. For $j>0$ the bound on $C(W^{\circ j}(n))$ survives $(h+1)(X(k)-3j)+h$ exponentiations at any eligible $k$. [At five](PureGame.lean#L133), $a,b,h\le t_{249}$ and $\max(n,3j)\le t_{250}$ suffice for the budget. The crossing and local rules for the three-output formulas are still required. No proof of the underlying existence statements or numerical estimate of their charges is supplied.

## Compactness for the coloring request

[Bar](Bar.lean) defines the sentence $B$ in set form. Every set containing the nodes $p$ with $D(r,p,p)$ and closed under the two-child rule contains the root. [Compact](Compact.lean#L86) instantiates this with the set defined by $\exists m\,D(r,p,m)$. The proof uses comprehension and opens the membership equivalence in both directions. The extra arithmetic premises identify the root and combine the child bounds. The [charge](Compact.lean#L120) for a matrix of size $a$ and trial of size $s$ is $1940a+184s+30071$.

For coloring, [restricted_iff](ColorArithmetic.lean#L103) allows a condition depending only on the colors through the interval endpoint. [ColorBar](ColorBar.lean) supplies the condition and proves the two implications. [ColorCompact](ColorCompact.lean) implements the condition in the bounded language and proves the premises true. The matrix has 710 nodes and $B$ has 767. [ColorPath](ColorPath.lean#L133) verifies $B$ in the standard model given the ordinary infinite coloring theorem. The dummy position zero is included in each coloring but never used as a positive term.

| Starting proofs | Additional true arithmetic premises | Result | Added charge |
| --- | --- | --- | ---: |
| $B$ | Root and child laws | [Some trial succeeds](ColorCompact.lean#L100) | 1,517,871 |
| $B$ | Both laws and the history premise | [Least answer and history](ColorCompact.lean#L118) | 1,828,046 |
| $B$ and both laws | None | [Some trial succeeds](ColorPath.lean#L153) | 1,534,483 |

The last row can be combined with the pure deduction above. The [index-five calculation](ColorPath.lean#L165) uses the second row with the two-output TREE request. The charges begin after the starting proofs. In particular, 767 is a formula size.

## Individual infinite paths

[Route](Route.lean#L51) defines the infinite input sentence $\mathcal I$. At node $p$ the selector goes right exactly if $2p$ is in its set. A node is reachable at time $i$ when its time–node pair belongs to every set containing the initial pair and closed under this move. [SelectPath](SelectPath.lean) and [IteratePath](IteratePath.lean#L72) implement the initial and successor cases inside the tableau.

[PathBar](PathBar.lean#L12) proves the induction under the denial of the root and fork alternatives. Use the putative counterexample set itself as selector. A reachable node stays outside, contradicting the leaf condition at the time supplied by $\mathcal I$. The [pure deduction](PathBar.lean#L67) adds $308a+97656$ for matrix size $a$. For coloring this is 316,336.

[PathModel](PathModel.lean) verifies that reachability in the standard model gives exactly the recursively defined walk. [Equivalence](InfiniteColor.lean#L39) proves that $\mathcal I$ holds there if and only if the ordinary infinite assertion holds. It covers arbitrary finite palettes and requested lengths.

| Starting proofs | Additional true arithmetic premises | Result | Added charge |
| --- | --- | --- | ---: |
| $\mathcal I$ | None | [Bar statement](InfiniteColor.lean#L61) | 316,336 |
| $\mathcal I$ | Root, child and history laws | [Two replies](InfiniteColor.lean#L67) | 2,144,382 |
| $\mathcal I$ and the root and child laws | None | [Three replies](InfiniteColor.lean#L79) | $2\,215\,725+236h$ |

Each row starts from the indicated proofs. The proof of $\mathcal I$ has unknown length. The [budget calculation](InfiniteColor.lean#L96) uses the second row with the earlier two-output TREE request.

## Checking the infinite theorem

The [optional check](../hindman/README.md) imports the ordinary coloring proof. The [standard-model theorem](../hindman/FromHindman.lean#L52) verifies the truth of $\mathcal I$, $B$ and the two requests for least answers with histories. The charges in the last table still require proofs in the tableau.
