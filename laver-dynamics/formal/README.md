# Lean supplement to the Laver papers

Lean 4.36.0 · 334 audited declarations · [proof inventory](../verification/CLAIMS.md)

The [finite shelf theorem](Minimum.lean) and the [full-twist bounds](Times.lean) hold for the actual Laver tables with no assumption of LT. The [quantitative limiting law](LimitingLaw.lean) also holds without LT. The theorem `limiting_law_quantitative` gives a sequence of limiting row frequencies summing to one with explicit bounds. The theorems `haar_stabilizes` and `haar_tail` concern normalized Haar measure on $\mathbb Z_2$. The proofs concern ordinary mathematical propositions in Lean. The internal PA proofs and the applications to reflection remain outside this supplement.

## Reproduce

Install the toolchain in [lean-toolchain](lean-toolchain) with elan. From the repository root, use two local Git clones containing the revisions below. For example, with Git, Bash, tar and Python 3 installed, run

```sh
deps=$(mktemp -d)
git clone https://github.com/Rogerhu12/laver-reflection "$deps/hu"
git clone https://github.com/hzyhhzy/laver-table-results "$deps/blocks"
bash laver-dynamics/formal/check.sh "$deps/hu" "$deps/blocks"
```

Passing just the first path checks the shelf and braid results. The two-path command also checks the finite probability results through [RowTail](RowTail.lean), [FourCount](FourCount.lean) and [Forcing](Forcing.lean), as well as [NextBit](NextBit.lean), [Midpoint](Midpoint.lean), [Insertion](Insertion.lean), the two finite counts in [SharpCount](SharpCount.lean) and the conditional [diagonal theorem](Transitions.lean). Allow several minutes for kernel reduction of the level-20 prefixes. To check the infinite law as well, supply a built [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) checkout as a third argument. One way to prepare it is

```sh
git clone https://github.com/leanprover-community/mathlib4 "$deps/mathlib"
git -C "$deps/mathlib" checkout --detach fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(cd "$deps/mathlib" && lake exe cache get)
bash laver-dynamics/formal/check.sh "$deps/hu" "$deps/blocks" "$deps/mathlib"
```

All three checks work offline with the inputs prepared. The [script](check.sh) builds in a new temporary directory and compares the output of [Audit](Audit.lean), [BlockAudit](BlockAudit.lean) and [LawAudit](LawAudit.lean) with [axioms.txt](axioms.txt), [block-axioms.txt](block-axioms.txt) and [law-axioms.txt](law-axioms.txt). The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`. This check tracks transitive axiom dependencies. Read the theorem statements for their mathematical hypotheses.

* [Rogerhu12/laver-reflection at 90b46bf](https://github.com/Rogerhu12/laver-reflection/tree/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LT) supplies Rows, Period, Algebra, Action and Orbit.
* [hzyhhzy/laver-table-results at d736642](https://github.com/hzyhhzy/laver-table-results/tree/d736642700645d84b608f9cf264a91f80889d543) supplies the backward representation, compression, restoration and stretch arguments. [blocks.py](blocks.py) reads a Git archive at that revision. It builds the 32 modules needed for compression using selected declarations in six of them. This avoids unrelated numerical targets, including a large numeral in EndpointArithmetic that exceeds the default reduction limit here.

The script also prepares two modules for the square induction. `SquareInputs` assembles finite auxiliary results from the same archive. `FiniteStretches` adapts parts of ShiftedCrossing, ShiftedPeriods, NativeStretch and DoubleWidths. It removes the parameters `H : FirstRowUnbounded` and `law : FiniteBlockLaw` from eight declarations and the matching arguments at thirteen calls. Lean recompiles those proofs against the two finite theorems in [Carry](Carry.lean). The script checks the substitution counts. No upstream checkout is modified. All local Lean files build with warnings treated as errors. The extracted source uses some deprecated names.

To inspect the generated proof text, run `work=$(mktemp -d)` and then `python3 laver-dynamics/formal/blocks.py "$deps/blocks" "$work"` from the repository root. This leaves `SquareInputs.lean` and `FiniteStretches.lean` in that directory. The full check command above compiles both in dependency order.

## Finite shelves

[Cycle](Cycle.lean) represents a shelf of size $n$ on `Fin n`. Faithfulness means injectivity of the map to left translations. Monogenicity means existence of an element contained in no proper subalgebra. [Classification](Classification.lean) proves that such a shelf admits a bijective presentation by a standard table. [Height](Height.lean) and [Transfer](Transfer.lean) connect consecutive powers to strict inclusion of images under a single endomorphism.

In [Minimum](Minimum.lean), `Realizes n r` asks for **r + 1** drops. The predicate `Threshold r m` is the graph of $q^{\circ r}(1)=m$. A missing iterate has no witness.

* `spectrum` gives every possible size, including the case when no shelf exists.
* `exact_minimum` and `unique_witness` give the least size and uniqueness of the endomorphism on each shelf of that size.
* `height_distribution` gives the pointwise tail event in terms of the preceding row. `shelves_iff_LT` proves the equivalence of the two unboundedness assertions.

## Full twists

[Products](Products.lean) defines a pass directly by moving the first strand past all the others. [Twist](Twist.lean) tracks a distinguished position through a revolution. [Width](Width.lean) proves `width_independent` for all counts of full twists and all colorings. [Survival](Survival.lean) gives both bounds by comparing critical points, including the depth estimate on the generator input.

In [Times](Times.lean), `tau s n` is the least successful time at level $s$ on **n + 2** strands. The predicate `Done` quantifies over every list of that length and counts nonzero entries after the prescribed passes. `beyond` connects the first zero of the right comb with the threshold definition of $d_s$. For positive levels `full_twists` proves

$$
\left\lceil (d_s+1)/2 \right\rceil \le \tau_{n+2}(s)=\tau_2(s) \le d_s.
$$

`divergence_iff_LT` uses eventual divergence over all sufficiently large levels. `four_twists` assumes only that the first-row period is less than 32. [Sixteen](Sixteen.lean) checks all 256 successor equations for a packed table with the Lean kernel and identifies its entries by induction. The arbitrary-word bounds, orbit sizes and the relation to the maximum two-strand zero-free length remain outside the proof.

## Random rows

[Words](Words.lean) identifies both libraries' table operations and proves that the period of row $2^m-1-w$ equals $2^{\ell(w)}$ for $w<2^m$. It proves suffix replacement by a run of ones. [Reset](Reset.lean) gives the deterministic mixed/reset criterion. [Counts](Counts.lean) bounds the number of words avoiding such a pair by a two-step recurrence.

[Stopping](Stopping.lean) proves `proposition8` by counting suffixes after a first hit. For $M=2^d$, write $B=\mathrm{bad}(d)$ for the number of failed resets, $u=U/(MV)$ and $G=U^2-2MV^2$. Take $U,V,G>0$. The assumptions on $u$ become $U\le MV$ and $BVU+2MV^2\le U^2$. For $t=d/2-1$, divide the concluding integer inequality by $2^{d^2}UV^{2t}G$ to recover the displayed estimate in Proposition 8 for rational $u$. [Jump](Jump.lean) counts changes between levels $d$ and $d^2$.

### From the square lemma to the recurrence

[Carry](Carry.lean) sets the cutoff to the finite value of the shifted action itself. Restoring the low digits at that cutoff gives the required comparison upon projection. This is where the proof avoids an unbounded first-row assumption.

For $d=2^{2^e}$, [Square](Square.lean) proves both parts of Lemma 6. The theorem `scaling` identifies the action of row $2^d-2$ on every index through $d$ at every level above $d^2$. The theorem `lemma6` covers every aligned cut $s$ with a mixed digit and cleared lower bits.

| Upper bound on word length | Upper bound on the period exponent |
| --- | --- |
| $s+d^2$ | $d$ |
| $s+2d^2-d$ | $2d$ |
| $s+4d^2-3d$ | $4d$ |

The theorem `square_estimates` supplies both predicates defined in [Reset](Reset.lean). Use `square_recurrence` and `jump_count` for the resulting statements with the square assumptions discharged.

### Starting and iterating the estimate

[bytes_cert.py](bytes_cert.py) proposes row entries. [RowCert](RowCert.lean) proves by descending induction that the checked entries agree with the table. [ByteRules](ByteRules.lean) handles aligned rows and period bounds. [ByteCheck](ByteCheck.lean) uses kernel reduction to check 2,681 entries in 255 rows at level 8 and 10,167 entries in 2,024 rows at level 16. The second certificate stores only the prefixes needed for the queries and their dependencies.

[Seed](Seed.lean) tests a byte by reading the level-16 row at its level-8 period. This gives exactly 48 failures among 256 bytes. [Decay](Decay.lean) proves Lemma 9 with denominators cleared. The induction gives $\alpha_d\le 2^{-\lfloor d/12\rfloor-2}$ at each square scale $d\ge256$.

[Coupling](Coupling.lean) compares any later finite level to a square scale. [FiniteTail](FiniteTail.lean) handles intermediate starting levels. In the original row numbering, [RowTail](RowTail.lean) proves that for $m\ge n\ge256$, at most a fraction $2^{-\lfloor n/36\rfloor}$ of the $2^m$ rows change period anywhere from $n$ through $m$.

### Limiting law

[Law](Law.lean) works with any compatible sequence of uniform residues. Continuity of measure from below gives the infinite tail bound. Off the change event, agreement holds simultaneously for every subset of exponents. This gives a uniform total variation estimate and identifies the limiting frequencies with the masses of the disjoint events of eventual constant period.

[HaarRows](HaarRows.lean) normalizes additive Haar measure on $\mathbb Z_2$. Translation identifies the masses of residue classes and the finite partition fixes their common value. The resulting bounds are $2\cdot 2^{-n/36}$ for $n\ge256$ and $105/10^9$ at 256 as in Theorem 1.

### Which images occur?

[FourBytes](FourBytes.lean) reuses the short certificates to give at least 135 bytes forcing exponent two over the required range of incoming exponents. [FourCount](FourCount.lean) counts two blocks and charges the preceding failures. At level 256 the fraction of rows of period four is at least $51704/100000$. Subtracting the tail bound gives $\omega_2>0.517$.

[Forcing](Forcing.lean) proves a uniform finite bound of $1/32$ at aligned cuts. [Support](Support.lean) passes to the event of infinitely many successes. Monotonicity between successes gives eventual equality, proving G14. For $2\le k\le p$ with $p=2^{2^e}\ge16$, the scaled count gives mass at least $2^{-p(k-1)-5}$. [SmallPeriods](SmallPeriods.lean) bounds the total number of rows of periods one and two by $n+1$ at level $n$. Together these give `exact_support`.

[Moments](Moments.lean) measures the cardinality of the range of the map sending a 2-adic argument to its coherent sequence of output residues. A stabilized period gives that cardinality exactly. Each disjoint stratum of valuation $k$ contributes at least $1/2$ to its expectation. The theorems `haar_imageSize_finite`, `haar_imageSize_mean` and `haar_imageSize_moment` give almost-sure finiteness, infinite mean and finite moments of orders $0<\alpha<1/36$. In Support, `haar_imageSize_four` and `haar_imageSize_support` apply the distribution results to this cardinality.

### A sharper interval from the same byte split

[Insertion](Insertion.lean) proves the finite insertion identity of Hu used in T §2. [prefix_cert.py](prefix_cert.py) proposes 73,176 cells in 5,523 row prefixes at level 20. [Prefix](Prefix.lean) and [TwentyCheck](TwentyCheck.lean) verify the successor equations by kernel reduction. In an aligned row, the shortcut tests the hypotheses for insertion before using it. A lookup outside a stored prefix needs either a verified zero at its end or an insertion calculation. Missing lookups return a sentinel outside the table. Each stored successor must be in range. The values at row zero come directly from the identity.

[ByteStats](ByteStats.lean) counts short outputs for one byte. [LastByte](LastByte.lean) checks the exceptional case of a high byte of all ones. [TwoBytes](TwoBytes.lean) combines them. [FiveSteps](FiveSteps.lean) propagates bounds at thresholds 16, 8 and 4 before the final block. [SharpCount](SharpCount.lean) proves the level-256 lower count and a level-32 upper count using just two blocks of 16 bits. [Interval](Interval.lean) and [LimitingLaw](LimitingLaw.lean) discharge the count assumptions and give $0.52851<\omega_2<0.529366$.

### The limiting law and the inverse limit

[JumpCover](JumpCover.lean) supplies covers at lengths $d$ and $2d$. [Dimension](Dimension.lean) bounds the Hausdorff dimension of nonstabilizing parameters and of injective rows by $11/12$. In [LimitingLaw](LimitingLaw.lean), `limiting_law_quantitative` assembles the estimates. The executable `approximate k` returns a list of equally weighted exponents. Its length is $2^{256+36k}$. The theorem `approximate_error` gives error at most $2^{-k}$ on every event. This proves an effective approximation with no efficiency claim.

[LimitShelf](LimitShelf.lean) constructs the operation on the 2-adic integers by compactness. [DynamicsCycle](DynamicsCycle.lean) proves the finite orbit shortcut in G11. The theorem `translations` classifies all abstract endomorphisms, and `EndRow.continuous` and `EndRow.identity` give automatic continuity and uniqueness of the surjective endomorphism. The theorems `imageSize_star` and `star_injective_dim` connect the coordinate results to this operation. [Congruence](Congruence.lean) proves the classification of all congruences in G11. G12–13 and G16 remain on paper.

## Atoms and the delayed drop

[Atoms](Atoms.lean) defines the scan on labels with generator one larger. Its invariant tracks a consecutive run and the maximum valuation among covering rows. [Factors](Factors.lean) gives the canonical product with decreasing valuations. [Intervals](Intervals.lean) proves that a run of $2^k+1$ forces an earlier crossing of $2^k$ and proves `runs_iff_LT`. No reflection hypothesis enters. The density argument and binary weight estimate remain on paper.

[Fourth](Fourth.lean) uses an odd label and three explicit values of the truncated action at the successor level. It proves the cutoff for a fourth drop at every level and computes two iterates at the row label. [NextBit](NextBit.lean) derives the first two values for $g=2^{256}-3$ using the square estimate and proves the exact image sizes. Its theorem `g23` assumes only the next bit at level $2^{2048}+1$. The proof counts images by enumerating residue classes, with injectivity and surjectivity onto each image. The proof below supplies this bit under the inputs of §§5–6 of Column fifteen. See the [audit](../verification/DIAGONAL.md).

[Midpoint](Midpoint.lean) checks part of F19 for any row. Given the old entry $2^t-2^u$ at column $2^j$, `low_lift_iff` makes preservation of that entry equivalent to the exact successor action at $j+1$. Given the preserved entry and old period $2^{j+1}$, `doubled_row` computes the entire new row. In F19 take $j=255$, $t=T=2^{2048}$ and $u=T/256$. The general lemma needs the preserved entry. We derive it for the diagonal below.

## The diagonal at the successor level

The theorem `diagonal_of_digits` in [StrictSteps](StrictSteps.lean) combines F16–19 and G23. Put $p=256$, $T=p^p=2^{2048}$ and $g=2^p-3$. The six fields of `DigitInputs T` in [the audit](../verification/DIAGONAL.md#remaining-inputs-in-0100) remain open in Lean. They imply `Short T 256`. The conclusions include the diagonal at $T$, its embedding property, the whole doubled row, $J_g(p)=T$ at level $T+1$, the threshold at every level and both image-size profiles.

* [FourCarry](FourCarry.lean) reduces two products at level 257 to 195 rank bounds. [carry_cert.py](carry_cert.py) searches for a proof of those bounds. [CarryRows](CarryRows.lean) checks 60,792 cells in 13,855 level-16 prefixes. [CarryEdge](CarryEdge.lean) proves the two rules in the [appendix](../manuscript/laver-fifteen.pdf#page=18). [CarryCheck](CarryCheck.lean) verifies the 594 applications and checks that they cover every required pair.
* [Certified](Certified.lean) proves `thirteen_product`, `rank_256`, `jump_256`, `rank_thirteen` and `offset_16` without table hypotheses. [Thirteen](Thirteen.lean) supplies the exact hits. [LongRank](LongRank.lean) uses hzyhhzy’s finite exponential growth estimate from EndpointGrowth, extracted by [blocks.py](blocks.py). [SmallProduct](SmallProduct.lean) descends from row 13 to prove $1*2=12$ at level 256.
* [LastDigits](LastDigits.lean) splits the labels into three cases. [LastPrefix](LastPrefix.lean) supplies the repetition prefix from the bottom-digit estimate. [LastPure](LastPure.lean) and [LastShift](LastShift.lean) transport the [small witnesses](SmallStep.lean). [LastMixed](LastMixed.lean) restores the lower bits and handles all positive offsets.
* [LastInterval](LastInterval.lean) excludes the twelve rows above $2^{256}-16$ through $g-1$. [LastRows](LastRows.lean) proves the products of F15 and the five other individual transitions under the stated inputs. [StrictSteps](StrictSteps.lean) assembles `f16` and the combined theorem.
* [Transition](Transition.lean) retains all the witness bounds of F17. [Repeated](Repeated.lean) computes the action at the boundaries of repeated digits. [Pure](Pure.lean) transports rank bounds and transitions there. The stronger interpolation statement of T7 is unnecessary.
* [MixedDigit](MixedDigit.lean) classifies the remaining labels. [ShiftRank](ShiftRank.lean) uses a square scale dividing the source width to bound the shift row. [ShiftTransport](ShiftTransport.lean) then transports a transition by insertion. [ShortRanks](ShortRanks.lean) bounds the rank at doubled levels and [ShortReady](ShortReady.lean) handles the short labels at the first cubic cap.
* [Transitions](Transitions.lean) proves `f17` for every positive exponent under `Short (2^23) 256`. Its proof of `Short.regular` discharges the higher-width hypothesis of `diagonal_of_regular` by projection from $T$.
* [BlockEnd](BlockEnd.lean) uses the last entry in the completed prefix to compute the halfway entry at each new cap. Projection then recovers the upper half at the next block endpoint. [CapInduction](CapInduction.lean) proves the base case of the small-table transitions from the short labels and carries the prefix between endpoints. Only the two columns at the first block are needed to start the induction.
* [Amplify](Amplify.lean), [DyadCut](DyadCut.lean), [CubeJump](CubeJump.lean), [CubeCut](CubeCut.lean) and [CubeTerminal](CubeTerminal.lean) prove the low-digit estimate at the cubic cap. [CubePrefix](CubePrefix.lean) uses hzyhhzy's shifted carry for positive offsets. [CubeDigits](CubeDigits.lean) groups the input bits into digits and [CubeFull](CubeFull.lean) handles the carry between them.
* [DiagonalDigits](DiagonalDigits.lean) computes the change in the digit formula under addition of one. [WideScale](WideScale.lean) derives repetition at $p^2w$, its projection to $pw$ and scaling at $pw+1$ for $w=p^s$ by composing the cubic repetition maps. It uses hzyhhzy's repeated digits and the finite adaptation of the stretch proof described above.
* [Aligned](Aligned.lean) recovers each old prefix from its endpoint. Its theorem `old_rank` gets the period and all the needed rank bounds from one old entry. [F19](F19.lean) deduces the lifted diagonal from the restricted one-level lemma.
* [RankDescent](RankDescent.lean) works with both possible lifts of an old label. [OldFill](OldFill.lean) computes intermediate entries by projection and insertion. [Outer](Outer.lean) bounds the outer rows and [Inner](Inner.lean) handles the smaller digits. [Weak](Weak.lean) lets the exceptional digit use the completed outer descent.
* [LowFill](LowFill.lean) turns these rank bounds into integer entries. [Lift](Lift.lean) combines the two descents and ordinary recursion. The theorem `transport` in [Diagonal](Diagonal.lean) reduces the exceptional case to adjacent entries in a single smaller row. [Exceptional](Exceptional.lean) proves the exact period and embedding property of the repetition map, computes those entries and supplies the upper endpoint separately. The final theorem uses neither an I3 hypothesis nor a successor-table computation as input.
