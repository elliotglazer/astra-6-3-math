# How the threshold proofs developed

[Paper](manuscript/hat-thresholds.pdf) · [Project](PROJECT.md) · [File catalogue](research/CATALOGUE.md) · [Provenance](research/ORIGINS.tsv) · [Findings](verification/FINDINGS.md) · [Release](verification/RELEASE.md)

This guide covers the first release, [hat-thresholds-v1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/hat-thresholds-v1.0.0/hat-thresholds). The research files are historical evidence. For the mathematical conclusions of this release use the [current proof](manuscript/hat-thresholds.tex) and the [claim inventory](verification/CLAIMS.md). The identifiers below refer to groups in the catalogue. They describe how the arguments fit together. Parts of the work proceeded in parallel.

## The questions

Give each player countably many binary hats. On seeing everyone else's stacks, a player specifies $h$ positions and predicts all $h$ colors. A successful player scores one, even when $h$ is large. The strategy must guarantee at least $w$ successful players on **every** deal. A team can always add a player without losing anything. Removing a player costs at most one point.

The starting question concerned the least team size at three guesses for one point. Once the individual values were understood, it made sense to ask for adjacent thresholds in a single model. Could the next point cost just one more player? Could this repeat for a prescribed number of points? There were two changes of scope. First allow $h$ to grow with the requested length. Then keep it at two. The last question reverses the order of quantifiers and asks for one model realizing every length for fixed $h$.

## S and P · One threshold

See [the original question and credits](verification/SOURCES.md) and the [early maxima argument](research/work/manuscript/00-introduction.tex). For the small endpoint use the CH order, then the order given by an injection on an inclusive initial segment. Deleting two players leaves a finite visible set of candidates for each survivor. Any prescribed finite number of repeated columns on that set suffices.

The obstruction began with [three players](research/work/manuscript/10-three.tex). Complementing whole stacks gives an upper bound of one half per player. The [rigidity argument](research/work/rigidity.md) and [odd team calculation](research/work/odd-upper.md) remove the last possible point. The issue is that each strategy can be arbitrary in the stacks it sees. Section 2 partitions one variable by the possible clopen functions, using a finite range and bounded support to turn equality in mean into pointwise rigidity. A visible player can then be made to fail on both complementary orientations.

For the opposite endpoint compare the [earlier random-real argument](research/outputs/First-win-thresholds.tex) with the [Cohen calculation](research/work/Cohen-hat-hierarchy.tex). The release uses the latter, free labels and the increase of at most one in the threshold under passage to the next Cohen cardinal. This gives the whole interval by interpolation, one sentence at a time. See [I06–I10](verification/CLAIMS.md#i06). Prescribing many thresholds simultaneously involves extra constraints.

## B · What one universe permits

The [score calculation](research/work/Fair-hat-scores.tex) and [dichotomy notes](research/work/Hat-game-dichotomy.tex) isolate a first strict gain over fair play. Finite lists convert it to many good sets for arbitrary finite palettes. The [bounded expected loss](research/outputs/Bounded-loss-hat-lotteries.tex) did not by itself bound the loss of a deterministic strategy. There were intermediate [logarithmic estimates](research/outputs/Log-squared-hat-loss.tex) and [syndrome methods](research/outputs/Syndromes-and-hat-runs.tex).

The decisive [two-team transfer](research/outputs/Bounded-hat-runs.tex) lets each side see the other's entire table of losses. Transfers pay off the deficits. Reserving enough to cover each mistaken pair twice makes this work even if a box loses. Section 3 verifies that the tables are computed before any transfer. Thus one strict improvement yields a bound on $M_h(w)-2w$ uniform in $w$ for each fixed $h$. A run decreases that difference by one at each step.

In the fair alternative the difference never falls. This proves the internal bound. It does not make that bound absolute between models. In particular compactness for the scheme over standard lengths is consistent with the bound. Each finite part of the scheme follows in the extension for its largest required length.

## R, X and A · Finding a run

The [small-team obstructions](research/work/run_obstruction.md), [local examples](research/work/run_small.md) and [global tests](research/work/run_small_global.md) explore what a first saving could look like. The distinction between an orientation cube and a rule defined on all deals is essential. A finite example on one cube does not define the full strategy. See catalogue X for the searches and the separate verifier.

The first [priority forcing](research/work/adjacent-forcing.tex) used weak compactness. The [stage-cut approach](research/work/adjacent-cuts.tex) allowed a different selection argument. The [adjacency construction](research/outputs/Two-guess-adjacency.tex) and [layered approach](research/outputs/Layered-hat-strategy.tex) progressively shortened the search for a single step.

Allowing the guess count to vary gave [runs by a different construction](research/outputs/Consecutive-hat-thresholds.tex). For two guesses the problem is keeping the smaller team from taking advantage of the very information used to help the larger one. The final forcing uses ordinary ZFC. The hats still have positions in $\omega$ even when the iteration has a very large cardinal length.

## D, V and K · Two guesses throughout

Read the [priority notebook](research/work/run_priority.md) beside the [forcing notebook](research/work/run_forcing.md). The automatic hits in the early accounting need not be distinct contributions. A score estimate for a typical large team also leaves open the behavior of a smaller team that asks about just the most useful positions. The V group investigates [information from other viewers](research/work/anti_dichotomy_transfer.md). The final solution instead treats the actual pattern of requests, including repeated labels and several uses of the same resource.

K01–K03 develop nominations, [common columns](research/work/portfolio/first_low.tex) and the [octet table](research/work/portfolio/b1_octets.tex). A player can use a selection rule only if the rule survives deletion of that very player. Slots with one or no private labels need separate treatment. The edits that made the selections unambiguous are in [the findings ledger](verification/FINDINGS.md). The table is small enough to verify directly against the printed digits.

K04–K06 handle the possible tests of the smaller team. The Fourier calculation controls the variation from a fair average on a large set of tests. Heavy use of a small group of resources requires a separate comparison with a matching. The [two-column calculation](research/work/run_transfer_new_matching.tex), [many-column coupling](research/work/run_transfer_new_many.tex) and [common masks](research/work/run_transfer_new_common_masks.tex) let several copies coexist with the right marginal constraints. Preserving the law on designated old slots is essential when extending a finite diagram.

K07–K09 combine the estimates. The [assembler](research/work/run_coding_assemble.py) performs substantive replacements. The [first assembly](research/work/run_coding_K2.tex) and [next draft](research/outputs/Consecutive-two-guess-thresholds.tex) have different proofs in several places. The iteration installs a strategy for the larger team. To refute each proposed smaller strategy select a coherent finite family of decisions, change the unseen test bits in compatible copies and find a losing deal. The argument through §32 already suffices for arbitrarily long runs. Section 33 reduces the possible number of flat steps to one.

## F and P · Reviews and subsequent changes

The [appendix audit](research/work/portfolio/k2_appendix_audit.md) found a genuine gap in the stronger endpoint. The proposed count of earlier probes could exceed the permitted error. The fix chooses the short interval first relative to the linear slack, then the lightness threshold. The [donor review](research/work/portfolio/k2_donor_audit.md) exhibits the effect of changing the preliminary list partway through an expansion. The [forcing audit](research/work/portfolio/k2_forcing_audit.md) explains the danger in deleting descendants after seeing a fair bit.

The combined [v0 draft](research/work/paper26/v0/hat-thresholds.tex) introduced the new spectrum proof, bounded-run proof and three appendices alongside the revised construction. Eight further reviews are in P06–P13. The [next draft](research/work/paper26/v1/hat-thresholds.tex) and [last working draft](research/work/paper26/v2/hat-thresholds.tex) show successive repairs and refinements. The version history in [REVIEW](verification/REVIEW.md) separates the scope of the reports from later author checks. In particular the two consequences about the first improvement and the common continuum received author checks. The [findings](verification/FINDINGS.md) link the earlier objections to their current resolutions.

## Reading or reusing the files

[ORIGINS.tsv](research/ORIGINS.tsv) gives the source path, original and archived SHA-256 and treatment for all 184 files. The archived paths retain their working layout under `research/`. There are 179 byte-preserved files, including the historical PDF cited by K08, and five line extracts P23–P27. The extracts isolate pertinent proofs from longer files which also contained private references or other projects. They can require notation from the surrounding work.

* For current checks run [the release commands](verification/COMPUTATIONS.md). C03 reconstructs a previously reported check from its description. Some other early in-memory experiments have no identified program. Their reports survive as reports. They do not verify the general estimates.
* Run historical assemblers only on scratch copies. They overwrite files and depend on their original layout. In particular K08 writes its own version. The numerical records of K08 and K09 refer to different sources. Use `verify-score-coverage.js` for A04, whose first comment still names A03's script.
* X04 scripts 2–4 expect `work/run_small_rainbow.py` at another path. The available file is under `work/run_small_exploration/`. X06 writes its candidate beside the generator. The verifier in R06 reads its saved input one directory above the generator. Some historical searches require Z3. Neither Z3 nor the searches are needed for the paper.
* D01 line 88 and D02 line 166 refer to an earlier version of [the selector file](research/work/run_coding_selector.tex). Its exact text was overwritten. The [four-mode alternative](research/work/run_coding_mode4.tex) survives separately. This limits reconstruction of that experiment. The final proof specifies its own selector.
* Precursor source notes supplied in confidence, correspondence, raw sessions, package caches, unrelated projects and third-party full texts are excluded. The mathematics needed here is reproduced in the release. The guide describes the available research, without claiming recovery of every intermediate state.

## Further questions

The sharper endpoint does not decide which of $4t-3$ and $4t-2$ occurs in the first-saving construction, or which step is delayed in the longer interval. Can the slack of one step be removed or positioned exactly? The place to start is [G14–G21](verification/CLAIMS.md#g14), comparing changes in the two endpoint counts. A separate question is the joint spectrum for several prescribed pairs $(h,w)$. The interpolation proof controls a single threshold and does not give arbitrary independent choices.
