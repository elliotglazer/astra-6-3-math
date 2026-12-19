# Optional finite-table replay

The main Lean package uses only Std. This separate check combines it with
[the finite-table proofs in hzyhhzy/laver-table-results](https://github.com/hzyhhzy/laver-table-results/tree/d736642700645d84b608f9cf264a91f80889d543).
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

All bridge declarations live in `Consequences.Tables`. A binary family `F`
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
