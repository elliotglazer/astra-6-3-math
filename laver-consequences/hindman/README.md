# Using the proof of the infinite coloring theorem

[FromHindman.lean](FromHindman.lean) imports Yao Xu’s
[proof](https://github.com/cadamcat/hindman-sums-products-lean4/blob/09b8fde6e5cd5c7217c93f212b5162092aaa848b/HindmanSumsProducts/Main.lean)
of the ordinary finite sums and products theorem for colorings of the natural numbers.
The imported proof uses OpenAI’s Alignment theorem. The import is
`HindmanSumsProducts.Main`. The upstream challenge file declares the same
theorem name and is excluded.

The proof of [bare](FromHindman.lean#L16) indexes the listed palette and sorts the
finite set of terms. In particular it needs no decidable equality on the color type.
The witness list is strictly decreasing. Every sublist is duplicate-free, so its
sum and product are unchanged on passing to a finite set.

| Result | Mathematical inputs left in the Lean statement |
| --- | --- |
| [Least lengths](FromHindman.lean#L40), including the five-parameter version with divisibility, separation and collision conditions | Only the indicated parameter ranges |
| [Success and history of the diagonal search](FromHindman.lean#L46) | None |
| [Truth in the standard model](FromHindman.lean#L52) of the individual path and bar sentences and the two requests for least answers with histories | None |
| [Theorem A](FromHindman.lean#L62), [Corollary 17](FromHindman.lean#L71) and [fixed numbers of adaptive requests](FromHindman.lean#L76) for a binary table family | The growth implication [Hu](../lean/Consequences/TheoremA.lean#L97) for compositions of three searches, plus existence of all crossings for the threshold comparisons |
| [Computed bound for a growing number of questions](FromHindman.lean#L106) | None |
| [Eventual comparison for that bound](FromHindman.lean#L93) | Growth for the particular [loop](../lean/Consequences/ColorRounds.lean#L159) and existence of every crossing |

The Lean theorem `standard` is a statement about satisfaction. A derivation of the
859-node path sentence in the finite-order tableau, its cost, the provability
assertion S in ZFC and the uniform PA assertion require separate arguments.

## Reproduction

This optional check uses Lean 4.34.1, selected by the Hindman project. The
[Std check](../lean/README.md) remains independent. Use clean checkouts outside
the Laver project. From this directory, with Git, Elan and Python 3 available, run

```sh
work=$(mktemp -d)
git clone https://github.com/cadamcat/hindman-sums-products-lean4 "$work/hsp"
git -C "$work/hsp" checkout --detach 09b8fde6e5cd5c7217c93f212b5162092aaa848b
git clone https://github.com/hzyhhzy/laver-table-results "$work/tables"
git -C "$work/tables" checkout --detach d736642700645d84b608f9cf264a91f80889d543
(cd "$work/hsp" && lake update)
```

Read the [upstream build notes](https://github.com/cadamcat/hindman-sums-products-lean4/blob/09b8fde6e5cd5c7217c93f212b5162092aaa848b/docs/verification.md)
before continuing. The OAI hook can exit after dependency resolution with
`iut: Lake resolved an unexpected checkout`. For that specific error continue
with the upstream patches. Check any other failure before proceeding.

```sh
(cd "$work/hsp" && scripts/apply-oai-patches.sh && lake exe cache get &&
  lake build HindmanSumsProducts.Main)
python3 check.py "$work/hsp" "$work/tables"
```

[check.py](check.py) checks the two source pins, the OAI and Mathlib revisions,
and the patched source trees for StrongPNT and PrimeNumberTheoremAnd. It builds
the local modules and the required finite-order and Laver sources afresh under
the Hindman toolchain, then compiles the combined proof with `--trust=0`.
It compares all thirteen reports with the [recorded output](../verification/hindman-axioms.txt)
and checks their axiom sets. As in the upstream build, compiled Mathlib dependencies
are trusted. This command does not replay the entire external library.

For a build of just the proof dependencies, pass `--objects DIR` where DIR is
the Lean module root containing the compiled import closure of
`HindmanSumsProducts.Main`. In this mode the Mathlib checkout supplies its
own Lake search path. The author check used this mode, the pinned Mathlib
cache and direct Lean compilation of the 2,543 required modules, including
2,446 from OAI, 20 from PrimeNumberTheoremAnd, seven from StrongPNT and 70
from HindmanSumsProducts. Both build modes use the same final import and audit.
