# Lean supplement

From the repository root, with elan and Lean 4.36.0 installed, run

```sh
deps=$(mktemp -d)
git clone https://github.com/Rogerhu12/laver-reflection "$deps/hu"
git clone --branch research/laver-random-endomorphisms https://github.com/cameronfreer/astra-6-3-math "$deps/fork"
bash laver-witness-certificates/formal/check.sh "$deps/hu" "$deps/fork"
```

[check.sh](check.sh) builds the pinned finite dependencies and all four local modules in a temporary directory. [Audit](Audit.lean) compares 30 declarations with [axioms.txt](axioms.txt). Only standard axioms occur. [Cutoffs](Cutoffs.lean) can also be checked alone with `lean -DwarningAsError=true Cutoffs.lean` inside this directory. It needs no external project. [Certificates](Certificates.lean) is the application to the earlier table development. [Progressions](Progressions.lean) proves the odd-step and missing-label tests, including the 33-term example.

[Proof inventory](../verification/CLAIMS.md) · [Inputs](../verification/SOURCES.md)

[Strategies](Strategies.lean) defines a reply tree and the outcome relation obtained by following actual requests. The first entries of a strictly increasing sequence enumerate precisely the terminal bounds. The theorem `strategy_dichotomy` applies the interval argument to that sequence. The finite example in `strategy_sharp` realizes every integer below the ceiling plus one.

The theorem `tuple_transfer` applies the conditional implication to a finite list of matrices with specified tuple lengths. The menu may contain repetitions. The specialization `thirty_three_transfer` starts from the 33 row labels. The supplied adaptive hypothesis at budget $X$ includes the strict ceiling on each reply. Deriving that hypothesis from proof lengths is outside this development.
