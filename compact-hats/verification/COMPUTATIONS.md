# Computation and build record

## K01 · Mathematical dependence

No essential computation, numerical assumption or software oracle enters the paper. In particular P04–P05, Z02–Z08, T05–T08 and R01–R25 are general proofs. Finite averages in the paper are exact counts or identities in the proof. There is no search for a favorable instance.

## K02 · Advisory finite check

From the project directory use Python 3.12 with only its standard library.

```sh
python -B -I scripts/mixed.py
python -B -I scripts/verify.py
```

[The example program](../scripts/mixed.py) checks the lower construction in [T10](CLAIMS.md#t10) on five specified tuples of word counts and 19 pairs of tuples and list lengths. Everything is represented by integers modulo their least common multiple. The code fixes the visible sum, tests every hidden word against the assigned half-open interval, requires exactly one possible prediction, and compares total score on each deal with an independent translate count. It checks both extremes and the sum over deals.

For example the 180 deals with word counts $4,5,9$ each score 101 in total over a list of length 180. The [recorded output](mixed.txt) lists total scores across the list, before division by list length. The examples do not establish the general result. There is no computational test here of forcing, consistency or strategies on infinite sets.

## K03 · Archive and typesetting

[The verifier](../scripts/verify.py) runs the program again and compares its standard output after normalizing line endings. It also checks [file digests](../SHA256SUMS), [origin records](../research/ORIGINS.tsv), local Markdown file targets, TeX line ranges, claim anchors, labels and the PDF signature. External websites, unpublished originals and mathematical implications are outside that script. Start with a clean tag checkout. Build into an existing empty scratch directory outside the project, for example from the project directory with a sibling directory named `build`.

```sh
tectonic --untrusted --keep-logs --keep-intermediates --outdir ../build manuscript/compact-hats.tex
```

The release was checked with CPython 3.12.10 and Tectonic 0.17.0+20260731 on Windows. The paper is standalone and uses amsart and Latin Modern. The first run may obtain missing TeX packages. The release PDF was generated from the same bytes with the source basename `compactness`. File names, metadata and bundle versions can affect PDF bytes. Compare the delivered PDF to the digest, and use a rebuild to check the text and layout. The release build had 58 pages, no unresolved labels or missing characters and no overfull or underfull boxes. The Fontconfig configuration notice and two unicode-math compatibility warnings about mathtools commands did not prevent font loading.
