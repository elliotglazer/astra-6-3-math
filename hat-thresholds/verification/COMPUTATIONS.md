# Computational evidence

[Application inventory](CLAIMS.md) · [Release files and hashes](../SHA256SUMS)

Use a clean checkout of the tag and run in `hat-thresholds/` with CPython 3.12.10. No third-party Python package, solver, external data or network is used.

```sh
python -B -I scripts/octets.py --negative-test
python -B -I scripts/examples.py
python -B -I scripts/records.py
python -B -I scripts/verify.py
```

The last command repeats all three tests and compares the outputs. To check just the calculation used in the proof, run the first command.

## C01 · The coloring in Lemma 10.1

[Input and mathematical specification](../manuscript/hat-thresholds.tex#L2937-L2998) · [Checker](../scripts/octets.py) · [Results](octets.txt) · [Application F26](CLAIMS.md#f26)

The five lines in the proof give a complete certificate, 255 digits in order of increasing nonzero mask. Prepend the stipulated zero. Each mask is an eight-element subset indicator, with bit $i$ carrying weight $2^i$. Colors are two-bit words with addition by exclusive or. For mask $x$ and each absent bit $i$, count the color difference from $x$ to $x+2^i$. For all four targets compare these counts to row $|x|$ of the lower bounds, extending the rows by zero above layer four. The checker reads both the digits and the displayed lower bounds, comparing the latter with an explicit array. It uses integer arithmetic and has no search phase.

All 256 masks, 1,024 upward edges and 1,024 lower bounds passed. In layer zero each target occurs twice. In each layer $1\le r\le8$ subtract $2-r/2+r/64$ from the average of the four lower bounds. In units of $1/64$ the margins are $15,14,29,12,27,58,89,120$, all at least eight. This is exactly the positive slack consumed before choosing the shifts of size words. The rest of the argument, including existence for unbounded $|V|$, is analytical. Flipping the low bit of the first singleton in memory reduces the count for target zero at the empty mask from two to one, and the checker rejected it for that reason.

## C02 · Supplementary finite tests

[Program](../scripts/examples.py) · [Output](examples.txt) · [Predecessor](../research/outputs/Check-two-guess-thresholds.py)

The earlier tests have been adapted to the released source. The script checks the octets again, 4,096 pairs of packet tables, all $11^5=161{,}051$ ordered five-entry lists with entries of size zero to two from four labels, 10,000 further lists using `Random(673824219)` and $4^7$ lists for a marker calculation. The endpoint tests cover 359,436 mixed profiles, 115,076 nominal quotas and 17,852,278 cases in the larger count. These are tests of the finite formulas only. Assertions must be enabled.

## C03 · Reconstruction of a review experiment

[Program](../scripts/records.py) · [Output](records.txt) · [Evidence for the reconstruction](../research/work/paper26/round2-matching.md)

The earlier account reports a check of lists of six tags. This is a new implementation from the stated rule and counts. It uses the order of introduction of labels, allowing a pair of new labels together. It permits duplicates up to relabeling. A missing seat is distinguished from a retained empty tag.

A fresh greedy scan after deletion is compared with the prediction from the record. The 650,291 lists give 3,901,746 single-seat deletions. The counts include 1,979,752 free-seat predictions, 362,511 lower and 230,845 upper one-private cases and 621,318 predictions for $T(R)$. At most two positions were erased. These reproduce the reported checks. The arguments for arbitrary sizes are in the manuscript. No inference to all sizes rests on C02 or C03.

## C04 · Integrity and typesetting

[The verifier](../scripts/verify.py) runs C01–C03 again and compares its standard output after normalizing line endings. It also checks [file digests](../SHA256SUMS), [origin records](../research/ORIGINS.tsv), local Markdown file targets, TeX line ranges, claim anchors, labels and the PDF signature. External websites, unpublished originals and mathematical implications are outside that script. Start with a clean tag checkout. Build into an existing empty scratch directory outside the project, for example from the project directory with a sibling directory named `build`.

```sh
tectonic --untrusted --keep-logs --keep-intermediates --outdir ../build manuscript/hat-thresholds.tex
```

The release was checked with CPython 3.12.10 and Tectonic 0.17.0+20260731 on Windows. The paper is standalone and uses amsart and Latin Modern. The first run may obtain missing TeX packages. File names, metadata and bundle versions can affect PDF bytes. Compare the delivered PDF to the digest, and use a rebuild to check the text and layout. The release build had 120 pages, no unresolved labels or missing characters and no overfull or underfull boxes. The Fontconfig configuration notice and two unicode-math compatibility warnings about mathtools commands did not prevent font loading.
