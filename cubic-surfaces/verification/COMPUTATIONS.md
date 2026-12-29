# Reproduction and computational scope

[Paper](../manuscript/cubic-surfaces.pdf) · [Claims](CLAIMS.md) · [Provenance](../research/ORIGINS.tsv) · [File manifest](../SHA256SUMS)

## C0. What the proof uses

No main theorem or lemma is inferred from sampled data or a search. The finite algorithms in §1 and Appendix D are mathematical constructions. Their termination proofs use the facts recorded in [EF](sources/effective.md), [AF](sources/affine.md), [SHA](sources/sha.md) and the intervening arguments. In particular it is unnecessary to compute a uniform annihilator of any family of Tate–Shafarevich groups, evaluate a series numerically, or enumerate all smooth cubic surfaces. The proof gives an algorithm, without implementing a general solver.

The two external formal theorems are cited at the revisions in the [source inventory](SOURCES.md#exact-formal-inputs). Their public verification records are evidence for the citations. This project did not rerun the external builds. Historical scripts and their outputs are retained as research notes. They have no role in the proof.

## C1. Finite checks of examples and counterexamples

Run the following from a clean copy of the project directory before generating typesetting files. The scripts use Python's standard library. The author used CPython 3.12.14. All inputs to the examples are constants in [the script](../scripts/check_examples.py).

```sh
python -I -B scripts/check_examples.py
python -I -B scripts/verify.py
```

Output of the example checks in this edition follows.

```text
Branch permutation tests passed: 36
Excluded type (3, 3) has nullities: (2, 0, 2)
Valuation lifts checked: 565
Ordered row/column permutation tests: 20340
Rejected invalid margin pairs: 3
```

**C1a.** On the augmentation kernel modulo the constant vector over $\mathbf F_3$, take the basis given by the first $j-2$ coordinate vectors minus the last. Compute the matrix by subtracting the penultimate coordinate in each image. Check the nullities of $F-1$, $F+1$ and $F^2-1$ by elimination for the four permutations at $d=6,12,\dots,36$ and the two at $s=9,15,\dots,39$ in [the signed calculation](../research/audits/signs.md#checking-every-switch). These are the cycle-count examples of §§10–11. The type $(3,3)$ deliberately lacks both a fixed label and a cycle of length prime to three. The naive dimension count would fail there. The general proof uses a fixed point or the specified two-cycle.

**C1b.** For each ordered sextuple of integers from zero to four with equal triple sums and at least two zeros, form the matrix of Appendix D. Check the two margins, exchange of the triples and every ordered pair of permutations. Check the negative central entry for $(1,1,0)$ on both sides. Deliberately reject a unique minimum, unequal sums and a negative input. The proof for all valuation vectors is the direct construction and equivariance calculation. See also [the obstruction examples](../research/audits/nine-units.md).

## C2. Integrity

[verify.py](../scripts/verify.py) reads the project files, checks SHA-256 and the inventory of paths, and compares all published digests in the provenance table. It checks the unchanged reading copies, the two sets of reports and their links, the article reading summaries, the Markdown file references and ordinary heading fragments, the TeX bibliography, citations, equation tags and labels, the counts of record IDs, the PDF envelope and the release digests. It does not access the network. A digest of an older input preserved only in part is an identifier, not a reconstruction check. Run on a clean project directory because extra local files are intentionally rejected.

## C3. Typesetting

Copy [cubic-surfaces.tex](../manuscript/cubic-surfaces.tex) to an empty build directory. The manuscript is standalone. It uses pdfLaTeX with the packages listed in its preamble, including Latin Modern. The author used pdfTeX 3.141592653-2.6-1.40.27 (MiKTeX 25.3), LaTeX2e 2024-11-01 patch level 2. Run three passes there.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error cubic-surfaces.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error cubic-surfaces.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error cubic-surfaces.tex
```

The recorded build also used MiKTeX's `-disable-installer`. No shell escape or image conversion is needed. Runtimes, creation dates, installation-specific metadata, font and package versions can affect a rebuilt PDF's hash. The released PDF has its own digest.
