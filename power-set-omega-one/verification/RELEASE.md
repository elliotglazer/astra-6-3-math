# Release record

**Defining the power set from the first uncountable ordinal**

Version 1.0.0 · 24 December 2026 · [power-set-omega-one-v1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/power-set-omega-one-v1.0.0/power-set-omega-one)

**Protocol_A tracked author verification** under [edition 2 with the 16 December 2026 handoff amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md). ChatGPT generated the paper and performed the author checks. No independent review, human refereeing, formal verification or priority determination is claimed.

[Project](../PROJECT.md) · [Research handoff](../RESEARCH.md) · [Claims](CLAIMS.md) · [Sources](SOURCES.md) · [Findings](FINDINGS.md) · [Manifest](../SHA256SUMS)

## Scope and mathematical status

Theorem 1.1 gives a simultaneous relative consistency result from consistency of ZF. The constructed model preserves the reals and first two uncountable cardinals of $L$. The power-set and cumulative hierarchy graphs are $\Delta_1$ from the singleton of the true first uncountable ordinal, equivalently from that ordinal itself. Proposition 1.2 gives the hereditarily countable obstruction in ZF. No countable transitive model assumption is used. The full hierarchy claim applies to every internal ordinal. Choice fails in this model.

The author checked the assembled R1 proof, the hypotheses at each use in C01–C19, the published inputs in S1–S3, the elementary reductions and the status of the contextual references in S4–S5. F01–F10 record prior arguments, substantive changes and the final rechecks. No necessary premise other than the displayed consistency assumption and no unresolved required source check was identified. All mathematical conclusions rest on arguments in the text. No computation, software system or numerical approximation is used as a mathematical premise.

## Objects bound to this record

| Object | Role | SHA-256 |
| --- | --- | --- |
| N0 | [Original notebook](../research/history/linear-orbits.md) | `c66b05f73764b6d5301c03cc965345c892657874ea076e9a27fb1c84993e609e` |
| W2 | [Second uncountable ordinal draft](../research/history/main.tex) | `9a25c4537fb2d4d26a6e8e20ca477b8ae1eda60020bde4aa381e6c9d3b4f2a5f` |
| W1 | [First uncountable ordinal draft](../research/history/omega-one.tex) | `ad40f349b6ec02297038886cdebecc9995794225c1651a503f7c34f4106bc2bd` |
| D1 | First release edit, [reverse edits](../research/working/revisions.json) | `8a5b01b7bdd35272b9f647a1d9deada54353888d39781d76325e516b87d08fe0` |
| D2 | Clean intermediate build, [reverse edits](../research/working/revisions.json) | `18b72a11a1e0b9fd6fa7e0892e57eb43d0ecc4fb030562138e8e6bc5b2d2c70b` |
| R1 | [Release source](../manuscript/power-set-omega-one.tex) | `f0d3cb91949d455cf2ce122a97c5d21d185a14e21562f3fc0f8033eef3eafdeb` |
| R1 PDF | [Typeset manuscript](../manuscript/power-set-omega-one.pdf) | `fb766c1c803b6072663519e748d00877d420b92fa5dbec0b9b00ad7cf3c8cc2b` |

The [origin table](../research/ORIGINS.tsv) identifies N0, W2, W1, H1–H4 and E1. The three earlier mathematical source files match their originals byte for byte. The four H notes belong to the release stage. E1 replays the TeX predecessors exactly. The [handoff](../RESEARCH.md) distinguishes the work in the successive drafts and gives the omissions. The complete project manifest covers every included file other than itself. The tag binds this ledger and the manifest.

## Reproduction and evidence

Run in the project directory at the tagged commit, with Python 3 and pdfLaTeX on PATH.

```sh
python -B scripts/verify.py
python -B scripts/test_verify.py
python -B scripts/build.py --check-pdf
```

* **T1.** [verify.py](../scripts/verify.py) checks the SHA-256 list against the entire project, verifies research paths, roles, file digests and ledger bindings, replays E1 from R1 back to D2 and D1, and resolves the local Markdown destinations and TeX line references. It does not test remote host availability.
* **T2.** [test_verify.py](../scripts/test_verify.py) tests detection of a changed TeX digest, a wrong revision input, a modified historical edit and a missing local PDF. It changes only in-memory inputs.
* **T3.** [build.py](../scripts/build.py) runs three shell-escape-disabled passes in a fresh directory, checks the final log and the PDF delimiters and compares the complete bytes with the distribution. It uses a metadata driver with a fixed epoch. Run without flags to compile and check the log without requiring identical PDF bytes. Option `--output` accepts a new file path outside this project. Different installations can change the output bytes.

Release environment and observations on 24 December 2026

```text
Python 3.14.7
MiKTeX-pdfTeX 4.21 (MiKTeX 25.3)
Poppler 26.11.0
Pass 1 complete
Pass 2 complete
Pass 3 complete
TeX SHA-256  f0d3cb91949d455cf2ce122a97c5d21d185a14e21562f3fc0f8033eef3eafdeb
PDF SHA-256  fb766c1c803b6072663519e748d00877d420b92fa5dbec0b9b00ad7cf3c8cc2b
Fresh build agrees byte for byte with the bundled PDF.
```

The final build had no unresolved references, missing characters, underfull or overfull boxes. All 28 pages were rendered with `pdftoppm -scale-to 850 -png` and inspected. The PDF is 516,322 bytes, letter size, with no embedded files or JavaScript. The PDF check was repeated independently of the original temporary build directory. These production checks establish file and rendering properties only.

### File checks on the assembled package

```text
Verified 21 SHA-256 entries, 8 research records, two TeX predecessors and 132 local Markdown links.
These checks cover file integrity only.
Rejected: SHA-256 mismatch for manuscript/power-set-omega-one.tex
Rejected: Wrong release source for edit sequence
Rejected: Wrong replay result D2
Rejected: Missing local target manuscript/power-set-omega-one.pdf from README.md
All four controls passed using only in-memory changes.
```
