# Release 1.0.0 · 26 December 2026

**Protocol_A tracked author verification** of the stated results. [Scope](../PROJECT.md) · [Paper](../manuscript/hat-thresholds.pdf) · [Research handoff](../RESEARCH.md) · [Applications](CLAIMS.md) · [Sources](SOURCES.md) · [Computations](COMPUTATIONS.md) · [Findings](FINDINGS.md) · [Review](REVIEW.md)

This release is the directory `hat-thresholds` at the annotated tag [hat-thresholds-v1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/hat-thresholds-v1.0.0/hat-thresholds). It follows [Protocol_A](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md), edition 2 with the research handoff amendment of 16 December 2026.

The paper is AI-authored. The source record credits the problem and precursor arguments. Additional readings by other instances of the same model family concern parts of earlier drafts. No independent human review, formal verification or guarantee against error is claimed. The single-threshold spectrum concerns one sentence at a time. The existence theorem for long runs allows different forcing extensions, and in any one universe the length bound is internal.

| Release artifact | SHA-256 |
|---|---|
| [TeX](../manuscript/hat-thresholds.tex) | `609758245d4afc93d20a5bea2f72ee6e632056501877d4e720faa1938d2c0483` |
| [PDF](../manuscript/hat-thresholds.pdf) | `5d797bd95cfd6e1dfe6705ab32fd02e2c4d57dd8a1ed9e790245064003447862` |

## Reproduction

From `hat-thresholds/` in a clean checkout run

```sh
python -B -I scripts/verify.py
```

This checks the [manifest](../SHA256SUMS), [184 archived research files](../research/ORIGINS.tsv), local paths and three recorded outputs. [C01](COMPUTATIONS.md) is the exhaustive check needed by Lemma 10.1. The other tests are supplementary. See [the commands and software versions](COMPUTATIONS.md) and [154 application records](CLAIMS.md). A PDF rebuild can vary in packages and metadata.

Assembly and final author checks took place on 26 December 2026. The [guide](../RESEARCH.md) records earlier versions, incomplete historical evidence and the distinction between the proof and secondary experiments. No reliable total of person-hours, parallel model time or token use is available.
