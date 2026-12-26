# Release 1.0.0 · 26 December 2026

**Protocol_A tracked author verification** of the stated results. [Scope](../PROJECT.md) · [Paper](../manuscript/compact-hats.pdf) · [Research handoff](../RESEARCH.md) · [Applications](CLAIMS.md) · [Sources](SOURCES.md) · [Computations](COMPUTATIONS.md) · [Findings](FINDINGS.md) · [Review](REVIEW.md)

The first release is the directory `compact-hats` at the annotated tag [compact-hats-v1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/compact-hats-v1.0.0/compact-hats). It follows [Protocol_A](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md), edition 2 with the research handoff amendment of 16 December 2026.

The authoring and verification work was done by AI, with the problem and precursor arguments credited in the paper. The checks by other instances of the same model family are supplementary. There is no claim of formal verification, external peer review or an error-free text. The special forcing hypothesis is part of the consistency implication. No optimality claim is made for its strength.

| Release artifact | SHA-256 |
|---|---|
| [TeX](../manuscript/compact-hats.tex) | `c2247e9fa7750fb247928873269f8e165b79b927c57658e36273e61ce095a4c8` |
| [PDF](../manuscript/compact-hats.pdf) | `934fa1c9fdbea0feb69abd68cff5ce69b87abde74b0887f96fb962092cabf4eb` |

## Reproduction and record

From `compact-hats/` in a clean checkout run

```sh
python -B -I scripts/verify.py
```

This checks the [manifest](../SHA256SUMS), including all 97 archived notes, their [provenance](../research/ORIGINS.tsv) and the optional finite example output. The proof uses no essential software computation. See [build commands](COMPUTATIONS.md) and the [66 application records](CLAIMS.md). A rebuild can vary in metadata and TeX packages.

The assembly and final author review took place on 26 December 2026. Earlier work and several parallel checks contributed, as described by the guide. No reliable total of person-hours, parallel model time or token use is available.
