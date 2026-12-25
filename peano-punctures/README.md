# Finite punctures of a planar Peano continuum

[Paper (PDF)](manuscript/peano-punctures.pdf) · [TeX](manuscript/peano-punctures.tex) · [Proof map](verification/PROOF-MAP.md) · [Lean supplement](formal/README.md) · [Research handoff](RESEARCH.md)

Can every finite complement of a planar curve be connected while deleting even one point gives exactly ℵ₁ homeomorphism types, with no perfect family of pairwise different types?

**Theorem 1 is a proposed construction.** The same one-dimensional Peano continuum would work for every positive number of deletions. A pair of gaps in a Cantor grid indexes a rectangle. The local branch numbers in that rectangle encode a color. [Figure 1](manuscript/peano-punctures.pdf#page=4) illustrates how the pieces attach.

**Theorem 13 is the verified conditional result.** For a compact metric space, good marked points and a recognizable action give the lower bound. Borel records with at most countably many tuple orbits over each coarse class give the upper bound and thinness under the hypotheses of [§7](manuscript/peano-punctures.pdf#page=13). Both conclusions apply to ordered tuples and to unordered finite deletions classified by homeomorphism of the remaining spaces.

## Verification

Version 0.1.0 · 19 December 2026. **Protocol_A tracked author verification** covers the [conditional scope](PROJECT.md). This is AI-generated research. There has been no independent review. The [claim inventory](verification/CLAIMS.md), [source applications](verification/SOURCES.md) and [findings](verification/FINDINGS.md) distinguish the checked argument from the remaining work on Theorem 1.

Lean checks both cardinalities, thinness on tuple codes, countable refinement and the simultaneous extension step under its stated tree hypotheses. The Vietoris chart argument is on paper. The planar realization and construction of the required order action remain open in the formalization.

From the repository root, with the [dependencies](formal/README.md) installed, run

```sh
python3 peano-punctures/verification/check.py --rebuild --lean --replay
```

See [reproduction and release scope](verification/RELEASE.md) and [file hashes](SHA256SUMS). The [earlier note](notes/peano-notes.pdf) includes other examples and obstructions outside this project's claims.
