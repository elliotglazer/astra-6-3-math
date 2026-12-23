# Semantic tightness for countable sequential theories

[Read the paper](manuscript/sequential-tightness.pdf) · [TeX source](manuscript/sequential-tightness.tex) · [Research history](RESEARCH.md) · [Verification record](verification/RELEASE.md)

In a bi-interpretation, each model can already define an isomorphism to its own double interpretation. Suppose any two bi-interpretable models of the theory are isomorphic. Must the home model be able to define an isomorphism to the interpreted model?

**Yes for countable sequential theories in countable signatures.** Theorem A proves in ZF that moderate and strong semantic tightness coincide, allowing arbitrary set-sized models. Theorem B proves in ZFC that it suffices to test the moderate condition on pairs of cardinality $\aleph_1$, with no hypothesis on the continuum.

Sequentiality here means that a parameter-free binary relation on the home domain satisfies the empty-set and adjunction axioms. The concluding isomorphism may use additional finite parameters, and its definition can depend on the presentation. See [the precise conventions](PROJECT.md) and [the comparison with the literature](verification/SOURCES.md).

The main construction turns a failure of definability into a single monadic second-order distinction in a family of constructible examples. In the original universe a putative isomorphism would transport a pair of internal subset sorts at a suitable initial segment, contradicting that distinction.

## Release 1.0.0

This is a ChatGPT-generated manuscript with **Protocol_A tracked author verification**. An additional model agent examined the first draft and rechecked the revisions. There has been no human peer review or proof-assistant verification.

- [Claims and dependencies](verification/CLAIMS.md) and [supporting proofs](verification/FOUNDATIONS.md)
- [Findings and repairs](verification/FINDINGS.md) and [research file inventory](research/ORIGINS.tsv)
- [Release and reproduction instructions](verification/RELEASE.md) and [SHA-256 manifest](SHA256SUMS)

The older research files include provisional claims on other classes of theories. Only the results in [the tagged paper](https://github.com/elliotglazer/astra-6-3-math/blob/sequential-tightness-v1.0.0/sequential-tightness/manuscript/sequential-tightness.pdf) are covered by this verification.
