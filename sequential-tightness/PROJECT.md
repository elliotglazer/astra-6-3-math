# Semantic tightness for countable sequential theories

Version 1.0.0 · 23 December 2026 · [Protocol A, edition 2 with the handoff amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md)

## Statements to verify

**A.** In ZF, for each countable sequential first-order theory in a countable signature, moderate semantic tightness is equivalent to strong semantic tightness.

**B.** In ZFC, for each such theory, these two assertions are also equivalent to moderate semantic tightness restricted to pairs of models both of cardinality $\aleph_1$. There is no hypothesis on the continuum.

## Conventions

- Countable includes finite. A countable signature comes with some enumeration or injection into the natural numbers. No effectiveness hypothesis is imposed on the theory or on the sequence of translations. All formulas are finitary.
- Use one home sort and actual equality. Sequentiality means direct interpretation of adjunctive set theory by a parameter-free binary relation on the whole domain. No extensionality, foundation, definable choice of codes or induction in the object theory is assumed.
- An interpretation is of fixed finite dimension, with a definable domain and a definable congruence. Each translation uses one common finite tuple of parameters. Remark 7.3 also verifies the two equivalences if separate finite tuples are permitted for the translated symbols on both sides. Round trips are definably isomorphic to the original structures with the parameters transported. Isomorphisms of quotients are defined on representatives.
- Moderate asks for an external isomorphism for every pair of bi-interpretable models. Strong asks for an isomorphism definable in the home model for each presented bi-interpretation, with additional parameters allowed. The graph formula may vary with the presentation. There is no assertion about a uniform formula or about restricting parameters to those of the presentation.
- A ranges over all set-sized domains. B concerns exactly the indicated cardinality for both models. Theories need not be consistent or complete. The inconsistent case is vacuous.

## Scope and release

There is no conditional premise beyond the hypotheses stated in A and B. The [paper](manuscript/sequential-tightness.pdf) and [source](manuscript/sequential-tightness.tex) give the mathematical argument. No calculation or software output is an input. The [inventory](verification/CLAIMS.md) and [source register](verification/SOURCES.md) record the trust boundary.

The release is for the public repository `elliotglazer/astra-6-3-math`, directory `sequential-tightness/`, tag `sequential-tightness-v1.0.0`. The [handoff](RESEARCH.md) retains mathematical working sources and identifies material outside the verified claims. Personal material, exchanges, third-party manuscripts and the supplied unpublished paper are excluded. The wider conceptual case, models restricted by well-orderability in ZF, one-sided solidity, and unrelated claims in preliminary notes are outside the release theorem.
