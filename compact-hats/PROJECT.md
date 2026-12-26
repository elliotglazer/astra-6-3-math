# Project and trust boundary

This is the scope of `compact-hats-v1.1.0`, dated 26 December 2026. See the [complete proof](manuscript/compact-hats.pdf) and its [claim ledger](verification/CLAIMS.md).

## Rules

In a simultaneous game with positive finite $n$, a deal is an ordered $n$-tuple of functions $K\to 2$. Repetitions are legal. At each seat a strategy is an arbitrary function of the other seats' ordered stacks. It chooses an injection $m\to K$ and predicts the word on it. The whole prediction must match for one point. The unordered variant returns a partial function of domain size $m$ without an enumeration. Use only nonzero $m$ admitting an injection into $K$. A guarantee is a minimum over all deals. A finite list gives the uniform mean, with repetitions allowed. A deterministic strategy is a list of length one. No regularity or definability of the rules is required.

## Targets and hypotheses

1. In ZFC, suppose $\kappa$ is strongly compact. For $n\ge2$ and every cardinal $2\le m<\kappa$, prove the sharp score $\lfloor(n-2)/2\rfloor$ at $\kappa$. For each such $m$ and each uncountable regular $\theta<\kappa$ get the same result unboundedly often at singular strong limits of cofinality $\theta$ below $\kappa$. State the local fine-measure and lower completeness variants with their own hypotheses.
2. In ZF, prove that for finite $n,m\ge2$ no set improves on the ordered score above. Attainment on every set containing a countable copy uses a bijection of the reals with $\omega_1$. On Dedekind-finite sets prove the exact ordered score $\lfloor n2^{-m}\rfloor$. For unordered predictions the ZF upper bound is $\lfloor(n-1)/2\rfloor$. From consistency of ZFC obtain a single ZF model and one infinite Dedekind-finite set of sets of reals attaining it for all these parameters. Include the finer finite-block and lottery statement of Theorem 11.1.
3. From consistency of ZFC with one $(\kappa+\omega+3)$-strong cardinal obtain consistency of ZFC with $G_{n,m}(K)=\lfloor n2^{-m}\rfloor$ simultaneously for every set $K$ and all admissible positive finite $n,m$. Strength uses ordinal addition and a set-derived elementary embedding with critical point $\kappa$, image above the indicated ordinal and target containing the corresponding rank. For every finite nonempty list, require one deal scoring at most $n2^{-m}$ on average. For seat-specific sets of positions, finite palette sizes $c_i\ge2$, finite lengths $k_i\ge1$ and list length $b\ge1$, prove the sharp mean $\lfloor b\sum_i c_i^{-k_i}\rfloor/b$.

The ground of Part IV is obtained by the preliminary set forcing in Appendix B, which preserves the indicated rank strength. No cardinal arithmetic is assumed in (3). The rank cut in (3) is part of the construction. It places the universal quantifier over sets in the receiving model. There is no assertion about all stacks of the larger universe. The hypothesis is sufficient. Exact consistency strength, bare weak compactness and the prediction length $m=\kappa$ in (1) are outside the target.

## Evidence and release

The paper supplies the required mathematical arguments from the indicated axioms. The [sources](verification/SOURCES.md) record precursors and alternatives. The [computational record](verification/COMPUTATIONS.md) covers the build and checks. The [research handoff](RESEARCH.md) identifies earlier, provisional and superseded material. Historical proposals have no standing as additional premises.

Publish the [standalone TeX](manuscript/compact-hats.tex), its PDF, evidence, code and cumulative notes under `compact-hats/` at the project tag in [astra-6-3-math](https://github.com/elliotglazer/astra-6-3-math). Exclude confidential inputs, private links, conversations and third-party full texts. The separately indexed manuscripts on countable stacks have no role as lemmas here.
