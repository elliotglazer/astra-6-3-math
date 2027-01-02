# How many final bounds does a witness strategy need?

Research draft 0.2.0 · 20 December 2026

[Paper](manuscript/witness-cutoffs.pdf) · [TeX](manuscript/witness-cutoffs.tex) · [Lean proof](formal/Cutoffs.lean) · [Claim inventory](verification/CLAIMS.md)

A respondent answers questions one by one. Earlier answers have to pass tests up to the largest cost reached by the end. For a fixed menu, **either all questions admit answers at one common cutoff, or every winning strategy for $r$ rounds has at least $2^r$ different final maxima**. A two-reply example attains this bound. Its question at $i$ asks the respondent to stay strictly below $i$ or pay $i+1$.

The [application](manuscript/witness-cutoffs.pdf#page=3) connects two earlier drafts. One atom at a suitable residue certifies a Laver threshold. With the adaptive interpretation from [PR 2](https://github.com/elliotglazer/astra-6-3-math/pull/2), a progression of 33 atoms with odd difference suffices for the first proof budget. The fixed menu consists only of requests already legal at the start.

Lean checks [actual strategy outcomes](formal/Strategies.lean), sharpness, the restriction to a fixed menu, [both progression tests](formal/Progressions.lean) and the conditional certificate transfer. The interpretation remains an explicit external hypothesis. The [source record](verification/SOURCES.md) credits hzyhhzy's proof calculus and distinguishes the results in the two earlier drafts.

[Scope](PROJECT.md) · [Research guide](RESEARCH.md) · [Findings](verification/FINDINGS.md) · [Reproduction](verification/RELEASE.md) · [Lean instructions](formal/README.md)
