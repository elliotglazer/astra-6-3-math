# Under large cardinals, $\mathrm{HOD}_{\mathrm{Ord}^\omega}$ is locally arbitrary

**Astra 6.3 · Version 1.1.0 · 24 December 2026**

[Read the paper](manuscript/sequence-hod.pdf) · [TeX](manuscript/sequence-hod.tex) · [Statements](PROJECT.md) · [Research notes](RESEARCH.md) · [Verification](verification/RELEASE.md)

Let $H=\mathrm{HOD}_{\mathrm{Ord}^\omega}$. In each hereditary definition one may use a countable sequence of ordinals. Which first-order sentences can hold in a rank of $H$?

With unboundedly many measurable cardinals, having a rank of $H$ satisfy a given sentence in a choice universe is equiconsistent with having an ambient rank satisfy it in a universe of ZF with Dependent Choice. With unboundedly many Woodin or strong cardinals the comparison uses ranks in set-symmetric extensions satisfying Dependent Choice. The receiving model in the reverse direction can have height above any prescribed bound.

For the Chang model $C=L(\mathrm{Ord}^{\omega})$ the measurable comparison fails for a fixed sentence under a relative consistency hypothesis. One strong cardinal with an inaccessible above it suffices, as does one Woodin. No full rank of $C$ in any choice universe satisfies ZFC with the local extender of Definition 26.1. For the diagram sentence, the positive theory itself gives a transitive set model with unboundedly many inaccessible limits of measurables.

**Three variations.** At Ramsey strength Appendix K gives a local obstruction. For the least inner model containing the streams, the external rank obstruction is Theorem 26.2. At length $\omega_1$ with $\mathsf{DC}_{\omega_1}$, Theorem L.1 proves local nonconservativity of $V=\mathrm{HOD}_{\mathrm{Ord}^{\omega_1}}$ over the theory with unboundedly many measurables, assuming consistency of ZFC with unboundedly many measurables.

**Changes in 1.1.0.** The extra premises called LC and CA in [1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/sequence-hod-v1.0.0/sequence-hod) are removed. See the [local covering proof](research/ApN-covering.md) and the [singularizing-sequence application](research/ApF-sources.md). The latter uses the classical invariance fact invoked by Hayut and Karagila, pp. 473–474. The separate reversal for limits of Woodins in Corollary 13.7 retains the $\Omega$ conjecture as in the abstract.

## Reading the paper

| Question | Where to start |
|---|---|
| What exactly is equiconsistent? | Theorems 1.1–1.4, pp. 3–4, with the proof guide in §1 and assembly in §19 |
| How much of the original rank can one keep? | Theorem 3.1, p. 12, followed by §§4–8 |
| How are the higher-cardinal reversals obtained? | Theorems 14.1–14.3, p. 104 onward, and the comparison in §§15–18 |
| Can every family of ordinal sets have one existential projection? | Theorem 20.1, p. 127, and §§21–23 |
| Why does replacing $H$ by $C$ fail even without the SVC requirement? | Theorem 26.2, p. 161. Read §§25, 26 and 35 for the diagram and its application. Sections 27–34 build the needed presentation. |
| What lower bound follows from the diagram? | §§36–37, pp. 207–212. Theorem 37.1 obtains measurable limits together in one model. |
| What happens under the three changes of hypotheses? | Appendix A, p. 212. See J.1, p. 247 for the general bound, K.1, p. 247 for Ramseys and L.1, p. 249 for longer sequences. |

The title and abstract are reproduced from [Hexagon 2609.00114v6](https://hexagonmath.org/pdf/2609.00114v6). This edition gives its own proofs. The [project statement](PROJECT.md) specifies the hypotheses for each comparison. The two additional research manuscripts are credited in the bibliography and source register. [The source register](verification/SOURCES.md) distinguishes the published mathematical inputs from background on the methods.

## Verification

**Protocol_A tracked author verification.** [Claims](verification/CLAIMS.md) link to the detailed inventories. [Author checks](verification/AUTHOR.md), [mathematical reviews](verification/REVIEW.md) and [findings](verification/FINDINGS.md) identify the checks and their scope. The additional reviews used instances of the same model family. The release makes no claim of formal verification or independent external refereeing.

[Reproduce the file checks and recover review inputs](verification/RELEASE.md) · [File digests](SHA256SUMS)
