# Laver tables, random rows and positive braids

Research draft 0.1.0 · 19 December 2026

How much of a Laver table does a random endomorphism see? Biane's data put over half the mass at four entries. The proposed answer gives a probability law on finite powers of two and an error bound for approximating it by a finite table.

| Paper | Files | Start here |
| --- | --- | --- |
| Random endomorphisms of Laver tables and the geometry of their images | [PDF](manuscript/laver-geometry.pdf) · [TeX](manuscript/laver-geometry.tex) | [Limiting law](manuscript/laver-geometry.pdf#page=1), [finite shelf question](manuscript/laver-geometry.pdf#page=2), [block recurrence](manuscript/laver-geometry.pdf#page=7), [positive mass](manuscript/laver-geometry.pdf#page=11) |
| Full twists and survival times in Laver tables | [PDF](manuscript/braid-dynamics.pdf) · [TeX](manuscript/braid-dynamics.tex) | [Bounds and examples](manuscript/braid-dynamics.pdf#page=2), [two-strand reduction](manuscript/braid-dynamics.pdf#page=4), [arbitrary words](manuscript/braid-dynamics.pdf#page=5) |

Both papers use the same sequence. Start at 1 and repeatedly take the first level whose first-row period reaches two to the current power. The resulting levels begin 1, 2, 3, 5. The first paper relates them to strict image drops in finite shelves. The second relates them to how long colors survive braid crossings.

**Review status.** These are proposed paper proofs with reproducible finite checks. The distribution and finite bounds use no assumption of unbounded first-row periods. The applications to arithmetic reflection and provably total programs explicitly invoke results of Hu's preprint. See the [scope](PROJECT.md), [research guide](RESEARCH.md), [proof inventory](verification/CLAIMS.md), [source applications](verification/SOURCES.md) and [findings](verification/FINDINGS.md). Independent review and Protocol_A release checks remain open.

The [Lean supplement](formal/README.md) proves the finite shelf minimum and uniqueness, the strand-independent twist bounds and both corresponding equivalences with LT. It checks Proposition 8 for rational parameters under two explicit estimates from Lemma 6. The full probability theorem and the internal PA arguments remain open in Lean.

From the repository root run `python3 laver-dynamics/verification/check.py`. See [reproduction instructions](verification/RELEASE.md) for the environment and limitations.
