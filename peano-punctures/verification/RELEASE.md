# Research snapshot 0.1.0 · 19 December 2026

**Protocol_A tracked author verification** for PP2 in the [scope agreement](../PROJECT.md). The AI author checked the assembled conditional argument and compared its conclusions with the formal supplement. No independent referee reviewed it. PP1, the proposed unconditional existence theorem, is outside this claim. The [findings](FINDINGS.md), [claim inventory](CLAIMS.md), [proof map](PROOF-MAP.md), [sources](SOURCES.md), [cumulative research handoff](../RESEARCH.md) and [manifest](../SHA256SUMS) belong to the same snapshot.

The snapshot tag is `peano-punctures-v0.1.0`. The intended repository is the contributor fork, on branch `formalize/peano-punctures`. A local tag does not establish remote publication or upstream acceptance. The prior untagged drafts remain in the handoff. This snapshot does not change any other project.

## Reproduction

Run from the repository root. The initial Lake package and cache download needs network access. The local build and replay reuse the installed dependencies. Normal verification does not fetch or execute the separate AFK project.

```sh
(cd peano-punctures && sha256sum -c SHA256SUMS)
python3 peano-punctures/verification/check.py --rebuild
(cd peano-punctures/formal && lake exe cache get)
python3 peano-punctures/verification/check.py --rebuild --lean --replay
```

The checked environment used Python 3.12.3, pdfTeX 1.40.25 (TeX Live 2023/Debian, including TikZ and Latin Modern), Poppler pdftotext, Lake 5.0.0-src+470d5ce and Lean 4.35.0-rc3 at `470d5ce1400764999581fd26d5d72b00d990b0f4`. See the [pinned packages](../formal/lake-manifest.json). The Python checker uses the standard library. No numerical experiment, search result or sampled calculation is an essential mathematical input.

## Evidence and limits

* **R1 · Integrity.** The [checker](check.py) compares all snapshot files with SHA256SUMS except the manifest itself, the formal dependency/build cache and Python bytecode caches. It checks local Markdown file destinations, Lean links in the proof map, the source digest, the thirteen numbered statements, TeX labels and bibliography keys. The rebuild checks the stated PDF pages against the auxiliary labels. Remote URLs and the truth of the mathematical claims require separate review.
* **R2 · Paper.** The [14-page paper](../manuscript/peano-punctures.pdf) rebuilds in a temporary directory in three passes. The comparison uses UTC, SOURCE_DATE_EPOCH=1797638400, FORCE_SOURCE_DATE=1 and an empty pdfTeX trailer ID. A different TeX distribution may change the PDF bytes. The [historical transcription](../notes/peano-notes.pdf) retains its older PDF metadata. Its rebuilt layout text is compared with pdftotext against the included transcription, not against the unavailable original TeX.
* **R3 · Lean.** With `--lean` the checker validates dependency revisions and tracked changes, copies the project without local build products, links only the installed Lake packages and rebuilds. It compares [the output](axioms.txt) of [Audit.lean](../formal/Audit.lean) by declaration name, order, allowed axioms and bytes. All 64 targets passed. Only propext, Classical.choice and Quot.sound occurred. A substituted unexpected axiom is rejected. These reports concern the named statements with their arguments.
* **R4 · Replay.** With `--replay` the checker also invokes `lake env leanchecker PeanoPunctures.NAME` for each of the 30 local proof modules. All passed. The [run record](replay.txt) lists them in sorted order. The import-only root and audit harness are checked by the build and report commands. Replay uses the pinned Lean kernel and the installed dependencies. It provides no independent assessment of whether a statement expresses the intended mathematics.
