# Release 1.0.0 · 24 December 2026

**Protocol_A tracked author verification** of the stated results. [Scope](../PROJECT.md) · [Paper](../manuscript/sequence-hod.pdf) · [Research handoff](../RESEARCH.md) · [Applications](CLAIMS.md) · [Sources](SOURCES.md) · [Findings](FINDINGS.md) · [Author checks](AUTHOR.md) · [Additional readings](REVIEW.md)

The release is the directory sequence-hod at the annotated tag [sequence-hod-v1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/sequence-hod-v1.0.0/sequence-hod). It follows the [tracked verification framework](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md), edition 2 with the 16 December 2026 research amendment. This is the initial release. All supporting material has the same visibility as the manuscript.

| File | SHA-256 |
| --- | --- |
| [TeX](../manuscript/sequence-hod.tex) | 2b55c58d3ae3740d1e0e872517433bc480d5d1e84c8c75e6badb37650a1c45a7 |
| [PDF](../manuscript/sequence-hod.pdf), 261 pages | eb4ac04153cdf7a39a104f6fb6489a7c7dc724d3803c3687d428a0f7f1c48580 |

The review record includes 503 claim entries in 33 linked inventories and 53 internal reports on the particular inputs identified in them. The final assembly and the two local variations are author checks. This is neither formal verification nor a claim of independent external review. The main results in §§1–37 do not require CA or LC. **A.2 forward, I.6 as a two-way comparison and J.1 assume CA. L.1 assumes LC.** The full source comparison for LC and the derivation of CA remain open. These are not unconditional verification claims. See Q19–Q24.

## Reproduction

No mathematical result depends on computation. From the sequence-hod directory use Python 3.9 or later. The optional export destination must be new.

~~~sh
python3 -I verification/check.py
python3 -I verification/check.py --export ../sequence-hod-review-inputs
~~~

[SHA256SUMS](../SHA256SUMS) covers every other file in this directory. The checker verifies the exact file set and digests, the inputs in [INPUTS.json](INPUTS.json), the [component intervals](SECTIONS.tsv), the [research origins](../research/ORIGINS.tsv), the label and citation targets, the consecutive inventory identifiers and local Markdown links. Each input is either already present, a closed line interval, a join with a blank line after each component, or an earlier version reconstructed by ordered replacements in its parent. Replacement offsets count lines from zero with the upper bound excluded. Sixty-one distinct local inputs named by report digests are recovered. The additional scan digest in S01 is a bibliographic identifier, not a redistributed PDF.

For typesetting, copy the TeX file to a clean directory. Run the following there with the standard Tectonic bundle. The release used Tectonic 0.17.0 with cached bundle files, Python 3.12.14 for integrity checks and Poppler 26.11.0 for PDF inspection.

~~~sh
tectonic --untrusted --keep-logs --keep-intermediates sequence-hod.tex
pdfinfo sequence-hod.pdf
pdftotext -layout sequence-hod.pdf sequence-hod.txt
~~~

The assembled PDF was checked for page count, missing glyphs, unresolved references, text on every page and the abstract's scope. Sampled rendered pages included the opening, the appendix guide, the Ramsey and longer-sequence statements and the final finite-rank application. The distributed PDF digest identifies this build. Font bundles and file metadata may vary across builds. These are integrity and presentation checks only.
