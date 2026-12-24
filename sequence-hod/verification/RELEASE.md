# Release 1.1.0 · 24 December 2026

**Protocol_A tracked author verification** of the stated results. [Scope](../PROJECT.md) · [Paper](../manuscript/sequence-hod.pdf) · [Research handoff](../RESEARCH.md) · [Applications](CLAIMS.md) · [Sources](SOURCES.md) · [Findings](FINDINGS.md) · [Author checks](AUTHOR.md) · [Additional readings](REVIEW.md)

The release is the directory sequence-hod at the annotated tag [sequence-hod-v1.1.0](https://github.com/elliotglazer/astra-6-3-math/tree/sequence-hod-v1.1.0/sequence-hod). It follows the [tracked verification framework](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md), edition 2 with the 16 December 2026 research amendment. The predecessor [sequence-hod-v1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/sequence-hod-v1.0.0/sequence-hod) remains at [d376bf16](https://github.com/elliotglazer/astra-6-3-math/commit/d376bf16eda795f619afe962a13865df1b4061cc). All supporting material has the same visibility as the manuscript.

| File | SHA-256 |
| --- | --- |
| [TeX](../manuscript/sequence-hod.tex) | d20c315c84e9d0445225a92277ee54522f2e0e8a676e105246bde449a6f5eb2d |
| [PDF](../manuscript/sequence-hod.pdf), 259 pages | b6b02f22b9e400a021027d8b85b3e2f7a0950d0b02612fe984bedb2e5313a18f |

The inventory has 507 claims in 33 linked tables. AV54–61 check the changes and final assembly. All 53 earlier internal reports are retained with their individual inputs. This is author verification, with no claim of independent refereeing or formal verification.

The release removes the separate premises called CA and LC in 1.0.0. F.2 constructs the singularizing extensions to which the published invariance fact of [S11](SOURCES.md) applies. H.2 identifies the common measure and applies H.1 locally. This closes the forward direction of A.2, the negative sharp comparisons I.6 and the general consequence J.1. The proof uses the fact invoked in the cited journal proof, without claiming that the authors there proved generic invariance. L.4 derives the necessary covering properties in one hull from [S09](SOURCES.md). Theorem L.1 retains the consistency hypothesis of the countermodel. The reverse implication in 13.7 for limits of Woodins is conditional on the $\Omega$ conjecture in the starting universe, as stated in the abstract. The three named cases have separate unconditional reversals. See [Q25–Q28](FINDINGS.md).

## Reproduction

No mathematical result depends on computation. From the sequence-hod directory use Python 3.9 or later. The optional export destination must be new.

~~~sh
python3 -I verification/check.py
python3 -I verification/check.py --export ../sequence-hod-review-inputs
~~~

[SHA256SUMS](../SHA256SUMS) covers every other file in this directory. The checker verifies the exact file set and digests, the inputs in [INPUTS.json](INPUTS.json), the [component intervals](SECTIONS.tsv) and their exact coverage by the claim links, the [research origins](../research/ORIGINS.tsv), the label and citation targets, the consecutive inventory identifiers and local Markdown links. Each input is either already present, a closed line interval, a join with a blank line after each component, or an earlier version reconstructed by ordered replacements in its parent. Replacement offsets count lines from zero with the upper bound excluded. Sixty-one distinct local inputs named by report digests are recovered. The additional scan digest in S01 is a bibliographic identifier. No external publication files are redistributed. The export includes all 39 components of 1.0.0 and their joined source as sequence-100.tex, with digest 2b55c58d3ae3740d1e0e872517433bc480d5d1e84c8c75e6badb37650a1c45a7. The 1.0.0 PDF is preserved at the earlier tag.

For typesetting, copy the TeX file to a clean directory. Run the following there with the standard Tectonic bundle. The release used Tectonic 0.17.0 with cached bundle files (bundle identifier 6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c), Python 3.12.14 for integrity checks and Poppler 26.11.0 for PDF inspection.

~~~sh
tectonic --untrusted --keep-logs --keep-intermediates sequence-hod.tex
pdfinfo sequence-hod.pdf
pdftotext -layout sequence-hod.pdf sequence-hod.txt
~~~

The compiled file has text on every page, no missing-glyph or unresolved-reference diagnostics, and no overfull boxes. The two package notices concern the definitions selected by unicode-math and mathtools. A clean build reported one temporary page-height warning before the contents existed. It cleared on rerunning TeX and was absent from the final log. A fresh build gave identical layout-mode text on all 259 pages. I recovered the prior manuscript byte for byte and checked that the verifier rejected a changed PDF, a damaged reconstruction, a missing author digest and a broken local link in separate test copies. Sampled rendered pages included the opening, the proof under the extra axiom, the new local extension and covering arguments, the statement of L.1, the two sequence tests and the bibliography. Font bundles and PDF metadata can change the digest of a rebuild. These are presentation checks.

## Title and abstract

The reference is [Hexagon 2609.00114v6](https://hexagonmath.org/pdf/2609.00114v6), SHA-256 4e1529abd3d13c69d68cc98249713e102e3463765d0ee17103d0b64324fa2d9d. The title and abstract are reproduced from that supplied file. The version and date identify this edition. The first-page layout, body headings and theorem styles follow that draft. The separate repository identifier on the margin is not part of this edition.

I checked the first pages visually and compared both abstract extractions. Save the reference as reference.pdf beside the distributed sequence-hod.pdf to repeat this text check with Poppler 26.11.0. With this extractor the two normalization substitutions below account for alternative encodings of the satisfaction and negated inequality signs. The procedure ignores whitespace and does not delete punctuation, hyphens or words.

~~~python
from hashlib import sha256
from subprocess import check_output
from unicodedata import normalize

def abstract(path):
    page = check_output(["pdftotext", "-f", "1", "-l", "1", "-raw", path, "-"]).decode()
    s = page.split("Abstract.", 1)[1].split("Contents", 1)[0]
    s = "".join(normalize("NFKC", s).split())
    return s.replace("⊧", "|=").replace("\u0338≤", "≰")

a = abstract("reference.pdf")
b = abstract("sequence-hod.pdf")
assert a == b and len(b) == 1265
assert sha256(b.encode()).hexdigest() == "18e49fd421fb34aad0791b71885cf5259b9d926334652f76510728b338a9ddf6"
~~~
