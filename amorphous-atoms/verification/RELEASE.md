# Release record

**Amorphous atoms, HOD and weak Löwenheim–Skolem cardinals**

Version 1.0.0 · December 24, 2026 · [amorphous-atoms-v1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/amorphous-atoms-v1.0.0/amorphous-atoms)

**Protocol_A tracked author verification** under [edition 2 with the December 16 amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md). ChatGPT generated the manuscript and performed the author checks. One contributing model agent supplied working arguments, read D1 and J0 and rechecked the D2 and J1 changes. This is additional contributor review. No human refereeing, independent certification, priority determination or formal verification is claimed.

[Project](../PROJECT.md) · [Research handoff](../RESEARCH.md) · [Claims](CLAIMS.md) · [Sources](SOURCES.md) · [Findings](FINDINGS.md) · [All checksums](../SHA256SUMS)

## Claims and limitations

Theorem A applies to every countable transitive ZFC ground. Theorem B exhibits one simultaneous example assuming a countable transitive model of ZFC exists. Neither statement asserts the existence of such a model in ZFC. The HOD comparison is made before the final labeling. Theorem C gives the two distinct obstructions under strict amorphousness. The first part needs only small violations of choice in the original kernel. The HOD obstruction has no choice assumption. See the inventory P0–P20, including Proposition 9 and both appendices.

The author checked the whole J1 proof after the last substantive changes, including the title, abstract, main results, remarks and consequences. All substantive mathematical findings are addressed. S1–S2 fix definitions. No unpublished statement or computational result is used as a proof input. The proof of the larger consistency scope in the predecessor is not part of this release. The historical collection has the limits in the [handoff](../RESEARCH.md).

## Version and evidence bindings

| Version | TeX SHA-256 | Status |
| --- | --- | --- |
| [D0](../research/history/D0.tex) | `96d1c178426c2a2be84352af13a725cc4236b23657c84957d16189c6af23d826` | First standalone draft, superseded |
| [D1](../research/history/D1.tex) | `2c8cfb5272e0e24827651f21203f6f56798a4494c567c91c0cb4b822a1343247` | Standalone draft reviewed in V1 |
| [D2](../research/history/D2.tex) | `36874cd3dc426774d9c72b96f42dda3ba4d8a66162cd3b2e88b708cdda4ab445` | Closure repair reviewed in V2 |
| [J0](../research/history/J0.tex) | `8b2b6f4686c08043e2d52ddba4c701674bb420a3b71ff8d22c05973dab59d8f4` | First joint draft reviewed in V3 |
| [J1](../manuscript/amorphous-atoms.tex) | `db2a502d06d574d30192b50aa3974b81bce9d5307d9ddddcad011256e628c6c2` | Joint release source rechecked in V4 |

**Released [PDF](../manuscript/amorphous-atoms.pdf)** · 20 pages · 500,611 bytes · SHA-256 `c6b691849b5db616696f2ae6e4f70bc95daeb78bd30848031bd3bf9b92782479`.

The [origin table](../research/ORIGINS.tsv) and [findings](FINDINGS.md) identify the reports and the stages they address. D0–D2 and J0 are historical source states only. The earlier local renderings, excluded from the package, had the following SHA-256 values. They are chronology information, not inputs to the proof or the rebuild.

| State | Earlier PDF |
| --- | --- |
| D0 | `6198742b6d16bfc7e958e85b10e5aeb7dfb5610bb9caf8f0a3e6b7383c1ac404` |
| D1 | `3b6b808f8c93ca3872f76d18bd786bcc915d24cb73235f60a1c8c9af28d8fa79` |
| D2 | `86954ce2de285f085bb27f48e64ff5ba506575b7575722afa0e545a9b0079e84` |
| J0 | `92554707f920449dc36fe60a34c8448d88bd54797b6ea0ddff72cb54ffeb6e99` |
| J1 before suppressing PDF identifiers | `826f166b7dc3086d847c4928bf15ccc356468f9d7de4a8b949b25ab67dac7dee` |

## Reproduction

Run from this project's directory with Python 3, pdfLaTeX and the manuscript's LaTeX packages available. No Python packages outside the standard library are required.

```text
python -B scripts/verify.py
python -B scripts/test_verify.py
python -B scripts/build.py --check-pdf
```

- [verify.py](../scripts/verify.py) checks 26 project digests, 13 items in the origin table, nine explicit review bindings, the current PDF digest, local Markdown targets and TeX line bounds. The manifest covers every distributed project file except itself. The PDF from which AH0 was extracted is not distributed. Its source checksum is provenance only.
- [test_verify.py](../scripts/test_verify.py) tests deliberate faults in memory. It must reject changed source bytes, a digest inconsistent with the J1 recheck and a missing PDF link target. All three controls were rejected for the intended reasons.
- [build.py](../scripts/build.py) runs three pdfLaTeX passes with shell escape off in a fresh temporary directory and checks the last log for errors, unresolved references, box problems and missing glyphs. An informational warning about disabled shell escape for `epstopdf` is permitted. The temporary TeX driver disables variable trailer IDs, dates and engine path metadata and inputs the unmodified source. It sets `SOURCE_DATE_EPOCH=1798070400` in the build environment.

Release checks used Python 3.14.7 and MiKTeX-pdfTeX 4.21 (MiKTeX 25.3). The first reproducibility check found a changing trailer ID. A byte comparison of two direct builds located all differences in that field. After the metadata change, the fresh three-pass build agreed byte for byte with the bundled PDF. The same source can be compiled directly for reading. With different engines, packages or fonts the PDF hash can differ. To check compilation without enforcing byte identity run `python -B scripts/build.py`. To keep a copy add `--output` with an unused PDF path outside the project.

All 20 reviewed pages were rendered with Poppler 26.11.0 using `pdftoppm -scale-to 940 -png`. Each corresponding page of the final metadata-controlled PDF matched the inspected page byte for byte. The `pdftotext -layout` results also matched, with SHA-256 `1583d3ee63d18f4974fd1ad3c8510a65688ad8d288888466fdd437ce7c822964` in that environment. The PDF has no embedded files. These build and integrity checks verify the documents and their relationships. They do not establish the mathematical results.
