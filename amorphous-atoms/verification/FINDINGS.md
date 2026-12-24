# Findings and revision history

[Claims and dependencies](CLAIMS.md) · [Sources](SOURCES.md) · [Handoff](../RESEARCH.md) · [Release](RELEASE.md)

## Objects reviewed

| Version | TeX SHA-256 | Status |
| --- | --- | --- |
| [D0](../research/history/D0.tex) | `96d1c178426c2a2be84352af13a725cc4236b23657c84957d16189c6af23d826` | First standalone draft, superseded |
| [D1](../research/history/D1.tex) | `2c8cfb5272e0e24827651f21203f6f56798a4494c567c91c0cb4b822a1343247` | Standalone draft reviewed in V1 |
| [D2](../research/history/D2.tex) | `36874cd3dc426774d9c72b96f42dda3ba4d8a66162cd3b2e88b708cdda4ab445` | Closure repair reviewed in V2 |
| [J0](../research/history/J0.tex) | `8b2b6f4686c08043e2d52ddba4c701674bb420a3b71ff8d22c05973dab59d8f4` | First joint draft reviewed in V3 |
| [J1](../manuscript/amorphous-atoms.tex) | `db2a502d06d574d30192b50aa3974b81bce9d5307d9ddddcad011256e628c6c2` | Joint release source rechecked in V4 |

The preserved reports, with their own checksums in [ORIGINS.tsv](../research/ORIGINS.tsv), are [V1](../research/working/audit-D1.md), [V2](../research/working/recheck-D2.md), [V3](../research/working/audit-J0.md) and [V4](../research/working/recheck-J1.md). One contributing model agent wrote these reports and helped develop the argument. V1 and V3 address the indicated assembled manuscripts. V2 and V4 focus on revisions, relying on the earlier readings for unchanged material. These are additional contributor checks. The release author checked the complete assembled J1 argument. There has been no independent human review or formal proof.

## F1. Compatibility does not imply a generic meets the bounded part

**Genuine gap in D0 and D1, resolved in D2 and retained in J1.** D1, Lemma 5, lines 277–302, used a bound $\eta$ such that each member of a definable class $D$ was compatible with some member at height at most $\eta$. This property alone did not justify the subsequent generic-filter inference. See the [original objection and alternatives](../research/working/audit-D1.md).

Choose two coordinates at heights one and two. Let $D$ consist of the two single-entry conditions assigning zero to the respective coordinate. Both are compatible with the first, so height one has the stated property. A generic containing the joint assignment $(1,0)$ meets $D$ through the second condition and misses the height-one part. This refutes the inference for an arbitrary such bound. It does not refute the existence of a better bound for that class.

**Repair.** Require closure under strengthening. Given $p$ compatible with $d\in D$, take a common extension $r$ in $D$, and apply the bound to $r$. A common extension with the bounded member now extends $p$. This proves the required density alternative. For Separation, forcing the conjunction persists below the condition. For Collection, the same witness name continues to work at stronger conditions. No definable global well-order has been added. [V2](../research/working/recheck-D2.md) checks both applications.

**Consumers rechecked.** [J1 Lemma 4](../manuscript/amorphous-atoms.tex#L377) and the two classes following it, the orbit collections, localization and kernel, construction of the pairs, the amorphous transfer and the rank test. The class predicate adds definable parameters to the ordinal recursion only. The count in Proposition 10 uses the antichain argument after bounding heights and does not apply the generic-filter inference to an unclosed class. The distinct class forcing in Lemma 11 has its own common-tail argument. See P5–P8 and P11–P15.

## J0 review and J1 repairs

**J0-1. Replacement in the constructible universe.** Reflecting just a graph formula could leave every actual value outside the chosen level. J1 [Appendix B](../manuscript/amorphous-atoms.tex#L1633) explicitly reflects its existential projection and the subformulas as well. By transitivity all arguments are present, and by agreement and uniqueness every actual value is present. The image is a definable subset of that level. Rechecked the use of constructibility and its canonical order throughout Lemma 11 and Theorem B. The finite-list reflection argument already supplied the necessary strengthened choice of list.

**J0-2. Uniform symbols and cutoff.** J1 [§3.1](../manuscript/amorphous-atoms.tex#L264) fixes natural-number tags for the formal labels independently of the predicate. In [§8.1](../manuscript/amorphous-atoms.tex#L890) truncation uses the first level affected by a generator. A swap of children of a node at the cutoff is removed. A root swap remains even at cutoff zero. Tail preservation and the common tags now explicitly justify support projection and literal inclusion of the two bounded sets of names. Rechecked the empty and occupied cases of the test and its parameter-free definition in Theorem B.

**J0-3. Introductory quantifiers.** A single marked pair can always be distinguished using a two-valued map. The assertion is that each map to a sufficiently low target splits only finitely many pairs in the sequence. The introduction now matches [§2](../manuscript/amorphous-atoms.tex#L156). Checked the order of quantification through the set forcing argument, Proposition 7 and the elementary submodel contradiction.

**J0-4. Bibliography.** The predecessor supplied an argument in §2 as well as constructions in later sections. J1 cites §§2–6, including the source of the strict-support analysis. Its separate consistency discussion is not an input. See S3.

The [J0 report](../research/working/audit-J0.md) records each issue before correction. The [J1 recheck](../research/working/recheck-J1.md) resolves all four on the new bytes.

## Further revision checks

**R1. Labeling versus enumeration.** The [finite-dependence note](../research/working/finite-dependence.md) uses the old number Proposition 10. Its successor is **Proposition 9** in J1. The additional conclusion about Dedekind finiteness is in J1 only. We checked projection to any old finite tuple and one new coordinate, the dense disagreement for each shorter name, and the coding of the entire countable sequence by one real. The two first-bit pieces are infinite and transfer to the pure set of labeling reals. This says nothing about Dedekind finiteness after the other forcing which explicitly enumerates the atoms. See P9–P10 and the supplement to V3.

**R2. Formulas and set satisfaction.** Lemma 14 now gives a bounded interpretation for satisfaction over a set level. The ordinal bound includes representations for the entire specified level and the canonical pure expressions. Finite matching preserves the first level of a value, by induction through the realized children. Quantification over the bounded formal interpretation therefore suffices. The labeled case uses the full hierarchy over a chosen pure label set. Rechecked P16–P18. No choice of a global labeling or truth predicate for a proper class is involved.

**R3. Hypotheses.** Theorem A does not require a special or definably well-ordered ground. Theorem B is one example with a separate existence hypothesis. The homogeneity calculation there concerns the pure language only. Theorem C(1) includes the sufficient SVC hypothesis, and the covering witness after forcing may contain atoms. C(2) allows a choiceless kernel and includes the possible trivial extension. Rechecked P13–P20 against the statements and abstract. No hypothesis that the original strictness survives the set forcing occurs.

## Disposition

All recorded concerns affecting the release claims are resolved. The earlier stronger metamathematical scope and alternative presentations in the archived material are outside this verification. There is no open published-source check or essential computation for these claims. See the [release record](RELEASE.md) for reproducibility limits.
