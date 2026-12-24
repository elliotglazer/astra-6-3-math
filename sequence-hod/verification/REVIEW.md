# Mathematical review

**Version scope.** The 53 internal reports below are carried forward from [1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/sequence-hod-v1.0.0/sequence-hod). Their input records and their judgments have not been changed. The new comparison, covering application, proof under the additional axiom and reassembly in 1.1.0 have [tracked author checks AV54–61](AUTHOR.md). No additional independent review is claimed.

On 24 December 2026, eight instances of the same model each reviewed mathematics written by others. The preservation review has two parts, giving nine primary reports. Shared training and context can lead to correlated errors. These internal readings carry no claim of formal verification or external refereeing.

The table follows [manuscript](../manuscript/sequence-hod.pdf) order. Report letters identify readers. For component letters and theorem labels see the [claims](CLAIMS.md) and [TeX source](../manuscript/sequence-hod.tex). SHA-256 prefixes identify the inputs each report names. Line numbers count within those inputs. See the [release record](RELEASE.md) for their relation to the distributed files.

## Primary assignments

| Report | Text examined | Main checks |
| --- | --- | --- |
| [RE](reviews/RE.md) | A `e873156a`, B `11915cd6`. RE17 rechecks A `6ee2ca5f`. | Forcing over ZF, symmetric intermediates, the prescribed measure, labeled sequences and the paired comparison. Includes all six conclusions of `A:power`, the version with atoms and applications in C. |
| [RF](reviews/RF.md) | D `90ed7775`, C `11fa5fe3`. RF19 checks C `589fe2f0` and `G-ground` in G `17aa6dbe`. | Forced measures, termination and agreement, rank preservation, descent to a choice ground and full second-order semantics in `C:atoms`. |
| [RH](reviews/RH.md) and [RH2](reviews/RH2.md) | G `234e701e`. RH covers lines 1–1275 (`4ce80568`) and checks the citation in `7a91a451`. RH2 covers lines 1276–2025 (`055b6086`). | Ground recovery, class forcing, delayed iterations and lifting. RH2 checks extendibility, the first-order Vopěnka scheme and rank embeddings. For `G-rank` the result gives (C1) and (C3) for unbounded occurrence. (C2) is outside that result. |
| [RA](reviews/RA.md) | E `e19df776`, Assembly `b97b9049` lines 3–31 and 43–56 | Coding at successors, recognition of grounds, exact recovery, the ideal construction and simultaneous internal and external realization at measurables. |
| [RB](reviews/RB.md) | F `25b92266`. RB16a rechecks the `G-ground` passage `70f61b2d`. | Bounds for symmetric witnesses, common extensions, coding, forward implications, ordinary HOD and the hypotheses of the general transfer theorem. |
| [RD](reviews/RD.md) | H `05aba919`, principally lines 1–1090 | Extender conventions, comparison on common arguments, countable realizations and branch selection at a split, with applications checked throughout H. |
| [RC](reviews/RC.md) | H `05aba919`, principally lines 1091–2001. RC21 checks the changes in `9cdb64bc` and their consequences. | The full comparison with emphasis on the first uncountable stage, termination, inheritance of strong and Woodin cardinals, the height alternatives and the reversals. |
| [RG](reviews/RG.md) | J `30a0475a`, Intro `5358ba87` and Assembly `b97b9049`. RG07 checks the wording in J `9655e690`. | The complete projection proof and its applications, including closure, one record for all positive and negative answers, internal definitions and full validity. |

## Additional checks

[XD](reviews/XD.md) lists all components of the assembled input `c7ff38a0`, including Intro `b87b12f7`, G `17aa6dbe`, H `9cdb64bc` and J `e64f5aa1`. It traces the abstract, comparisons, hypotheses and applications against the stated theorems. The following reports use the corresponding components for narrower checks. As the reports indicate, some applications involve the reader’s own work.

* [XB](reviews/XB.md) checks J lines 1–393 through `J:recognize`, including the dictionary of measures, with an author check of the labeling input from B.
* [XC](reviews/XC.md) uses that dictionary and checks `J:recognize` through `J:structure`, including the joint record, with an author check of the application of C.
* [XF](reviews/XF.md) checks selected comparison and inheritance arguments in H, especially the Woodin case, and the bounded transfer, including the reader’s [F inventory](../research/F-ledger.md).
* [XH](reviews/XH.md) traces (C1)–(C3) through G, F, the reversals, assembly and projection, including an author check of H.

## Scope of the first fourteen reports

The readers report no outstanding mathematical objection within these scopes. Application checks take cited results as hypotheses unless the report examines their proofs. In particular `F:general` gives an implication to the rank theory. The Woodin and strong reversals require the separate argument in H. The Chang model section lies outside these fourteen reports. See the [author checks](AUTHOR.md) and [findings](FINDINGS.md) for separate evidence and the disposition of individual questions.

The [source register](SOURCES.md) records how the published statements were accessed. In particular, the Martin–Steel checks used a paginated transcription with OCR errors. RE and RF include the blank page 100 in the range for Usuba’s chapter. XF records the last printed page as 99. For uniform quantification over grounds the readers identify Fuchs–Hamkins–Reitz Theorem 12, with the application checked in RH02.

## Full ranks and supplemental arguments

[XK1](reviews/XK1.md) and [XK2](reviews/XK2.md) each cover the entire 592-line §24, component Chang `92c86485`. XK1 is a nonauthor reading. XK2 includes a self-check of the contribution to K:successor. The questions cover full ranks versus stages, the finite movement calculation, the SVC obstruction, external sizes, selection at singular cardinals and the guarded strong-cardinal instance.

* [YE](reviews/YE.md) and [YG](reviews/YG.md) read the [countable realization argument](../research/H-countable.md) at input `48949f8f`, with H `9cdb64bc`. YE emphasizes SH01–SH06. YG also follows the enlargement arguments. Q09 records the subsequent author checks.
* [YK](reviews/YK.md) checks KB01–KB04, including their use in KB05 of the [diagonal argument](../research/K-diagonal.md). [YV](reviews/YV.md) checks KV1–KV6 in the [varying-domain argument](../research/K-varying.md).

## Constructing and using the presentation

The next 17 reports use two sets of source files, recoverable as `chang-first` and `chang-second`. In the first group each primary reader examined another contributor's proof. Chapter codes identify the mathematics, and the letter after Z identifies the reader. The second group checks the hypotheses for the local construction and the assembly. These eight readers are the same contributors as in the first group. Their reports distinguish the components they wrote or previously checked.

| Reader | First collection | Second collection |
|---|---|---|
| A | [ZA](reviews/ZA.md) checks ChG, lifts, genericity and use in ChD | [WA](reviews/WA.md) checks local data through the tableau, forcing, guides and reflection |
| B | [ZB](reviews/ZB.md) checks ChH, products, finite terms and supported streams | [WB](reviews/WB.md) checks stretching, predecessor bounds, stage tests and full ranks |
| C | [ZC](reviews/ZC.md) checks ChB and ChF, especially splitting and fusion | [WC](reviews/WC.md) checks term extraction, guarded tests, local witnesses and reflection |
| D | [ZD](reviews/ZD.md) checks ChE, stage labels and the simultaneous induction | [WD](reviews/WD.md) checks assumptions for terms and reflection, including use of ChD |
| E | [ZE](reviews/ZE.md) checks ChD and its use in the diagram. [WE](reviews/WE.md) further checks ChG and ChH | [WE2](reviews/WE2.md) checks the movement and comparison calculations in the local setting |
| F | [ZF](reviews/ZF.md) checks Diagram, its input and the resulting exclusion | [WF](reviews/WF.md) checks bounded seed data, reflection and the explicit stage totality test |
| G | [ZG](reviews/ZG.md) checks ChA, simultaneous realization, iterations and hulls | [WG](reviews/WG.md) checks the local input and the changes of universe |
| H | [ZH](reviews/ZH.md) checks ChQ, its projection and guides | [WH](reviews/WH.md) checks the order of implications, reflection and the final full-rank application |

The first collection has eleven files. The second has fourteen, including ChStart and ChEnd. Each report names its own subset and its mathematical inputs. ZF and WF in this table designate individual reports. Changes between collections and final clarifications are recorded in [Q12–Q15](FINDINGS.md).

## The lower bound

The next eight readings examine Lower `d1776184`, with the named inputs in `lower`. The readers could use the prior work on D:parameter and D:choice. This round examines their new applications. Where a report records an additional reading of Diagram `95e50d26` or Lower `27b054b8`, the corresponding files are also available under `limits`.

| Reports | Focus |
|---|---|
| [UA](reviews/UA.md), [UG](reviews/UG.md) | The finite tests for a history, elementarity on individual stages, decoding definitions and scope of the maps |
| [UB](reviews/UB.md), [UE](reviews/UE.md) | Interval copies and changes of a single bit, tail classes, the ultrafilter and its internal completeness |
| [UC](reviews/UC.md), [UH](reviews/UH.md) | Dependent Choice, the guard, the transitive collapse, parameterized HOD and rank consequences |
| [UD](reviews/UD.md), [UF](reviews/UF.md) | Separate forcing possibilities over a common ground, use of the forced-measure theorem, the final model and its consistency consequence |

Review assignments overlap. These 45 reports include multiple readings by the same readers. The coordinating author's checks of the actual text in 1.0.0 cover the subsequent clarifications as well as the stronger final corollary. See AV45–AV47 and [the findings](FINDINGS.md).

## Measurable limits and appendices

A further eight reports cover the strengthened construction. [PA](reviews/PA.md), [PB](reviews/PB.md), [PC](reviews/PC.md) and [PD](reviews/PD.md) check the comparison with a regressive assignment, the choice of isolated points and the two cuts. [PE](reviews/PE.md), [PF](reviews/PF.md), [PG](reviews/PG.md) and [PH](reviews/PH.md) check the lower-bound inputs and the new conclusions, with additional attention to elementary segments where indicated. The release reconstructs their inputs under strength, sequence-36 and notes. See AV47 and Q19.

The 53 reports are internal readings of specified versions. AV48–53 record the first appendix reading. AV54–61 check the revised application and the assembled text. For the disposition of the two earlier assumptions see [Q25–Q26](FINDINGS.md). No separate independent review of the final assembly is claimed.
