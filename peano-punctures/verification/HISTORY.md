> Archived ledger through 18 December 2026. Adapted from the project brief at
> `3e6cf97e24f3297f5649c4cebda204977bd09fab` with links rebased for this directory.
> Statements about review status and page counts refer to the drafts named below.
> See the [current scope](../PROJECT.md) and [findings](FINDINGS.md).

# Planar Peano punctures · target and evidence ledger

## Scope and trust boundary

This is work toward [Protocol A, edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md)
with a Lean supplement. Development is on the fork branch
`formalize/peano-punctures`. There is no upstream PR, tag or release.
The [new paper](../manuscript/peano-punctures.pdf) targets the planar result.
The [transcription](../notes/peano-notes.pdf) preserves the other arguments for reference.
Neither artifact is a claim of completed Protocol A review.

## Target PP

Source is *Punctures of Peano continua*, December 2026, Theorem 2.4 on pp. 13–14,
using §1 and Theorems 2.1–2.2 with Lemma 2.3. The supplied PDF has SHA-256
`5830df271726eef1fd853c269df1c5f3e9db57a55c5afe1b15f316fec8cc2f68`.
The original PDF remains outside the repository. Check attribution and redistribution
terms before release. The transcription at `4352760` is a reading aid.

The original target assumes a thin infinitary sentence with uncountably many
countable model types. Theorem 1 of the new manuscript at `49bd63f` explicitly
assumes the intermediate order hypothesis. For one countable pair coloring of the
interior rationals the action on the completed interval must have uncountably
many point orbits, with thinness and at most ℵ₁ orbits in each positive finite
power. At `d5ccf10` the paper proves this as the order lemma, using the
specific infinitary theorem (V) and the construction of the adjacent project.
The main statement is now unconditional. Its proof is proposed, with the review
status recorded below. The formal proof of (V) is a separate external Lean
development and was not replayed during this revision.

Construct **one** compact, connected, locally connected metrizable subspace X of the
plane of covering dimension exactly one. Require no free arcs and connected
complement in X of every finite subset, including the empty set. For every positive
integer k require both of the following quotients to have cardinality ℵ₁ and no
nonempty perfect antichain, even under CH.

* Ordered k-tuples in X, allowing repetitions, under the diagonal action of all
  self-homeomorphisms of X.
* Unordered k-element subsets of X, identified when the remaining spaces are
  homeomorphic. All homeomorphisms of the remaining spaces count.

Use injective tuples in the ambient product as codes for k-element sets. Proposition 3
also proves thinness informally on the Vietoris hyperspace using local continuous
enumerations near any set of the prescribed size. The CAT(0) construction and the negative
results are outside PP.

## Checked units

All entries below have Lean proofs. None has received outside review. Identifiers
name proof units, not review approvals. See [reproduction commands](../README.md).

| ID | Supplier | What it establishes and where it is used |
| --- | --- | --- |
| E1 | [Extension](../formal/PeanoPunctures/Extension.lean) | In compact Hausdorff spaces, a homeomorphism between good finite complements extends uniquely. Each puncture needs arbitrarily small neighborhoods with connected nonempty remainder. Inverse continuity excludes surviving target points as cluster values. Compactness forces the image filter into any open cover of the finite target deletion, and connectedness rules out two separated limits. Used in E2. |
| E2 | [Orbits](../formal/PeanoPunctures/Orbits.lean) | Finite good sets can be checked point by point. Their complement relation is ambient set equivalence. An infinite family of inequivalent good points supplies equally many distinct complement types at size k+1 by reserving k distinct orbits for fixed deletions. Includes k = 0. Used in E4. |
| E3 | [Attachments](../formal/PeanoPunctures/Attachments.lean) | In a T1 space, iterate deletion on an infinite connected piece with no local cuts. A base and any family of such sectors remain connected after every finite deletion if each seam is infinite. Used in G2. This does not assert that the union has no local cuts. |
| E4 | [Spectrum](../formal/PeanoPunctures/Spectrum.lean) | Given ℵ₁ inequivalent good points and the tuple upper bound, E2 gives exact cardinality on unordered deletions. For the upper bound, choose a tuple per complement class. For thinness, any perfect antichain on injective codes would already be a tuple antichain. No measurable choice is used in the count. |
| E5 | [Square](../formal/PeanoPunctures/Square.lean) | Countability and density of the interior rationals, product splitting, and both directions of the labeled-square characterization. The map need only preserve each union of lines. The comparison is part of the label. |
| E6 | [Descent](../formal/PeanoPunctures/Descent.lean) | One horizontal and one vertical identification generate each product fiber. A homeomorphism preserving and reflecting both relations descends uniquely. The distinct-partner test supplies the unions of lines used in E5. |
| E7 | [Split](../formal/PeanoPunctures/Split.lean) | The closed bit model is compact. Each marked fiber has two choices and every other fiber one. E6 yields the unique increasing action in Lemma 4 once the endpoint relations and labels are given. |
| E8 | [Embedding](../formal/PeanoPunctures/Embedding.lean) | Uniformly summable binary terms and the projection give the normalized real coordinate. It separates all points, including the two in a marked fiber, and gives a closed embedding. |
| E9 | [Gaps](../formal/PeanoPunctures/Gaps.lean) and [CantorAxis](../formal/PeanoPunctures/CantorAxis.lean) | Compactness gives nearest neighbors of an omitted point. Their collapse coordinates coincide, so gaps are exactly the marked intervals. No point can be isolated, including 0 and 1. Every interval between axis points contains a gap. |
| E10 | [Rectangles](../formal/PeanoPunctures/Rectangles.lean) | Coordinate crosses give a compact connected grid. Every point outside it in the unit square lies in a unique rectangle. Projecting a connected subset onto each axis prevents it from crossing a gap endpoint. |
| E11 | [Recognition](../formal/PeanoPunctures/Recognition.lean) and [Segments](../formal/PeanoPunctures/Segments.lean) | The points of local connectedness in the grid are exactly its crossings. Their complement has the open segments as components. This conclusion concerns the grid itself. |
| E12 | [Branches](../formal/PeanoPunctures/Branches.lean) | Given the successor inequalities, a tail becomes bounded with constant size. Given distinct paths, matching prefix patterns and finitely many old survivor tracks per path, deterministic transport and eventual agreement give a common cut past any prescribed threshold. |
| E13 | [BackForth](../formal/PeanoPunctures/BackForth.lean) and [Colors](../formal/PeanoPunctures/Colors.lean) | A countable back-and-forth system completes a prescribed match, realizing each finite restriction at a stage. Applied to extend a finite order and color match between countable dense orders with dense color fibers and no endpoints. |
| E14 | [Boundary](../formal/PeanoPunctures/Boundary.lean) | In any metric space, the ball relation, membership in a common closed member of a null family and chains of two stars respect neighborhoods of exterior points. A homeomorphism controlled by these stars extends by the identity, including continuity of the inverse. |
| E15 | [Analytic](../formal/PeanoPunctures/Analytic.lean), [Avoidance](../formal/PeanoPunctures/Avoidance.lean) and [Category](../formal/PeanoPunctures/Category.lean) | Analytic sets have the Baire property. Checked Borel preimages, the shrinking of ordered rectangles, Cantor avoidance, continuity on a residual set, residual sections and extraction of a homogeneous perfect subset. |
| E16 | [Refinement](../formal/PeanoPunctures/Refinement.lean) and [Records](../formal/PeanoPunctures/Records.lean) | Lemma 10 and the finite-power argument for complete separable metric presentations. A record need not be constant on an orbit. Counting uses chosen representatives and class numbers only for cardinal bounds. |
| E17 | [Assembly](../formal/PeanoPunctures/Assembly.lean) | For each positive arity, E4, E7 and E16 give exactly ℵ₁ classes of both kinds and thinness on tuple codes from the explicit geometric and record hypotheses. |
| E18 | [Configurations](../formal/PeanoPunctures/Configurations.lean) and [Cut](../formal/PeanoPunctures/Cut.lean) | Keep the nodes at the cut fixed and enlarge their selections. The incoming maps still commute, including at missing images. Applying finite extension once to the whole truncation allows all the prescribed tails to be glued back. |
| E19 | [Survivors](../formal/PeanoPunctures/Survivors.lean), [Paths](../formal/PeanoPunctures/Paths.lean) and [Simultaneous](../formal/PeanoPunctures/Simultaneous.lean) | A class is a sequence of images modulo eventual equality. Terminating sequences have one dead class. Equality of prescribed classes forces agreement on all old selections sufficiently far out. Reading the classes back through the cut works on each path sharing an ancestor. |
| E20 | [Enlargement](../formal/PeanoPunctures/Enlargement.lean) and [Stabilized](../formal/PeanoPunctures/Stabilized.lean) | Generate a closed source by adding the requested node and ancestors, closing each level and forwarding defined images. The rank rules give eventual bijections. Class uniqueness then forces the individual maps to commute. The theorem `extend_request` combines these results with E18–E19. |

The [audit](../formal/Audit.lean) covers the main conclusions. At commit `53bef94`
the default Lake build passed and the audit reported only the three standard
Lean axioms listed in the README. No external mathematical premises are added
as axioms. At `b8c0225` the build and all 14 inspected declarations passed
with the same axiom list, including E5–E7. No external solver or numerical
computation enters the argument. The checks were repeated at `49bd63f`.
At `ab8e841` the default build and all 23 audited declarations passed with
only the same three axioms. This includes E8–E10. At `60cff3c` the default
build and all 47 audited declarations passed with the same three axioms.
At `a77f5ea` the default build and 64 audited declarations passed, including
E18–E20. Each declaration used only a subset of the same three axioms.

## Remaining Lean work and review obligations

| ID | Obligation | Why it needs review |
| --- | --- | --- |
| M1 | From the infinitary input obtain a countable pair coloring of the ordered rationals with thinly ℵ₁ completed tuple orbits in every positive arity. | The [existing supplement](https://github.com/elliotglazer/astra-6-3-math/blob/99a2c7c7f521829d96122f5bb322f777369e7480/smoothings-and-vaught/formal/README.md) covers the input sentence. The cut transfer, finite powers, incidence coding, completion and dense fibers need proofs. |
| G1 | Use the grid of E8–E10 to construct marked disks, residual carpet and null family of carpet sectors with prescribed branch numbers. | Verify disjointness, density, diameter control and accumulation on the intended sides simultaneously. |
| G2 | Prove the Peano and dimension claims, no free arcs, the hypotheses of E3, and good singleton deletions on the grid. | Check punctured neighborhoods at seam endpoints and limits of distinct sectors. Local connectedness alone does not give E1. Check the carpet facts and the countable closed sum theorem for covering dimension. |
| G3 | Recognize the grid and codes intrinsically and descend every ambient map to the labeled square. | Recover the apexes and their branch counts, and the horizontal versus vertical segments. Identify the resulting endpoint relations with E6. The quotient action is now checked in E5–E7. With M1 and G2 this should supply E2's good points. |
| G4 | Lift all required actions with finite-point control. | Check Banakh–Repovš, Theorem 2, against Lemma 9, including tameness, vanishing and the precise star hypothesis of E14. Check crosscuts and uniform control in long thin rectangles separately. Nullness of the disks does not imply nullness of the rectangles. |
| D1 | Bound tuple orbits and prove thinness, then assemble PP via E3 and E4. | Give Borel records and prove countable refinement orbit by orbit. Prove analyticity of the specific actions. E15–E16 supply the general category argument of §5. A cardinal bound alone cannot prove thinness. |

## Six verification tasks at `a77f5ea`

| Paper argument | Lean status | Next missing step |
| --- | --- | --- |
| Lemma 12 | Partial, E12–E13 and E18–E20 | Construct the initial match and inverse, alternate requests and prove that the resulting bijection preserves the structure. Prove the tree and ideal hypotheses for the configuration in the neighboring manuscript. |
| Lemmas 7–9 | Partial, E14 | Construct the controlled maps. The long rectangles, marked crosscuts and hypotheses of the tame open set theorem require separate verification. |
| Proposition 5 and Corollary 6 | Partial, E3 and E5–E11 | Identify apexes in the union and recover the grid and the two directions from them. Connect the segment endpoints to E6. |
| Lemma 10 and finite powers | Proved, E15–E16 | Apply to the actual record maps once defined. The general lemma makes no regularity assumption on the fine relation. |
| Proposition 11 | Partial, E13 | Match stopped cuts and continuing paths simultaneously, then verify the projection, incidence coding and Borel record maps. |
| Source applications and Theorem 1 | Partial, E17 | Supply the order and planar constructions and prove the hypotheses of E17 for the same space in every arity. Check the Vietoris charts separately. |

## December 18 verification of Lemma 12

The main checked step is [`Configurations.extend_request`](../formal/PeanoPunctures/Stabilized.lean).
Start with an evolving closed match on a finite family of distinct source
paths with prescribed images, and only finitely many levels with extra nodes.
A request names an actual node and a finite set of its representatives, possibly
empty. The result extends the match, includes the request, and preserves both
the evolution rule on a tail and every path prescription. The cut can be after
all splittings even when the new item lies on several paths.

The remaining assumptions for that step are as follows.

* `LocallyFiniteClosure` supplies the root, valid parents and images, and
  finite closed supersets for finite selections at one node.
* `RankRules` states that a bounded closed selection has a bounded, already
  closed image, and ranks decrease between unbounded selections.
* `FiniteExtension` extends an embedding of a closed finite subconfiguration
  over a larger finite one. This is where the amalgamation construction enters.
* `LiftsIdeals` realizes the prescribed survivor map on individual stable
  selections by local isomorphisms whose images form a stable target tail.
  The proof derives commutation between consecutive maps. It allows empty
  selections. A prescription acts on germs of tracks and fixes the dead class.

These statements have not been instantiated for the decorated structure
of Appendix A. The abstract theorem assumes an old match, so the initial
path matching, the inverse construction and the passage to an automorphism
are separate obligations. E13 supplies a general countable completion lemma.

## December 17 revision

| ID | Evidence and status |
| --- | --- |
| F1a | Revisited F1 below using the adjacent manuscript at `99a2c7c7`, §§A.1–A.3 and Appendix B, and its verification claims C01–C09. The original single-branch numerical conclusion is insufficient on its own. Lemma 12 of the revised paper gives the additional argument. After the final split, each enlarged tail stabilizes to an ideal or the empty set. Finitely many merge thresholds admit one common terminal level. Matching all terminal ideals before invoking finite extension keeps the shared prefix constraints in a single embedding. Only forward images are required. The old target tail is empty whenever the enlarged source tail is eventually empty. Author-side analysis only. |
| F1b | Proposition 11 records actual lifted prefixes beyond every splitting and stopping node so that the relative order of a stopped cut and a continuing branch is retained. Analyticity of the single-branch action allows the product argument in §5. Countable refinement is used once for the simultaneous orbits and again for passing to cuts. The transfer now appears in the paper. Review of the full composition remains open. |
| S1 | The infinitary input is the [pinned proof](https://github.com/cameronfreer/vaught-conjecture-palomar/blob/032ccb7a25b0ff6227128aa0aeba549c5901ea9a/Palomar/Solution.lean) identified by the adjacent [formal interface](https://github.com/elliotglazer/astra-6-3-math/blob/99a2c7c7f521829d96122f5bb322f777369e7480/smoothings-and-vaught/formal/Spectrum.lean). Its three clauses concern the same sentence. The proof of the configuration properties is the linked project argument in Appendix A. No result about simultaneous branches is imported from an unpublished companion note. |
| R2 | Paper at `d5ccf10` builds to 12 pages with pdfLaTeX and inline TikZ. Figure 1 is a schematic. The theorem uses the explicit null sequences in §3, independently of the finite spacings and example codes drawn. No PR or release is implied by a branch update. |

## Application and findings ledger for the December 16 draft

Evidence below concerns `49bd63f` with Lean sources at `b8c0225`. It records
author-side checks only. Open source checks and incomplete formalization are
different statuses. No outside reports have been received.

| ID | Location | Check and outstanding work |
| --- | --- | --- |
| A1 | Theorem 1, §§1–5 | Proposition 5 supplies finite connectivity and good points. Corollary 6 uses Lemma 4 to separate good orbits. Lemmas 7–9 supply lifts for the count in §5. Lemma 10 and Proposition 3 transfer thinness and the bounds. Recheck assembly after the following source and geometry checks. |
| A2 | Proposition 5 | Read Bonk, [ICM 2006, vol. II, p. 1363](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM2006.2/ICM2006.2.ocr.pdf#page=1373), Theorems 7.1–7.2. Include the exterior Jordan domain on the sphere. The interiors are dense, closures disjoint and diameters null. The resulting carpet is a planar locally connected continuum of dimension one without local cuts. Check corrections, the countable closed sum theorem and the interval parametrization theorem against published sources. |
| A3 | Lemma 9, §§4–5 | Read Banakh–Repovš, [CMUC 54 (2013), Theorem 2](https://dml.cz/bitstream/handle/10338.dmlcz/143268/CommentatMathUnivCarolRetro_54-2013-2_5.pdf#page=7). The cover controls the map by intersecting stars of closed components. Lemma 9 proves shrinking at the boundary using the distance-to-complement cover. Check corrections and the conventions for tame balls and vanishing in each use, especially after removing finitely many disks and ordinary points. |
| A4 | Lemmas 7–8 | Check planar Schoenflies, annulus interpolation, finite motions and the simultaneous crosscut construction. Long rectangles require a separate uniform estimate because a fixed horizontal gap can occur infinitely often. The marked disks and the additional dense family are treated in separate steps. |
| A5 | Proposition 3, Lemma 10, §§5–6 | The paper now gives the binary avoidance construction and the local Vietoris argument. Verify the background results on Polish hyperspaces, Cantor subsets, analytic Baire property, continuity on a comeager set, Kuratowski–Ulam and countable dense orders. Verify the orbit count after selecting representatives without assuming a Borel transversal. |
| F1 | §6, Proposition 11 | The source note invokes a companion simultaneous cut theorem. Its TeX and PDF were unavailable. The neighboring [smoothing paper](https://github.com/elliotglazer/astra-6-3-math/blob/99a2c7c7f521829d96122f5bb322f777369e7480/smoothings-and-vaught/manuscript/smoothings-and-vaught.tex) v1.3.0, §1 and Appendices A–B, treats individual branches. A single-orbit count alone does not give finite powers. The new draft states the order hypothesis, proves a conditional tree reduction and proposes simultaneous stabilization at one common level. Audit the finite extension and gluing assumptions before claiming the original target. |
| R1 | Artifacts | Local PDF builds of the paper and transcription used pdfTeX 1.40.25, TeX Live 2023/Debian. Final passes were free of warnings and overfull boxes. The transcription rebuilt with identical extracted text. Reproduction commands are in the [README](../README.md). The original note, the paper and the Lean export have distinct scopes. |

## Earlier review investigation

Protocol A plus the formal supplement is the present target. The adjacent [SV project](https://github.com/elliotglazer/astra-6-3-math/blob/99a2c7c7f521829d96122f5bb322f777369e7480/smoothings-and-vaught/PROJECT.md) declares
[Protocol A, edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md).
At base `d117bdd` there was no repository-wide contribution guide or PR template.
No public rule requiring B for this repository was found. The maintainer's
acceptance policy for a new project remains unconfirmed.

* **A preparation.** Keep targets, source applications, constructions, findings
  and reproducible evidence together. Before release, supply the manuscript,
  reconcile each claim with the code and record the exact versions and hashes.
* **[B](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_B.md).**
  Treat this as a new result. Inventory all critical steps and source applications,
  including repairs. Outside review needs the manuscript and primary sources.
  The automated gate belongs to the default branch and requires two owner-approved
  model families pinned by version, acceptance by all reviewers on the exact commit,
  persistent findings and archived reports. Reviewers also reconstruct dependencies
  blind and check the assembled argument before release or after a route change.
  Same-family checks cannot supply outside acceptance.
* **[C](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_C.md)**
  adds checked project proofs and statement comparisons to B. Any trusted published
  theorem must be explicitly listed and faithfully translated. Preprint inputs need
  proof or a conditional target. **[D](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_D.md)**
  also requires formal proofs of cited results.

No release, reviewer gate, outside reports or protocol certification exist for PP.
The open units above are proof obligations. No external review findings have been received.
