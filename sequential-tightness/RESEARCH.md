# Research handoff for semantic tightness

**Coverage** · [v1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/sequential-tightness-v1.0.0/sequential-tightness) · [Paper](manuscript/sequential-tightness.pdf) · [TeX](manuscript/sequential-tightness.tex) · [Claim inventory](verification/CLAIMS.md) · [Findings](verification/FINDINGS.md) · [Origins and checksums](research/ORIGINS.tsv)

The question asks whether the existence of an isomorphism between every pair of bi-interpretable models forces the existence of one *definable in the home model*, for each presentation. There are already two definable maps in a bi-interpretation. They identify the models with their respective double interpretations. The new map must identify the two different models.

**What is proved here.** For countable sequential theories in countable signatures, the two conditions are equivalent in ZF for arbitrary set-sized models. With choice, testing ordinary isomorphism on pairs of size $\aleph_1$ suffices. The [definitions and scope](PROJECT.md) specify the permitted parameters. Our [source register](verification/SOURCES.md) identifies the different conventions in the literature.

The work began with a question about removing CH for finite signatures and conceptual theories. It branched into the countable-language problem, the effect of dropping choice, and the difference between arbitrary and well-orderable domains. The present paper concentrates on sequential theories. In them **points themselves** code all finite subsets of points. This gives short arguments both for naming a countable submodel and for turning full second-order tests into monadic ones. The branches below preserve the earlier research, including claims that go beyond this release. Use the release paper and inventory to determine which claims have been checked here.

## How the proof changed

### 1. Removing CH

The [early no-CH draft](research/working/tmp/local-draft.tex) and [assembled version](research/working/output/pdf/semantic-tightness-without-ch.tex) pursued a rigidity theorem. Requiring all traces on just one countably infinite set would already require continuum many parameter tuples. A model of size $\aleph_1$ cannot meet that demand in general. A second issue was identification of the points after passing to smaller models. The [sparse identification argument](research/working/agent/sparse-identification.tex) and [certificate for fixing a map](research/working/agent/pinning-certificate.tex) worked on that issue. The [wrapper](research/working/agent/check/proof-test.tex) combines the two fragments.

The release retains the idea of making a proposed map impossible to extend. In [§3](manuscript/sequential-tightness.tex#L367), a column splits the first two images of a row that will remain indiscernible over any candidate preimage of that column. The main distinction is between a nonalgebraic image, where a bit can be prescribed freely, and algebraic ambiguity, where a common tail and finite sets of alternatives are needed. In [§4](manuscript/sequential-tightness.tex#L563) the construction takes place inside $L$ at a succession of different cardinals. The transfer out of $L$ no longer needs a tree specialization or a collapse. See [F01–F02](verification/FINDINGS.md).

### 2. Testing the choiceless case

The proposed example with pairs of atoms led to [the first argument](research/working/agent/gitik-socks.tex), its [typesetting wrapper](research/working/agent/check/socks-test.tex), [the Gitik-model draft](research/working/output/pdf/socks-in-gitiks-model.tex) and [a choice obstruction](research/working/output/pdf/socks-choice-obstruction.tex). The basic test was to relabel pairs so that an external isomorphism itself would make choices for the pairs. Assuming just that all uncountable cardinals are singular does not supply a specific failed selection principle. The drafts distinguish the use of the symmetry system from conclusions using cardinal cofinalities alone.

A [general symmetric-model argument](research/working/agent/gitik-general.tex) and a [small-forcing supplement](research/working/agent/gitik-small-real.tex) were combined in [the longer draft](research/working/output/pdf/semantic-tightness-in-gitiks-model.tex). Another route [used forcing to restore choice](research/working/output/pdf/semantic-tightness-and-svc.tex). The [earlier guide](research/working/output/RESEARCH.md) records the two initial obstructions and identifies questions that were still open at that stage. Its last section predates the final argument.

The lesson used in [§7](manuscript/sequential-tightness.tex#L1019) is to leave all real codes for each countable ordinal available. When a putative isomorphism is supplied, restrict to the indices ordinal-definable from a parameter coding it and the fixed data. Finite essential supports make the restriction legitimate. A later block is too large to fit into an earlier cover. The least simultaneous bounds therefore give an invariant cut even if the actual $\omega_1$ is singular. No hypothesis about forcing choice enters this proof.

### 3. Countable languages and the test cardinal

The [countable-signature note](research/working/output/pdf/countable-signatures.tex) explains why the existence of separate definable isomorphisms on all finite pieces is insufficient by itself. It develops a finite determination argument for definable automorphisms. The earlier proof uses the moderate property at countable models, leaving open the step from the single $\aleph_1$ test.

In [§2](manuscript/sequential-tightness.tex#L191) the coding tuple names the entire old countable model using a directed path. Successive definable permutations give a binary tree of structures with different behavior on the old elements. The type of the image of the coding tuple under an isomorphism recovers the branch. For the $\aleph_1$ test, take the hull of indiscernibles so that only countably many such types are realized. Counting possible images of the tuple instead would fail when CH holds. A fixed isomorphism on one finite reduct can then be compared to each larger finite test. See [C2–C4](verification/CLAIMS.md).

### 4. A common sentence for all fragments

The [monadic transfer draft](research/working/output/pdf/monadic-transfer-in-zf.tex) develops the use of internal unary subsets and a definable cut. Its final section records the obstruction to a naive coordinatewise translation for general tuple codes. A [different draft for conceptual theories](research/working/output/pdf/countable-conceptual-tightness-zf.tex) investigates finite partitions, unary coding on pieces, and two cuts. The [large-model check](research/working/agent/large-seed-audit.md) discusses the exact versions it inspected, including the need for disjoint tests on both sides. These files are exploratory with respect to the wider scope. No general conceptual result is certified by the present tag.

The sequential proof has a shorter route. The full theory of a presentation can lie outside $L$. For every finite fragment with number $n$, build a model in $L$ at $\lambda=\aleph_{n+2}^L$. From the largest cardinal of $H_{\lambda^+}^L$ one can read $n$, hence the fragment and the least suitable model. [Lemma 5.1](manuscript/sequential-tightness.tex#L778) turns this single definition into a monadic sentence distinguishing the two sides with a fixed orientation. Merely obtaining a different sentence for each fragment would not give the compactness argument.

[Section 6](manuscript/sequential-tightness.tex#L847) freezes the two subset sorts as part of a first-order structure. An ultrafilter construction in $L$ supplies one type for both covers. In the ambient universe countable compactness supplies the common theory. In its term models old internally finite predicates gain no new members and later predicates have internal traces. A proposed bijection preserving the coding relation and carrying one initial cut onto the other then transports the subset sorts and contradicts the sentence. The only remaining job is to find the cut. With choice use $\omega_1$ directly. For ZF use the order of §7.

## Versions and review

| Source | Status and changes |
| --- | --- |
| [D0](research/history/D0.tex) | First unified sequential paper. The [full initial model review](research/working/agent/sequential-audit.md) identifies three points requiring clarification. |
| [D1](research/history/D1.tex) | Independent instances in the type scheme, diagonal proof of internal infinitude, fixed language for prediction, and explicit quotient and closure conventions. |
| [D2](manuscript/sequential-tightness.tex) | Tagged paper. Adds the case of different tuples of parameters for different symbols, clarifies finite term diagrams, and pins the relevant preprint versions. The [focused model recheck](research/working/agent/sequential-recheck.md) covers the changes. The [findings](verification/FINDINGS.md) preserve the earlier qualifications. |

[ORIGINS.tsv](research/ORIGINS.tsv) names 22 archived files relative to this project. It records 21 byte-identical files and one edited guide. The working texts are mathematical drafts, fragments, two small build wrappers, and checks produced during the same investigation. D0 and D1 are the actual earlier combined TeX sources. Only T03 has an editorial notice and the removal of three links to unbundled renderings. The mathematical text of that guide is unchanged. Its old claims retain their historical status. D2 and the accompanying verification files are bound by [SHA256SUMS](SHA256SUMS).

Earlier rendering products, intermediate build files and unrecorded edits are not a complete version history. The earlier problem manuscript and other third-party inputs are not redistributed. No private correspondence or conversational material is included. There is no reconstruction offered in place of an absent original. The argument in D2 can be checked from the paper and its accompanying [foundational proofs](verification/FOUNDATIONS.md) without those materials.

## Further questions

1. Can one require that an isomorphism use only the parameters already in a presentation? The negative scheme in §2 currently quantifies over **all** finite graph parameters. Restricting them changes the inference from type invariance to a prohibited definition in §3.
2. For a general conceptual theory the code for a finite subset can itself be a tuple. Check the finite graph argument and the transport between two distinct cuts in T05 before using that proposed extension. The precise difference from the sequential proof occurs in C1 and C10.
3. In ZF, what happens if one tests only well-orderable domains? The real-code factors in §7 need not be well-orderable. The pairs-of-atoms notes are a natural place to examine this change of quantifier.

For reproduction start with the [release record](verification/RELEASE.md). For a new proof attempt, the [claim inventory](verification/CLAIMS.md) separates the construction in $L$ from the first-order transfer and the two final cardinal arguments.
