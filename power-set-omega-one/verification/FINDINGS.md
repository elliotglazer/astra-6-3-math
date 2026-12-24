# Findings and revision history

[Release](RELEASE.md) · [Claims C01–C19](CLAIMS.md) · [Sources](SOURCES.md) · [Research history](../RESEARCH.md)

**Review scope.** Author examination of the project files and release, completed on 24 December 2026. N0 records the originating work's own change in the tree proof. W2 and W1 are working drafts, in that order of development. D1 and D2 identify the untagged release edits. R1 is the source reviewed as assembled. No separate human referee report or independent review of this result was supplied. The issues below record the mathematical checks and changes, without assigning a verdict on R1 to an earlier draft.

| Object | Role | SHA-256 |
| --- | --- | --- |
| N0 | [Original notebook](../research/history/linear-orbits.md) | `c66b05f73764b6d5301c03cc965345c892657874ea076e9a27fb1c84993e609e` |
| W2 | [Second uncountable ordinal draft](../research/history/main.tex) | `9a25c4537fb2d4d26a6e8e20ca477b8ae1eda60020bde4aa381e6c9d3b4f2a5f` |
| W1 | [First uncountable ordinal draft](../research/history/omega-one.tex) | `ad40f349b6ec02297038886cdebecc9995794225c1651a503f7c34f4106bc2bd` |
| D1 | First release edit, [reverse edits](../research/working/revisions.json) | `8a5b01b7bdd35272b9f647a1d9deada54353888d39781d76325e516b87d08fe0` |
| D2 | Clean intermediate build, [reverse edits](../research/working/revisions.json) | `18b72a11a1e0b9fd6fa7e0892e57eb43d0ecc4fb030562138e8e6bc5b2d2c70b` |
| R1 | [Release source](../manuscript/power-set-omega-one.tex) | `f0d3cb91949d455cf2ce122a97c5d21d185a14e21562f3fc0f8033eef3eafdeb` |
| R1 PDF | [Typeset manuscript](../manuscript/power-set-omega-one.pdf) | `fb766c1c803b6072663519e748d00877d420b92fa5dbec0b9b00ad7cf3c8cc2b` |

## F01. Projected branches, N0 → W2

**Issue.** The initial tree proof proposed a further diamond argument against names for extra projected branches. This would require simultaneous verification that the branch tasks do not obstruct future levels and that the property of the chosen tree is tested absolutely.

**Disposition.** The supersession notice already present in N0 gives a different route. W2 and W1 use it. R1 Lemmas 3.1–3.2 retained and checked it. Only antichains need to be guessed. The quotient of two projected branches stabilizes on every level of cofinality $\mu$ and hence globally by the successive-disagreement argument. A lift at one late level gives an actual ground word. The initial system uses the same calculation coordinate by coordinate. Rechecked C02–C03, C06, C08, C14, C18. The original branch-name argument is superseded and is not certified here.

## F02. The start of the height induction, W2 → W1

**Issue.** Replacing the $\omega_2$ parameter by $\omega_1$ in the original test fails. Even in $L$ the product of ordinary two-element rows can map onto $\omega_1$. The first example in [H1](../research/working/heights.md) makes this explicit.

**Disposition.** W1 had already added the sequence of stationary sets and the low and high initial factors. R1 checks both uses. Proposition 9.1 forces a large starting height by moving low names inside an unsupported block. Lemmas 10.1–10.4 and Proposition 10.3 recover sufficient high data to evaluate names on that factor. The initial coordinate is included even on prefix zero. The finite increase in the initial size bound is absorbed by the first limit of the power hierarchy. Rechecked C02, C05–C08, C11, C14–C19.

## F03. Singular heights and choice, N0, W2, W1

**Issue.** A sequence of individual presentations may have no simultaneous enumeration. At a limit, bounding each one on a different earlier stage is insufficient. Proper squares at a successor miss the last row and column.

**Disposition.** The limit restriction appears in the earlier files. R1 Definition 9.2 retains it. The small-cofinality case chooses one earlier index from the cofinality and the stage. The other case uses support intersection and one condition deciding cofinally many squares. The full comparison model enumerates the rows there. The final application of short sequences brings down the values of the map, even if the original map was not known to belong to that model. Collection supplies sets of witnesses for the bounded tests. Rechecked C07, C11–C13, C19 and H1.

## F04. Hereditary symmetry and dense actions, W1 → D1

**Issue.** An automorphism acting by translation is generally an order isomorphism on a dense domain only. A raw product of array conditions cannot simply be treated as carrying the entire group. A name fixed up to forced equality also needs hereditarily symmetric children before union over a subgroup can be used.

**Disposition.** W1 used the local completions and stated the forced-equality convention. R1 explicitly uses Boolean entries for the initial factor too, reserves the raw presentation for decisions, and gives the children and coefficients of the section graph. Conversion of names in Proposition 7.1 now specifies the group-invariant dense product. Rechecked C04, C06–C10, C15–C18 and [H2](../research/working/orbits.md).

## F05. Countable models and rank bounds, W1 → D1 → R1

**Issue.** A proof for countable transitive grounds would not give the stated implication from mere consistency. The class union also needs Collection for its own formulas. An appeal to Replacement in the final model to bound the ranks would be circular.

**Disposition.** W1 already proposed the quotient and the prefix/tail argument. D1 expanded the internal Boolean membership argument, end extension and the class forcing clauses. R1 makes explicit where the prefix condition enters the actual generic and why the selected name rank bounds the value. All inductions over set forcing objects are internal. H3 gives the construction from consistency, with no external induction on the model's ordinals. Rechecked C08–C10, C13, C17–C19.

## F06. Coherence and Boolean membership, W1 → D1

**Issue.** A family can contain arbitrarily large independent finite tuples and still omit vectors. Moreover the orbit's eventual independence requirement by itself would accept some false claims of membership in a particular array condition.

**Disposition.** R1 uses the finite domain move and supported translation in Proposition 8.3. The proof only transports a finite modification test to the full extension. The Boolean test requires independence at every row from the condition length. The text now isolates the base entry at the last displayed row, including length one, and explains the use of the full membership coefficient and simultaneous translates. Rechecked C04, C07, C10, C12, C15–C17 and H2.

## F07. Initial support stabilizers, W1 retained and checked

**Issue.** Equality at a given initial generic need not be forced equality. Filling the unidentified bits of a partial tuple with zeros can also give a nonground word.

**Disposition.** Use the uniform bound and an actual coordinate of a ground node quotient in Lemma 10.2. Use the low Boolean test to patch by the identity in Lemmas 10.4 and 11.2. The test depends on the low generic alone on the relevant block, so the action belongs to the designated group. Rechecked C06, C14–C17.

## F08. Certifying the correct constructible data, W1 → D1

**Issue.** A tall candidate level can be a successor or fail Replacement. The least constructible choices and the exhaustiveness of the finite tests cannot be left to an unspecified external oracle.

**Disposition.** R1 Lemma 12.1 bounds the entire comparison data and makes the constructible order part of the verified recursion. The last proof includes the least-code ordering rule, checks on syntax, tuple closure, and the positive test for the complement of the hierarchy. The initial lower bound uses only the true $L_\Omega$ to define the stationary sets. Rechecked C01–C03, C11–C13, C18–C19 and [H4](../research/working/definitions.md).

## F09. Parameter lower bound, W1 → D1 → R1

**Issue.** W1 used a collapse of a witness set over ZF. One should justify the forcing conventions without choice or avoid this use.

**Disposition.** D1 replaced the collapse by the realized finite diagrams argument. R1 explicitly limits congruence to the membership language. A witness term is an indexed name, so no global Skolem functions are required in the arbitrary ZF universe. The ZFC obstruction separately uses a genuine elementary hull under Choice. Rechecked C01, C19 and S1. This change does not claim an error in the earlier collapse argument.

## F10. Production and final check

D1's final TeX log reported an underfull line in the Morris bibliography entry. D2 removed the redundant preprint link, retaining the published DOI. R1 refined the title setting, the term convention in Proposition 1.2, the homogeneity and Collection explanations, the disjoint-copy comparison and the final complement test. The two older TeX states are recoverable exactly by [E1](../research/working/revisions.json). R1 was reread with C01–C19 and the source checks, and the final rendered pages and clean rebuild were checked separately. No open necessary mathematical or source check was identified in this author review.
