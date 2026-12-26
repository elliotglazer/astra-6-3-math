# Forcing foundations and their applications

Second review of [hat-thresholds.tex](v0/hat-thresholds.tex), SHA-256 F7701E9C76AE8D0BD2698001069D71CD95239D5BC8940A6DDBAA9B61BD220022. Line references are to this version.

**Finding.** I found no failure of the forcing argument in Appendix C or of the uses of its results. The main point worth making explicit for publication is how statements about all the stacks or vertices of an earlier extension reduce to statements about a **set of ground codes**. A complete Boolean embedding need only preserve bounded formulas in these applications. The proofs do not require an ambient truth predicate, a transitive model, or the preservation of an assertion about all future stacks.

This review covers the foundations in lines 9567–9976 and their uses in the spectrum, iteration, restriction and diagram arguments. It takes the finite score, coupling and lifting estimates as inputs. The suggested insertions below are local clarifications.

## 1. Names, rank bounds and the scope of the truth calculation

**Location.** [Boolean values, lines 9581–9661](v0/hat-thresholds.tex#L9581-L9661), [consistency and generic notation, lines 9663–9746](v0/hat-thresholds.tex#L9663-L9746).

**Objection.** An existential quantifier ranges over a proper class, and an unqualified appeal to recursion on tuples of ordinal ranks could conceal a class recursion principle. The witness, collection and truth calculations must all be available in ZFC.

**Resolution.** For an ordinal \(\alpha\) put
\[
 \mathcal N_\alpha=\bigcup_{\beta<\alpha}
   \{f\mid f\text{ is a function},\
      \operatorname{dom} f\subseteq\mathcal N_\beta,\
      \operatorname{ran} f\subseteq B\}.
\]
This is ordinary set recursion, with \(\mathcal N_\alpha\) precisely the names of rank less than \(\alpha\). For the atomic recursions work on pairs from one such set, ordered by the lexicographic order of the two ranks sorted decreasingly. Each recursive call replaces a coordinate by a strictly smaller one. The solutions agree on smaller initial sets by uniqueness. The three simultaneous substitution inequalities at lines 9619–29 use the same argument on triples. In particular, the third inequality uses the second on \(c,t,b\) with \(t\in D_a\), which strictly decreases the sorted ranks.

For each fixed formula \(\psi\), the inductively obtained formula defining its value permits separation of
\[
 \{b\in B\mid\exists\alpha\ \exists u\in\mathcal N_\alpha\
                  (b=\|\psi(u,\vec a)\|)\}.
\]
The displayed definition is a schema in the external formula. This distinction is sufficient even for the iteration, where the finite parameters are variables in a fixed formula. For each member of a set of required witnesses take its least possible name rank by the defining formula. Replacement supplies a set of rank bounds, after which ordinary choice applies. This justifies both mixing and collection. No definable global choice is assumed.

**Suggested insertion after line 9616.**

> For each ordinal the names of smaller rank form a set, obtained by iterating the operation of taking \(B\)-valued functions on subsets of the preceding levels. The atomic recursions can be performed on each such set separately and agree on overlaps by uniqueness. Induction on each fixed formula thus gives a formula defining its Boolean value. All later assertions about formulas, including the verification of the axiom schemes, are understood instance by instance.

### Checks of the underlying deductions

* For a downward closed \(D\), a condition is in \(D^{\perp\perp}\) exactly when every extension has a further extension in \(D\). Consequently \(C\cap D^{\perp\perp}=(C\cap D)^{\perp\perp}\) for closed \(C\). This gives the distributivity needed for the atomic calculations, including finite meets over arbitrary joins. In a preorder \(e(p)\le e(q)\) need not imply \(p\le q\). The use of common extensions in the decisions lemma correctly accounts for this.
* On a disjoint family \((b_i)\), the mixed coefficients agree with the chosen witness coefficients after meeting with \(b_i\). The bounded membership rule gives \(b_i\le E(a,a_i)\). A family maximal among disjoint pieces below possible witness values exhausts their join, so mixing proves the maximum principle even when the existential value is less than one.
* For the power set of \(a\), all pointwise bounded coefficient functions on \(D_a\) form a set. The coefficients \(a(t)\wedge M(t,x)\) give \(a\cap x\), equal to \(x\) on \(\|x\subseteq a\|\). For collection, witnesses may be listed unconditionally because the stated requirement only asks that each necessary witness occur somewhere in the collecting set. Separation then recovers the replacement instance.
* In the foundation argument put \(c=b\wedge M(x,a)>0\). The purported failure implies \(c\le\bigvee_{t\in D_x}x(t)\wedge M(t,a)\). One summand meets \(c\) positively, contradicting the choice of rank. For choice the proposed map has domain a subset of the checked ordinal, with a unique index assigned to each listed argument even when two arguments acquire equal values. Least preimages give the required well-order without first invoking internal choice.
* If \(a\) has rank \(\gamma\), on the value where it is an ordinal each \(t\in D_a\) occurring with positive coefficient there is an ordinal at most its checked rank on the overlapping value. Thus \(a\subseteq\check\gamma\) there. The possible ordinal values belong to \(\check{\gamma+1}\), so dense decisions follow from the checked membership lemma.
* For \(b=\|\varphi(\vec a)\|\), meeting the ground set of conditions forcing \(\varphi\) has value \(\bigvee_{e(p)\le b}e(p)=b\). The recursive evaluation of each checked ground name gives the corresponding name with value one. Hence these events are equivalent with value one. This is the precise sense of generic truth used in the paper. In particular, a hypothetical finite refutation from ZFC and \(\psi\) translates into a ZFC proof that \(\|\psi\|=0\). A theory proving that some nonzero condition forces \(\psi\) would then be inconsistent. The argument does not infer the existence of a transitive model from consistency.

## 2. Restriction and what a smaller order can read

**Location.** [Lines 9748–9808](v0/hat-thresholds.tex#L9748-L9808), [interpolation, lines 465–499](v0/hat-thresholds.tex#L465-L499), [restriction of the stage orders, lines 8137–8180](v0/hat-thresholds.tex#L8137-L8180).

**Objection.** A smaller extension may lack stacks, strategies or other sets belonging to a larger one. In particular a strategy named in the large order need not descend to a name in a suborder.

**Resolution.** The embedding calculation uses only a bounded transfer principle. For a regular inclusion, predensity of a maximal antichain in the smaller order gives \(h(1)=1\). The dense-below argument in the proof shows that closing a downward set does not change the join computed in the large algebra. Preservation of incompatibility gives disjoint images of disjoint elements. Together these prove completeness, and any nonempty regular open set contains a condition with nonzero image. For a projection \(\pi\) the preimage of a downward set dense below \(\pi(p)\) is dense below \(p\). Conversely if \(\pi(p)\notin b\) for closed \(b\), a refinement in \(b^\perp\) lifts below \(p\). Thus
\[
 e_P(p)\le h(b)\quad\Longleftrightarrow\quad \pi(p)\in b .
\]
This uses the allowed inequality in the lifting property and requires no exact lift. Translation of the smaller generic follows since \(e_Q(q)\) is the closure of the principal downset at \(q\). The atomic recursion and bounded quantifier rule commute with the embedding. For a regular inclusion, a maximal antichain below \(p_*\) can also be used conditionally by adjoining an antichain covering the incompatible region.

**Suggested insertion after line 9808.**

> In particular let \(A\) be a ground set of smaller names and form the smaller name listing them with coefficient one. Its image lists their translated evaluations. We can take \(A\) to be the set of nice stack codes of the smaller order. After passing to the larger order we quantify over this displayed set and its finite powers. A finite tuple from the set is already represented by a tuple of its codes.

The last sentence follows either by deciding the finitely many indices, or by the bounded quantifier rule for a Cartesian power of fixed finite length. It applies to a finite tuple chosen in the large extension even if there is no uniform choice of its indices in advance.

### Spectrum argument

* [Lines 383–439](v0/hat-thresholds.tex#L383-L439). All predictions lie in the checked countable set of finite patterns with \(h\) distinct positions. Below \(p\) take countable maximal deciding antichains for each specified tuple. A member of such an antichain avoids the distinguished row when its entire support does. Any trial containing that member forces its answer. Agreement off the row therefore fixes the answer, without any assumption that an arbitrary strategy is a function in a smaller model.
* [Lines 466–484](v0/hat-thresholds.tex#L466-L484). A name for a list of at most \(\lambda\) stacks, below a given condition, can be padded in the nonempty case and mixed with fixed defaults elsewhere. Countably many coordinates per entry and the coordinates of the condition give a ground support of size at most \(\lambda\). Enlarge it to size \(\lambda\) and translate a winning strategy there by the regular inclusion. Restriction to the named set of earlier stacks gives the guarantee on the required segment. Different initial segments may use different supports. Ordinary choice in the large extension selects their strategies.
* [Lines 486–498](v0/hat-thresholds.tex#L486-L498). The reverse direction uses an output table, not the full large strategy as a small name. At a given step there are at most \(\lambda^{\aleph_0}=\lambda\) nice codes and hence at most \(\lambda\) finite input tuples. Their countable antichain supports fit in the next step. At the \(\omega_1\)-union each nice code is supported in some earlier step. Its antichains are maximal there by coordinate restriction. The deciding antichains for every such tuple are consequently contained in the order on the union, where they remain maximal. The ground table of these antichains is a set. In the large order its readings respect equality of evaluations and give the guarantee on the listed stacks. Both assertions are bounded on the codes, evaluations, guesses and finite tuples, so injectivity of the embedding reflects them to the smaller order. Relabelling the union proves the inequality. One may add the words “choose one such deciding antichain per coded tuple in the union” at line 493 to specify the table completely.

## 3. The chain condition, the iteration and the use of stage names

**Location.** [Lines 9810–9909](v0/hat-thresholds.tex#L9810-L9909), [stage order and upper strategy, lines 8010–8101](v0/hat-thresholds.tex#L8010-L8101).

**Objection.** A stage uses all nice names available at its own cut. A name's ordinal rank in Appendix C can far exceed the cut. The recursive definition must be a set construction without choosing representatives for a proper class.

**Resolution.** At cut \(\alpha\), \(P_\alpha\) is already defined. Its nice codes are countable lists of bit-labelled maximal antichains, a subset of \(\mathcal P(P_\alpha\times 2)^\omega\). Their vertex rank is the cut index, independently of the rank of a corresponding Boolean name. Codes from earlier cuts lift by the prefix embeddings already constructed. Take the ground set of all finite words, vertex sets and guess tables so obtained. Each candidate table's legality tests finitely many vertex bits. Their Boolean values in \(P_\alpha\) therefore determine the stage membership relation and comparison. Now form \(P_{\alpha+1}\) from the ground records as in Appendix C. Replacing a prefix by a strengthening proves the projection property at each step of the same recursion. All record sets and all relevant antichain families are sets before the elementary submodels are chosen.

**Suggested insertion after line 8031.**

> Here vertex rank only records the cut. Once \(P_\alpha\) has been constructed, its nice codes form a ground set of sequences of labelled antichains. Earlier codes lift by prefix restriction. The possible finite records thus form a ground set, and legality of each table is a finite Boolean test on the indicated bits. This defines the stage name before constructing \(P_{\alpha+1}\).

### Checks of the iteration proof

1. An antichain deciding an ordinal has countably many possible answers in a ccc order. Taking these sets of answers for each argument of a function with ground ordinal domain gives one ground cover of its range. In particular, if the top forces a subset of \(\omega_1\) countable, choose a name for an enumeration padded with a fixed index in the empty case. This gives a single countable ground cover below the top, as required at lines 9893–95.
2. At a successor, on the event that two prefixes \(p_i,p_j\) belong to the earlier generic, a common lower stage entry, if one exists, can be decided in the ground record set. The meet identity for \(e(p_i)\) and \(e(p_j)\) then supplies a common refinement of the two prefixes deciding such an entry. This contradicts the proposed antichain. The argument applies also to repeated equal stage entries, so the index set itself is forced countable. Its ground cover cannot contain all \(\omega_1\) indices.
3. At a limit, compatibility of two prefixes above the finite root of a delta system suffices. Their remaining supports are disjoint, and appending them in increasing order only strengthens earlier prefixes. The same prefix calculation proves density of the decided presentation and regularity of initial cuts. Meeting a named dense set at a successor requires deciding one ground entry after strengthening the prefix. Only bounded membership and comparison on the preceding names are transferred.
4. The last sentence of the proposition at lines 9870–72 uses the ccc hypothesis for countable nice antichains. For clarity begin it with “Under the same hypothesis, at a cut of uncountable cofinality…”. The support of a nice real code is then a countable union of finite sets and is bounded below an earlier cut. The same deciding antichains stay maximal there by restriction. All applications in the paper satisfy this hypothesis.
5. In the table application, the delta-system thinning at lines 8066–69 takes place inside the preceding extension. Root tables and Cohen words have only countably many possibilities for a fixed finite root. Pairwise amalgamation there proves that the stage is forced ccc. No transfer of a ccc assertion upwards by bounded absoluteness is needed.
6. For the upper strategy take the checked sequence of ground code sets and ground well-orders, with code evaluations read in the final generic. Thus \(\rho(z)\) is the minimum of a nonempty set of cuts. For finite positive \(j\), \(\rho\le\omega\cdot\rho+j<\lambda\) since \(\lambda\) is an uncountable initial ordinal preserved by the iteration. Distinct pairs \((\rho,j)\) have distinct indices. Every finite list of available symbols is in the ground set of finite lists. The stage filter meets the corresponding dense requirement for each list, even if the final choice of list uses later generics.

## 4. Diagram readings and the final contradiction

**Location.** [Lines 8111–8180](v0/hat-thresholds.tex#L8111-L8180), [8216–8271](v0/hat-thresholds.tex#L8216-L8271), [8469–8508](v0/hat-thresholds.tex#L8469-L8508), [8641–8677](v0/hat-thresholds.tex#L8641-L8677).

The bit and announcement families chosen before the elementary submodels are sets, and each chosen antichain is countable. If its arguments belong to a model, the corresponding family member belongs to it, hence all the records of that antichain do too. Finite supports, vertices and table entries of those records are likewise available. In the induction for the smaller orders, a vertex available at stage \(\alpha\) has its bit readings at a cut at most \(\alpha\), before the new stage. Thus agreement on these readings comes from the preceding induction hypothesis. A contrary extension to the legality of an induced table lifts to a contrary extension for the original table. The two-table filling rule need only decide finitely many positions and bits below a common earlier refinement.

The projection to each face in the diagram applies to the **preceding cut** when choosing columns for a new stage. The same vertex occurrence, with the same slots on its tag, has the same bit readings on all larger faces because the chosen antichains already live on that tag. An occurrence on a different slot assignment may have a different value and is included separately in the finite list. One may choose the two columns by the maximum principle and decide their indices and all finitely many bits. For an explicit simultaneous decision, lift successively from each tag face to the earlier diagram. Each later strengthening preserves previous decisions. This needs set forcing for the diagram, with no chain condition on that diagram.

At lines 8641–56 the smaller order reads the announcement by its fixed deciding antichain below \(p_*\). The full strategy itself need never be interpreted on that face. Once the projection decides this antichain reading, every extending full-face condition forces that answer, by the bounded transfer for the reading and the original choice of the antichain. Copying an already decided record preserves the same ground decision. A selected full face therefore yields a condition in the original iteration below \(p_*\) that decides all the relevant answers and bits simultaneously. The contradiction uses the existence of this one condition, with no additional generic or forcing extension needed.

## 5. Cohen homogeneity, CH and the consistency conclusions

**Location.** [Lines 9911–9976](v0/hat-thresholds.tex#L9911-L9976), [501–516](v0/hat-thresholds.tex#L501-L516), [128–152](v0/hat-thresholds.tex#L128-L152).

The Cohen coordinate factorization, density of disagreements and countable supports justify the coordinate readings. Finite flips are automorphisms fixing the checked parameters in the threshold assertion. They commute with each fixed formula's valuation by induction, so incompatible assertions of opposite truth cannot both be forced somewhere. Existence of a numerical threshold and density of decisions then give a value decided by the top.

Countable partial maps from \(\omega_1\) to the ground reals are closed under descending sequences of length \(\omega\). For each name of a countable ordinal sequence, the conditions deciding the entire sequence as a ground sequence are dense, by taking the union after successive decisions. Hence the old \(\omega_1\) and all reals are preserved. The generic union surjects onto the old reals, yielding CH. The later Cohen argument uses CH and the elementary induction on successor cardinals to count nice codes. It does not require GCH.

For a fixed standard target the spectrum proof needs only a finite disjunction of forcing statements over ZFC with CH. Consistency gives a consistent disjunct, to which the finite-proof translation applies. The prescribed-run scheme uses the largest length in any given finite fragment and the same translation. Neither inference asserts that an \(\omega\)-standard model realizes the whole scheme. For the assertions about arbitrary ground universes, the exact reading is that the specified set forcing has top Boolean value one for the claimed conclusion. No extra model-existence hypothesis is needed.
