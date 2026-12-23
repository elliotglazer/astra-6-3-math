# Large-model input for the finite coding argument

23 December 2026. This checks Theorem 1.2 of *Semantic tightness when choice is forceable* and its reliance on Sections 2, 3 and 5 of *Semantic tightness without the continuum hypothesis*. The versions inspected have source SHA-256 digests `55ffd626671b2238bfd2e87385fae464978b6a40677f11155e16857b64d188c8` and `8348f2e160aa0b987317ccb4d725c00dc98fffe51c1181d45e243ce0f573790d`, respectively.

I found no gap in the large-model input. The following details explain what is available beyond the wording of the theorem.

## Cardinality and disjoint tests on both sides

In the SVC construction let λ be the successor of μ. In the final auxiliary union every internally infinite set X has externally λ elements. Once a stage contains X, its successor has an internally finite cover of the entire old stage. It contains a point of X outside that cover, since X is still internally infinite. Points obtained at successive steps are distinct. The union has size at most λ. This applies to both interpreted domains and to each internally infinite family of test tuples.

In the transitive seed, for each side separately maximize the number of fixed entries leaving the closure of the traces with nonempty interior. Take a cylinder in the closure and let F be its finite support. For two distinct points off F require opposite bits inside the cylinder. Each additional equality fixing a free entry has nowhere dense trace closure. Avoiding finitely many such equalities therefore leaves a separating tuple. This proves finite avoidance with one choice of fixed entries and F for the whole side.

Finite avoidance for a given pair is first-order for each standard bound on the forbidden set. The auxiliary complete theory can retain the stronger single assertion quantifying over all internally finite forbidden sets. To obtain λ disjoint free tuples one can proceed in either of two ways.

* Record the two-sided assertion in the auxiliary complete theory. In the transitive seed every such pair admits an infinite family of tuples pairwise disjoint on the free slots, by finite avoidance and recursion. This assertion uses standard finite lists for the fixed entries and F. The same internal families in the final union have external size λ by the cover argument.
* Alternatively choose the fixed data anew by applying the cylinder argument externally to the final union. Over the pair and fixed entries, finite avoidance yields a complete type of a separating tuple with all free coordinates outside algebraic closure in the full auxiliary language. That closure is countable. Such types can be realized outside any old stage by the ordinary coheir step, requiring avoidance of its small elementary base on each free coordinate. In particular the construction may explicitly schedule such fresh realizations at every ordinary step.

Disjointness means that different tuples have disjoint sets of free entries. A tuple may repeat entries. The stated independent-set property in the seed lemma is one-sided, so the first argument should explicitly retain the elementary two-sided assertion if used.

## Nonisomorphism and saturation

The auxiliary forcing uses end extension first at ω₁, then at the newly computed ω₂. It adds no reals, which suffices to return the countable complete theory to the ground. The diamond argument needs only the splitting step, preservation by the ordinary ultrapower extension and guessing graphs on elementary stages. No sparse coloring or final countable-model transfer enters this seed. Countable saturation and the disjoint-translation argument give the row-preservation and opposite-bit tests in both algebraic cases of the splitting lemma.

In the SVC construction μ raised to κ equals μ. This bounds the number of interval systems and choices. The club intersection has fewer than λ terms. For fewer than θ choices their distinct branches separate eventually in every sufficiently late block, by regularity of θ. Nonsplitting at a retained upper endpoint thus uses just the one current point and fewer than θ earlier parameters. Pressing down on closed stages of cofinality θ⁺ is legitimate since θ⁺ is below λ. The second realization contradicting the chosen trace exists in the intermediate saturated stage, closed under the putative bijection and its inverse. The two pointwise bounds then give a relation with internally finite fibers by countable saturation. Restriction to internal independent sets and a finite truth table over the pressed-down base give one internal isomorphism if an external one exists.

Each ordinary stage realizes all small types in θ rounds. Every set of fewer than θ parameters in the final union lies in a successor stage. Translation to the interpreted sorts, including quotients, gives the required θ-saturation.

## Small forcing

For a forcing of infinite size at most ρ below θ, a failure to decide a map off at most ρ ground points provides disjoint pairs of possible images, one pair for each stronger condition. A single column separating all pairs contradicts a condition deciding the finite inverse tuple. The remaining old target set has old size at most ρ. Saturation and the maximal-cylinder argument there allow recovery from known inverse images and finitely many additional values. Thus no isomorphism is added.

Use saturation before any coding forcing. The small-forcing lemma by itself makes no assertion about preservation of saturation. Existing finite relational codes with finite unary witnesses, fixed finite decompositions and the disjoint tuple families remain witnesses after forcing.

## Application in the integrated proof

I also checked the integrated draft *Semantic tightness for countable conceptual theories in ZF*, source SHA-256 `5d944401ad82d781f3b213ae4a625fe6c06cde62b652496b11bf732e8ae8246d`. Its large-model lemma uses precisely the two-sided finite avoidance assertion. Applying it to each successive cover directly yields λ disjoint free tuples. In an infinite piece of a finite rectangular partition, tests with every free slot outside that piece have only finitely many traces. Two points agreeing on those traces force each of their λ disjoint separating tuples to meet the piece in a free slot. This proves the size condition on both sides, including new partitions after forcing.

The finite graph argument uses only finite unary witnesses, so statements of existence on a finite tuple transfer by the ordinary first-order type of that tuple. The two closed cuts avoid any assumption that a large-cut image of a piece equals the extension of its small-cut image. One takes the trace of the decoded relation itself. At the larger cut the empty-graph and single-edge adjunction conditions on parameters imply the inverse coding assertion by internal finite induction.

Two optional clarifications are to specify nonzero limit cuts for the cardinal calculations and to note explicitly that the finite determination argument uses only finite-set representation, as required for the stronger formulation of the main theorem.
