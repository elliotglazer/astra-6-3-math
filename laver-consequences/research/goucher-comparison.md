# Comparison of the proposed fixed-index reflection bound

## Positive evidence

* [Goucher's MathOverflow answer 519834](https://mathoverflow.net/a/519834),
  read via the [public API](https://api.stackexchange.com/2.3/posts/519834?site=mathoverflow&filter=withbody),
  specifies one application of f_ε₀ at 120 as the Hilbert proof budget for
  ZFC plus a proper class of 1-superhuge cardinals. Its numerical ceiling is
  the order of a table meeting the period condition. Its informal discussion
  of compact descriptions does not change either quantitative parameter.
* [The repository](https://github.com/apgoucher/q5_bounds) at
  [4997b0c](https://github.com/apgoucher/q5_bounds/tree/4997b0cf25f2ae8cf2633c07cab80b379aacd09c)
  gives the same parameters in Q5Bounds.lean and Q5Bounds/Q5/Lower.lean,
  lines 202–216. Lower/Epsilon.lean gives the auxiliary maximum of 2^257
  and fastEpsilon 120 via one grid. Lower/Diagonal.lean:88 and
  Lower/Cantor.lean:82 already give the uniform evaluation lemma used in
  each iteration. Lower/Graph.lean:215 and Lower/Reduction.lean:22
  expose where to reuse the post-funding argument. The compiler,
  numerical hierarchy, projection laws, reflection and local line/grid
  constructions are Goucher's.
* [hzyhhzy's fixed-order results](https://github.com/hzyhhzy/laver-table-results/tree/d736642700645d84b608f9cf264a91f80889d543/finite-order)
  give a lower bound 2↑↑250 for one existence proof in finite-order
  arithmetic strengthened by true Π₁ sentences. Its finite-table arguments
  already exploit a smaller endpoint. The [BMS bound](https://github.com/hzyhhzy/laver-table-atlas)
  is a lower bound for the value of q(5). Neither statement gives the
  proposed simultaneous bound on all witnesses in Goucher's T.
* Boyang Hu, Classical Laver tables and the Wholeness Axiom, Dec 18 2026
  version 2612.03816v1, pp. 52–53, Theorem 18.2 and Corollary 18.3
  (locally supplied hu.pdf). The bound q(k)−1 holds eventually with
  threshold depending on the data, under period unboundedness. This does
  not specialize to k=5 just from a crossing at 5.

## Is it a corollary?

A numerical inequality such as f_ε₀ iterated 14 times on 2000 < q(5)
would follow from the old witness theorem IF a sufficiently short Hilbert
proof is charged for the existence of a coded terminating run whose code
dominates its output. That would only be a numerical lower bound. To get
the simultaneous reflection extension the analogous single-program trick
would have to run the searches for *all* bounded requests with T proofs up
to the new cutoff and certify their completion, e.g. by finite T reflection.
This is reflection for the same theory T. Appealing to T's totality proof
for the hierarchy computation does not prove that the searches terminate.
Even if one produces a finite proof for the fixed cutoff, its charge
relative to fastEpsilon 120 is a further obligation. Gödel's second
incompleteness theorem alone does not rule out such a finite certificate.

More directly, WitnessBound.mono in Lower/Request.lean:95–100 permits
*decreasing* the proof budget and *increasing* the witness ceiling. Both
directions would be reversed. The projected table at order C=Rν<q(5)
cannot itself satisfy the period hypothesis by minimality. Thus neither
a second invocation at C nor plugging a larger integer into the exported
theorem establishes the result. Retaining the terminal grid equations
and reconstructing LiftData below C bypasses that obstruction.

## Scope of the novelty claim

I found no matching statement in the sources checked. I would describe the
contribution narrowly as repeated funding from successive high links plus
projection of the final diagram to a common smaller order, giving stronger
explicit parameters in Goucher's theorem. The prior work already contains
the ingredients for each local step. An increase to input 21796 in one
grid is particularly immediate. I have no priority proof, no separation
result showing that the two statements differ in logical strength, and
no evidence that the actual maximum least witness strictly increases.
To avoid a monotonicity assumption about fastEpsilon, take the maximum
over all smaller inputs at each step, including 120 at the first step.
