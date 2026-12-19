# Lean supplement to the two Laver papers

Lean 4.36.0 · 46 audited declarations · [proof inventory](../verification/CLAIMS.md)

The [finite shelf theorem](Minimum.lean) and the [full-twist bounds](Times.lean) hold for the actual Laver tables with no assumption of LT. The [probability recurrence](Stopping.lean) uses two explicit mixed-block hypotheses. The proofs concern ordinary mathematical propositions in Lean. The internal PA proofs and the applications to reflection remain outside this supplement.

## Reproduce

Install the toolchain in [lean-toolchain](lean-toolchain) with elan. From the repository root, use two local Git clones containing the revisions below. For example, with Git, Bash, tar and Python 3 installed, run

```sh
deps=$(mktemp -d)
git clone https://github.com/Rogerhu12/laver-reflection "$deps/hu"
git clone https://github.com/hzyhhzy/laver-table-results "$deps/blocks"
bash laver-dynamics/formal/check.sh "$deps/hu" "$deps/blocks"
```

Passing just the first path checks the shelf and braid results. The full command checks both groups, including the probability proof. Neither command needs network access once the sources and toolchain are available. The [script](check.sh) builds in a new temporary directory and compares the output of [Audit](Audit.lean) and [BlockAudit](BlockAudit.lean) with [axioms.txt](axioms.txt) and [block-axioms.txt](block-axioms.txt). The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`. This check tracks transitive axiom dependencies. Read the theorem statements for their mathematical hypotheses.

* [Rogerhu12/laver-reflection at 90b46bf](https://github.com/Rogerhu12/laver-reflection/tree/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LT) supplies Rows, Period, Algebra, Action and Orbit.
* [hzyhhzy/laver-table-results at d736642](https://github.com/hzyhhzy/laver-table-results/tree/d736642700645d84b608f9cf264a91f80889d543) supplies the backwards representation and compression proof. [blocks.py](blocks.py) reads a Git archive at that revision, selects intact declarations by fixed line ranges in six modules, adjusts imports and namespaces and builds the resulting 32 modules. This avoids unrelated numerical targets, including a large numeral in EndpointArithmetic that exceeds the default reduction limit here. The selection is part of this supplement. No upstream checkout is modified. All local modules build with warnings treated as errors.

## Finite shelves

[Cycle](Cycle.lean) represents a shelf of size $n$ on `Fin n`. Faithfulness means injectivity of the map to left translations. Monogenicity means existence of an element contained in no proper subalgebra. [Classification](Classification.lean) proves that such a shelf admits a bijective presentation by a standard table. [Height](Height.lean) and [Transfer](Transfer.lean) connect consecutive powers to strict inclusion of images under a single endomorphism.

In [Minimum](Minimum.lean), `Realizes n r` asks for **r + 1** drops. The predicate `Threshold r m` is the graph of $q^{\circ r}(1)=m$. A missing iterate has no witness.

* `spectrum` gives every possible size, including the case when no shelf exists.
* `exact_minimum` and `unique_witness` give the least size and uniqueness of the endomorphism on each shelf of that size.
* `height_distribution` gives the pointwise tail event in terms of the preceding row. `shelves_iff_LT` proves the equivalence of the two unboundedness assertions.

## Full twists

[Products](Products.lean) defines a pass directly by moving the first strand past all the others. [Twist](Twist.lean) tracks a distinguished position through a revolution. [Width](Width.lean) proves `width_independent` for all counts of full twists and all colorings. [Survival](Survival.lean) gives both bounds by comparing critical points, including the depth estimate on the generator input.

In [Times](Times.lean), `tau s n` is the least successful time at level $s$ on **n + 2** strands. The predicate `Done` quantifies over every list of that length and counts nonzero entries after the prescribed passes. `beyond` connects the first zero of the right comb with the threshold definition of $d_s$. For positive levels `full_twists` proves

$$
\left\lceil (d_s+1)/2 \right\rceil \le \tau_{n+2}(s)=\tau_2(s) \le d_s.
$$

`divergence_iff_LT` uses eventual divergence over all sufficiently large levels. `four_twists` assumes only that the first-row period is less than 32. [Sixteen](Sixteen.lean) checks all 256 successor equations for a packed table with the Lean kernel and identifies its entries by induction. The arbitrary-word bounds, orbit sizes and the relation to the maximum two-strand zero-free length remain outside the proof.

## Random rows

[Words](Words.lean) identifies both libraries' table operations and proves that the period of row $2^m-1-w$ equals $2^{\ell(w)}$ for $w<2^m$. It proves suffix replacement by a run of ones. [Reset](Reset.lean) gives the deterministic mixed/reset criterion. [Counts](Counts.lean) bounds the number of words avoiding such a pair by a two-step recurrence.

[Stopping](Stopping.lean) proves `proposition8` by counting suffixes after a first hit. For $M=2^d$, write $B=\mathrm{bad}(d)$ for the number of failed resets, $u=U/(MV)$ and $G=U^2-2MV^2$. Take $U,V,G>0$. The assumptions on $u$ become $U\le MV$ and $BVU+2MV^2\le U^2$. For $t=d/2-1$, divide the concluding integer inequality by $2^{d^2}UV^{2t}G$ to recover the displayed estimate in Proposition 8 for rational $u$. [Jump](Jump.lean) counts changes between levels $d$ and $d^2$.

Two inputs from Lemma 6 remain explicit in [Reset](Reset.lean). For a mixed block at an aligned cut in a word with the lower bits cleared, `Square d` bounds the exponent by $d$ for words of length at most $d^2$. `DoubleSquare d` bounds it by $2d$ for length at most $2d^2$ and cuts at least $d$. The second input is used only for the stopping argument. The proof of these inputs, the initial numerical estimates, passage to the infinite law, support, dimension and inverse-limit geometry remain open in Lean.
