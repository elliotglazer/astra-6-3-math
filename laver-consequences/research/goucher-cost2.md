# Grid audit, q5_bounds 4997b0cf25f2ae8cf2633c07cab80b379aacd09c

Paths below are relative to Q5Bounds/Q5/Lower/. This is a proof by source
inspection. I did not modify the clone or run an altered Lean build.

## Existing index schedule

21796 is safe and maximal with the existing Diagonal.idx and the same
price16, lowLine. The evaluation point j must satisfy j+16+1 ≤ 65535.
With j = idx(i+2) = 130+3i this gives i ≤ 21796 with equality at j = 65518.
GridLine.lean:84 gives 2^(x 122) ≤ x 124 at gap index 121. Since
x 122 ≥ 122, the input 21796 fits. The exact low proof is

    have low : 21796 < coords x 0 := by
      have h : 2 ^ 122 ≤ 2 ^ x 122 :=
        Nat.pow_le_pow_right (by decide) (g.index_le (by decide))
      exact Nat.lt_of_lt_of_le (by decide : 21796 < 2 ^ 122)
        (h.trans (g.gap (i := 121) (by decide) (by decide)))

## Stronger two-step schedule

Use Diagonal.lean:12 with idx i := 8 + 2*i. Take i = 32753, again
idx(i+2) = 65518. This is the largest for this schedule. The same loop
proof (Diagonal.lean:17–34) takes root index r=idx k−1=7+2k,
j'=idx(k+1)=10+2k. Thus r ≥ 7, r < j', 2 < j' and
j'+2=idx(k+2). The earlier coordinates idx l for l < k are ≤ 6+2k < r.
Hence the strict fixed-coordinate condition in FiniteTypes.lean:130 holds.
The line starts at x(j'+1) ≥ x(j') and its end is ≤ x(idx(k+2)).
Good.widen needs only ≤, including equality. The count uses idx 0 ≤ j'.
The remaining uses in iter, step_bound, successor, finish, level_lt
only need positive and increasing idx or these same bounds. The original
omega proofs are linear in k. A stride of 1 would violate the longLine
endpoint and fixed-coordinate requirements in this proof. The offset 8
is the first one giving 32753 < x(offset) by index_le and repeated gap
alone (gap starts at 3 and advances two positions from i+1 to i+3).
The new low proof can read

    have low : 32753 < coords x 0 := by
      have s : 2 ^ 4 ≤ 2 ^ x 4 :=
        Nat.pow_le_pow_right (by decide) (g.index_le (by decide))
      have six : 16 ≤ x 6 :=
        s.trans (g.gap (i := 3) (by decide) (by decide))
      have h : 2 ^ 16 ≤ 2 ^ x 6 := Nat.pow_le_pow_right (by decide) six
      exact Nat.lt_of_lt_of_le (by decide : 32753 < 2 ^ 16)
        (h.trans (g.gap (i := 5) (by decide) (by decide)))

## Common changes for either schedule

In Epsilon.lean replace the low proof, 120 with the selected i, 493 with
65518 and 509 with 65534 throughout. Trim to 65518. To avoid expensive
elaboration unfolding a large finite type, explicitly supply the indices

    have a : level 32753 32753 < x 65518 :=
      level_lt (i := 32753) (n := 32753) room (by decide) low
    rw [level_eq] at a

(or use 21796 throughout). Cantor.lean:82 is uniform in n. No actual
computation of the hierarchy is used. The other maximum term satisfies
allowance = 2^257 ≤ x 259 < x 65518 by the unchanged gap at 256.
GridCost.lean:57 price16 needs 100 ≤ 65518 and 65518+16 ≤ 65535.
GridLine.lean:55 lowLine needs 2 < 65534 and 65534+1 ≤ 65535.
It returns x 65534 < t and z ≤ x 65535 < theta A m 6, exactly the
inequalities used in fundedDiagram. If elaboration of the reflexive
mono step is costly, use cap.trans hx.le directly for live. No extra
spare grid point is consumed by diagramOfGrid.

Downstream searches for symbolLimit, epsilon_le_limit, allowance_le_limit,
fastEpsilon, gridLimit, 493 and 509 find only two exported targets to
change outside Epsilon.lean (and Diagonal.idx for 32753).
Q5Bounds/Q5/Lower.lean:215 and Q5Bounds.lean:19 replace 120 with i.
GenericZFDCPositive.lean:36–43 uses allowance_le_limit and the constant
5960 ≤ allowance. UniformBound.lean:46, FiniteReflection.lean:73,
Graph.lean:216, Reduction.lean:27 use symbolic limits. None require
evaluating fastEpsilon or impose a second upper endpoint. Other occurrences
of 120 in Frontend are unrelated fixed local costs. Update README and
doc comments to match. To preserve the published 120 theorem as well,
use max allowance (max (fastEpsilon 120) (fastEpsilon i)) and prove the
120 bound separately via the same level_lt on the same trim with low
weakened. This avoids invoking any monotonicity of fastEpsilon.

## Further optimization allowing two local changes to loop

43671 is safe with idx k := 8 + (3*k)/2. This is maximal with offset
8 and the following single longLine per level. Take r = idx k itself
and j' = idx k + 1 in g.longLine. The range conditions hold since
idx(k+2) = idx k + 3 = j'+2 and idx(k+1) ≤ j'+1. Earlier coordinates
are strictly below r by strict increase, and Good.along (FiniteTypes:132)
requires only r ≤ γ k after applying x, so root can be equality. The
pivot being the actual input coordinate costs nothing because Good at
type k depends only on coordinates strictly below k. Count uses
idx 0 ≤ j'. Thus one can change Diagonal.lean:21–34 to the following.

    obtain ⟨t,z,line,room,last⟩ := g.longLine (i := idx i) (j := idx i + 1)
      (by unfold idx; omega) (by omega) (by unfold idx; omega) (by unfold idx; omega)
    have lo : 1 < x (idx i) :=
      Nat.lt_of_lt_of_le (by unfold idx; omega) (g.index_le (by unfold idx; omega))
    have fixed (j) (p : j < i) : coords x j < x (idx i) :=
      g.strict (by unfold idx; omega) (by unfold idx; omega)
    have root : x (idx i) ≤ coords x i := le_rfl
    have pre : coords x (i+1) ≤ x (idx i + 1 + 1) :=
      g.mono (by unfold idx; omega) (by unfold idx; omega)
    have count : n+1 ≤ t := Nat.le_trans small
      ((g.mono (show idx 0 ≤ idx i + 1 by unfold idx; omega) (by unfold idx; omega)).trans room)
    exact (h.along line lo fixed root pre
      (arg.widen (g.mono (by unfold idx; omega) (by unfold idx; omega))) count).widen
      (last.trans (g.mono (by unfold idx; omega) le_rfl))

Use the 32753 low proof with 43671 substituted, still less than 65536.
idx(43671+2)=65517 ≤ 65518. Keep the same trim, pay and lowLine.
Every such loop with pivot idx k needs idx(k+2) ≥ idx k+3, so idx(43672+2)
would have to be at least 8+3·21837=65519. This is a maximum only with
these local choices. The 32753 alternative changes fewer lines.

## Best simple schedule using flexible pivots — 49131

In fact one can take the minimal pivot allowed by the strict fixed condition
rather than always using the input coordinate. Set

    def idx (k : Nat) := 8 + (4*k)/3
    def pivot (k : Nat) := 7 + (4*k+2)/3

Use the following loop replacement.

    obtain ⟨t,z,line,room,last⟩ := g.longLine (i := pivot i) (j := pivot i + 1)
      (by simp only [idx, pivot]; omega) (by omega) (by simp only [idx, pivot]; omega) (by simp only [idx, pivot]; omega)
    have lo : 1 < x (pivot i) :=
      Nat.lt_of_lt_of_le (by simp only [idx, pivot]; omega) (g.index_le (by simp only [idx, pivot]; omega))
    have fixed (j) (p : j < i) : coords x j < x (pivot i) :=
      g.strict (by simp only [idx, pivot]; omega) (by simp only [idx, pivot]; omega)
    have root : x (pivot i) ≤ coords x i :=
      g.mono (by unfold idx pivot; omega) (by simp only [idx, pivot]; omega)
    have pre : coords x (i+1) ≤ x (pivot i + 1 + 1) :=
      g.mono (by simp only [idx, pivot]; omega) (by simp only [idx, pivot]; omega)
    have count : n+1 ≤ t := Nat.le_trans small
      ((g.mono (show idx 0 ≤ pivot i + 1 by simp only [idx, pivot]; omega) (by simp only [idx, pivot]; omega)).trans room)
    exact (h.along line lo fixed root pre
      (arg.widen (g.mono (by simp only [idx, pivot]; omega) (by simp only [idx, pivot]; omega))) count).widen
      (last.trans (g.mono (by simp only [idx, pivot]; omega) le_rfl))

The arithmetic is exact.
pivot(k) = idx(k−1)+1 for k>0, pivot(0)=7,
pivot(k) ≤ idx(k), idx(k+1) ≤ pivot(k)+2,
idx(k+2)=pivot(k)+3. Thus every inequality above still holds.
For equalities of the endpoint the final g.mono is still weak.
The input bound uses the same x 8 ≥ 65536. The endpoint is
idx(49131+2)=8+floor(196532/3)=65518 exactly.
For any schedule with strictly increasing integer coordinates beginning
at index 8 and a longLine of this form, r>idx(k−1), j'>r, and j'+2≤idx(k+2)
force idx(k+2) ≥ idx(k−1)+4. Consequently idx(49132+2)
≥ idx(0)+4·16378 = 65520. The displayed schedule is maximal in this
class. No claim of optimality among all diagrams is needed.
