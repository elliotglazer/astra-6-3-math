import PeanoPunctures.Split
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact

/-!
# The weighted embedding of the split interval

Section 2 of *Finite punctures of a planar Peano continuum*. Number the marked
coordinates starting at zero, so the bit at index n has weight 2^(-n-1).
-/

open Set Function unitInterval Topology

namespace PeanoPunctures.Grid

noncomputable section

theorem rationals_infinite : rationals.Infinite := by
  intro h
  have hx := h.isClosed.closure_eq ▸ rationals_dense (0 : I)
  exact (lt_irrefl (0 : I)) hx.1

/-- Any enumeration without repetitions will do. -/
def enumeration : ℕ ≃ rationals := by
  have := rationals_countable.to_subtype
  have := rationals_infinite.to_subtype
  exact nonempty_equiv_of_countable.some

abbrev Point := ↥(cuts rationals)

private def weight (n : ℕ) : ℝ := 1 / 2 / 2 ^ n

private theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private def term (p : Point) (n : ℕ) : ℝ :=
  if p.val.2 (enumeration n) then weight n else 0

private theorem term_bounds (p : Point) (n : ℕ) : term p n ∈ Icc 0 (weight n) := by
  unfold term
  split <;> exact ⟨by first | exact le_rfl | exact (weight_pos n).le,
    by first | exact le_rfl | exact (weight_pos n).le⟩

private theorem term_summable (p : Point) : Summable (term p) :=
  Summable.of_nonneg_of_le (fun n ↦ (term_bounds p n).1)
    (fun n ↦ (term_bounds p n).2) (summable_geometric_two' 1)

/-- The real coordinate of a cut. The factor of two normalizes the full span. -/
def coord (p : Point) : ℝ := ((collapse p).val + ∑' n, term p n) / 2

theorem continuous_coord : Continuous coord := by
  have ht (n : ℕ) : Continuous (fun p : Point ↦ term p n) := by
    have h : Continuous (fun p : Point ↦ p.val.2 (enumeration n)) := by fun_prop
    exact (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then weight n else 0)).comp h
  have hsum : Continuous (fun p : Point ↦ ∑' n, term p n) := by
    refine continuous_tsum ht (summable_geometric_two' 1) ?_
    intro n p
    rw [Real.norm_eq_abs, abs_of_nonneg (term_bounds p n).1]
    exact (term_bounds p n).2
  exact ((continuous_subtype_val.comp collapse_continuous).add hsum).div_const _

theorem coord_mem (p : Point) : coord p ∈ Icc 0 1 := by
  have h₀ : 0 ≤ ∑' n, term p n := tsum_nonneg fun n ↦ (term_bounds p n).1
  have h₁ := (term_summable p).tsum_le_tsum (fun n ↦ (term_bounds p n).2)
    (show Summable weight from summable_geometric_two' 1)
  rw [show ∑' n, weight n = 1 from tsum_geometric_two' 1] at h₁
  unfold coord
  constructor <;> linarith [(collapse p).property.1, (collapse p).property.2]

theorem coord_lt {a b : Point} (hab : collapse a < collapse b) : coord a < coord b := by
  have h (n : ℕ) : term a n ≤ term b n := by
    by_cases ha : a.val.2 (enumeration n) = true
    · have hl : (enumeration n).val ≤ collapse a := by
        rcases a.property (enumeration n) with h | h
        · exact h.2
        · simp [ha] at h
      have hb : b.val.2 (enumeration n) = true := by
        rcases b.property (enumeration n) with h | h
        · exact h.1
        · exact ((hl.trans_lt hab).not_ge h.2).elim
      simp [term, ha, hb]
    · simpa [term, ha] using (term_bounds b n).1
  exact div_lt_div_of_pos_right (add_lt_add_of_lt_of_le
    (show (collapse a).val < (collapse b).val from hab)
    ((term_summable a).tsum_le_tsum h (term_summable b))) (by norm_num : (0 : ℝ) < 2)

/-- The lower and upper endpoint of the gap indexed by r. -/
def endpoint (r : rationals) (b : Bool) : ℝ := coord (side rationals r.val b)

theorem endpoint_lt (r : rationals) : endpoint r false < endpoint r true := by
  obtain ⟨n, hn⟩ := enumeration.surjective r
  have h : term (side rationals r.val false) ≤ term (side rationals r.val true) := by
    intro i
    by_cases he : (enumeration i).val = r.val
    · simp [term, side, he, (weight_pos i).le]
    · simp [term, side, he]
  have hn' : term (side rationals r.val false) n < term (side rationals r.val true) n := by
    simp [term, side, hn, weight_pos]
  have ht := (term_summable _).tsum_lt_tsum h hn' (term_summable _)
  exact div_lt_div_of_pos_right (add_lt_add_right ht _) (by norm_num : (0 : ℝ) < 2)

theorem coord_injective : Injective coord := by
  intro a b h
  have he : collapse a = collapse b := by
    rcases lt_trichotomy (collapse a) (collapse b) with hl | he | hg
    · exact ((coord_lt hl).ne h).elim
    · exact he
    · exact ((coord_lt hg).ne h.symm).elim
  by_contra hne
  let r : rationals := ⟨collapse a, (collapse_marks rationals a).mpr ⟨b, Ne.symm hne, he.symm⟩⟩
  have hlt : coord (side rationals (collapse a) false) <
      coord (side rationals (collapse a) true) := endpoint_lt r
  have hb := fiber_side b
  rw [← he] at hb
  rcases fiber_side a with ha | ha <;> rcases hb with hb | hb
  · exact hne (ha.trans hb.symm)
  · exact hlt.ne (by rw [← ha, ← hb, h])
  · exact hlt.ne (by rw [← ha, ← hb, h])
  · exact hne (ha.trans hb.symm)

theorem coord_embedding : IsClosedEmbedding coord :=
  continuous_coord.isClosedEmbedding coord_injective

/-- The compact subset of the line used for each grid axis. -/
def axis : Set ℝ := range coord

theorem axis_compact : IsCompact axis := isCompact_range continuous_coord

theorem zero_mem_axis : 0 ∈ axis := by
  let p := side rationals 0 false
  have ht (n) : term p n = 0 := by
    simp [term, p, side]
  refine ⟨p, ?_⟩
  simp only [coord, ht, tsum_zero]
  norm_num [p, collapse, side]

theorem one_mem_axis : 1 ∈ axis := by
  let p := side rationals 1 true
  have ht (n) : term p n = weight n := by
    have h := (enumeration n).property.2.1
    simp [term, p, side, h.ne, h]
  refine ⟨p, ?_⟩
  unfold coord
  simp only [ht, show ∑' n, weight n = 1 from tsum_geometric_two' 1]
  norm_num [p, collapse, side]

end
end PeanoPunctures.Grid
