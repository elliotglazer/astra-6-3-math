import Law
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! The normalized Haar measure on the 2-adic integers realizes the limiting law. -/
open MeasureTheory Set TopologicalSpace PadicInt Filter
open scoped Topology

namespace Laver.Dynamics.Words

noncomputable section

local instance : MeasurableSpace ℤ_[2] := borel _
local instance : BorelSpace ℤ_[2] := ⟨rfl⟩

private def whole : PositiveCompacts ℤ_[2] :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

def haar : Measure ℤ_[2] := Measure.addHaarMeasure whole

instance haar_prob : IsProbabilityMeasure haar :=
  ⟨Measure.addHaarMeasure_self (K₀ := whole)⟩

def residue (n : ℕ) (x : ℤ_[2]) : ℕ := (toZModPow n x).val

private def fiber (n : ℕ) (i : ZMod (2^n)) : Set ℤ_[2] :=
  {x | toZModPow n x = i}

private theorem fiber_measurable (n : ℕ) (i : ZMod (2^n)) : MeasurableSet (fiber n i) := by
  have eq : fiber n i = {x : ℤ_[2] | ‖x - i.val‖ ≤ ((2:ℕ):ℝ)^(-(n:ℤ))} := by
    ext x
    change toZModPow n x = i ↔ ‖x - i.val‖ ≤ ((2:ℕ):ℝ)^(-(n:ℤ))
    rw [norm_le_pow_iff_mem_span_pow, ← ker_toZModPow, RingHom.mem_ker,
      map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
  rw [eq]
  exact (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet

private theorem fiber_mass (n : ℕ) (i : ZMod (2^n)) :
    haar.real (fiber n i) = 1 / (2:ℝ)^n := by
  have same (j : ZMod (2^n)) : haar.real (fiber n j) = haar.real (fiber n i) := by
    let u : ℤ_[2] := (i-j).val
    have eq : fiber n j = (fun x ↦ u + x) ⁻¹' fiber n i := by
      ext x
      simp only [fiber, mem_ofPred, mem_preimage, u, map_add, map_natCast,
        ZMod.natCast_zmod_val]
      constructor
      · intro he; rw [he, sub_add_cancel]
      · intro he
        exact add_left_cancel (he.trans (sub_add_cancel i j).symm)
    unfold Measure.real haar
    rw [eq, measure_preimage_add]
  have disj : Pairwise (Function.onFun Disjoint (fiber n)) := by
    intro j k ne
    exact disjoint_left.mpr fun x hj hk ↦ ne (Eq.trans (Eq.symm hj) hk)
  have all : (⋃ j, fiber n j) = univ := eq_univ_of_forall fun x ↦
    mem_iUnion.mpr ⟨toZModPow n x, rfl⟩
  have sum := measureReal_iUnion_fintype (μ := haar) disj (fiber_measurable n)
  rw [all, probReal_univ] at sum
  simp only [same, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat] at sum
  exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans sum.symm)

theorem haar_rows : UniformRows haar residue where
  lt _ x := ZMod.val_lt _
  reduce := by
    intro n m le x
    unfold residue
    rw [← cast_toZModPow n m le x, ZMod.cast_eq_val, ZMod.val_natCast]
  measurable := by
    intro n s _
    have eq : residue n ⁻¹' s = ⋃ i : ZMod (2^n), ⋃ (_ : i.val ∈ s), fiber n i := by
      ext x
      simp only [mem_preimage, residue, mem_iUnion, fiber, mem_ofPred]
      exact ⟨fun hx ↦ ⟨_, hx, rfl⟩, fun ⟨_, hi, he⟩ ↦ he.symm ▸ hi⟩
    rw [eq]
    exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ fiber_measurable _ _
  uniform := by
    intro n i hi
    have eq : {x | residue n x = i} = fiber n i := by
      ext x
      simp only [mem_ofPred, fiber, residue]
      exact ⟨fun e ↦ by rw [← e, ZMod.natCast_zmod_val],
        fun e ↦ by rw [e, ZMod.val_natCast_of_lt hi]⟩
    rw [eq, fiber_mass]

/-- A single normalized law accounts for all limiting row frequencies. -/
theorem limiting_law :
    ∃ ω : ℕ → ℝ, HasSum ω 1 ∧ ∀ k,
      Tendsto (fun n ↦ (count (fun b ↦ rowPeriod n b = 2^k) (2^n) : ℝ) / (2:ℝ)^n)
        atTop (𝓝 (ω k)) :=
  ⟨fun k ↦ haar.real (settles residue k), haar_rows.mass_one, haar_rows.frequency_limit⟩

/-- The period of a Haar row is eventually constant with probability one. -/
theorem haar_stabilizes :
    ∀ᵐ x ∂haar, ∃ n, ∀ j, n ≤ j →
      rowPeriod j (residue j x) = rowPeriod n (residue n x) :=
  haar_rows.stabilizes_ae

theorem haar_tail {n : ℕ} (hn : 256 ≤ n) :
    haar.real (ever residue n) ≤ 2 * (2:ℝ)^(-(n:ℝ)/36) :=
  haar_rows.exponential_tail hn

theorem haar_tail_256 : haar.real (ever residue 256) ≤ 105 / (10:ℝ)^9 :=
  haar_rows.level_256

end
end Laver.Dynamics.Words
