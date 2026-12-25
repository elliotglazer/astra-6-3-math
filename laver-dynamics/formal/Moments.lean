import HaarRows
import NextBit
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Cardinality and moments of the image of a Haar row. -/

open MeasureTheory Set PadicInt
open scoped ENNReal

namespace Laver.Dynamics.Words

noncomputable section

local instance : MeasurableSpace ℤ_[2] := borel _
local instance : BorelSpace ℤ_[2] := ⟨rfl⟩

/-- The output of a 2-adic row, represented by all its finite coordinates. -/
def rowOutput (x y : ℤ_[2]) (n : ℕ) : ℕ := table n (residue n x) (residue n y)

theorem rowOutput_reduce {n m : ℕ} (le : n ≤ m) (x y : ℤ_[2]) :
    rowOutput x y m % 2^n = rowOutput x y n := by
  unfold rowOutput
  rw [project le, ← haar_rows.reduce le x, ← haar_rows.reduce le y, table_mod_left,
    table_mod_right]

/-- Infinite images count as infinity. -/
def imageSize (x : ℤ_[2]) : ℝ≥0∞ := (range (rowOutput x)).encard.toENNReal

private theorem residue_nat (n i : ℕ) : residue n i = i % 2^n := by
  rw [residue, map_natCast, ZMod.val_natCast]

private theorem distinct_columns (x : ℤ_[2]) (k : ℕ)
    (sep : ∀ y z, rowOutput x y = rowOutput x z → residue k y = residue k z) :
    (range (fun i : Fin (2^k) ↦ rowOutput x i.val)).encard.toENNReal = 2^k := by
  have inj : Function.Injective (fun i : Fin (2^k) ↦ rowOutput x i.val) := by
    intro i j he
    have e := sep i.val j.val he
    rw [residue_nat, residue_nat, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at e
    exact Fin.ext e
  rw [inj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  simp

theorem imageSize_lower {x : ℤ_[2]} {k : ℕ} (hz : residue k x = 0) :
    (2:ℝ≥0∞)^k ≤ imageSize x := by
  have sep (y z : ℤ_[2]) (e : rowOutput x y = rowOutput x z) : residue k y = residue k z := by
    have eq := congrFun e k
    rwa [rowOutput, rowOutput, hz, table_zero, table_zero,
      Nat.mod_eq_of_lt (haar_rows.lt k y), Nat.mod_eq_of_lt (haar_rows.lt k z)] at eq
  rw [← distinct_columns x k sep]
  exact ENat.toENNReal_mono (encard_le_encard
    (range_comp_subset_range (fun i : Fin (2^k) ↦ (i.val : ℤ_[2])) (rowOutput x)))

theorem rowOutput_eq_iff {x : ℤ_[2]} {k : ℕ} (hx : x ∈ settles residue k) (y z : ℤ_[2]) :
    rowOutput x y = rowOutput x z ↔ residue k y = residue k z := by
  obtain ⟨N, hN⟩ := hx
  have atLevel (j : ℕ) (hj : N ≤ j) (hk : k ≤ j) :
      rowOutput x y j = rowOutput x z j ↔ residue k y = residue k z := by
    rw [rowOutput, rowOutput, row_kernel, hN j hj, haar_rows.reduce hk, haar_rows.reduce hk]
  constructor
  · intro he
    exact (atLevel (max N k) (by omega) (by omega)).mp (congrFun he _)
  · intro he
    funext n
    let j := max n (max N k)
    rw [← rowOutput_reduce (le_max_left n (max N k)),
      ← rowOutput_reduce (le_max_left n (max N k)) x z,
      (atLevel j (by unfold j; omega) (by unfold j; omega)).mpr he]

theorem imageSize_of_settles {x : ℤ_[2]} {k : ℕ} (hx : x ∈ settles residue k) :
    imageSize x = 2^k := by
  have eq : range (rowOutput x) = range (fun i : Fin (2^k) ↦ rowOutput x i.val) := by
    refine Subset.antisymm ?_
      (range_comp_subset_range (fun i : Fin (2^k) ↦ (i.val : ℤ_[2])) (rowOutput x))
    rintro _ ⟨y, rfl⟩
    refine ⟨⟨residue k y, haar_rows.lt k y⟩, (rowOutput_eq_iff hx _ _).mpr ?_⟩
    exact (residue_nat _ _).trans (Nat.mod_eq_of_lt (haar_rows.lt k y))
  rw [imageSize, eq]
  exact distinct_columns x k fun y z ↦ (rowOutput_eq_iff hx y z).mp

theorem haar_imageSize_finite : ∀ᵐ x ∂haar, imageSize x < ∞ := by
  filter_upwards [haar_stabilizes] with x hx
  obtain ⟨N, hN⟩ := hx
  obtain ⟨k, _, hk⟩ := rowPeriod_power N (residue N x)
  rw [imageSize_of_settles (x := x) (k := k) ⟨N, fun j le ↦ (hN j le).trans hk⟩]
  finiteness

/-- The strata of exact 2-adic valuation each contribute at least 1/2. -/
theorem haar_imageSize_mean : (∫⁻ x, imageSize x ∂haar) = ∞ := by
  let s : ℕ → Set ℤ_[2] := fun k ↦ {x | residue (k+1) x = 2^k}
  have ms (k : ℕ) : MeasurableSet (s k) :=
    (haar_rows.measurable (k+1)) (measurableSet_singleton (2^k))
  have zero {k n : ℕ} {x : ℤ_[2]} (hx : x ∈ s k) (le : n ≤ k) : residue n x = 0 := by
    rw [← haar_rows.reduce (le.trans (Nat.le_succ k)), show residue (k+1) x = 2^k from hx]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow _ le)
  have disj : Pairwise (Function.onFun Disjoint s) := by
    intro i j ne
    apply disjoint_left.mpr
    intro x hi hj
    rcases ne.lt_or_gt with lt | lt
    · exact (Nat.two_pow_pos i).ne (Eq.trans (zero hj lt).symm hi)
    · exact (Nat.two_pow_pos j).ne (Eq.trans (zero hi lt).symm hj)
  apply top_unique
  refine le_trans ?_ (setLIntegral_le_lintegral (⋃ k, s k) imageSize)
  rw [lintegral_iUnion ms disj, ← ENNReal.tsum_const_eq_top_of_ne_zero
    (α := ℕ) (show (2:ℝ≥0∞)⁻¹ ≠ 0 by simp)]
  apply tsum_le_tsum
  intro k
  refine le_trans ?_ (setLIntegral_mono' (ms k)
    (f := fun _ ↦ (2:ℝ≥0∞)^k) fun _ hx ↦ imageSize_lower (zero hx le_rfl))
  have mass : haar.real (s k) = 1 / (2:ℝ)^(k+1) :=
    haar_rows.uniform _ _ (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
  rw [setLIntegral_const, ← ofReal_measureReal, mass, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
    one_div, pow_succ, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by finiteness), one_mul]

/-- The dyadic tail bound, indexed so the comparison level is n. -/
theorem haar_imageSize_tail {n : ℕ} (hn : 256 ≤ n) :
    1 / (2:ℝ)^(n+1) ≤ haar.real {x | (2:ℝ≥0∞)^(n+1) ≤ imageSize x} ∧
    haar.real {x | (2:ℝ≥0∞)^(n+1) ≤ imageSize x} ≤ 2 * (2:ℝ)^(-(n:ℝ)/36) := by
  constructor
  · rw [← haar_rows.uniform (n+1) 0 (Nat.two_pow_pos _)]
    exact measureReal_mono fun _ hx ↦ imageSize_lower hx
  · refine le_trans (measureReal_mono ?_) (haar_tail hn)
    intro x hx
    by_contra he
    obtain ⟨k, hk, heq⟩ := rowPeriod_power n (residue n x)
    have hs : x ∈ settles residue k := by
      refine ⟨n, fun j le ↦ Eq.trans ?_ heq⟩
      exact by_contra fun ne ↦ he ⟨j, le, ne⟩
    change (2:ℝ≥0∞)^(n+1) ≤ imageSize x at hx
    rw [imageSize_of_settles hs] at hx
    have lt : (2:ℝ≥0∞)^k < 2^(n+1) := by
      exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_of_le hk)
    exact lt.not_ge hx

/-- The limiting frequencies are the weights for every nonnegative image statistic. -/
theorem haar_imageSize_lintegral (f : ℝ≥0∞ → ℝ≥0∞) :
    (∫⁻ x, f (imageSize x) ∂haar) = ∑' k : ℕ, f (2^k) * haar (settles residue k) := by
  have full : (⋃ k, settles residue k) =ᵐ[haar] univ := by
    filter_upwards [haar_stabilizes] with x hx
    obtain ⟨N, hN⟩ := hx
    obtain ⟨k, _, hk⟩ := rowPeriod_power N (residue N x)
    refine ⟨fun _ ↦ mem_univ _, fun _ ↦ ?_⟩
    change x ∈ ⋃ i, settles residue i
    exact mem_iUnion.mpr ⟨k, N, fun j le ↦ (hN j le).trans hk⟩
  have disj : Pairwise (Function.onFun Disjoint (settles residue)) := by
    intro i j ne
    apply disjoint_left.mpr
    rintro x ⟨n, hn⟩ ⟨m, hm⟩
    exact ne (Nat.pow_right_injective (by decide : 2 ≤ 2)
      ((hn (max n m) (le_max_left _ _)).symm.trans (hm _ (le_max_right _ _))))
  have eq := Measure.restrict_congr_set full
  rw [Measure.restrict_univ] at eq
  conv => lhs; arg 1; rw [← eq]
  rw [lintegral_iUnion haar_rows.measurable_settles disj]
  apply tsum_congr
  intro k
  rw [← setLIntegral_const]
  exact setLIntegral_congr_fun (haar_rows.measurable_settles k)
    fun _ hx ↦ congrArg f (imageSize_of_settles hx)

private theorem summable_moment {α : ℝ} (ha : α < 1/36) :
    Summable (fun k : ℕ ↦ ((2:ℝ)^k)^α * haar.real (settles residue k)) := by
  rw [← summable_nat_add_iff 1]
  have geo := summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2)
      (show α - 1/36 < 0 by linarith))
  apply Summable.of_norm_bounded_eventually_nat (geo.mul_left ((2:ℝ)^α * 2))
  filter_upwards [Filter.eventually_ge_atTop 256] with n hn
  have bound : haar.real (settles residue (n+1)) ≤ 2 * (2:ℝ)^(-(n:ℝ)/36) := by
    refine le_trans (measureReal_mono ?_) (haar_imageSize_tail hn).2
    exact fun _ hx ↦ (imageSize_of_settles hx).ge
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)]
  refine (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ ((2:ℝ)^(n+1))^α)).trans ?_
  have pos : (0:ℝ) < 2 := by norm_num
  rw [← Real.rpow_natCast_mul pos.le, ← Real.rpow_mul_natCast pos.le, ← mul_assoc,
    mul_right_comm _ (2:ℝ), mul_right_comm ((2:ℝ)^α) 2, ← Real.rpow_add pos,
    ← Real.rpow_add pos]
  push_cast
  exact le_of_eq (by congr 2; ring)

/-- All positive moments of order below 1/36 are finite. -/
theorem haar_imageSize_moment {α : ℝ} (hpos : 0 < α) (ha : α < 1/36) :
    (∫⁻ x, imageSize x ^ α ∂haar) < ∞ := by
  rw [haar_imageSize_lintegral (fun t ↦ t ^ α)]
  refine lt_of_eq_of_lt ?_ (summable_moment ha).tsum_ofReal_lt_top
  apply tsum_congr
  intro k
  rw [ENNReal.ofReal_mul (by positivity), ofReal_measureReal,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hpos.le,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

end
end Laver.Dynamics.Words
