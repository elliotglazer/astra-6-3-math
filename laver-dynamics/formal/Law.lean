import RowTail
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Pass from finite table counts to the law of a uniformly sampled compatible row. -/

open MeasureTheory Set Filter
open scoped Topology

namespace Laver.Dynamics.Words

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : ℕ → Ω → ℕ}

/-- The finite marginals of Haar sampling. No independence hypothesis is needed. -/
structure UniformRows (μ : Measure Ω) (a : ℕ → Ω → ℕ) : Prop where
  lt : ∀ m x, a m x < 2^m
  reduce : ∀ {n m}, n ≤ m → ∀ x, a m x % 2^n = a n x
  measurable : ∀ m, Measurable (a m)
  uniform : ∀ m i, i < 2^m → μ.real {x | a m x = i} = 1 / (2:ℝ)^m

namespace UniformRows

theorem mass (h : UniformRows μ a) (p : ℕ → Prop) (m : ℕ) :
    μ.real {x | p (a m x)} = count p (2^m) / (2:ℝ)^m := by
  classical
  suffices aux : ∀ k ≤ 2^m,
      μ.real {x | a m x < k ∧ p (a m x)} = count p k / (2:ℝ)^m by
    simpa only [h.lt, true_and] using aux _ le_rfl
  intro k
  induction k with
  | zero => simp [count]
  | succ k ih =>
    intro hk
    specialize ih (Nat.le_of_succ_le hk)
    rw [count.eq_2]
    by_cases hp : p k
    · have eq : {x | a m x < k+1 ∧ p (a m x)} =
          {x | a m x < k ∧ p (a m x)} ∪ {x | a m x = k} := by
        ext x
        simp only [mem_ofPred, mem_union, Nat.lt_succ_iff, le_iff_lt_or_eq]
        by_cases e : a m x = k <;> simp [e, hp]
      rw [eq, measureReal_union, ih, h.uniform m k hk, ite_eq_left hp, Nat.cast_add,
        Nat.cast_one, add_div]
      · exact disjoint_left.mpr fun x hx he ↦ (ne_of_lt hx.1) he
      · exact (h.measurable m) (measurableSet_singleton k)
    · have eq : {x | a m x < k+1 ∧ p (a m x)} = {x | a m x < k ∧ p (a m x)} := by
        ext x
        simp only [mem_ofPred, Nat.lt_succ_iff, le_iff_lt_or_eq]
        by_cases e : a m x = k <;> simp [e, hp]
      rw [eq, ih, ite_eq_right hp, Nat.add_zero]

end UniformRows

def ever (a : ℕ → Ω → ℕ) (n : ℕ) : Set Ω :=
  {x | ∃ j, n ≤ j ∧ rowPeriod j (a j x) ≠ rowPeriod n (a n x)}

namespace UniformRows

private theorem tail_of_count (h : UniformRows μ a) {n C D : ℕ} (hd : 0 < D)
    (bound : ∀ m, n ≤ m → count (Moves n m) (2^m) * D ≤ C * 2^m) :
    μ.real (ever a n) ≤ (C:ℝ) / D := by
  let s : ℕ → Set Ω := fun m ↦ {x | ∃ j, n ≤ j ∧ j ≤ m ∧
    rowPeriod j (a j x) ≠ rowPeriod n (a n x)}
  have inc : Monotone s := by
    rintro i j le x ⟨k, lo, hi, ne⟩
    exact ⟨k, lo, hi.trans le, ne⟩
  have eq : ever a n = ⋃ m, s m := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun ⟨j, lo, ne⟩ ↦ ⟨j, j, lo, le_rfl, ne⟩,
      fun ⟨_, j, lo, _, ne⟩ ↦ ⟨j, lo, ne⟩⟩
  rw [eq]
  apply le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop inc))
  filter_upwards [eventually_ge_atTop n] with m hm
  have proj (j : ℕ) (le : j ≤ m) (x : Ω) :
      rowPeriod j (a m x) = rowPeriod j (a j x) := by
    rw [← h.reduce le x]
    simp only [rowPeriod, table, Nat.mod_mod]
  have sub : s m ⊆ {x | Moves n m (a m x)} := by
    rintro x ⟨j, lo, hi, ne⟩
    exact ⟨j, lo, hi, by rwa [proj j hi, proj n hm]⟩
  refine (measureReal_mono (μ := μ) sub).trans ?_
  rw [h.mass, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast bound m hm

theorem row_tail_real (h : UniformRows μ a) {n : ℕ} (hn : 256 ≤ n) :
    μ.real (ever a n) ≤ 1 / (2:ℝ)^(n/36) := by
  simpa using h.tail_of_count (n := n) (C := 1) (D := 2^(n/36)) (by positivity)
    (fun _ le ↦ by rw [one_mul]; exact row_tail hn le)

theorem level_256 (h : UniformRows μ a) :
    μ.real (ever a 256) ≤ 105 / (10:ℝ)^9 := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h.tail_of_count (n := 256) (C := 105) (D := 10^9) (by decide)
    (fun _ le ↦ row_tail_256 le)

theorem strict_256 (h : UniformRows μ a) :
    μ.real (ever a 256) < 105 / (10:ℝ)^9 := by
  refine lt_of_le_of_lt (h.tail_of_count (n := 256) (C := 1041) (D := 10^10)
    (by decide) (fun _ le ↦ row_tail_fine le)) ?_
  norm_num

theorem exponential_tail (h : UniformRows μ a) {n : ℕ} (hn : 256 ≤ n) :
    μ.real (ever a n) ≤ 2 * (2:ℝ)^(-(n:ℝ)/36) := by
  apply (h.row_tail_real hn).trans
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  conv => rhs; lhs; rw [← Real.rpow_one 2]
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hi : (n:ℝ) ≤ 36 * ((n/36 : ℕ):ℝ) + 35 := by
    exact_mod_cast (show n ≤ 36*(n/36)+35 by omega)
  linarith

theorem tail_zero (h : UniformRows μ a) :
    Tendsto (fun n ↦ μ.real (ever a n)) atTop (𝓝 0) := by
  have div : Tendsto (fun n : ℕ ↦ n/36) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (36*b)] with n hn
    omega
  have top := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 256] with n hn
  simpa only [Function.comp_apply, div_pow, one_pow] using h.row_tail_real hn

theorem stabilizes_ae (h : UniformRows μ a) :
    ∀ᵐ x ∂μ, ∃ n, ∀ j, n ≤ j → rowPeriod j (a j x) = rowPeriod n (a n x) := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm (ge_of_tendsto h.tail_zero ?_) measureReal_nonneg
  apply Eventually.of_forall
  intro n
  refine measureReal_mono ?_
  intro x hx
  by_contra he
  exact hx ⟨n, fun j le ↦ by_contra fun ne ↦ he ⟨j, le, ne⟩⟩

end UniformRows

/-- The limiting log-period is k. -/
def settles (a : ℕ → Ω → ℕ) (k : ℕ) : Set Ω :=
  {x | ∃ N, ∀ j, N ≤ j → rowPeriod j (a j x) = 2^k}

namespace UniformRows

omit [IsProbabilityMeasure μ] in
theorem measurable_settles (h : UniformRows μ a) (k : ℕ) :
    MeasurableSet (settles a k) := by
  simp only [settles, ofPred_exists, ofPred_forall]
  refine MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun j ↦ ?_
  exact MeasurableSet.iInter fun _ ↦
    h.measurable j (t := {b | rowPeriod j b = 2^k}) (Set.to_countable _).measurableSet

theorem mass_one (h : UniformRows μ a) : HasSum (fun k ↦ μ.real (settles a k)) 1 := by
  have disj : Pairwise (Function.onFun Disjoint (settles a)) := by
    intro i j ne
    apply disjoint_left.mpr
    rintro x ⟨n, hn⟩ ⟨m, hm⟩
    exact ne (Nat.pow_right_injective (by decide : 2 ≤ 2)
      ((hn (max n m) (le_max_left _ _)).symm.trans (hm _ (le_max_right _ _))))
  have full : (⋃ k, settles a k) =ᵐ[μ] univ := by
    filter_upwards [h.stabilizes_ae] with x hx
    obtain ⟨n, hn⟩ := hx
    obtain ⟨k, _, hk⟩ := rowPeriod_power n (a n x)
    refine ⟨fun _ ↦ mem_univ _, fun _ ↦ ?_⟩
    change x ∈ ⋃ i, settles a i
    exact mem_iUnion.mpr ⟨k, n, fun j le ↦ (hn j le).trans hk⟩
  have sum : (∑' k, μ (settles a k)) = 1 := by
    rw [← measure_iUnion disj h.measurable_settles, measure_congr full, measure_univ]
  have hs := ENNReal.hasSum_toReal (sum ▸ ENNReal.one_ne_top :
    (∑' k, μ (settles a k)) ≠ ⊤)
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top μ _), sum, ENNReal.toReal_one] at hs
  exact hs

/-- One bound uniform over all sets of exponents. -/
theorem event_error (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℕ → Ω → ℕ) (s : Set ℕ) (n : ℕ) :
    |μ.real {x | ∃ k ∈ s, rowPeriod n (a n x) = 2^k} -
      μ.real (⋃ k ∈ s, settles a k)| ≤ μ.real (ever a n) := by
  let A := {x | ∃ k ∈ s, rowPeriod n (a n x) = 2^k}
  let B := ⋃ k ∈ s, settles a k
  have agree (x : Ω) (hx : x ∉ ever a n) : x ∈ A ↔ x ∈ B := by
    have eq (j : ℕ) (le : n ≤ j) : rowPeriod j (a j x) = rowPeriod n (a n x) :=
      by_contra fun ne ↦ hx ⟨j, le, ne⟩
    simp only [A, B, mem_ofPred, mem_iUnion]
    constructor
    · rintro ⟨k, hs, hk⟩
      exact ⟨k, hs, n, fun j le ↦ (eq j le).trans hk⟩
    · rintro ⟨k, hs, N, hN⟩
      exact ⟨k, hs, (eq (max n N) (le_max_left _ _)).symm.trans (hN _ (le_max_right _ _))⟩
  have upper : A ⊆ B ∪ ever a n := fun x hx ↦ or_iff_not_imp_right.mpr
    fun he ↦ (agree x he).mp hx
  have lower : B ⊆ A ∪ ever a n := fun x hx ↦ or_iff_not_imp_right.mpr
    fun he ↦ (agree x he).mpr hx
  change |μ.real A - μ.real B| ≤ _
  have hi := (measureReal_mono (μ := μ) upper).trans (measureReal_union_le _ _)
  have lo := (measureReal_mono (μ := μ) lower).trans (measureReal_union_le _ _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem uniform_error (h : UniformRows μ a) (s : Set ℕ) {n : ℕ} (hn : 256 ≤ n) :
    |(count (fun b ↦ ∃ k ∈ s, rowPeriod n b = 2^k) (2^n) : ℝ) / (2:ℝ)^n -
      μ.real (⋃ k ∈ s, settles a k)| ≤ 2 * (2:ℝ)^(-(n:ℝ)/36) := by
  rw [← h.mass]
  exact (event_error μ a s n).trans (h.exponential_tail hn)

theorem frequency_limit (h : UniformRows μ a) (k : ℕ) :
    Tendsto (fun n ↦ (count (fun b ↦ rowPeriod n b = 2^k) (2^n) : ℝ) / (2:ℝ)^n)
      atTop (𝓝 (μ.real (settles a k))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.tail_zero
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
  apply Eventually.of_forall
  intro n
  rw [Real.dist_eq, ← h.mass]
  simpa using event_error μ a {k} n

end UniformRows
end Laver.Dynamics.Words
