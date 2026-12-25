import FourCount
import SmallPeriods
import Forcing
import Moments
import Mathlib.Analysis.SpecificLimits.Normed

/-! From finite word counts to the exact support, and a majority for image size four. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Laver.Dynamics.Words

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : ℕ → Ω → ℕ}

namespace UniformRows
private theorem ratio {a b c n : ℕ} (pos : 0 < b) (h : a * 2^n ≤ c*b) :
    (a:ℝ) / b ≤ (c:ℝ) / (2:ℝ)^n := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h


theorem four_mass (h : UniformRows μ a) : 517 / 1000 < μ.real (settles a 2) := by
  have err := (event_error μ a {2} 256).trans h.level_256
  simp at err
  rw [h.mass (fun w ↦ rowPeriod 256 w = 4)] at err
  have lower : (51704:ℝ) / 100000 ≤
      (count (fun b ↦ rowPeriod 256 b = 4) (2^256) : ℝ) / (2:ℝ)^256 := by
    have hh := ratio (by decide) four_count
    simpa only [Nat.cast_ofNat] using hh
  linarith [(abs_le.mp err).2]

/-- Lemma 14. Clear the lowest d bits and sample the remaining bits uniformly.
A cofinal sequence of hits with exponent two forces eventual equality by monotonicity. -/
theorem forcing_mass (h : UniformRows μ a) {d : ℕ} (align : 16 ∣ d) :
    1 / 32 ≤ μ.real {x | ∃ N, ∀ n ≥ N, ell (2^d * a n x) = 2} := by
  let hit := fun n ↦ {x | ell (2^d * a n x) = 2}
  let s := fun i : ℕ ↦ ⋃ n ≥ i, hit n
  have meas (n : ℕ) : MeasurableSet (hit n) :=
    h.measurable n (Set.to_countable {w | ell (2^d * w) = 2}).measurableSet
  have dec : Antitone s := by
    intro i j le x hx
    obtain ⟨n,hn,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨n,le.trans hn,hx⟩
  have lim := tendsto_measure_iInter_atTop
    (s := s) (μ := μ) (fun i ↦ (MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ meas n).nullMeasurableSet) dec ⟨0,measure_ne_top _ _⟩
  have lower : 1 / 32 ≤ μ.real (⋂ i, s i) := by
    apply ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp lim)
    filter_upwards [eventually_ge_atTop 4] with n hn
    have sub : hit n ⊆ s n := fun x hx ↦ mem_iUnion₂.mpr ⟨n,le_rfl,hx⟩
    refine le_trans ?_ (measureReal_mono (μ := μ) sub)
    unfold hit
    rw [h.mass (fun w ↦ ell (2^d*w) = 2),div_le_div_iff₀ (by norm_num) (by positivity),one_mul]
    exact_mod_cast forcing_count align hn
  apply lower.trans
  refine measureReal_mono ?_
  intro x hx
  have inc : Monotone fun n ↦ ell (2^d*a n x) := by
    intro i j le
    have u := ell_prefix (2^d*a j x) (d+i)
    rwa [Nat.pow_add,Nat.mul_mod_mul_left,h.reduce le] at u
  obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp (mem_iInter.mp hx 0)
  refine ⟨i,fun n hn ↦ ?_⟩
  obtain ⟨j,le,hj⟩ := mem_iUnion₂.mp (mem_iInter.mp hx n)
  exact le_antisymm ((inc le).trans (le_of_eq hj)) ((ge_of_eq hi).trans (inc hn))

theorem positive_mass (h : UniformRows μ a) (e : ℕ) {p k : ℕ} (hp : p = 2^(2^e))
    (big : 16 ≤ p) (lo : 2 ≤ k) (hi : k ≤ p) :
    1 / (2:ℝ)^(p*(k-1)+5) ≤ μ.real (settles a k) := by
  apply ge_of_tendsto (h.frequency_limit k)
  filter_upwards [eventually_ge_atTop (p*(k-1)+4)] with n hn
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast positive_count e hp big lo hi hn

theorem low_mass (h : UniformRows μ a) {k : ℕ} (low : k < 2) :
    μ.real (settles a k) = 0 := by
  have l := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)).add
    (tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ) < 2))
  simp only [pow_zero,pow_one,zero_add,← add_div] at l
  apply le_antisymm _ measureReal_nonneg
  refine le_of_tendsto_of_tendsto (h.frequency_limit k) l (Eventually.of_forall ?_)
  intro n
  exact div_le_div_of_nonneg_right (by exact_mod_cast small_periods n k low) (by positivity)

theorem exact_support (h : UniformRows μ a) (k : ℕ) :
    0 < μ.real (settles a k) ↔ 2 ≤ k := by
  constructor
  · intro pos
    exact Nat.le_of_not_gt fun lt ↦ pos.ne' (h.low_mass lt)
  intro lo
  let e := k+16
  have he : e < 2^(2^e) :=
    lt_trans (Nat.lt_two_pow_self (n := e)) Nat.lt_two_pow_self
  apply lt_of_lt_of_le _ (h.positive_mass e rfl (by omega) lo (by omega))
  positivity

end UniformRows

noncomputable section
local instance : MeasurableSpace ℤ_[2] := borel _
local instance : BorelSpace ℤ_[2] := ⟨rfl⟩

theorem haar_imageSize_mass (k : ℕ) :
    haar.real {x | imageSize x = 2^k} = haar.real (settles residue k) := by
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [haar_stabilizes] with x hx
  obtain ⟨N, hN⟩ := hx
  obtain ⟨j, _, hj⟩ := rowPeriod_power N (residue N x)
  have sj : x ∈ settles residue j := ⟨N, fun n le ↦ (hN n le).trans hj⟩
  change imageSize x = 2^k ↔ x ∈ settles residue k
  refine ⟨fun e ↦ ?_,imageSize_of_settles⟩
  have eq := (imageSize_of_settles sj).symm.trans e
  have real := congrArg ENNReal.toReal eq
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat] at real
  rwa [← pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2) |>.injective real]

theorem haar_imageSize_four : 517 / 1000 < haar.real {x | imageSize x = 4} := by
  have h := haar_imageSize_mass 2
  norm_num at h
  rw [h]
  exact haar_rows.four_mass

theorem haar_imageSize_support (k : ℕ) :
    0 < haar.real {x | imageSize x = 2^k} ↔ 2 ≤ k := by
  rw [haar_imageSize_mass,haar_rows.exact_support]

end
end Laver.Dynamics.Words
