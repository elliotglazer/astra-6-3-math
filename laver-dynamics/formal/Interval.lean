import Support
import SharpCount
import LastByte

/-! A two-sided estimate for the mass of period four. The upper count uses
the exponent of the upper 16 bits, grouped into zero, one or two, and larger. -/
open MeasureTheory
namespace Laver.Dynamics.Words


set_option exponentiation.threshold 300

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : ℕ → Ω → ℕ}

theorem UniformRows.interval_of_check (h : UniformRows μ a)
    (valid : Cert.all Cert.Twenty.data.check Cert.Twenty.data.size = true) :
    52851 / 100000 < μ.real (settles a 2) ∧ μ.real (settles a 2) < 529366 / 1000000 := by
  obtain ⟨ea,eb,ec⟩ := last_byte valid
  have low := (sharp_rows ea eb ec).1
  have hi := (sharp_rows ea eb ec).2
  constructor
  · have err := (UniformRows.event_error μ a {2} 256).trans h.level_256
    simp at err
    have freq (n : ℕ) : μ.real {x | rowPeriod n (a n x) = 4} =
        (fourRows n : ℝ) / (2:ℝ)^n := h.mass (fun w ↦ rowPeriod n w = 4) n
    rw [freq] at err
    have est : (52851014:ℝ) / 10^8 ≤ (fourRows 256 : ℝ) / (2:ℝ)^256 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have z := (Nat.cast_le (α := ℝ)).mpr low
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at z
      exact z
    linarith [(abs_le.mp err).2]
  · have upper : count (fun b ↦ table 32 b 4 = 0) (2^32) ≤ 2273609647 := by
      rw [← reverse_count]
      refine (mono ?_).trans hi
      intro w hw hz
      rw [zero_iff,actual hw,show 4 = 2^2 by rfl,Nat.pow_dvd_pow_iff_le_right
        (by decide)] at hz
      exact hz
    have sub : settles a 2 ⊆ {x | table 32 (a 32 x) 4 = 0} := by
      rintro x ⟨m,hm⟩
      let j := max 32 m
      have le : 32 ≤ j := le_max_left _ _
      have zero : table j (a j x) 4 = 0 :=
        (zero_iff ..).mpr (by rw [hm j (le_max_right _ _)]; exact Nat.dvd_refl _)
      change table 32 (a 32 x) 4 = 0
      rw [← h.reduce le, table_mod_left, ← project le, zero, Nat.zero_mod]
    refine lt_of_le_of_lt (measureReal_mono (μ := μ) sub) ?_
    rw [h.mass (fun b ↦ table 32 b 4 = 0)]
    have : (count (fun b ↦ table 32 b 4 = 0) (2^32):ℝ) ≤ 2273609647 := by exact_mod_cast upper
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right this (by positivity)) (by norm_num)

end Laver.Dynamics.Words
