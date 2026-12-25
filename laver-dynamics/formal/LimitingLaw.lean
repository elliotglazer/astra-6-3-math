import Interval
import Dimension
import TwentyCheck

/-! G1. Combine the analytic estimates with the kernel-checked finite counts. -/
open MeasureTheory MeasureTheory.Measure Filter
open scoped Topology

namespace Laver.Dynamics.Words
/-- The empirical law, represented by a list of equally weighted exponents. -/
def exponents (n : ℕ) : List ℕ :=
  (List.range (2^n)).map fun i ↦ (rowPeriod n i).log2

def approximate (k : ℕ) : List ℕ := exponents (256+36*k)

theorem approximate_length (k : ℕ) : (approximate k).length = 2^(256+36*k) := by
  simp [approximate, exponents]

noncomputable section
local instance : MeasurableSpace ℤ_[2] := borel _
local instance : BorelSpace ℤ_[2] := ⟨rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : ℕ → Ω → ℕ}

theorem UniformRows.sharp_interval (h : UniformRows μ a) :
    52851 / 100000 < μ.real (settles a 2) ∧ μ.real (settles a 2) < 529366 / 1000000 :=
  h.interval_of_check Cert.Twenty.valid

theorem haar_imageSize_interval :
    52851 / 100000 < haar.real {x | imageSize x = 4} ∧
      haar.real {x | imageSize x = 4} < 529366 / 1000000 := by
  have h := haar_imageSize_mass 2
  norm_num at h
  rw [h]
  exact haar_rows.sharp_interval

/-- One finite table for any requested binary precision, uniformly over events. -/
theorem precision (k : ℕ) (s : Set ℕ) :
    let n := 256 + 36*k
    |(count (fun b ↦ ∃ j ∈ s, rowPeriod n b = 2^j) (2^n) : ℝ) / (2:ℝ)^n -
      haar.real (⋃ j ∈ s, settles residue j)| ≤ 1 / (2:ℝ)^k := by
  intro n
  rw [← haar_rows.mass]
  refine (UniformRows.event_error haar residue s n).trans
    ((haar_rows.row_tail_real (by unfold n; omega)).trans ?_)
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by unfold n; omega))

/-- Correctness of the executable list representation, for every subset of exponents. -/
theorem approximate_error (k : ℕ) (s : Set ℕ) [DecidablePred (· ∈ s)] :
    |(((approximate k).filter fun j ↦ decide (j ∈ s)).length : ℝ) / (approximate k).length -
      haar.real (⋃ j ∈ s, settles residue j)| ≤ 1 / (2:ℝ)^k := by
  have aux (n m : ℕ) :
      (((List.range m).map fun i ↦ (rowPeriod n i).log2).filter
        fun j ↦ decide (j ∈ s)).length =
      count (fun b ↦ ∃ j ∈ s, rowPeriod n b = 2^j) m := by
    induction m with
    | zero => simp [count]
    | succ m ih =>
      obtain ⟨e, _, he⟩ := rowPeriod_power n m
      rw [List.range_succ, List.map_append, List.filter_append, List.length_append,
        ih, count.eq_2]
      by_cases h : e ∈ s <;> simp [he, Nat.log2_two_pow, h]
  rw [approximate_length, approximate, exponents, aux, Nat.cast_pow, Nat.cast_ofNat]
  exact precision k s

/-- The limiting frequencies, their support and the geometric exceptional set. -/
theorem limiting_law_quantitative :
    (∀ᵐ x ∂haar, ∃ n, ∀ j, n ≤ j →
      rowPeriod j (residue j x) = rowPeriod n (residue n x)) ∧
    (∀ n ≥ 256, haar.real (ever residue n) ≤ 2 * (2:ℝ)^(-(n:ℝ)/36)) ∧
    haar.real (ever residue 256) < 105 / (10:ℝ)^9 ∧
    (∃ ω : ℕ → ℝ, HasSum ω 1 ∧
      (∀ k, Tendsto (fun n ↦ (count (fun b ↦ rowPeriod n b = 2^k) (2^n) : ℝ) / (2:ℝ)^n)
        atTop (𝓝 (ω k))) ∧
      (∀ k, 0 < ω k ↔ 2 ≤ k) ∧ 52851 / 100000 < ω 2 ∧ ω 2 < 529366 / 1000000) ∧
    dimH {x | Function.Injective (rowOutput x)} ≤ 11/12 :=
  ⟨haar_stabilizes, fun _ hn ↦ haar_tail hn, haar_rows.strict_256,
    ⟨fun k ↦ haar.real (settles residue k), haar_rows.mass_one, haar_rows.frequency_limit,
      haar_rows.exact_support, haar_rows.sharp_interval⟩, injective_dim⟩

end
end Laver.Dynamics.Words
