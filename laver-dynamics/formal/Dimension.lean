import JumpCover
import Moments
import Mathlib.Topology.MetricSpace.HausdorffDimension

open MeasureTheory MeasureTheory.Measure Set PadicInt Filter Metric
open scoped Topology ENNReal NNReal

namespace Laver.Dynamics.Words
noncomputable section
local instance : MeasurableSpace ℤ_[2] := borel _
local instance : BorelSpace ℤ_[2] := ⟨rfl⟩

/-! Hausdorff covers by 2-adic residue classes. -/

private def cylinder (n i : ℕ) := {x | residue n x = i}

private theorem cyl_diam (n i : ℕ) :
    ediam (cylinder n i) ≤ ENNReal.ofReal (((2 : ℝ)⁻¹)^n) := by
  apply ediam_le
  intro x hx y hy
  have eq := ZMod.val_injective (2^n)
    (show residue n x = residue n y from Eq.trans hx (Eq.symm hy))
  rw [edist_dist, dist_eq_norm]
  apply ENNReal.ofReal_le_ofReal
  have h : ‖x - y‖ ≤ ((2:ℕ):ℝ)^(-(n:ℤ)) := by
    rw [norm_le_pow_iff_mem_span_pow, ← ker_toZModPow, RingHom.mem_ker,
      map_sub, sub_eq_zero]
    exact eq
  simpa [inv_pow] using h

private theorem cyl_cost (s : ℝ≥0) (n : ℕ) (A : Finset ℕ)
    (h : A.card ^ 12 ≤ (2^n)^11) :
    (∑' i : A, ediam (cylinder n i) ^ (s : ℝ)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (11/12 - (s : ℝ))) ^ n := by
  have countBound : (A.card : ℝ) ≤ ((2 : ℝ) ^ (11/12 : ℝ)) ^ n := by
    apply le_of_pow_le_pow_left₀ (n := 12) (by decide) (by positivity)
    rw [← pow_mul, mul_comm n, pow_mul, ← Real.rpow_mul_natCast (by norm_num),
      show (11/12 : ℝ) * (↑(12:ℕ)) = ↑(11:ℕ) by norm_num, Real.rpow_natCast,
      ← pow_mul, mul_comm, pow_mul]
    exact_mod_cast h
  refine (tsum_le_tsum fun i : A ↦
    ENNReal.rpow_le_rpow (cyl_diam n i) s.2).trans ?_
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) s.2, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [sub_eq_add_neg, Real.rpow_add (by norm_num), mul_pow, Real.rpow_neg (by norm_num),
    ← Real.inv_rpow (by norm_num), ← Real.rpow_mul_natCast (by positivity) (s : ℝ),
    mul_comm (s : ℝ),
    Real.rpow_natCast_mul (by positivity)]
  exact mul_le_mul_of_nonneg_right countBound (by positivity)

private def recurrent (w : ℕ → ℕ) (A : ℕ → Finset ℕ) :=
  {x | ∀ n, ∃ d ≥ n, residue (w d) x ∈ A d}

/- Each tail covers the recurrent set. For s > 11/12 their costs have a common
   geometric majorant, so the Hausdorff measure is finite. -/
private theorem recurrent_dim (w : ℕ → ℕ) (hw : ∀ d, d ≤ w d)
    (A : ℕ → Finset ℕ) (ha : ∀ d, (A d).card ^ 12 ≤ (2 ^ w d)^11) :
    dimH (recurrent w A) ≤ 11/12 := by
  apply dimH_le
  intro s hs
  by_contra! h
  have gt : (11/12 : ℝ) < (s : ℝ) := by
    have h' : (11/12 : ℝ≥0) < s := by
      apply ENNReal.coe_lt_coe.mp
      simpa [ENNReal.coe_div (by norm_num : (12:ℝ≥0) ≠ 0)] using h
    exact_mod_cast h'
  let q := ENNReal.ofReal ((2 : ℝ) ^ (11/12 - (s : ℝ)))
  have hq : q < 1 := ENNReal.ofReal_lt_one.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr gt))
  let t (n : ℕ) (p : Σ m : ℕ, ↥(A (n+m))) := cylinder (w (n+p.1)) p.2
  have hr : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((2 : ℝ)⁻¹)^n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num))
  have bound := hausdorffMeasure_le_liminf_tsum (s : ℝ) (recurrent w A) _ hr t
  have cover (n : ℕ) : recurrent w A ⊆ ⋃ p, t n p := by
    intro x hx
    obtain ⟨d, hn, hd⟩ := hx n
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact mem_iUnion.mpr ⟨⟨m, ⟨_, hd⟩⟩, rfl⟩
  have small (n : ℕ) (p : Σ m : ℕ, ↥(A (n+m))) :
      ediam (t n p) ≤ ENNReal.ofReal (((2 : ℝ)⁻¹)^n) := by
    refine (cyl_diam _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      ((Nat.le_add_right n p.1).trans (hw _))
  have b := bound (Eventually.of_forall small) (Eventually.of_forall cover)
  rw [hs] at b
  apply (not_le.mpr (show (∑' m : ℕ, q ^ m) < ∞ by
    rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
    exact tsub_pos_of_lt hq))
  refine b.trans (liminf_le_of_le (h := ?_))
  intro a he
  obtain ⟨n, hn⟩ := he.exists
  apply hn.trans
  unfold t
  rw [tsum_sigma (fun (m : ℕ) (i : A (n+m)) ↦ ediam (cylinder (w (n+m)) i) ^ (s : ℝ))]
  apply tsum_le_tsum
  intro m
  exact (cyl_cost s _ _ (ha (n+m))).trans
    (pow_le_pow_of_le_one bot_le hq.le ((Nat.le_add_left m n).trans (hw _)))

/-- Hausdorff dimension of the exceptional set of nonstabilizing rows. -/
theorem nonstabilizing_dim :
    dimH {x | ¬ ∃ m, ∀ j, m ≤ j →
      rowPeriod j (residue j x) = rowPeriod m (residue m x)} ≤ 11/12 := by
  obtain ⟨A, B, h, hc⟩ := jump_cover
  refine (dimH_mono (t := recurrent id A ∪ recurrent (fun d ↦ d+d) B) ?_).trans ?_
  · intro x hx
    by_cases ha : x ∈ recurrent id A
    · exact Or.inl ha
    change ¬ ∀ n, ∃ d ≥ n, residue d x ∈ A d at ha
    push Not at ha
    obtain ⟨k, hk⟩ := ha
    right
    intro n
    obtain ⟨d, hd, hd'⟩ := hc x hx (max k n)
    exact ⟨d, le_trans (le_max_right _ _) hd,
      hd'.resolve_left (hk d (le_trans (le_max_left _ _) hd))⟩
  · rw [dimH_union]
    exact max_le (recurrent_dim id (fun _ ↦ le_rfl) A (fun d ↦ (h d).1))
      (recurrent_dim _ (fun d ↦ Nat.le_add_right d d) B (fun d ↦ (h d).2))

/-- A stabilizing row identifies 0 and its eventual period. -/
theorem injective_dim :
    dimH {x | Function.Injective (rowOutput x)} ≤ 11/12 := by
  refine (dimH_mono ?_).trans nonstabilizing_dim
  intro x hx h
  obtain ⟨N, hN⟩ := h
  obtain ⟨k, _, hk⟩ := rowPeriod_power N (residue N x)
  have hs : x ∈ settles residue k := ⟨N, fun j le ↦ (hN j le).trans hk⟩
  have eq : ((2^k : ℕ) : ℤ_[2]) = 0 := by
    apply hx
    apply (rowOutput_eq_iff hs _ _).mpr
    rw [residue, residue, map_natCast, ZMod.val_natCast, Nat.mod_self, map_zero, ZMod.val_zero]
  exact (Nat.cast_ne_zero.mpr (Nat.two_pow_pos k).ne') eq

end
end Laver.Dynamics.Words
