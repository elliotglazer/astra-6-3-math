import Survival
import Sixteen

/-! Least successful times, including divergence as the level tends to infinity. -/
namespace Laver.Dynamics.Braid

theorem scale_exists (s : Nat) : ∃ d, R s 1 d = 0 ∧ ∀ i, R s 1 i = 0 → d ≤ i :=
  least ⟨s, Classical.byContradiction (fun h => Nat.lt_irrefl s (R_long h))⟩

noncomputable def scale (s : Nat) := Classical.choose (scale_exists s)

theorem scale_spec (s : Nat) : R s 1 (scale s) = 0 ∧ ∀ i, R s 1 i = 0 → scale s ≤ i :=
  Classical.choose_spec (scale_exists s)

/-- q iterated d times exceeds the level, including a missing iterate. -/
theorem beyond (s d : Nat) : R s 1 d = 0 ↔ ∀ k, Threshold d k → s < k := by
  constructor
  · intro h k hit
    exact Nat.lt_of_not_ge (fun le => (threshold_test hit s).mpr le h)
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨k,hit,le⟩ := threshold_exists_iff.mp hn
    exact Nat.not_lt_of_ge le (h k hit)

theorem time_exists (s n : Nat) :
    ∃ t, Done s (n+2) t ∧ ∀ j, Done s (n+2) j → t ≤ j :=
  least ⟨scale s, upper n _ (scale_spec s).1⟩

/-- Width is n+2, so tau s 0 is the time for two strands. -/
noncomputable def tau (s n : Nat) := Classical.choose (time_exists s n)

theorem tau_spec (s n : Nat) :
    Done s (n+2) (tau s n) ∧ ∀ j, Done s (n+2) j → tau s n ≤ j :=
  Classical.choose_spec (time_exists s n)

theorem full_twists {s : Nat} (hs : 0 < s) (n : Nat) :
    (scale s + 2)/2 ≤ tau s n ∧ tau s n = tau s 0 ∧ tau s n ≤ scale s := by
  have e : ∀ t, Done s (n+2) t ↔ Done s (0+2) t := fun t =>
    (width_independent ..).trans (width_independent ..).symm
  have h := (scale_spec s).2 _ (lower n _ (tau_spec s n).1)
  have hh : scale s ≠ 0 := fun eq => (R_start s).mpr hs (eq ▸ (scale_spec s).1)
  exact ⟨by omega, Nat.le_antisymm ((tau_spec s n).2 _ ((e _).mpr (tau_spec s 0).1))
    ((tau_spec s 0).2 _ ((e _).mp (tau_spec s n).1)),
    (tau_spec s n).2 _ (upper n _ (scale_spec s).1)⟩

theorem divergence_iff_LT (n : Nat) :
    (∀ k, ∃ m, ∀ s, m ≤ s → k < tau s n) ↔ LT := by
  constructor
  · intro h k
    obtain ⟨m,hm⟩ := h k
    have hi := hm m (Nat.le_refl _)
    exact ⟨m,R_period (show R m 1 k ≠ 0 from fun hz =>
      Nat.not_lt_of_ge ((tau_spec m n).2 _ (upper n k hz)) hi)⟩
  · intro h k
    obtain ⟨m,hm,hn⟩ := LT_orbit h (2*k)
    refine ⟨m,fun s hs => ?_⟩
    have high : 2*k < scale s := by
      apply Nat.lt_of_not_ge
      intro le
      apply R_nonzero_mono hs hn
      generalize 2*k = i at le ⊢
      induction le with
      | refl => exact (scale_spec s).1
      | step _ ih => rw [R, ih, table_col_zero]
    have := (full_twists (Nat.lt_of_lt_of_le hm hs) n).1
    omega

theorem four_twists {s : Nat} (h : period s < 2^5) (n : Nat) : Done s (n+2) 4 := by
  apply upper
  rw [R_down]
  rw [(f_spec s).2] at h
  have le : f s ≤ 4 := by have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h; omega
  exact Classical.byContradiction (fun hn => R_nonzero_mono le hn level_four)

end Laver.Dynamics.Braid
