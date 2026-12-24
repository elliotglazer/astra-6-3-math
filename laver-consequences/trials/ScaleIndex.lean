import Consequences.Scaling

/-! Square-scale selection and the numerical length estimate for Theorem 14. -/

namespace LTF.GROWTH.LocalTrial.Long

open Consequences Consequences.Rows Consequences.Lines

def scale (m : Nat) := 2 ^ (2 ^ m)
def index (m : Nat) := 2 ^ (m - 1)

structure Selected (b k m : Nat) : Prop where
  large : 32 ≤ scale m
  above : b ≤ scale m
  fits : scale m * b + 1 < k
  last : k < scale m * scale m * b + 2

theorem scale_eq {m : Nat} (h : 32 ≤ scale m) : scale m = 4 ^ index m := by
  cases m with
  | zero => exact absurd h (by decide)
  | succ m =>
    unfold scale index
    rw [Nat.succ_sub_one, Nat.pow_succ, Nat.mul_comm, Nat.pow_mul]

private theorem scale_gt (m : Nat) : m < scale m :=
  Nat.lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self

theorem startScale (b : Nat) : ∃ m, 32 ≤ scale m ∧ b < scale m := by
  have := scale_gt (b + 32)
  exact ⟨b + 32, by omega, by omega⟩

theorem select {b k m₀ : Nat} (pos : 0 < b) (big : 32 ≤ scale m₀)
    (more : b ≤ scale m₀) (low : scale m₀ * b + 2 ≤ k) : ∃ m, Selected b k m := by
  have high : ∃ n, m₀ ≤ n ∧ k < scale n * b + 2 := by
    have := scale_gt (m₀ + k)
    have := Nat.le_mul_of_pos_right (scale (m₀ + k)) pos
    exact ⟨m₀ + k, by omega, by omega⟩
  obtain ⟨n, ⟨lo, hi⟩, first⟩ := Consequences.least high
  have ne : n ≠ m₀ := by intro e; subst n; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have ge : scale m₀ ≤ scale m :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨m, Nat.le_trans big ge, Nat.le_trans more ge, ?_, ?_⟩
  · apply Nat.lt_of_not_ge
    intro h
    have := first m ⟨by omega, by omega⟩
    omega
  · have sq : scale (m + 1) = scale m * scale m := by
      unfold scale
      rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_two]
    rw [sq] at hi
    exact hi

private theorem later (d i j : Nat) (le : i ≤ j) : endpoint f d i ≤ endpoint f d j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases e : i = j + 1
    · exact e ▸ Nat.le_refl _
    rw [endpoint]
    exact Nat.le_trans (ih (by omega)) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

private theorem lengthBound (n : Nat) : (4 ^ (n + 2)) ^ 3 + 8 ≤ Orbit.length (n + 2) := by
  induction n with
  | zero =>
    rw [Orbit.length, grow]
    change _ ≤ endpoint f 8 (2 ^ 8)
    apply Nat.le_trans _ (later 8 2 _ (by decide))
    have lower (x : Nat) (hx : 2 ≤ x) : x * 2 ^ 2 ≤ f x :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hx)
    rw [endpoint]
    apply Nat.le_trans _ (lower _ (by decide))
    decide
  | succ n ih =>
    let d := Orbit.length (n + 2)
    have hd : 6 ≤ d := by unfold d; omega
    have step : d * 64 ≤ grow d := by
      apply Nat.le_trans _ (later d 1 (2 ^ d) (Nat.pow_pos (by decide)))
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
    change (4 ^ ((n + 2) + 1)) ^ 3 + 8 ≤ grow d
    rw [Nat.pow_succ 4 (n + 2), Nat.mul_pow]
    apply Nat.le_trans _ step
    unfold d
    omega

theorem selectedLength {b k m : Nat} (a : Selected b k m) :
    k ≤ Consequences.Rows.Orbit.length (index m) := by
  have eq := scale_eq a.large
  have ge : 2 ≤ index m := by
    apply Nat.le_of_not_gt
    intro h
    have bound : 4 ^ index m ≤ 4 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
    have := a.large
    omega
  have len := lengthBound (index m - 2)
  rw [Nat.sub_add_cancel ge, ← eq] at len
  have h := Nat.mul_le_mul_left (scale m * scale m) a.above
  rw [← Nat.pow_two, ← Nat.pow_succ, Nat.pow_two] at h
  change scale m * scale m * b ≤ scale m ^ 3 at h
  have := a.last
  omega

end LTF.GROWTH.LocalTrial.Long

#print axioms LTF.GROWTH.LocalTrial.Long.select
#print axioms LTF.GROWTH.LocalTrial.Long.selectedLength
