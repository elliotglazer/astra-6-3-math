import Transition

/-! F17. The action of a pure label at the boundaries of the repeated
digits suffices for transporting both slack and strict progress. -/
namespace Laver.Dynamics.Diagonal
open Gamma11 Words Gamma11.Backward

variable {d k i y e : Nat}

/-- The projection of the cubic repetition formula to k input bits. -/
theorem cube_at (j : Nat) (hd : d = 2^(2^j)) (fit : k ≤ d*d) (small : i < 2^k) :
    table (k*d) (2^d-2) i = repeatBits d k i := by
  have lt := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide : 0 < 2) fit)
  rw [← project (Nat.mul_le_mul_right d fit),cube_full j hd _ lt,repeat_trim _ fit small,
    Nat.mod_eq_of_lt (repeatBits_lt ..)]

theorem cube_period (j : Nat) (hd : d = 2^(2^j)) (fit : k ≤ d*d) (hk : 1 ≤ k) :
    rowPeriod (k*d) (2^d-2) = 2^k := by
  have pos : 0 < d := hd ▸ Nat.two_pow_pos _
  have room := Nat.mul_le_mul_right d fit
  have le := Nat.le_mul_of_pos_left d hk
  apply exact_period rfl pos _ (fun _ hi ↦ cube_at j hd fit hi)
  intro x hx
  rw [← action_agree,act_at_smaller_degree tables (Nat.le_succ_of_le room),
    action_agree,
    scaling j hd (Nat.lt_succ_of_le (Nat.le_mul_of_pos_right (d*d) pos)) (by omega : x ≤ d),
    Nat.mul_comm d x,
    Nat.min_eq_right (Nat.mul_le_mul_right _ (by omega))]

theorem cube_scale (j : Nat) (hd : d = 2^(2^j)) (fit : k ≤ d*d) (hk : 1 ≤ k) (i : Nat) :
    act (k*d) (2^d-2) i = min k i * d := by
  by_cases small : i < k
  · have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) small
    rw [Nat.min_eq_right (Nat.le_of_lt small), act, cube_at j hd fit lt,
      repeatBits_single _ _ _ small]
    exact valuation_run (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
      (hd ▸ Nat.two_pow_pos _)) (Nat.mul_le_mul_right d small)
  rw [Nat.min_eq_left (by omega)]
  apply Nat.le_antisymm (act_le ..)
  rw [at_least (Nat.le_refl _),zero_iff,cube_period j hd fit hk]
  exact Nat.pow_dvd_pow _ (by omega)

/-- At digit boundaries, left distributivity gives the action exactly,
including saturation. No interpolation between boundaries is required. -/
theorem repeat_action (j : Nat) (hd : d = 2^(2^j)) (fit : k ≤ d*d) (hk : 1 ≤ k)
    (y i : Nat) (le : i ≤ k) :
    act (k*d) (table (k*d) (2^d-2) y) (i*d) = act k y i * d := by
  have room := Nat.le_mul_of_pos_right k (hd ▸ Nat.two_pow_pos _ : 0 < d)
  have exactI := cube_scale j hd fit hk i
  rw [Nat.min_eq_right le] at exactI
  rw [← exactI,act_intertwine,cube_scale j hd fit hk,
    ← action_agree k y i,act_at_smaller_degree tables room,action_agree]

/-- A bound on the source rank gives a bound on the repeated rank. -/
theorem repeat_slack (j : Nat) (hd : d = 2^(2^j)) (fit : k ≤ d*d) (hk : 1 ≤ k)
    (le : i ≤ k) (small : y < 2^k) (hit : table k y (2^i) = 0) :
    table (k*d) (repeatBits d k y) (2^(i*d)) = 0 := by
  rw [← cube_at j hd fit small,← at_least (Nat.le_refl _),repeat_action j hd fit hk _ _ le]
  exact Nat.mul_le_mul_right _ ((at_least (Nat.le_refl _) ..).mpr hit)

theorem repeat_strict {a b : Nat} (j : Nat) (hd : d = 2^(2^j)) (fit : k ≤ d*d)
    (hk : 1 ≤ k) (lt : a < b) (hi : b < 2^k) :
    repeatBits d k a < repeatBits d k b := by
  have per := cube_period j hd fit hk
  rw [← cube_at j hd fit (Nat.lt_trans lt hi),← cube_at j hd fit hi]
  apply Nat.lt_of_le_of_ne (before (Nat.le_of_lt lt) (by rw [per]; exact hi))
  rw [row_kernel,per,Nat.mod_eq_of_lt (Nat.lt_trans lt hi),Nat.mod_eq_of_lt hi]
  exact Nat.ne_of_lt lt

theorem repeat_range (j : Nat) (hd : d = 2^(2^j)) (fit : k ≤ d*d) (hk : 1 ≤ k)
    (lo : 1 ≤ y) (hi : y ≤ 2^k-2) :
    1 ≤ repeatBits d k y ∧ repeatBits d k y ≤ 2^(k*d)-2 := by
  have high := repeat_strict j hd fit hk (by omega : y < 2^k-1) (by omega)
  rw [repeatBits_last] at high
  exact ⟨repeatBits_pos (hd ▸ Nat.two_pow_pos _) lo (by omega),by omega⟩

end Laver.Dynamics.Diagonal
