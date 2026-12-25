import FiniteTail

/-! State the coupling estimate in the original row numbering. -/
namespace Laver.Dynamics.Words
open Gamma11.Backward

variable {n m : Nat}

/-- Change at some level in [n,m], tested on the same row index at every level. -/
def Moves (n m a : Nat) : Prop :=
  ∃ j, n ≤ j ∧ j ≤ m ∧ rowPeriod j a ≠ rowPeriod n a

theorem reverse_count (p : Nat → Prop) (N : Nat) :
    count (fun i ↦ p (N-1-i)) N = count p N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Nat.succ_sub_one, count.eq_2 p N]
    conv => lhs; rw [Nat.add_comm N 1, split_count]
    have aux : (fun i ↦ p (N-(1+i))) = (fun i ↦ p (N-1-i)) := by
      funext i; rw [Nat.sub_sub]
    rw [aux, ih, count, count.eq_1, Nat.sub_zero, Nat.zero_add, Nat.add_comm]

theorem reverse_period {w : Nat} (fit : w < 2^m) (hi : n ≤ m) :
    rowPeriod n (2^m-1-w) = 2^(ell (w%2^n)) := by
  have low := Nat.mod_lt w (Nat.two_pow_pos n)
  have e (l t : Nat) (h : t < 2^l) : neg l (t+1) = 2^l-1-t := by
    by_cases he : t+1 = 2^l
    · rw [he, (neg_eq_zero_iff _ _).mpr (Nat.mod_self _)]
      omega
    rw [neg_small (Nat.zero_lt_succ _) (by omega : t+1 < 2^l)]
    omega
  have eq : (2^m-1-w)%2^n = 2^n-1-w%2^n := by
    rw [← e _ _ fit, neg_project hi, ← e _ _ low]
    simp only [neg, Nat.mod_add_mod]
  rw [← actual low, ← eq]
  simp only [rowPeriod, table, Nat.mod_mod]

theorem moves_iff {w : Nat} (fit : w < 2^m) (le : n ≤ m) :
    Moves n m (2^m-1-w) ↔ Change n w := by
  have inj {i j : Nat} (h : 2^i = 2^j) : i = j :=
    Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq h))
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq h.symm))
  constructor
  · rintro ⟨j,lo,hi,ne⟩
    rw [reverse_period fit hi, reverse_period fit le] at ne
    apply later lo
    unfold Change
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 lo)]
    exact fun h ↦ ne (congrArg (fun k ↦ 2^k) h)
  · intro h
    refine ⟨m,le,Nat.le_refl _,?_⟩
    rw [reverse_period fit (Nat.le_refl _), reverse_period fit le, Nat.mod_eq_of_lt fit]
    exact fun eq ↦ h (inj eq)

theorem moves_count (le : n ≤ m) : count (Moves n m) (2^m) = changes n m := by
  rw [← reverse_count]
  exact Nat.le_antisymm (mono (fun _ fit ↦ (moves_iff fit le).mp))
    (mono (fun _ fit ↦ (moves_iff fit le).mpr))

theorem row_tail (large : 256 ≤ n) (le : n ≤ m) :
    count (Moves n m) (2^m) * 2^(n/36) ≤ 2^m := by
  rw [moves_count le]
  exact finite_tail large le

private theorem first_jump {d : Nat} (hd : d = 256) :
    changes d (d*d) * 10^9 ≤ 104 * 2^(d*d) := by
  have seed : (bad d + 2)*10^9 ≤ 104 * 2^d := by
    rw [hd, Nat.add_mul]
    have := bad_256
    omega
  have h := jump_count 3 (d := d) hd
  apply Nat.le_trans (Nat.mul_le_mul_right _ h)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ seed)
  have le := Nat.le_mul_of_pos_right d (by omega : 0 < d)
  rw [Nat.mul_left_comm, ← Nat.pow_add, Nat.sub_add_cancel le]
  exact Nat.le_refl _

set_option exponentiation.threshold 65536 in
private theorem two_jumps {k : Nat} (hk : k = 65536) (le : 256 ≤ m) :
    changes 256 m * 10^10 ≤ 1041 * 2^m := by
  have jump : changes 256 k * 10^10 ≤ 1040 * 2^k := by
    have base := Eq.subst (motive := fun t ↦ changes 256 t * 10^9 ≤ 104 * 2^t)
      (show 256*256 = k by omega) (first_jump rfl)
    rw [show 10^10 = 10^9*10 by decide, ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right 10 base)
    rw [Nat.mul_right_comm]
    exact Nat.le_refl _
  by_cases short : m ≤ k
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (k-m))
    rw [← Nat.mul_assoc, Nat.mul_left_comm _ 1041, ← Nat.pow_add, Nat.sub_add_cancel short]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (lift_changes le short))
      (Nat.le_trans jump (Nat.mul_le_mul_right _ (by decide)))
  have le' : k ≤ m := by omega
  have tail := square_tail 4 (d := k) hk (by omega) le'
  have last : changes k m * 10^10 ≤ 2^m :=
    Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 10^10 ≤ 2^34))
      (tail.weaken (by omega))
  have first := Nat.mul_le_mul_left (2^(m-k)) jump
  rw [Nat.mul_left_comm _ 1040, ← Nat.pow_add, Nat.sub_add_cancel le', ← Nat.mul_assoc] at first
  apply Nat.le_trans (Nat.mul_le_mul_right _ (split_changes (by omega : 256 ≤ k) le'))
  rw [Nat.add_mul, show 1041 = Nat.succ 1040 from rfl, Nat.succ_mul]
  exact Nat.add_le_add first last

theorem row_tail_fine (le : 256 ≤ m) :
    count (Moves 256 m) (2^m) * 10^10 ≤ 1041 * 2^m := by
  rw [moves_count le]
  exact two_jumps rfl le

/-- Reserve 104 parts in a billion for the first jump and one more for the rest. -/
theorem row_tail_256 (le : 256 ≤ m) :
    count (Moves 256 m) (2^m) * 10^9 ≤ 105 * 2^m := by
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 10)
  rw [Nat.mul_assoc, Nat.mul_right_comm 105]
  exact Nat.le_trans (row_tail_fine le) (Nat.mul_le_mul_right _ (by decide))

end Laver.Dynamics.Words
