import Thirteen

/-! Four-bit carries through the penultimate column of row 14. -/
namespace Laver.Dynamics.Diagonal
open Words Gamma11

def shiftFour (k : Nat) : Nat :=
  4 * (if k%8 = 7 then 3 else if k%4 = 3 then 2 else if k%2 = 1 then 1 else 0)

def fourLabel (k i : Nat) : Nat := repeatBits 4 4 k + 2^shiftFour k*i

def FourGuards (t : Nat) : Prop :=
  ∀ k, 1 ≤ k → k ≤ 14 → ∀ i, 1 ≤ i → i ≤ (if k = 14 then 13 else 14) →
    table t (fourLabel k i) (2^4) = 0

private theorem fourDigits : ∀ k : Fin 14,
    let l := shiftFour k
    let H := repeatBits 4 4 k - (2^l-1)
    4 ∣ l ∧ l+4 ≤ 16 ∧ 2^(l+4) ∣ H ∧ H+2^(l+4) ≤ 2^16 ∧
    repeatBits 4 4 k = H+(2^l-1) ∧ repeatBits 4 4 (k.val+1) = H+2^l*15 := by
  decide +kernel

private theorem prefix_four {t : Nat} (room : 257 ≤ t) (guard : FourGuards t)
    (k : Nat) (top : k ≤ 14) : table t 14 k = repeatBits 4 4 k := by
  induction k with
  | zero => rw [table_col_zero,repeatBits_zero]
  | succ k ih =>
    by_cases first : k = 0
    · subst k
      rw [table_one,Nat.mod_eq_of_lt]
      · rfl
      exact Nat.lt_of_lt_of_le (by decide : 15 < 2^4) (Nat.pow_le_pow_right (by decide) (by omega))
    let l := shiftFour k
    let H := repeatBits 4 4 k - (2^l-1)
    obtain ⟨mult,span,div,fit,old,next⟩ := fourDigits ⟨k,top⟩
    have fill := low_fill_at (H := H) (l := l) (m := t) (w := 4)
      ⟨2,rfl⟩ mult (Nat.le_trans span (by omega)) div
      (Nat.le_trans fit (Nat.pow_le_pow_right (by decide) (by omega)))
    have bound (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 2^4-2) :
        table t (H+2^l*i+2^l-1) (2^4) = 0 := by
      have h := guard k (by omega) (by omega) i lo (by split <;> omega)
      have eq : repeatBits 4 4 k = H+(2^l-1) := old
      change table t (repeatBits 4 4 k + 2^l*i) (2^4) = 0 at h
      rw [eq,show H+(2^l-1)+2^l*i = H+2^l*i+2^l-1 by have := Nat.two_pow_pos l; omega] at h
      exact h
    have step := fill bound 15 (by decide) (by decide)
    rw [table_step,ih (by omega)]
    exact (congrArg (fun a ↦ table t a 15) old).trans (step.trans next.symm)

theorem four_carries {t : Nat} (room : 257 ≤ t) (guard : FourGuards t) :
    table t 14 14 = 65520 ∧ table t 65520 14 = 65534 := by
  have size := Nat.pow_le_pow_right (by decide : 0 < 2) (show 16 ≤ t by omega)
  have last (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 14) : table t 65520 i = 65520+i := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases first : i = 0
      · subst i
        rw [table_one,Nat.mod_eq_of_lt (by omega)]
      have h : table t (65520+i) (2^4) = 0 := by
        have h := guard 14 (by decide) (by decide) i (by omega) (by simp; omega)
        simpa only [fourLabel,show repeatBits 4 4 14 = 65520 by rfl,
          show shiftFour 14 = 0 by rfl,Nat.pow_zero,Nat.one_mul] using h
      have per := Nat.dvd_trans ((zero_iff ..).mp h) (by decide : 2^4 ∣ 65520)
      rw [table_step,ih (by omega) (by omega),skip_period per,table_one,
        Nat.mod_eq_of_lt (by omega),Nat.add_assoc]
  exact ⟨prefix_four room guard 14 (by decide),last 14 (by decide) (by decide)⟩

end Laver.Dynamics.Diagonal
