import SmallStep

/-! Two exact hits forced by the third entry of row thirteen. -/
namespace Laver.Dynamics.Diagonal
open Words Gamma11

private theorem three_hit : act 5 3 2 = 4 := by
  have seven : act 5 7 1 = 4 := by
    apply midpoint_action (j := 0) (u := 3) (by decide) (by decide) (by decide)
    rw [Nat.pow_zero,table_one]
  have guard : table 5 (4+2^2-1) (2^2) = 0 := by
    rw [← at_least (Nat.le_refl _)]
    change 5 ≤ act 5 7 2
    have := act_strict (by omega : act 5 7 1 < 5) (by decide : 1 < 2)
    omega
  have four : act 5 4 3 = 4 :=
    (insertion_action (p := 2) (s := 2) ⟨1,rfl⟩ (by decide) (by decide)
      (V := 4) (by decide) guard 1).trans seven
  have three : act 5 3 1 = 3 := by
    apply midpoint_action (j := 0) (u := 2) (by decide) (by decide) (by decide)
    rw [Nat.pow_zero,table_one]
  have one : act 5 1 1 = 2 := by
    apply midpoint_action (j := 0) (u := 1) (by decide) (by decide) (by decide)
    rw [Nat.pow_zero,table_one]
  have h := act_intertwine 5 3 1 1
  rw [table_one,three,one] at h
  exact h.symm.trans four

theorem thirteen_hits {t : Nat} (room : 257 ≤ t) (prod : table 257 13 3 = 65534) :
    act t 13 0 = 1 ∧ act t 13 1 = 4 ∧ act t 13 4 = 256 ∧ act t 14 16 = 256 := by
  have first : act 5 13 0 = 1 := by
    rw [act,Nat.pow_zero,table_one,v_mod]
    exact valuation_run (t := 4) (u := 1) (by decide) (by decide)
  have second : act 5 13 1 = 4 := by
    apply midpoint_action (j := 0) (u := 1) (by decide) (by decide) (by decide)
    rw [Nat.pow_zero,table_one]
  have one : act 257 1 1 = 2 := by
    apply persist (c := 5) (by decide) (by decide)
    apply midpoint_action (j := 0) (u := 1) (by decide) (by decide) (by decide)
    rw [Nat.pow_zero,table_one]
  have second := persist (m := 257) (by decide) (by decide) second
  have col {m : Nat} (fit : 4 ≤ m) (a : Nat) (h : a < 15) : table m a 1 = a+1 := by
    rw [table_one]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : a+1 < 2^4)
      (Nat.pow_le_pow_right (by decide) fit))
  have two : act 257 1 2 = 4 := by
    have h := act_intertwine 257 1 1 1
    rw [col (m := 257) (by decide) 1 (by decide),one] at h
    exact h.symm.trans (scaling 0 (d := 2) rfl (by decide) (by decide))
  have third : act 257 13 2 = 16 := by
    have h := act_intertwine 257 13 1 1
    rw [col (m := 257) (by decide) 13 (by decide),one,second] at h
    exact h.symm.trans (scaling 1 (d := 4) rfl (by decide) (by decide))
  have fourth : act 257 13 4 = 256 := by
    have h := act_intertwine 257 13 3 2
    rw [prod,third,persist (by decide) (by decide) three_hit] at h
    exact h.symm.trans (scaling 2 (d := 16) rfl (by decide) (by decide))
  have last := act_intertwine 257 13 1 2
  rw [col (m := 257) (by decide) 13 (by decide),third,two,fourth] at last
  exact ⟨persist (by decide) (by omega) first,persist (by decide) room second,
    persist (by decide) room fourth,persist (by decide) room last⟩

end Laver.Dynamics.Diagonal
