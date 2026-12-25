import RowTail

/-! The words with exponent below two have at most one set bit. -/
namespace Laver.Dynamics.Words

private theorem one_bit (n : Nat) : ell (2^n) = 1 := by
  simpa using run (s := n) (d := 1) (r := 1) ⟨0,rfl⟩ (Nat.one_dvd _) (Nat.le_refl _)

private theorem sparse {n w : Nat} (fit : w < 2^n) (low : ell w < 2) :
    w = 0 ∨ ∃ i < n, w = 2^i := by
  induction n generalizing w with
  | zero => left; omega
  | succ n ih =>
    have h := ih (Nat.mod_lt w (Nat.two_pow_pos n))
      (Nat.lt_of_le_of_lt (ell_prefix w n) low)
    by_cases lo : w < 2^n
    · rw [Nat.mod_eq_of_lt lo] at h
      rcases h with e|⟨i,lt,e⟩
      · exact .inl e
      exact .inr ⟨i,by omega,e⟩
    rw [Nat.pow_succ] at fit
    have eq : w = 2^n + w%2^n := by
      have e := Nat.mod_eq_sub_mod (Nat.le_of_not_gt lo)
      rw [Nat.mod_eq_of_lt (by omega : w-2^n < 2^n)] at e
      omega
    rcases h with e|⟨i,lt,e⟩
    · exact .inr ⟨n,by omega,by omega⟩
    have step := block (d := 1) (s := i) (X := 2^n) (y := 1)
      ⟨0,rfl⟩ (Nat.one_dvd _) (Nat.pow_dvd_pow _ lt) (by decide) (Nat.le_of_eq (one_bit n))
    rw [Nat.mul_one,one_bit] at step
    have two : T 1 1 1 = 2 := full 1 1
    rw [eq,e] at low
    omega

theorem small_periods (n k : Nat) (low : k < 2) :
    count (fun b ↦ rowPeriod n b = 2^k) (2^n) ≤ n+1 := by
  rw [← reverse_count]
  let p := fun w ↦ ell w < 2
  refine Nat.le_trans (mono (q := p) ?_) ?_
  · intro w hw he
    rw [actual hw,Nat.pow_right_inj (by decide : 1 < 2)] at he
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq he) low
  induction n with
  | zero => exact count_le p 1
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_two,split_count]
    refine Nat.add_le_add ih (Nat.le_trans (mono (q := fun w ↦ w = 0) ?_)
      (Nat.le_trans (single _ _) (by split <;> omega)))
    intro w hw he
    have fit : 2^n+w < 2^(n+1) := by rw [Nat.pow_succ]; omega
    rcases sparse fit he with h|⟨i,lt,e⟩
    · omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ n)
    omega

end Laver.Dynamics.Words
