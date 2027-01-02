import LastShift
import LongRank

/-! A mixed digit at positive offset. Restoration leaves just one possible
offset and a zero lower remainder. -/
namespace Laver.Dynamics.Diagonal
open Words Gamma11 Gamma11.Backward LaverLowerBounds
open LaverLowerBounds.FiniteTable hiding act act_le act_mono

variable {t s : Nat}

theorem last_offset (room : 257 ≤ t) (cap : t ≤ 256^256) (prod : table 257 13 3 = 65534)
    (mult : 16 ∣ s) (ds : 16 ≤ s) (span : s+16 ≤ 256) (a y : Nat)
    (lo : 1 ≤ y) (hi : y ≤ 65534) (word : a%2^(s+16) = 2^s*y+(2^s-1)) :
    table t a (2^16) = 0 := by
  rw [← tables_agree,← le_act_iff tables _ _ _ _ (Nat.le_refl _)]
  apply shifted_digit_bound ⟨4,rfl⟩ mult (by decide) (by omega) ds (by omega)
    (by omega) (double_width_bridges 2 t (by omega)) _ a y lo hi word
  intro r z low high sig hit
  rw [action_agree] at hit ⊢
  rw [← sig] at hit
  exact Nat.le_of_eq (long_jump room cap prod z (by omega) (by omega) hit).symm

theorem last_mixed (room : 257 ≤ t) (cap : t ≤ 256^256) (prod : table 257 13 3 = 65534)
    (period : table t (2^240-1) (2^32) = 0)
    (steps : ∀ y, 1 ≤ y → y < 65534 → table 256 y (2^15) = 0 ∨ SmallStep y)
    {x : Nat} (fit : x < 2^256-3) (mult : 16 ∣ s) (ds : 16 ≤ s) (span : s+16 ≤ 256)
    (low : 1 ≤ x/2^s%2^16) (high : x/2^s%2^16 ≤ 65534) :
    table t x (2^255) = 0 ∨ Strict t 256 x := by
  have p := Nat.two_pow_pos s
  have word : fillLow x s % 2^(s+16) = 2^s*(x/2^s%2^16)+(2^s-1) := by
    have small := Nat.mod_lt (x/2^s) (Nat.two_pow_pos 16)
    have lt := Nat.mul_le_mul_left (2^s) (show x/2^s%2^16+1 ≤ 2^16 from small)
    rw [Nat.mul_succ, ← Nat.pow_add] at lt
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right s 16)
    rw [fillLow, Nat.add_mod, Nat.pow_add, Nat.mul_mod_mul_left, ← Nat.pow_add,
      Nat.mod_eq_of_lt (by omega : 2^s-1 < 2^(s+16)), Nat.mod_eq_of_lt (by omega)]
  have hit := last_offset room cap prod mult ds span _ _ low high word
  rw [← tables_agree, ← le_act_iff tables _ _ _ _ (Nat.le_refl _)] at hit
  have restore := restore_tail_periods finite_restoration s 16 (by omega)
    ⟨16, ⟨4,rfl⟩, Nat.le_refl _, mult⟩ (Nat.le_antisymm (FiniteTable.act_le ..) hit)
  by_cases short : s+16 < 256
  · left
    rw [← at_least (Nat.le_refl _),← action_agree]
    exact Nat.le_trans (Nat.le_of_eq restore.1.symm)
      (FiniteTable.act_mono tables t x (by omega))
  by_cases nz : x%2^s ≠ 0
  · left
    rw [← at_least (Nat.le_refl _),← action_agree]
    exact Nat.le_trans (Nat.le_of_eq (restore.2 nz).symm)
      (FiniteTable.act_mono tables t x (by omega))
  have eq : s = 240 := by omega
  subst s
  rw [Nat.mod_eq_of_lt (by omega : x/2^240 < 2^16)] at low high
  let y := x/2^240
  have eq : x = 2^240*y := by unfold y; omega
  rw [eq]
  apply last_shift (y := y) room low high _ period
  · by_cases last : y = 65534
    · left
      rw [last,← at_least (by decide : 32 ≤ 257)]
      have := scaling 2 (d := 16) rfl (by decide : 256 < 257) (by decide : 2 ≤ 16)
      exact Nat.le_trans (Nat.le_of_eq this.symm) (act_mono (by decide))
    rcases steps y low (by unfold y at *; omega) with slack | step
    · left; rw [← project (by decide : 32 ≤ 256),slack,Nat.zero_mod]
    exact Or.inr step
  · intro u pos top
    apply last_offset room cap prod (by decide : 16 ∣ 240) (by decide) (by decide) _ u pos top
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

end Laver.Dynamics.Diagonal
