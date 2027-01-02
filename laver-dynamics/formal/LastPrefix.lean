import SmallStep

/-! Proposition 14 through the last allowed column. -/
namespace Laver.Dynamics.Diagonal
open Words Gamma11 Gamma11.Backward
open LaverLowerBounds.FiniteTable hiding act act_le act_mono

private theorem even_digit16 {y : Nat} (even : y%2 = 0) :
    2^16 ∣ repeatBits 16 16 y ∧
      repeatBits 16 16 (y+1) = repeatBits 16 16 y + (2^16-1) := by
  have low := repeat_split 16 1 16 0 (y/2) (by decide) (by decide)
  have next := repeat_split 16 1 16 1 (y/2) (by decide) (by decide)
  rw [show 0+2^1*(y/2) = y by omega,repeatBits_zero,Nat.zero_add] at low
  rw [show 1+2^1*(y/2) = y+1 by omega,repeatBits_one _ _ (by decide)] at next
  rw [low,next]
  exact ⟨Nat.dvd_mul_right .., Nat.add_comm ..⟩

/-- Odd predecessors carry across at least sixteen bits. Even predecessors
need the bottom-digit bound only through the block starting at F(65532). -/
theorem last_prefix {t : Nat} (room : 257 ≤ t)
    (cross : ∀ z, 2 ≤ signature t z → signature t z < 256 →
      256 ≤ act t z (signature t z) → act t z 256 = t)
    (guard : ∀ y, 1 ≤ y → y ≤ 65532 → y%2 = 0 →
      ∀ i, 1 ≤ i → i ≤ 65534 → table t (repeatBits 16 16 y + i) (2^16) = 0)
    (x : Nat) (fit : x ≤ 65534) : table t 65534 x = repeatBits 16 16 x := by
  have full := Nat.pow_le_pow_right (by decide : 0 < 2) room
  induction x with
  | zero => rw [repeatBits_zero,table_col_zero]
  | succ y ih =>
    by_cases first : y = 0
    · subst y
      rw [repeatBits_one _ _ (by decide),table_one,Nat.mod_eq_of_lt (by omega)]
    rw [table_step,ih (by omega)]
    by_cases even : y%2 = 0
    · obtain ⟨div,next⟩ := even_digit16 even
      have small := repeatBits_lt 16 16 y
      have fill := low_fill (m := t) (H := repeatBits 16 16 y) (l := 0) (w := 16)
        ⟨4,rfl⟩ (Nat.dvd_zero _) (by omega) div (by omega)
      simp only [Nat.pow_zero, Nat.one_mul, Nat.sub_self, Nat.add_zero,
        Nat.add_sub_cancel] at fill
      rw [next]
      exact fill (guard y (by omega) (by omega) even)
    · rw [← tables_agree]
      refine even_stretched_step (n := 16) ⟨4,rfl⟩ (by decide) (by omega)
        (double_width_bridges 2 t (by omega)) ?_ even (by omega)
      intro r z lo hi sig hit
      rw [action_agree,← sig] at hit
      rw [action_agree]
      exact Nat.le_of_eq (cross z (by omega) (by omega) hit).symm

end Laver.Dynamics.Diagonal
