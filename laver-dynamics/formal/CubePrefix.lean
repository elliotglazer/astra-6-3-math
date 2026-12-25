import Amplify
import LowFill

namespace Laver.Dynamics.Diagonal
open Words Gamma11 Gamma11.Backward
open LaverLowerBounds.FiniteTable hiding act act_le act_mono

theorem cube_prefix {n : Nat} (e : Nat) (hn : n = 2^(2^e))
    (guard : ∀ a, 0 < a % 2^n → a % 2^n ≤ 2^n-2 → 2^n ≤ a % 2^(n*n) →
      table (n*n*n) a (2^n) = 0)
    (x : Nat) (fit : x < 2^n) : table (n*n*n) (2^n-2) x = repeatBits n n x := by
  have width : 2 ≤ n := hn ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.two_pow_pos e)
  have large := Nat.mul_le_mul_left n width
  have bigger := Nat.mul_le_mul_left (n*n) width
  rw [Nat.mul_two] at large bigger
  have room : n*n < n*n*n := by omega
  have bridges : AllUpperBridges n := hn.symm ▸ double_width_bridges e
  have two : 2 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n)
  induction x with
  | zero => rw [repeatBits_zero, zero_iff]; exact Nat.dvd_zero _
  | succ y ih =>
    have base : 2^n-2+1 = 2^n-1 := by omega
    by_cases first : y = 0
    · subst y
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ n*n*n)
      rw [repeatBits_one _ _ (by omega), table_one, base, Nat.mod_eq_of_lt (by omega)]
    rw [table_step, ih (by omega), base]
    by_cases even : y%2 = 0
    · let A := repeatBits n n y
      have digits : 2^n ∣ A ∧ repeatBits n n (y+1) = A+(2^n-1) := by
        unfold A
        cases n with
        | zero => omega
        | succ k =>
          simp only [repeatBits, ite_eq_left even, ite_eq_right (show (y+1)%2 ≠ 0 by omega),
            show (y+1)/2 = y/2 by omega, Nat.zero_add]
          exact ⟨Nat.dvd_mul_right .., Nat.add_comm ..⟩
      have pos : 0 < A := repeatBits_pos (by omega) (by omega) (by omega)
      have small : A < 2^(n*n) := repeatBits_lt n n y
      have lower := Nat.le_of_dvd pos digits.1
      have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt small)
        (Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega : n ≤ n*n)) digits.1)
      have full := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt room)
      have fill := low_fill (m := n*n*n) (H := A) (l := 0) (w := n) ⟨_,hn⟩
        (Nat.dvd_zero _) (by omega) (by simpa using digits.1) (by rw [Nat.zero_add]; omega)
      simp only [Nat.pow_zero, Nat.one_mul, Nat.sub_self, Nat.add_zero,
        Nat.add_sub_cancel] at fill
      rw [digits.2]
      apply fill
      intro i i1 i2
      have low : (A+i)%2^n = i := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd digits.1, Nat.zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega)]
      apply guard
      · omega
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have sq : n*n = 2^(2^(e+1)) := by rw [hn,Nat.pow_succ 2 e,Nat.mul_two,Nat.pow_add]
      rw [← tables_agree]
      exact even_stretched_step ⟨_,hn⟩ width (Nat.le_of_lt room) (bridges _ (by omega))
        (fun r z lo hi sig _ ↦ mixed_cap (z := z) (e+1) sq (by omega) room
          (Nat.mul_le_mul_left _ (by omega)) (by omega) (by omega)) even fit

end Laver.Dynamics.Diagonal
