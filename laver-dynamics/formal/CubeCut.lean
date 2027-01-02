import CubeJump

namespace Laver.Dynamics.Diagonal
open Words Gamma11 Gamma11.Backward LaverLowerBounds

theorem cube_cut {n a d i : Nat} (e : Nat) (hn : n = 2^(2^e)) (dy : IsDyadic d)
    (nd : n ≤ d) (fit : d+d ≤ n*n) (bg : 2^d ≤ a % 2^(d+d))
    (before : table d (a % 2^d) (2^i) = 0)
    (twice : table (d+d) (a % 2^d) (2^(i+i)) = 0) :
    table (d+d) a (2^i) = 0 ∨
      table (if d+d = n*n then n*n*n else d+d+d+d) a (2^(i+i)) = 0 := by
  by_cases full : a % 2^(d+d) = a % 2^d + (2^(d+d)-2^d)
  · exact Or.inl (dyad_full dy full before)
  right
  have pos : 0 < n := hn ▸ Nat.two_pow_pos _
  have dpos := Nat.lt_of_lt_of_le pos nd
  have width : 2 ≤ n := hn ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.two_pow_pos e)
  have size := Nat.mul_le_mul_left (n*n) width
  rw [Nat.mul_two] at size
  have room : d+d ≤ n*n*n := by omega
  let c := a - a % 2^d + 2^d - 1
  let b := a % 2^(d+d) - a % 2^d
  have small := Nat.mod_lt a (Nat.two_pow_pos d)
  have two : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) dpos
  have large := Nat.mod_lt a (Nat.two_pow_pos (d+d))
  have aligned : 2^d ∣ b := by
    have eq := Nat.mod_add_div (a % 2^(d+d)) (2^d)
    rw [Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 (Nat.le_add_right d d))] at eq
    exact ⟨a % 2^(d+d) / 2^d, by unfold b; omega⟩
  have gap := Nat.le_of_dvd (by unfold b; omega : 0 < 2^(d+d)-b)
    (Nat.dvd_sub (Nat.pow_dvd_pow 2 (Nat.le_add_right d d)) aligned)
  have upper : b + 2^d < 2^(d+d) := by unfold b at *; omega
  have residue : c % 2^(d+d) = b + 2^d - 1 := by
    have eq := Nat.mod_add_div a (2^(d+d))
    rw [show c = b + 2^d - 1 + 2^(d+d)*(a / 2^(d+d)) by unfold c b; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have low : d ≤ act (n*n*n) c 0 := by
    rw [← action_agree, FiniteTable.le_act_iff tables _ _ _ _ (by omega), tables_agree,
      Nat.pow_zero, table_one, ← Nat.mod_mod_of_dvd c.succ
        (Nat.pow_dvd_pow 2 (Nat.le_add_right d d))]
    change ((c+1) % 2^(d+d)) % 2^d = 0
    rw [← Nat.mod_add_mod, residue, Nat.sub_add_cancel (by omega),
      Nat.mod_eq_of_lt upper, Nat.add_mod_right, Nat.mod_eq_zero_of_dvd aligned]
  have high : act (n*n*n) c 0 < d+d := by
    apply Nat.lt_of_not_ge
    change ¬ d+d ≤ act (n*n*n) c 0
    rw [← action_agree, FiniteTable.le_act_iff tables _ _ _ _ room, tables_agree,
      Nat.pow_zero, table_one, ← Nat.mod_add_mod, residue, Nat.sub_add_cancel (by omega),
      Nat.mod_eq_of_lt upper]
    omega
  have hit := cube_jump e hn dy nd fit c low high (by rw [residue]; unfold b; omega)
  rw [← action_agree, FiniteTable.le_act_iff tables _ _ _ _ (by split <;> omega),
    tables_agree] at hit
  exact dyad_cut dy (by split <;> omega) hit twice

end Laver.Dynamics.Diagonal
