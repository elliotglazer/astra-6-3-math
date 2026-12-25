import CubeTerminal
import CubeDigits

/-! Lift the prefix on n input bits to the entire table on n² input bits.
The carry now takes place between blocks of width n². -/
namespace Laver.Dynamics.Diagonal
open Words Gamma11 Gamma11.Backward LaverLowerBounds

private theorem square_fill {m w H l : Nat} (e : Nat) (hw : w = 2^(2^e))
    (mult : w ∣ l) (span : l+w ≤ m) (room : w < m) (cap : m ≤ w*w)
    (div : 2^(l+w) ∣ H) (small : H < 2^m) :
    ∀ i, 1 ≤ i → i < 2^w → table m (H+(2^l-1)) i = H+2^l*i := by
  have width : 2 ≤ w := hw ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.two_pow_pos e)
  have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt small)
    (Nat.dvd_sub (Nat.pow_dvd_pow 2 span) div)
  apply low_fill_at ⟨_,hw⟩ mult span div (by omega)
  intro x lo hi
  have pos := Nat.two_pow_pos l
  have big : 4 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) width
  have lt := Nat.mul_lt_mul_of_pos_left (by omega : x+1 < 2^w) pos
  rw [Nat.mul_succ,← Nat.pow_add] at lt
  have word : (H+2^l*x+2^l-1) % 2^(l+w) = 2^l*x+(2^l-1) := by
    rw [Nat.add_sub_assoc pos, Nat.add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd div,
      Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
  have bridges : AllUpperBridges w := hw.symm ▸ double_width_bridges e
  rw [← tables_agree,← FiniteTable.le_act_iff tables _ _ _ _ (Nat.le_refl _)]
  exact shifted_period_bound width ⟨_,hw⟩ mult span room (Nat.le_refl _) (by omega)
    (bridges m room) _ x lo hi word (by omega)

/-- At cap n³ the row of 2^n−2 repeats every one of n² bits n times. -/
theorem cube_full {n : Nat} (e : Nat) (hn : n = 2^(2^e)) (x : Nat) (fit : x < 2^(n*n)) :
    table (n*n*n) (2^n-2) x = repeatBits n (n*n) x := by
  let m := n*n*n
  have width : 2 ≤ n := hn ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.two_pow_pos e)
  have sq : n*n = 2^(2^(e+1)) := by rw [hn,Nat.pow_succ 2 e,Nat.mul_two,Nat.pow_add]
  have large := Nat.mul_le_mul_left n width
  have bigger := Nat.mul_le_mul_left (n*n) width
  rw [Nat.mul_two] at large bigger
  have room : n*n < m := by unfold m; omega
  have cap : m ≤ n*n*(n*n) := Nat.mul_le_mul_left _ (by omega)
  induction x with
  | zero => rw [table_col_zero,repeatBits_zero]
  | succ x ih =>
    obtain ⟨H,l,u,mult,span,div,small,old,next⟩ := cube_digits (by omega : 0 < n) fit
    have bound := repeatBits_lt n (n*n) x
    rw [old] at bound
    have fill := square_fill (e+1) sq mult span room cap div (by omega)
    let y := repeatBits n n u
    let z := repeatBits n n (u+1)
    have pos : 0 < z := repeatBits_pos (by omega) (by omega) small
    have endpt : table m y (2^n-2+1) = z := by
      rw [show y = table m (2^n-2) u from (cube_repeat e hn u (by omega)).symm,
        ← table_step,cube_repeat e hn _ small]
    have size : y < 2^m := Nat.lt_trans (repeatBits_lt ..)
      (Nat.pow_lt_pow_right (by decide) room)
    have inc : y < z := by
      have pair := (tables m).row_grows y (2^n-2+1) size
      rw [tables_agree,endpt] at pair
      exact pair.resolve_left (Nat.ne_of_gt pos)
    have zfit : z < 2^(n*n) := repeatBits_lt ..
    have compY : comp m (H+(2^l-1)) y = H+2^l*y+(2^l-1) := by
      have power := Nat.two_pow_pos l
      have lim : H+2^l*y+(2^l-1) < 2^m := bound
      rw [comp, fill _ (by omega) (by omega),Nat.mul_succ,
        show H+(2^l*y+2^l)+(2^m-1) = H+2^l*y+(2^l-1)+2^m by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt lim]
    rw [table_step, ih (by omega), old, next, ← compY, comp_table, endpt, fill _ pos zfit]

end Laver.Dynamics.Diagonal
