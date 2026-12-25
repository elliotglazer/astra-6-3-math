import Exceptional

namespace Laver.Dynamics.Diagonal
open Words Gamma11 Gamma11.Backward LaverLowerBounds
open LaverLowerBounds.FiniteTable hiding act act_le act_mono
local notation "J" => LaverLowerBounds.FiniteTable.act tables

theorem dyad_double {a d i : Nat} (dy : IsDyadic d) (di : IsDyadic i)
    (nz : a % 2^d < 2^d-1) (old : table d a (2^i) = 0) :
    table (d+d) a (2^(i+i)) = 0 := by
  let m := d+d+i+i+1
  have room : d+d ≤ m := by unfold m; omega
  have hit : d ≤ J m a i := by
    rw [le_act_iff tables m a i d (by omega), tables_agree, old]
  have small : J m a 0 < d := by
    apply Nat.lt_of_not_ge
    change ¬ d ≤ J m a 0
    rw [le_act_iff tables m a 0 d (by omega), tables_agree, Nat.pow_zero, table_one,
      ← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega : a % 2^d + 1 < 2^d)]
    omega
  obtain ⟨k, rfl⟩ := di
  have eq : 2^(k+1) = 2^k+2^k := by rw [Nat.pow_succ,Nat.mul_two]
  obtain ⟨sig, _, last⟩ := standard_segment tables m k (by rw [eq]; unfold m; omega)
  let z := (tables m).mul a (2^(2^k)-1)
  have zs : signature m z = J m a 0 := (signature_mul tables m a _).trans
    (congrArg (J m a) sig)
  have ne : z % 2^d ≠ 0 := by
    rw [Ne, ← le_signature m z d (by omega), zs]
    omega
  have cross := dyad_cross dy room ne
  have step := act_application tables m a (2^(2^k)-1) (2^k)
  rw [last, eq] at step
  rw [← action_agree] at cross
  rw [← tables_agree, ← le_act_iff tables m _ _ _ room, ← step]
  exact Nat.le_trans cross (FiniteTable.act_mono tables m z hit)

theorem dyad_iterate (k : Nat) {a d i : Nat} (dy : IsDyadic d) (di : IsDyadic i)
    (nz : a < 2^d-1) (old : table d a (2^i) = 0) :
    table (2^k*d) a (2^(2^k*i)) = 0 := by
  have scale {x : Nat} (dx : IsDyadic x) (k : Nat) : IsDyadic (2^k*x) := by
    obtain ⟨j,rfl⟩ := dx
    exact ⟨k+j, (Nat.pow_add ..).symm⟩
  induction k with
  | zero => simpa using old
  | succ k ih =>
    have le : d ≤ 2^k*d := by simpa using Nat.mul_le_mul_right d (Nat.two_pow_pos k)
    have := Nat.pow_le_pow_right (by decide : 0 < 2) le
    rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul, Nat.add_mul]
    exact dyad_double (scale dy k) (scale di k) (by have := Nat.mod_le a (2^(2^k*d)); omega) ih

theorem short_square {n x : Nat} (j : Nat) (hn : n = 2^(2^j)) (lo : 1 ≤ x)
    (hi : x ≤ 2^n-2) : table (n*n) x (2^n) = 0 := by
  have width : 2 ≤ n := hn ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.two_pow_pos j)
  have sq := Nat.mul_le_mul_left n width
  rw [Nat.mul_two] at sq
  have bridges : AllUpperBridges n := hn.symm ▸ double_width_bridges j
  rw [← tables_agree, ← le_act_iff tables _ _ _ _ (Nat.le_refl _)]
  exact shifted_period_bound width ⟨_,hn⟩ (Nat.dvd_zero n) (by omega) (by omega)
    (Nat.le_refl _) (by omega) (bridges _ (by omega)) x x lo hi
    (by simp [Nat.mod_eq_of_lt (by omega : x < 2^n)]) (by omega)

end Laver.Dynamics.Diagonal
