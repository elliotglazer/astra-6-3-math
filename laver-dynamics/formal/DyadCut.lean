import Midpoint
import LowFill

namespace Laver.Dynamics.Diagonal
open Words Gamma11 Gamma11.Backward LaverLowerBounds

theorem dyad_cut {a d m i : Nat} (dy : IsDyadic d) (room : d+d ≤ m)
    (hit : table m (a - a % 2^d + 2^d - 1) (2^d) = 0)
    (before : table (d+d) (a % 2^d) (2^i) = 0) : table m a (2^i) = 0 := by
  obtain ⟨r, _, per⟩ := rowPeriod_power m (a - a % 2^d + 2^d - 1)
  have aligned : 2^d ∣ a - a % 2^d := by
    have := Nat.mod_add_div a (2^d)
    exact ⟨a / 2^d, by omega⟩
  have cut := insertion_cut dy (Nat.dvd_refl _) (by omega : d ≤ m) aligned hit per
    (Nat.mod_lt a (Nat.two_pow_pos d))
  rw [Nat.sub_add_cancel (Nat.mod_le ..)] at cut
  rw [zero_iff, per, Nat.pow_dvd_pow_iff_le_right (by decide)] at hit
  rw [zero_iff, cut, ← zero_iff, ← project (by omega : d+r ≤ d+d), before, Nat.zero_mod]

private theorem filled_zero (a d r : Nat) : table (d+r) (fillLow a d) (2^r) = 0 := by
  induction r with
  | zero =>
    have := Nat.two_pow_pos d
    rw [Nat.add_zero, Nat.pow_zero, table_one, fillLow, Nat.add_assoc,
      Nat.sub_add_cancel (by omega)]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_mul_right ..) (Nat.dvd_refl _))
  | succ r ih =>
    rw [zero_iff, ← Nat.add_assoc, Nat.pow_succ]
    rw [zero_iff] at ih
    rcases rowPeriod_double (d+r) (fillLow a d) with eq | eq
    · rw [eq]
      exact Nat.dvd_mul_right_of_dvd ih _
    · rw [eq]
      exact Nat.mul_dvd_mul ih (Nat.dvd_refl _)

theorem dyad_cross {a d m : Nat} (dy : IsDyadic d) (room : d+d ≤ m)
    (nz : a % 2^d ≠ 0) : d+d ≤ act m a d := by
  have start : FiniteTable.act tables (d+d) (fillLow a d) d = d+d := by
    apply Nat.le_antisymm (FiniteTable.act_le ..)
    rw [FiniteTable.le_act_iff tables _ _ _ _ (Nat.le_refl _), tables_agree]
    exact filled_zero a d d
  have bound := restore_tail_periods finite_restoration d d (Nat.le_add_right d d)
    ⟨d, dy, Nat.le_refl _, Nat.dvd_refl _⟩ start
  have eq := bound.2 (by omega)
  rw [act_at_smaller_degree tables room, action_agree] at eq
  omega

theorem dyad_full {a d i : Nat} (dy : IsDyadic d)
    (full : a % 2^(d+d) = a % 2^d + (2^(d+d)-2^d))
    (before : table d (a % 2^d) (2^i) = 0) : table (d+d) a (2^i) = 0 := by
  have room := Nat.le_add_right d d
  have aligned : 2^d ∣ 2^(d+d)-2^d :=
    Nat.dvd_sub (Nat.pow_dvd_pow 2 room) (Nat.dvd_refl _)
  have per : rowPeriod (d+d) (2^(d+d)-2^d+2^d-1) = 2^0 := by
    rw [Nat.pow_zero]
    apply Nat.dvd_one.mp
    rw [← zero_iff, table_one, Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide) room),
      Nat.sub_add_cancel (Nat.two_pow_pos _), Nat.mod_self]
  have hit : table (d+d) (2^(d+d)-2^d+2^d-1) (2^d) = 0 := by
    rw [zero_iff, per, Nat.pow_zero]
    exact Nat.one_dvd _
  have cut := insertion_cut dy (Nat.dvd_refl _) room aligned hit per
    (Nat.mod_lt a (Nat.two_pow_pos d))
  rw [← table_mod_left (d+d) a, full, Nat.add_comm (a % 2^d), zero_iff, cut, Nat.add_zero,
    ← zero_iff, before]

end Laver.Dynamics.Diagonal
