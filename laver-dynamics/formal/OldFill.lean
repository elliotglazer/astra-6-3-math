import LowFill
import RankDescent

namespace Laver.Dynamics.Diagonal
open Words Gamma11

theorem short_zero (l w : Nat) : table (l+w) (2^l-1) (2^w) = 0 := by
  induction w with
  | zero =>
    rw [Nat.pow_zero, table_one, Nat.sub_add_cancel (Nat.two_pow_pos _), Nat.add_zero, Nat.mod_self]
  | succ w ih =>
    rw [zero_iff, ← Nat.add_assoc, Nat.pow_succ]
    rw [zero_iff] at ih
    rcases rowPeriod_double (l+w) (2^l-1) with e | e
    · rw [e]
      exact Nat.dvd_mul_right_of_dvd ih _
    · rw [e]
      exact Nat.mul_dvd_mul ih (Nat.dvd_refl _)

variable {t H l w b D x : Nat}

/-- Recover the short row by projecting to l+w and bounding it between its first
entry and the given endpoint. -/
theorem old_fill (dy : IsDyadic w) (mult : w ∣ l) (room : l+w ≤ b) (cap : b ≤ t)
    (div : 2^(l+w) ∣ H) (base : 2^b ∣ D)
    (fit : H+2^(l+w) ≤ 2^t)
    (hit : table t (H+(2^l-1)) (D+(2^w-1)) = H+2^l*(2^w-1))
    (lo : 1 ≤ x) (hi : x ≤ 2^w-1) :
    table t (H+(2^l-1)) x = H+2^l*x := by
  let Y := H+(2^l-1)
  have pos := Nat.two_pow_pos l
  have bound (i : Nat) (small : i < 2^w) : 2^l*i < 2^(l+w) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left small pos
  have projected (i : Nat) (small : i < 2^w) : table t Y i % 2^(l+w) = 2^l*i := by
    have zero := short_zero l w
    have ins := insertion_endpoint dy mult (Nat.le_add_right l w) (Nat.dvd_zero _) (by
      rw [Nat.zero_add]; exact zero) i
    rw [table_zero, Nat.zero_add, Nat.mod_eq_of_lt (bound i small)] at ins
    rw [project (Nat.le_trans room cap), ← table_mod_left, show Y = H+(2^l-1) from rfl,
      Nat.add_mod, Nat.mod_eq_zero_of_dvd div, Nat.zero_add, Nat.mod_mod, table_mod_left, ← ins]
  have large : 2^w ≤ rowPeriod t Y := by
    apply Nat.le_of_not_lt
    intro h
    obtain ⟨r,_,e⟩ := rowPeriod_power t Y
    have h' := projected (rowPeriod t Y) (by omega)
    rw [(zero_iff ..).mpr (Nat.dvd_refl _), Nat.zero_mod, e] at h'
    exact (Nat.ne_of_gt (Nat.mul_pos pos (Nat.two_pow_pos r))) h'.symm
  have upper : table t Y x ≤ H+2^l*(2^w-1) := by
    change table t Y _ = _ at hit
    rw [← hit]
    obtain ⟨r,_,e⟩ := rowPeriod_power t Y
    rcases Nat.le_total r b with h|h
    · have per : rowPeriod t Y ∣ D := Nat.dvd_trans (by rw [e]; exact Nat.pow_dvd_pow _ h) base
      rw [skip_period per]
      exact before hi (by omega)
    let j := (D+(2^w-1)) % rowPeriod t Y
    have rem : j % 2^b = 2^w-1 := by
      have wb := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ b by omega)
      unfold j
      rw [e, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h), Nat.add_mod,
        Nat.mod_eq_zero_of_dvd base, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have eq : table t Y (D+(2^w-1)) = table t Y j :=
      (row_kernel ..).mpr (Nat.mod_mod ..).symm
    rw [eq]
    exact before (by have := Nat.mod_le j (2^b); omega) (Nat.mod_lt _ (by omega))
  have first : table t Y 1 = H+2^l := by
    have := bound 1 (by omega)
    rw [Nat.mul_one] at this
    rw [table_one, show Y+1 = H+2^l by unfold Y; omega, Nat.mod_eq_of_lt (by omega)]
  have lower := before lo (show x < rowPeriod t Y by omega)
  rw [first] at lower
  have rem := projected x (by omega)
  have split : table t Y x = H + (table t Y x - H) := by omega
  rw [split, Nat.add_mod, Nat.mod_eq_zero_of_dvd div, Nat.zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt (by have := bound (2^w-1) (by omega); omega)] at rem
  change table t Y x = _
  omega

/-- The composition point immediately precedes the next entry. -/
theorem old_comp
    (fill : ∀ i, 1 ≤ i → i ≤ 2^w-1 → table t (H+(2^l-1)) i = H+2^l*i)
    (lo : 1 ≤ x) (hi : x ≤ 2^w-2) :
    comp t (H+(2^l-1)) x = H+2^l*x+2^l-1 := by
  have next := fill (x+1) (by omega) (by omega)
  have limit := table_lt t (H+(2^l-1)) (x+1)
  rw [next, Nat.mul_succ, ← Nat.add_assoc] at limit
  have pos := Nat.two_pow_pos l
  have size := Nat.two_pow_pos t
  rw [comp, next, Nat.mul_succ, ← Nat.add_assoc,
    show H+2^l*x+2^l+(2^t-1) = H+2^l*x+2^l-1+2^t by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

end Laver.Dynamics.Diagonal
