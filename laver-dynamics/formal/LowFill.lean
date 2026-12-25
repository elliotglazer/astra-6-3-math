import Insertion

namespace Laver.Dynamics.Diagonal
open Words Gamma11

theorem skip_period {m a D : Nat} (per : rowPeriod m a ∣ D) (j : Nat) :
    table m a (D+j) = table m a j := by
  induction j with
  | zero => exact (zero_iff m a D).mpr per |>.trans (by simp)
  | succ j ih => rw [← Nat.add_assoc, table_step, ih, ← table_step]

variable {m H l w : Nat}

/-- Before the final carry, each step increases the entry by one block of size 2^l. -/
theorem low_fill_at (dy : IsDyadic w) (mult : w ∣ l) (room : l+w ≤ m)
    (div : 2^(l+w) ∣ H) (fit : H+2^(l+w) ≤ 2^m)
    (guard : ∀ x, 1 ≤ x → x ≤ 2^w-2 → table m (H+2^l*x+2^l-1) (2^w) = 0) :
    ∀ i, 1 ≤ i → i < 2^w → table m (H+(2^l-1)) i = H+2^l*i := by
  have pos := Nat.two_pow_pos l
  have two : 2 ≤ 2^w := by
    obtain ⟨b, rfl⟩ := dy
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 2^b from Nat.two_pow_pos b)
  rw [Nat.pow_add] at fit div
  have base : H+(2^l-1)+1 = H+2^l := by omega
  intro i hi hi'
  induction i with
  | zero => omega
  | succ x ih =>
    have small : H+2^l*(x+1) < 2^m :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hi' pos) _) fit
    by_cases hx : x = 0
    · subst x
      rw [table_one, base, Nat.mul_one]
      simpa using Nat.mod_eq_of_lt small
    have hit := guard x (by omega) (by omega)
    have align := Nat.dvd_add (Nat.dvd_trans (Nat.dvd_mul_right _ _) div)
      (Nat.dvd_mul_right (2^l) x)
    have rank := insertion_rank dy mult (by omega : l ≤ m) align hit
    have per : rowPeriod m (H+2^l*x) ∣ H := by
      rw [rank]
      exact Nat.dvd_trans (Nat.mul_dvd_mul (Nat.dvd_refl _) ((zero_iff ..).mp hit)) div
    have endpoint := insertion_endpoint dy mult (by omega : l ≤ m) align hit 1
    rw [Nat.mul_one, table_one, Nat.sub_add_cancel (by omega)] at endpoint
    rw [table_step, ih (by omega) (by omega), base, skip_period per, endpoint,
      Nat.add_assoc, ← Nat.mul_succ, Nat.mod_eq_of_lt small]

theorem low_fill (dy : IsDyadic w) (mult : w ∣ l) (room : l+w ≤ m)
    (div : 2^(l+w) ∣ H) (fit : H+2^(l+w) ≤ 2^m)
    (guard : ∀ x, 1 ≤ x → x ≤ 2^w-2 → table m (H+2^l*x+2^l-1) (2^w) = 0) :
    table m (H+(2^l-1)) (2^w-1) = H+2^l*(2^w-1) := by
  have two : 2 ≤ 2^w := by
    obtain ⟨b, rfl⟩ := dy
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 2^b from Nat.two_pow_pos b)
  exact low_fill_at dy mult room div fit guard _ (by omega) (by omega)

theorem low_step {D : Nat} (dy : IsDyadic w) (mult : w ∣ l) (room : l+w ≤ m)
    (div : 2^(l+w) ∣ H) (fit : H+2^(l+w) ≤ 2^m)
    (guard : ∀ x, 1 ≤ x → x ≤ 2^w-2 → table m (H+2^l*x+2^l-1) (2^w) = 0)
    (per : rowPeriod m (H+(2^l-1)) ∣ D) :
    table m (H+(2^l-1)) (D+(2^w-1)) = H+2^l*(2^w-1) := by
  rw [skip_period per, low_fill dy mult room div fit guard]

end Laver.Dynamics.Diagonal
