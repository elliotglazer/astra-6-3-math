import Outer
import LowFill

/-! The second descending induction of F18, including the exceptional digit. -/
namespace Laver.Dynamics.Diagonal
open Words Gamma11

/-- Each label has slack, a transition to a later label, or a transition whose target
has already been bounded independently of this induction. -/
def InnerSteps (t Y H l w : Nat) : Prop :=
  ∀ x, 1 ≤ x → x ≤ 2^w-2 →
    (∃ k, w = k+1 ∧ table t (comp t Y x) (2^k) = 0) ∨
    (∃ z b β, x < z ∧ z ≤ 2^w-2 ∧ act (t+1) b β = w ∧
      l+w ≤ act t (comp t Y x) β ∧ table t (comp t Y x) b = H+2^l*z) ∨
    (∃ b β r, act (t+1) b β = w ∧ r ≤ act t (comp t Y x) β ∧
      Bound t (table t (comp t Y x) b) r)

variable {t Y H l w : Nat}

/-- Insertion applies to every lift because its low l bits still vanish. -/
theorem insert_bound {V : Nat} (dy : IsDyadic w) (mult : w ∣ l) (room : l ≤ t)
    (aligned : 2^l ∣ V) (fit : V+2^l ≤ 2^t) (bound : Bound t (V+2^l-1) w) :
    Bound t V (l+w) := by
  intro y lift
  have pos := Nat.two_pow_pos l
  have div : 2^l ∣ y := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd y (Nat.pow_dvd_pow 2 room), lift]
    exact Nat.mod_eq_zero_of_dvd aligned
  have hit : table (t+1) (y+2^l-1) (2^w) = 0 := by
    apply bound
    rw [Nat.add_sub_assoc pos, ← Nat.mod_add_mod, lift, ← Nat.add_sub_assoc pos,
      Nat.mod_eq_of_lt (by omega)]
  rw [Nat.pow_add, insertion_endpoint dy mult (by omega : l ≤ t+1) div hit]
  exact hit

theorem inner (dy : IsDyadic w) (mult : w ∣ l) (room : l+w ≤ t)
    (div : 2^(l+w) ∣ H) (fit : H+2^(l+w) ≤ 2^t)
    (fill : ∀ x, 1 ≤ x → x ≤ 2^w-2 → comp t Y x = H+2^l*x+2^l-1)
    (steps : InnerSteps t Y H l w) (x : Nat) (lo : 1 ≤ x) (hi : x ≤ 2^w-2) :
    Bound t (comp t Y x) w ∧ Bound t (H+2^l*x) (l+w) := by
  generalize hd : 2^w-2-x = d
  induction d using Nat.strongRecOn generalizing x with
  | ind d ih =>
    suffices first : Bound t (comp t Y x) w by
      refine ⟨first, ?_⟩
      rw [fill x lo hi] at first
      apply insert_bound dy mult (by omega : l ≤ t) _ _ first
      · exact Nat.dvd_add (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : l ≤ l+w)) div)
          (Nat.dvd_mul_right _ _)
      · rw [Nat.add_assoc, ← Nat.mul_succ]
        rw [Nat.pow_add] at fit
        have le := Nat.mul_le_mul_left (2^l) (by omega : x+1 ≤ 2^w)
        exact Nat.le_trans (Nat.add_le_add_left le _) fit
    rcases steps x lo hi with ⟨k, eq, old⟩ | ⟨z, b, β, xz, zh, hit, ge, prod⟩ |
      ⟨b, β, r, hit, ge, target⟩
    · rw [eq]
      exact grow old
    · apply descend hit ge
      rw [prod]
      exact (ih (2^w-2-z) (by omega) z (by omega) zh rfl).2
    · exact descend hit ge target

end Laver.Dynamics.Diagonal
