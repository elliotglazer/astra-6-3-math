import Midpoint

/-! The two-lift descent used in both descending inductions of F18. -/
namespace Laver.Dynamics.Diagonal

/-- Every lift of row x at the next level has rank at most k. -/
def Bound (t x k : Nat) : Prop := ∀ y, y % 2^t = x → table (t+1) y (2^k) = 0

variable {t x k C b β w r c m : Nat}

private theorem test (room : c ≤ m) (x k : Nat) :
    c ≤ act m x k ↔ table c x (2^k) = 0 :=
  (v_table room x (2^k)).trans (zero_iff ..).symm

/-- An exact hit below the certifying cap survives at every larger level. -/
theorem persist (lt : w < c) (room : c ≤ m) (hit : act c b β = w) :
    act m b β = w := by
  have same (i : Nat) (hi : i ≤ c) : i ≤ act m b β ↔ i ≤ w := by
    rw [← hit, test (Nat.le_trans hi room), test hi]
  have lo := (same w (Nat.le_of_lt lt)).mpr (Nat.le_refl _)
  have hi := same (w+1) lt
  omega

theorem grow (old : table t x (2^k) = 0) : Bound t x (k+1) := by
  intro y hy
  rw [← hy, table_mod_left] at old
  have dvd := (zero_iff ..).mp old
  rw [zero_iff, Nat.pow_succ]
  rcases rowPeriod_double t y with h | h
  · rw [h]
    exact Nat.dvd_mul_right_of_dvd dvd _
  · rw [h]
    exact Nat.mul_dvd_mul_right dvd _

theorem descend (hit : act (t+1) b β = w) (ge : r ≤ act t C β)
    (target : Bound t (table t C b) r) : Bound t C w := by
  intro y hy
  have step := project (Nat.le_succ t) y b
  rw [← hy, table_mod_left] at target
  have sat := (test (Nat.le_refl _) _ _).mpr (target _ step)
  have room := Nat.le_trans ge (v_le t _)
  rw [← hy, act, table_mod_left] at ge
  change r ≤ act t y β at ge
  rw [test room] at ge
  have up := (test (Nat.le_trans room (Nat.le_succ t)) y β).mpr ge
  rw [← test (Nat.le_refl _), ← hit, ← act_intertwine]
  exact Nat.le_trans sat (act_mono up)

/-- At each label i in [lo, hi), either the old rank has room to grow or a certified
transition leads to a later label j. The transfer hypothesis lets the bound on X i
also control Y i, the row earlier transitions may use. In the first descent X and Y
are Z and Y respectively. For direct descent take Y = X and r = w. -/
theorem descending {lo hi : Nat} (X Y w r : Nat → Nat)
    (transfer : ∀ i, lo ≤ i → i < hi → Bound t (X i) (w i) → Bound t (Y i) (r i))
    (step : ∀ i, lo ≤ i → i < hi →
      (∃ k, w i = k+1 ∧ table t (X i) (2^k) = 0) ∨
      ∃ j b β c, i < j ∧ j < hi ∧ w i < c ∧ c ≤ t+1 ∧ act c b β = w i ∧
        r j ≤ act t (X i) β ∧ table t (X i) b = Y j)
    (i : Nat) (lower : lo ≤ i) (upper : i < hi) :
    Bound t (X i) (w i) ∧ Bound t (Y i) (r i) := by
  suffices first : Bound t (X i) (w i) from ⟨first, transfer i lower upper first⟩
  rcases step i lower upper with ⟨k, eq, old⟩ | ⟨j, b, β, c, ij, jhi, lt, room, hit, ge, eq⟩
  · rw [eq]
    exact grow old
  · apply descend (persist lt room hit) ge
    rw [eq]
    exact (descending X Y w r transfer step j (by omega) jhi).2
termination_by hi - i
decreasing_by omega

theorem before {t a x y : Nat} (xy : x ≤ y) (hy : y < rowPeriod t a) :
    table t a x ≤ table t a y := by
  have h : table t a x + (y-x) ≤ table t a (x+(y-x)) := by
    apply rise_block (Nat.mod_lt _ (Nat.two_pow_pos _))
    intro i pos fit
    change table t a (x+i) ≠ 0
    intro hz
    have := Nat.le_of_dvd (by omega : 0 < x+i) ((zero_iff ..).mp hz)
    omega
  rw [Nat.add_sub_of_le xy] at h
  omega

end Laver.Dynamics.Diagonal
