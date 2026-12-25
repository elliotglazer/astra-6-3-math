import Decay

/-! Uniform bounds on changes over a finite interval of levels, coupling
all levels by the low bits of one uniform word. -/
namespace Laver.Dynamics.Words

variable {n m k d r : Nat}

def Change (n w : Nat) := ell w ≠ ell (w % 2^n)
noncomputable def changes (n m : Nat) := count (Change n) (2^m)

theorem repeat_count (p : Nat → Prop) (u v : Nat) :
    count (fun w ↦ p (w%u)) (u*v) = v * count p u := by
  induction v with
  | zero => simp [count]
  | succ v ih =>
    rw [Nat.mul_succ, split_count, ih, Nat.succ_mul]
    congr 1
    simp only [Nat.mul_add_mod]
    exact Nat.le_antisymm
      (mono (fun i hi h ↦ by rwa [Nat.mod_eq_of_lt hi] at h))
      (mono (fun i hi h ↦ by rwa [Nat.mod_eq_of_lt hi]))

theorem lift_count (p : Nat → Prop) (le : n ≤ m) :
    count (fun w ↦ p (w%2^n)) (2^m) = 2^(m-n) * count p (2^n) := by
  conv => lhs; arg 2; rw [← Nat.add_sub_of_le le, Nat.pow_add]
  exact repeat_count ..

theorem earlier (le : n ≤ k) (w : Nat) : Change k w → Change n w := by
  have h := ell_prefix (w%2^k) n
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le)] at h
  have := ell_prefix w k
  unfold Change
  omega

theorem later (le : n ≤ k) (w : Nat) : Change n (w%2^k) → Change n w := by
  unfold Change
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le)]
  have h := ell_prefix (w%2^k) n
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le)] at h
  have := ell_prefix w k
  omega

theorem lift_changes (lo : n ≤ k) (hi : k ≤ m) :
    2^(m-k) * changes n k ≤ changes n m := by
  unfold changes
  rw [← lift_count _ hi]
  exact mono (fun w _ ↦ later lo w)

theorem split_changes (lo : n ≤ k) (hi : k ≤ m) :
    changes n m ≤ 2^(m-k) * changes n k + changes k m := by
  unfold changes
  rw [← lift_count _ hi]
  refine Nat.le_trans (mono ?_) (union_le _ _ _)
  intro w _ ne
  unfold Change at *
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 lo)]
  by_cases e : ell w = ell (w%2^k)
  · exact Or.inl (fun eq ↦ ne (e.trans eq))
  exact Or.inr e

/-- A density bound by 2^(-r), with no division. -/
def Rare (n m r : Nat) : Prop := changes n m * 2^r ≤ 2^m

theorem Rare.weaken {q : Nat} (h : Rare n m r) (le : q ≤ r) : Rare n m q :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)) h

theorem Rare.start (h : Rare n m r) (le : n ≤ k) : Rare k m r :=
  Nat.le_trans (Nat.mul_le_mul_right _ (mono (fun w _ ↦ earlier le w))) h

theorem Rare.stop (h : Rare n m r) (lo : n ≤ k) (hi : k ≤ m) : Rare n k r := by
  unfold Rare
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (m-k))
  rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hi]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (lift_changes lo hi)) h

theorem Rare.join (lo : n ≤ k) (hi : k ≤ m)
    (left : Rare n k (r+1)) (right : Rare k m (r+1)) : Rare n m r := by
  have h := Nat.mul_le_mul_left (2^(m-k)) left
  rw [← Nat.pow_add, Nat.sub_add_cancel hi, ← Nat.mul_assoc] at h
  unfold Rare at right ⊢
  refine Nat.le_trans (Nat.mul_le_mul_right _ (split_changes lo hi)) ?_
  rw [Nat.add_mul]
  rw [Nat.pow_succ, ← Nat.mul_assoc] at h right
  omega

theorem square_jump (e : Nat) (hd : d = 2^(2^e)) (large : 256 ≤ d) :
    Rare d (d*d) (d/12+1) := by
  have extra : bad d+2 ≤ 2^(d-d/12-1) := by
    have hp : 2 ≤ 2^(d-d/12-2) := Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 1 ≤ d-d/12-2)
    have h := dyadic_decay e hd large
    rw [show d-d/12-1 = d-d/12-2+1 by omega, Nat.pow_succ]
    omega
  have le := Nat.le_mul_of_pos_right d (by omega : 0 < d)
  have h := Nat.le_trans (jump_count e hd) (Nat.mul_le_mul_left _ extra)
  apply Nat.le_trans (Nat.mul_le_mul_right _ h)
  rw [← Nat.pow_add, ← Nat.pow_add, show d*d-d+(d-d/12-1)+(d/12+1) = d*d by omega]
  exact Nat.le_refl _

theorem square_tail {d : Nat} (e : Nat) (hd : d = 2^(2^e)) (large : 256 ≤ d)
    (le : d ≤ m) : Rare d m (d/12) := by
  have jump := square_jump e hd large
  by_cases hi : m ≤ d*d
  · exact (jump.stop le hi).weaken (Nat.le_succ _)
  have dbl := Nat.mul_le_mul_left d (by omega : 2 ≤ d)
  rw [Nat.mul_two] at dbl
  have sq : d*d = 2^(2^(e+1)) := by rw [hd, Nat.pow_succ 2 e, Nat.mul_two, Nat.pow_add]
  have tail := square_tail (e+1) sq (by omega) (by omega)
  exact Rare.join (by omega) (by omega) jump (tail.weaken (by omega))
termination_by m-d
decreasing_by omega

end Laver.Dynamics.Words
