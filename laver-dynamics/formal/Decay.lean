import Seed

/-! The numerical induction of Lemma 9, using only natural numbers.
On the paper's scales d ≥ 256, write d = 12j+4. We prove the slightly
stronger bound α_d ≤ 2^(-j-2) using a dyadic majorant in Proposition 8. -/
namespace Laver.Dynamics.Words

theorem bad_256 : bad 256 * 10^9 < 103 * 2^256 := by
  let U := 29*2^16
  let V := 100
  let G := U^2-2^16*2*V^2
  have root : bad 16*V*U + 2*2^16*V^2 ≤ U^2 :=
    Nat.le_trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right U (Nat.mul_le_mul_right V bad_sixteen)) (2*2^16*V^2))
      (by decide +kernel)
  have h := square_recurrence 2 (d := 16) rfl (t := 7) rfl U V G
    (by decide +kernel) root (by decide +kernel)
  apply Nat.lt_of_mul_lt_mul_right (a := U * V^(2*7) * G)
  rw [Nat.mul_comm (bad 256), Nat.mul_assoc, ← Nat.mul_assoc (bad 256),
    ← Nat.mul_assoc (bad 256)]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (10^9) h) (by decide +kernel)

theorem seed_decay : bad 256 ≤ 2^233 := by
  apply Nat.le_of_lt
  apply Nat.lt_of_mul_lt_mul_right
  exact Nat.lt_trans bad_256 (by decide +kernel)

/-- With u = U/2^d, it suffices to pay a factor two for the geometric series. -/
theorem coarse_recurrence {d t : Nat} (e : Nat) (hd : d = 2^(2^e))
    (len : d = 2*(t+1)) (pos : 0 < t) (U : Nat) (unit : U ≤ 2^d)
    (initial : bad d * 2 ≤ U) (margin : 4 * 2^d ≤ U^2) :
    bad (d*d) ≤ (2^d*2)^t + 2^(2*d)*2^d*U^(2*t-1)*2 := by
  let G := U^2-2^d*2
  have hp : 0 < U := by
    have := Nat.two_pow_pos d
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, Nat.zero_pow (by decide)] at margin
    omega
  have gp : 0 < G := by unfold G; have := Nat.two_pow_pos d; omega
  have gm : U^2 ≤ 2*G := by unfold G; omega
  have root : bad d*1*U + 2*2^d*1^2 ≤ U^2 := by
    have lim := Nat.mul_le_mul_right U initial
    rw [Nat.mul_right_comm, ← Nat.pow_two] at lim
    simp only [Nat.mul_one, Nat.one_pow]; omega
  have gap : G + 2^d*2*1^2 = U^2 := by simp only [G, Nat.one_pow, Nat.mul_one]; omega
  have h := square_recurrence e hd len U 1 G (by simpa) root gap
  simp only [Nat.one_pow, Nat.mul_one] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp gp)
  rw [← Nat.mul_assoc, Nat.add_mul, ← Nat.mul_assoc _ U G]
  refine Nat.le_trans h (Nat.add_le_add_left ?_ _)
  refine Nat.le_trans (Nat.mul_le_mul_left _ gm) (Nat.le_of_eq ?_)
  conv => lhs; rw [show 2*t = 2*t-1+1 by omega, Nat.pow_succ]
  ac_rfl

/-- On the residue class 4 mod 12, squaring takes j to 12j² + 8j + 1. -/
def nextIndex (j : Nat) := 12*(j*j)+8*j+1

theorem square_index (j : Nat) :
    (12*j+4)*(12*j+4) = 12*nextIndex j + 4 := by
  unfold nextIndex
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  omega

theorem decay_step {d j : Nat} (e : Nat) (hd : d = 2^(2^e)) (len : d = 12*j+4)
    (hj : 1 ≤ j) (ih : bad d ≤ 2^(11*j+2)) :
    bad (d*d) ≤ 2^(11*nextIndex j+2) := by
  have init : bad d * 2 ≤ 2^(11*j+3) := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ ih
  have margin : 4 * 2^d ≤ (2^(11*j+3))^2 := by
    rw [← Nat.pow_mul, show 4 = 2^2 by decide, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h := coarse_recurrence e hd (t := 6*j+1) (by omega) (by omega) _
    (Nat.pow_le_pow_right (by decide) (by omega)) init margin
  have miss : (d+1)*(6*j+1) ≤ 11*nextIndex j+1 := by
    rw [len]
    unfold nextIndex
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc,
      Nat.mul_left_comm, Nat.mul_comm]
    simp only [← Nat.mul_assoc]
    omega
  have hit : 2*d+d+(11*j+3)*(2*(6*j+1)-1)+1 ≤ 11*nextIndex j+1 := by
    rw [len, show 2*(6*j+1)-1 = 12*j+1 by omega]
    unfold nextIndex
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_assoc,
      Nat.mul_left_comm, Nat.mul_comm]
    omega
  apply Nat.le_trans h
  rw [← Nat.pow_succ, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul,
    ← Nat.pow_add, ← Nat.pow_succ, Nat.pow_succ 2 (11*nextIndex j+1), Nat.mul_two]
  exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) miss)
    (Nat.pow_le_pow_right (by decide) hit)

theorem decay_indices (r : Nat) :
    ∃ j, 1 ≤ j ∧ 2^(2^(r+3)) = 12*j+4 ∧ bad (2^(2^(r+3))) ≤ 2^(11*j+2) := by
  induction r with
  | zero => exact ⟨21, by decide, rfl, seed_decay⟩
  | succ r ih =>
    obtain ⟨j,hj,len,b⟩ := ih
    have sq : 2^(2^(r+1+3)) = 2^(2^(r+3))*2^(2^(r+3)) := by
      rw [← Nat.pow_add, ← Nat.mul_two, ← Nat.pow_succ]
    rw [sq]
    refine ⟨nextIndex j, by unfold nextIndex; omega, ?_, decay_step (r+3) rfl len hj b⟩
    rw [len, square_index]

theorem dyadic_decay {d : Nat} (e : Nat) (hd : d = 2^(2^e)) (large : 256 ≤ d) :
    bad d ≤ 2^(d - d/12 - 2) := by
  have he : 3 ≤ e := by
    have h : 2^(2^3) ≤ 2^(2^e) := hd ▸ large
    rw [Nat.pow_le_pow_iff_right (by decide), Nat.pow_le_pow_iff_right (by decide)] at h
    exact h
  obtain ⟨j,_,eq,lim⟩ := decay_indices (e-3)
  rw [Nat.sub_add_cancel he, ← hd] at eq lim
  rwa [show d - d/12 - 2 = 11*j+2 by omega]

/-- Lemma 9 in integer form. The last inequality is the twelfth power of
α_d ≤ (1/2) 2^(-d/12), with the denominator 2^d cleared. -/
theorem lemma9 :
    bad 16 * 128 ≤ 37 * 2^16 ∧ bad 256 * 10^9 < 103 * 2^256 ∧
    ∀ e d, d = 2^(2^e) → 256 ≤ d → bad d ^ 12 * 2^(d+12) ≤ (2^d)^12 := by
  refine ⟨Nat.mul_le_mul_right 128 bad_sixteen, bad_256, ?_⟩
  intro e d hd large
  have h := Nat.pow_le_pow_left (dyadic_decay e hd large) 12
  apply Nat.le_trans (Nat.mul_le_mul_right _ h)
  rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Laver.Dynamics.Words
