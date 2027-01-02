import Coupling

/-! Pass from the sparse sequence of scales to arbitrary levels. -/
namespace Laver.Dynamics.Words

variable {n m k d : Nat}

theorem avoid_decay (e : Nat) (hd : d = 2^(2^e)) (large : 256 ≤ d) (k : Nat) :
    Acount d (k+1) * 2^((d/12+1)*k) ≤ 2^(d*(k+1)) := by
  let U := 2^(d-d/12-1)
  have root : bad d * 1 * U + 2*2^d*1^2 ≤ U^2 := by
    have margin : 4 * 2^d ≤ U^2 := by
      unfold U
      rw [← Nat.pow_mul, show 4 = 2^2 by decide, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have init : bad d * 2 ≤ U := by
      have h := Nat.mul_le_mul_right 2 (dyadic_decay e hd large)
      rwa [← Nat.pow_succ, Nat.succ_eq_add_one, show d-d/12-2+1 = d-d/12-1 by omega] at h
    have lim := Nat.mul_le_mul_right U init
    rw [Nat.mul_right_comm, ← Nat.pow_two] at lim
    simp only [Nat.mul_one, Nat.one_pow]
    omega
  have cap : U ≤ 2^d*1 := by
    rw [Nat.mul_one]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have bound := avoid_bound d U 1 cap root (k+1)
  simp only [Nat.one_pow, Nat.mul_one, Nat.pow_succ U k, ← Nat.mul_assoc] at bound
  have h := Nat.le_of_mul_le_mul_right bound (Nat.two_pow_pos _)
  apply Nat.le_trans (Nat.mul_le_mul_right _ h)
  unfold U
  rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, Nat.add_assoc, ← Nat.add_mul,
    show d-d/12-1+(d/12+1) = d by omega, Nat.mul_succ, Nat.add_comm d]
  exact Nat.le_refl _

theorem block_comparison (e : Nat) (hd : d = 2^(2^e)) (large : 256 ≤ d)
    (fit : d*(k+1) ≤ d*d) : Rare (d*(k+1)) (d*d) ((d/12+1)*k) := by
  let l := d*(k+1)
  have lim : changes l (d*d) ≤ count (fun w ↦ Avoid d (k+1) (w%2^l)) (2^(d*d)) := by
    apply mono
    intro w hw change
    let X := 2^l*(w/2^l)
    have eq : X + w%2^l = w := Nat.div_add_mod ..
    have low := Nat.mod_lt w (Nat.two_pow_pos l)
    have hx : 2^(0+d*(k+1)) ∣ X := by rw [Nat.zero_add]; exact Nat.dvd_mul_right _ _
    have h := no_pair (s := 0) (z := 0) (d := d) (k := k+1) ⟨_,hd⟩
      (square_estimates e hd).1 (Nat.dvd_zero _) hx (Nat.dvd_zero _) low (by decide)
    simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero, Nat.zero_add, eq] at h
    exact h hw (Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) fit)) change
  rw [lift_count _ fit, Nat.pow_mul 2 d (k+1)] at lim
  apply Nat.le_trans (Nat.mul_le_mul_right _ lim)
  rw [Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (avoid_decay e hd large k)) ?_
  rw [← Nat.pow_add, Nat.sub_add_cancel fit]
  exact Nat.le_refl _

theorem between (e : Nat) (hd : d = 2^(2^e)) (large : 256 ≤ d)
    (lo : 2*d ≤ n) (hi : n < d*d) : Rare n (d*d) (n/36+1) := by
  have dp : 0 < d := by omega
  have enough : 2 ≤ n/d := (Nat.le_div_iff_mul_le dp).mpr lo
  let k := n/d-1
  have eq : n/d = k+1 := by unfold k; omega
  have lower : d*(k+1) ≤ n := by rw [← eq]; exact Nat.mul_div_le ..
  have upper : n < d*(k+2) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul dp).mp (by omega)
  have small : k+2 ≤ 3*k := by omega
  have goal : n/36+1 ≤ (d/12+1)*k := by
    have a := Nat.mul_le_mul_left d small
    have b := Nat.mul_le_mul_right (3*k) (show d ≤ 12*(d/12+1) by omega)
    rw [Nat.mul_assoc, Nat.mul_left_comm (d/12+1) 3] at b
    omega
  exact ((block_comparison e hd large (Nat.le_trans lower (Nat.le_of_lt hi))).start
    lower).weaken goal

theorem bracket (hn : 256 ≤ n) : ∃ e d, d = 2^(2^e) ∧ 256 ≤ d ∧ d ≤ n ∧ n < d*d := by
  induction hn with
  | refl => exact ⟨3,256,rfl,Nat.le_refl _,Nat.le_refl _,by decide⟩
  | @step n _ ih =>
    obtain ⟨e,d,hd,large,lo,hi⟩ := ih
    by_cases h : n+1 < d*d
    · exact ⟨e,d,hd,large,by omega,h⟩
    have sq : d*d = 2^(2^(e+1)) := by rw [hd, Nat.pow_succ 2 e, Nat.mul_two, Nat.pow_add]
    have dbl := Nat.mul_le_mul_left (d*d) (show 2 ≤ d*d by omega)
    rw [Nat.mul_two] at dbl
    exact ⟨e+1,d*d,sq,by omega,by omega,by omega⟩

/-- For a uniform m-bit word, the chance of any change after n up through m
is at most 2^(-⌊n/36⌋). The bound is uniform in the later level m. -/
theorem finite_tail (large : 256 ≤ n) (le : n ≤ m) :
    changes n m * 2^(n/36) ≤ 2^m := by
  obtain ⟨e,d,hd,big,lo,hi⟩ := bracket large
  by_cases early : n < 2*d
  · exact ((square_tail e hd big (Nat.le_trans lo le)).start lo).weaken (by omega)
  have first := between e hd big (by omega : 2*d ≤ n) hi
  by_cases cut : m ≤ d*d
  · exact (first.stop le cut).weaken (Nat.le_succ _)
  have sq : d*d = 2^(2^(e+1)) := by rw [hd, Nat.pow_succ 2 e, Nat.mul_two, Nat.pow_add]
  have second := square_tail (m := m) (e+1) sq (by omega) (by omega)
  exact Rare.join (Nat.le_of_lt hi) (by omega) first (second.weaken (by omega))

end Laver.Dynamics.Words
