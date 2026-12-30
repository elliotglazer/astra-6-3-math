import TheoremB.Progression
import Mathlib.Algebra.Polynomial.Taylor

/-! Coefficients of a translated polynomial and the cost of a monomial pivot. -/

namespace TheoremB.Polys
open Polynomial Finset
set_option exponentiation.threshold 1000

variable {m s k K d : ℕ} {p : ℤ[X]} {a : ℤ}

private theorem choose (i j : ℕ) : i.choose j ≤ 2^i := by
  induction i generalizing j with
  | zero => cases j <;> simp
  | succ i ih =>
    cases j with
    | zero => simpa using Nat.one_le_pow (i+1) 2 (by decide)
    | succ j =>
      rw [Nat.choose_succ_succ, Nat.pow_succ]
      have := ih j
      have := ih j.succ
      omega

def cap (m : ℕ) := 201 * (m+1)^401 + m

theorem cap_fits (hm : 2 ≤ m) : 2 * cap m + 1 ≤ E m := by
  have a : m+1 ≤ (m+1)^401 := Nat.le_self_pow (by decide) _
  have b : 405 ≤ (m+1)^599 :=
    (by decide : 405 ≤ 2^9).trans ((Nat.pow_le_pow_left (by omega : 2 ≤ m+1) _).trans
      (Nat.pow_le_pow_right (by omega) (by decide : 9 ≤ 599)))
  have c : 405 * (m+1)^401 ≤ (m+1)^1000 := by
    exact (Nat.mul_le_mul_right _ b).trans_eq (Nat.pow_add _ 599 401).symm
  unfold cap
  exact Nat.le_trans (by omega : 2*(201*(m+1)^401+m)+1 ≤ 405*(m+1)^401)
    (c.trans Nat.lt_two_pow_self.le)

private theorem translated (deg : p.natDegree ≤ 200) (bd : ∀ i, (p.coeff i).natAbs ≤ m)
    (hs : s ≤ m) (hm : 2 ≤ m) (k : ℕ) :
    ((taylor (s : ℤ) p).coeff k).natAbs ≤ 201 * (m+1)^401 := by
  have hd := natDegree_hasseDeriv_le p k
  rw [taylor_coeff,eval_eq_sum_range' (by omega : (hasseDeriv k p).natDegree < 201)]
  apply (Int.natAbs_sum_le _ _).trans
  have term (i : ℕ) (hi : i ∈ range 201) :
      ((hasseDeriv k p).coeff i * (s : ℤ)^i).natAbs ≤ (m+1)^401 := by
    rw [hasseDeriv_coeff]
    by_cases h : 200 < i+k
    · rw [coeff_eq_zero_of_natDegree_lt (deg.trans_lt h)]
      simp
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,Int.natAbs_natCast]
    have a : (i+k).choose k ≤ (m+1)^200 :=
      (choose _ _).trans ((Nat.pow_le_pow_left (by omega : 2 ≤ m+1) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have b : s^i ≤ (m+1)^200 :=
      (Nat.pow_le_pow_left (by omega : s ≤ m+1) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    have c := Nat.mul_le_mul (Nat.mul_le_mul a ((bd (i+k)).trans (Nat.le_succ m))) b
    rw [← Nat.pow_succ, ← Nat.pow_add] at c
    exact c
  simpa only [card_range,smul_eq_mul] using sum_le_card_nsmul _ _ _ term

noncomputable def changePoly (p : ℤ[X]) (s k : ℕ) (a : ℤ) :=
  taylor (s : ℤ) p - C (p.eval (s : ℤ)) - monomial k a

theorem change_zero (hk : 0 < k) : (changePoly p s k a).coeff 0 = 0 := by
  simp [changePoly,coeff_monomial,hk.ne',taylor_coeff_zero]

theorem change_bound (deg : p.natDegree ≤ 200) (bd : ∀ i, (p.coeff i).natAbs ≤ m)
    (hs : s ≤ m) (hm : 2 ≤ m) (hk : 0 < k) (ha : a.natAbs ≤ m) (i : ℕ) :
    ((changePoly p s k a).coeff i).natAbs ≤ cap m := by
  by_cases h : i = 0
  · rw [h,change_zero hk]; exact Nat.zero_le _
  have b := translated deg bd hs hm i
  simp only [changePoly,coeff_sub,coeff_C,if_neg h,sub_zero,coeff_monomial]
  unfold cap
  split <;> omega

theorem pivot_size (ha : a.natAbs ≤ m) (hk : k ≤ 200) (hm : 2 ≤ m)
    (hK : E m ≤ K) (hd : d ≤ K) :
    (a*(d : ℤ)^k).natAbs + K + m ≤ E K := by
  have l := (E_gt m).le.trans hK
  have c := cap_fits (hm.trans l)
  have hp : d^k ≤ (K+1)^200 :=
    (Nat.pow_le_pow_left (hd.trans (Nat.le_succ _)) _).trans
      (Nat.pow_le_pow_right (by omega) hk)
  have b := Nat.mul_le_mul (ha.trans (l.trans (Nat.le_succ _))) hp
  rw [← Nat.pow_succ'] at b
  have u : a.natAbs * d^k ≤ (K+1)^401 :=
    b.trans (Nat.pow_le_pow_right (by omega) (by decide : 201 ≤ 401))
  rw [Int.natAbs_mul, Int.natAbs_pow,Int.natAbs_natCast]
  unfold cap at c
  omega

end TheoremB.Polys
