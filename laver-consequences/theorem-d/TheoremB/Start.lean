import TheoremB.Bounds
import TheoremE.Charge

/-! The first few iterates pay for the tower and the exponential envelope. -/

namespace TheoremB
open Q5Bounds.Q5.Lower.Hierarchy TheoremD.Comparison
set_option exponentiation.threshold 1000

def F (i : Nat) : Fn := (step 0 : Op)^[i] Nat.succ
theorem F_ok (i : Nat) : (dom 1).ok (F i) :=
  (iter_ok (dom 1) (step_ok 0) i).1 _ succ_ok

theorem F_le {i j : Nat} (h : i ≤ j) (x : Nat) : F i x ≤ F j x :=
  iter_le (dom 1) (step_ok 0) (step_ok 0) ((dom 2).refl (step_ok 0)) h _ succ_ok _ trivial

theorem F_reps {x i j : Nat} (h : j ≤ x+1) : (F i)^[j] x ≤ F (i+1) x := by
  have e : F (i+1) = (step 0 : Op) (F i) := Function.iterate_succ_apply' _ _ _
  rw [e]
  exact op_base (k := 0) (F_ok i) h

theorem F_two {x : Nat} (hx : 1 ≤ x) : 2^x ≤ F 2 x := by
  have aux (k : Nat) : 2^k ≤ (F 1)^[k] x := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [Nat.pow_succ', Function.iterate_succ_apply']
      exact (Nat.mul_le_mul_left _ ih).trans (TheoremE.Charge.double _)
  exact (aux x).trans (F_reps (Nat.le_succ x))

theorem F_three {x : Nat} (hx : 120 ≤ x) : 2^(2^(2^x)) ≤ F 3 x := by
  have two {a b : Nat} (ab : a ≤ b) (hb : 1 ≤ b) : 2^a ≤ F 2 b :=
    (Nat.pow_le_pow_right (by decide) ab).trans (F_two hb)
  have h : 1 ≤ x := by omega
  have h' (z) : z ≤ F 2 z := (F_ok 2).2.1 _ trivial
  exact (two (two (F_two h) (h.trans (h' x))) ((h.trans (h' x)).trans (h' _))).trans
    (F_reps (i := 2) (j := 3) (by omega))

theorem F_E {x : Nat} (hx : 120 ≤ x) : E x ≤ F 3 x := by
  have h : x*1000 ≤ 2^x := by
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ x hx ih => rw [Nat.pow_succ]; omega
  have l : (x+1)^1000 ≤ 2^(2^x) := by
    calc
      _ ≤ (2^x)^1000 := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = 2^(x*1000) := (Nat.pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) h
  exact (Nat.pow_le_pow_right (by decide) l).trans (F_three hx)

theorem tower_succ (k : Nat) : tower (k+1) = 2^tower k :=
  Function.iterate_succ_apply' _ _ _

theorem tower_mono {i j : Nat} (h : i ≤ j) : tower i ≤ tower j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [tower_succ]; exact ih.trans Nat.lt_two_pow_self.le

theorem T_large : 600 ≤ T := by
  have h : 600 ≤ tower 4 := by decide
  exact h.trans (tower_mono (by decide : 4 ≤ 250))

theorem F_T : T ≤ F 4 120 := by
  have aux (k : Nat) : tower (3*k) ≤ (F 3)^[k] 120 := by
    induction k with
    | zero => exact Nat.le_of_lt (by decide : 1 < 120)
    | succ k ih =>
      rw [Nat.mul_succ,tower_succ,tower_succ,tower_succ,Function.iterate_succ_apply']
      have y : 120 ≤ (F 3)^[k] 120 := (iter_ok (dom 0) (F_ok 3) k).2.1 _ trivial
      have p {a b : Nat} (ab : a ≤ b) : 2^a ≤ 2^b := Nat.pow_le_pow_right (by decide) ab
      exact (p (p (p ih))).trans (F_three y)
  exact (tower_mono (by decide : 250 ≤ 3*121)).trans
    ((aux 121).trans (F_reps (by decide)))

def A : Op := step 2 (step 1) (step 0)
theorem A_ok : (dom 2).ok A := ((step_ok 2).1 _ (step_ok 1)).1 _ (step_ok 0)

theorem start {x : Nat} (hx : 120 ≤ x) : F 4 x ≤ A Nat.succ x :=
  (op_reps (k := 0) (i := 4) succ_ok (by omega : 4 ≤ x+1)).trans
    (op_le (Nat.succ_le_succ (Nat.zero_le x)) _ succ_ok x trivial)

theorem start_good : Good (A Nat.succ) :=
  ⟨A_ok.1 _ succ_ok,fun x hx ↦ (F_E hx).trans ((F_le (by decide : 3 ≤ 4) x).trans (start hx))⟩
end TheoremB
