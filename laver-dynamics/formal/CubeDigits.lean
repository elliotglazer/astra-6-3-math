import Midpoint

namespace Laver.Dynamics.Diagonal
open Words Gamma11 Gamma11.Backward

theorem repeat_split (b a n x y : Nat) (fit : a ≤ n) (low : x < 2^a) :
    repeatBits b n (x + 2^a*y) =
      repeatBits b a x + 2^(a*b)*repeatBits b (n-a) y := by
  induction a generalizing n x with
  | zero =>
    have : x = 0 := by omega
    simp [this,repeatBits]
  | succ a ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.pow_succ] at low
      rw [Nat.pow_succ,Nat.mul_right_comm _ 2 y,repeatBits,Nat.add_mul_mod_self_right,
        Nat.add_mul_div_right _ _ (by decide),ih n (x/2) (by omega) (by omega),
        repeatBits,Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc (2^b),
        ← Nat.pow_add,Nat.succ_mul,Nat.add_comm b,Nat.succ_sub_succ]

theorem cube_digits {n k x : Nat} (pos : 0 < n) (fit : x+1 < 2^(k*n)) :
    ∃ H l u, n*n ∣ l ∧ l+n*n ≤ k*n*n ∧ 2^(l+n*n) ∣ H ∧ u+1 < 2^n ∧
      repeatBits n (k*n) x = H+2^l*repeatBits n n u+(2^l-1) ∧
      repeatBits n (k*n) (x+1) = H+2^l*repeatBits n n (u+1) := by
  induction k generalizing x with
  | zero => simp at fit
  | succ k ih =>
    rw [Nat.succ_mul, Nat.pow_add, Nat.mul_comm] at fit
    rw [Nat.succ_mul, Nat.add_mul]
    have split (y z : Nat) (small : y < 2^n) :
        repeatBits n (k*n+n) (y+2^n*z) = repeatBits n n y + 2^(n*n)*repeatBits n (k*n) z := by
      rw [repeat_split n n _ _ _ (by omega) small, Nat.add_sub_cancel]
    let y := x % 2^n
    let z := x / 2^n
    have decomp : x = y + 2^n*z := (Nat.mod_add_div ..).symm
    have small : y < 2^n := Nat.mod_lt _ (Nat.two_pow_pos n)
    rw [decomp, split y z small]
    by_cases more : y+1 < 2^n
    · refine ⟨2^(n*n)*repeatBits n (k*n) z, 0, y, Nat.dvd_zero _, by omega,
        by rw [Nat.zero_add]; exact Nat.dvd_mul_right .., more, ?_, ?_⟩
      · simp [Nat.add_comm]
      · rw [Nat.add_right_comm, split _ _ more]
        simp [Nat.add_comm]
    have two : 2 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) pos
    have carry : y + 2^n*z + 1 = 0 + 2^n*(z+1) := by rw [Nat.mul_succ]; omega
    have next : z+1 < 2^(k*n) := by
      rw [decomp, carry, Nat.zero_add] at fit
      exact Nat.lt_of_mul_lt_mul_left fit
    obtain ⟨H,l,u,mult,span,div,last,old,new⟩ := ih next
    refine ⟨2^(n*n)*H,n*n+l,u,Nat.dvd_add (Nat.dvd_refl _) mult,by omega,?_,last,?_,?_⟩
    · rw [Nat.add_assoc, Nat.pow_add]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) div
    · rw [old, show y = 2^n-1 by omega, repeatBits_last, Nat.pow_add,
        Nat.mul_add, Nat.mul_add, Nat.mul_sub, Nat.mul_one, Nat.mul_assoc]
      have weight := Nat.two_pow_pos (n*n)
      have bound := Nat.mul_le_mul_left (2^(n*n)) (Nat.two_pow_pos l)
      rw [Nat.mul_one] at bound
      omega
    · rw [carry, split _ _ (by omega : 0 < 2^n), repeatBits_zero, Nat.zero_add, new,
        Nat.mul_add, Nat.pow_add, Nat.mul_assoc]

end Laver.Dynamics.Diagonal
