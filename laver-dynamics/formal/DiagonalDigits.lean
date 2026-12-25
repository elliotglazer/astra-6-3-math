import Midpoint

namespace Laver.Dynamics.Diagonal

def digit (p n : Nat) := 2^(p^(n+1)) - 2^(p^n)

/-- Sum the digits indexed by the set bits of the low n bits of j,
reading from the most significant of these bits downwards. -/
def pi (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, j =>
    let k := j % 2^(n+1)
    if k < 2^n then pi p n k else digit p n + pi p n (k - 2^n)

theorem low {n j : Nat} (p : Nat) (h : j < 2^n) :
    pi p (n+1) j = pi p n j := by
  have fit := Nat.lt_trans h (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n))
  simp only [pi, Nat.mod_eq_of_lt fit, ite_eq_left h]

theorem high {n j : Nat} (p : Nat) (h : 2^n ≤ j) (fit : j < 2^(n+1)) :
    pi p (n+1) j = digit p n + pi p n (j - 2^n) := by
  simp only [pi, Nat.mod_eq_of_lt fit, ite_eq_right (Nat.not_lt.mpr h)]

theorem zero (p n : Nat) : pi p n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [low p (Nat.two_pow_pos n), ih]

theorem single {p n i : Nat} (hi : i < n) : pi p n (2^i) = digit p i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have fit := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
    by_cases h : i = n
    · subst i
      rw [high p (Nat.le_refl _) fit, Nat.sub_self, zero, Nat.add_zero]
    rw [low p (Nat.pow_lt_pow_right (by decide) (show i < n by omega)), ih (by omega)]

theorem ones {p : Nat} (hp : 2 ≤ p) (n : Nat) :
    pi p n (2^n - 1) = 2^(p^n) - 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have pos := Nat.two_pow_pos n
    rw [high p (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega),
      show 2^(n+1) - 1 - 2^n = 2^n - 1 by rw [Nat.pow_succ]; omega, ih, digit]
    have h := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.pow_le_pow_right (by omega : 0 < p) (Nat.le_succ n))
    have b := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ p^n from Nat.pow_pos (by omega))
    change 2^(p^n) ≤ 2^(p^(n+1)) at h
    omega

theorem step {p n r : Nat} (hp : 2 ≤ p) (hr : r+1 < 2^n) :
    ∃ s D : Nat, s < n ∧ 2^(p^(s+1)) ∣ D ∧ pi p n r = D + (2^(p^s)-2) ∧
      pi p n (r+1) = D + digit p s := by
  induction n generalizing r with
  | zero => simp at hr
  | succ n ih =>
    rcases Nat.lt_trichotomy (r+1) (2^n) with h | h | h
    · obtain ⟨s,D,hs,hd,e,f⟩ := ih h
      rw [low p (show r < 2^n by omega), low p h]
      exact ⟨s,D,by omega,hd,e,f⟩
    · refine ⟨n,0,Nat.lt_succ_self _,Nat.dvd_zero _,?_,?_⟩
      · rw [low p (show r < 2^n by omega), show r = 2^n-1 by omega, ones hp, Nat.zero_add]
      · rw [h, single (Nat.lt_succ_self n), Nat.zero_add]
    · have fit : r - 2^n + 1 < 2^n := by rw [Nat.pow_succ] at hr; omega
      obtain ⟨s,D,hs,hd,e,f⟩ := ih fit
      have dv : 2^(p^(s+1)) ∣ digit p n :=
        Nat.dvd_sub
          (Nat.pow_dvd_pow _ (Nat.pow_le_pow_right (by omega) (by omega)))
          (Nat.pow_dvd_pow _ (Nat.pow_le_pow_right (by omega) hs))
      refine ⟨s,digit p n + D,by omega,Nat.dvd_add dv hd,?_,?_⟩
      · rw [high p (show 2^n ≤ r by omega) (by omega), e, Nat.add_assoc]
      · rw [high p (show 2^n ≤ r+1 by omega) hr, show r+1-2^n = r-2^n+1 by omega,
          f, Nat.add_assoc]

end Laver.Dynamics.Diagonal
