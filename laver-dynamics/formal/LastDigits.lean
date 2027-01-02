import SmallStep

/-! Split the labels in Lemma 16 by inspecting the upper fifteen digits first. -/
namespace Laver.Dynamics.Diagonal
open Gamma11

theorem last_digits {x : Nat} (pos : 1 ≤ x) (top : x < 2^256-3) :
    (∃ y, 1 ≤ y ∧ y ≤ 65534 ∧ x = repeatBits 16 16 y) ∨
    (∃ s, 16 ∣ s ∧ 16 ≤ s ∧ s+16 ≤ 256 ∧ 1 ≤ x/2^s%2^16 ∧ x/2^s%2^16 ≤ 65534) ∨
    (∃ y i, y ≤ 65534 ∧ y%2 = 0 ∧ 1 ≤ i ∧ i ≤ 65534 ∧ x = repeatBits 16 16 y + i) := by
  have fit : x/2^16 < 2^(15*16) := by omega
  rcases digit_cases fit with ⟨y,small,eq⟩ | ⟨s,mult,span,lo,hi⟩
  · have dec := Nat.mod_add_div x (2^16)
    rw [eq] at dec
    have base : repeatBits 16 16 (2*y) = 2^16 * repeatBits 16 15 y := by
      rw [repeatBits,ite_eq_left (by omega),show 2*y/2 = y by omega,Nat.zero_add]
    by_cases zero : x%2^16 = 0
    · have nz : y ≠ 0 := by intro h; rw [h,repeatBits_zero] at dec; omega
      left
      exact ⟨2*y,by omega,by omega,by rw [base]; omega⟩
    by_cases full : x%2^16 = 2^16-1
    · have next : x = repeatBits 16 16 (2*y+1) := by
        rw [repeatBits,ite_eq_right (by omega),show (2*y+1)/2 = y by omega]
        omega
      have last : 2*y+1 ≠ 2^16-1 := by
        intro h
        rw [h,repeatBits_last] at next
        omega
      exact Or.inl ⟨2*y+1,by omega,by omega,next⟩
    exact Or.inr (Or.inr ⟨2*y,x%2^16,by omega,by omega,by omega,by omega,by rw [base]; omega⟩)
  · right; left
    refine ⟨16+s,Nat.dvd_add (Nat.dvd_refl _) mult,by omega,by omega,?_⟩
    rw [Nat.pow_add,← Nat.div_div_eq_div_mul]
    exact ⟨lo,hi⟩

end Laver.Dynamics.Diagonal
