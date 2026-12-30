import Consequences.Envelope

namespace Consequences.Budget

theorem scale_exists {k : Nat} (h : 5 ≤ k) : ∃ r : Nat, 4 ^ r * 4 < k ∧ k ≤ 4 ^ (r+2) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : 5 ≤ k
    · obtain ⟨r, lo, hi⟩ := ih e
      by_cases a : k + 1 ≤ 4 ^ (r + 2)
      · exact ⟨r, by omega, a⟩
      refine ⟨r+1, ?_, ?_⟩
      · rw [← Nat.pow_succ]; exact Nat.lt_of_not_ge a
      rw [show r+1+2 = r+2+1 by omega, Nat.pow_succ]
      omega
    exact ⟨0, by simp; omega, by simp; omega⟩

theorem schedule_cost {L a : Nat} (large : 4096 ≤ L) (count : a ≤ (L+1) * 2^(L+1)) :
    a + L ≤ X L := by
  have bound : L+2 ≤ 2^(L+1) := Nat.lt_two_pow_self
  have sq := Nat.mul_le_mul_right (2^(L+1)) bound
  have lower := Nat.mul_le_mul_right L (by omega : 4 ≤ L)
  rw [← Nat.pow_two] at lower
  have exp := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : L+1+(L+1) ≤ L^2)
  rw [Nat.pow_add] at exp
  rw [Nat.succ_mul] at sq
  unfold X
  omega

end Consequences.Budget
