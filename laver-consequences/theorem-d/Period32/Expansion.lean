import Period32.All

/-! A purely finite version of the test, using only expansions of binary trees. -/
namespace Period32.Power
open Q5Bounds Q5 LDTerm

open private Word word wordOp wordLD evalWord joinSetoid from Q5Bounds.Tables.LDTerms

theorem valid_iff (a b : LDTerm) :
    Valid a b ↔ ∃ c, Expands a c ∧ Expands b c := by
  constructor
  · intro h
    have e := h Word wordOp wordLD (word gen)
    rw [evalWord,evalWord] at e
    exact Quotient.exact e
  · rintro ⟨c,ha,hb⟩ X op ld x
    exact (ha.eval_eq ld x).trans (hb.eval_eq ld x).symm

def Certificate (k m : Nat) : Prop :=
  ∃ (op : Fin m → Fin m → Fin m) (x : Fin m), LD op ∧
    Function.Injective (fun y ↦ op y x) ∧
    ∀ a b : LDTerm, leaves a + leaves b ≤ k → a.eval op x = b.eval op x →
      ∃ c, Expands a c ∧ Expands b c

theorem certificate_iff (k m : Nat) : Certificate k m ↔ Fits k m := by
  simp only [Fits,Tests,valid_iff,Certificate]

theorem finite_iff : (∀ k, ∃ m, Certificate k m) ↔ Unbounded := by
  simp only [certificate_iff,total_iff]

/-- The least crossing of a given exponent stays crossed. -/
theorem rising {d e : Nat} (le : d ≤ e) : period d 1 ≤ period e 1 := by
  apply (tables d).firstZero_le_of_zero (period_spec d 1) (period_spec e 1).1
  rw [← (tables e).projection (tables d) (Nat.pow_dvd_pow 2 le),
    (period_spec e 1).2.1,Nat.zero_mod]

noncomputable def threshold (h : Unbounded) (k : Nat) : Nat := by
  classical
  exact Nat.find (h k)

theorem threshold_iff (h : Unbounded) (k d : Nat) :
    threshold h k ≤ d ↔ 2^k ≤ period d 1 := by
  classical
  exact ⟨fun le ↦ (Nat.find_spec (h k)).trans (rising le),fun hi ↦ Nat.find_min' (h k) hi⟩

end Period32.Power
