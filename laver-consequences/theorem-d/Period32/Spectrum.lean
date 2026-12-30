import Period32.All

/-! The exceptional equation characterizes complete tests at seven leaves.
Without the cancellation requirement a one-point extension suffices. -/
namespace Period32.Power
open Q5Bounds LDTerm Q5 Q5.Lower

theorem detects {X : Type} [Finite X] {op : X → X → X} {x : X} (ld : LD op)
    (inj : Function.Injective (fun y ↦ op y x)) :
    Tests op x 7 ↔ op (op x (op x (op x (op x x)))) x ≠ x := by
  obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make (returns inj)
  obtain ⟨t,_⟩ := Orbit.restrict ld cyc
  obtain ⟨d,_,rfl⟩ := Cyclic.binary t
  change Tests op (c 1) 7 ↔ lhs.eval op (c 1) ≠ gen.eval op (c 1)
  rw [cycleTests ld cyc,seven_iff,Ne,cycleEq ld cyc,← Ne,fails]

theorem exists_iff : (∃ m, Fits 7 m) ↔ Hit := by
  constructor
  · rintro ⟨m,ok⟩
    obtain ⟨d,_,h⟩ := restrictFits ok
    exact ⟨d,(seven_iff _).mp h⟩
  · exact fun h ↦ ⟨_,(minSeven h).1⟩

/-- This version uses the original arithmetic encoding, via equivalence. -/
theorem code_iff : (∃ w, witnessed matrix w) ↔ ∃ m, Fits 7 m :=
  exact_iff.trans exists_iff.symm

theorem generalLower (q : Nat → Nat)
    (least : ∀ k d, q k ≤ d ↔ 2^k ≤ period d 1)
    {n m : Nat} (ok : Fits (n+3) m) : 2^(q^[n] 1) ≤ m := by
  obtain ⟨d,le,h⟩ := restrictFits ok
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((combThreshold q least n d).mp (necessary h))).trans le

namespace Extension

abbrev X := Option (Fin 32)

def project : X → Fin 32
  | none => (tables 5).numeral 1
  | some i => i

def op (a b : X) : X := some ((tables 5).op (project a) (project b))

theorem ld : LD op := fun a b c ↦ congrArg some
  ((tables 5).left_distrib (project a) (project b) (project c))

theorem projected (a : LDTerm) :
    project (a.eval op none) = a.eval (tables 5).op ((tables 5).numeral 1) := by
  induction a with
  | gen => rfl
  | app a b ha hb => exact congrArg₂ (tables 5).op ha hb

theorem tests : Tests op none 7 := by
  intro a b fit eq
  have same := (projected a).symm.trans ((congrArg project eq).trans (projected b))
  have ce := (cycleEq (tables 5).left_distrib (standard 5) a b).mp same
  rcases Check.classify fit ce with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact fun _ _ ld x ↦ obvious h ld x
  · simp [lhs,LDTerm.eval,op] at eq
  · simp [lhs,LDTerm.eval,op] at eq

theorem collision : ¬ Function.Injective (fun y ↦ op y none) := by
  intro injective
  have := injective (a₁ := none) (a₂ := some ((tables 5).numeral 1)) rfl
  contradiction

end Extension
end Period32.Power
