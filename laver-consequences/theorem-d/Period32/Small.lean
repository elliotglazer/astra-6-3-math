import Period32.Spectrum

/-! The first four nonempty test lengths. Back-project the checked
values in the 32-element table and exclude new equalities. -/
namespace Period32.Power
open Q5Bounds LDTerm

private def screen (d : Nat) :=
  (List.range (d+1)).all (fun i ↦ (List.range (d+1-i)).all (fun j ↦
    (Check.trees (d+1) i).all (fun a ↦ (Check.trees (d+1) j).all (fun b ↦
      (Small.value a % 2^d != Small.value b % 2^d) || (Small.value a == Small.value b)))))

private theorem checked (d : Nat) (h : d ≤ 3) : screen d = true := by
  have ok : (List.range 4).all screen = true := by decide +kernel
  exact List.all_eq_true.mp ok d (List.mem_range.mpr (by omega))

theorem smallTest (d : Nat) (h : d ≤ 3) : At d (d+2) := by
  intro a b fit eq
  apply (six_iff 5).mpr le_rfl a b (by omega)
  unfold leaves at fit
  have l := List.all_eq_true.mp (checked d h) (nodes a) (List.mem_range.mpr (by omega))
  have r := List.all_eq_true.mp l (nodes b) (List.mem_range.mpr (by omega))
  have t := List.all_eq_true.mp (List.all_eq_true.mp r a (Check.mem a _ (by omega))) b
    (Check.mem b _ (by omega))
  have le : d ≤ 5 := by omega
  rw [← tableEval_project tables le,← tableEval_project tables le,Small.eval,Small.eval] at eq
  rw [Small.eval,Small.eval]
  simpa only [eq,bne_self_eq_false,Bool.false_or,beq_iff_eq] using t

theorem minSmall (d : Nat) (h : d ≤ 3) : Minimum (d+2) (2^d) := by
  refine ⟨standardFits (smallTest d h),?_⟩
  intro m test
  obtain ⟨e,le,ok⟩ := restrictFits test
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans le
  cases d with
  | zero => exact Nat.zero_le _
  | succ n => exact depthBound (necessary (n:=n) ok)

theorem firstSix (h : Hit) :
    Minimum 2 1 ∧ Minimum 3 2 ∧ Minimum 4 4 ∧ Minimum 5 8 ∧
    Minimum 6 32 ∧ Minimum 7 (2^Q5.q5 h) :=
  ⟨minSmall 0 (by decide),minSmall 1 (by decide),minSmall 2 (by decide),
    minSmall 3 (by decide),minSix,minSeven h⟩

namespace Extension

/-- All collisions of right multiplication by the new generator involve
the new point and its original. -/
theorem onlyCollision {a b : X} (h : op a none = op b none) (ne : a ≠ b) :
    (a = none ∧ b = some ((tables 5).numeral 1)) ∨
    (b = none ∧ a = some ((tables 5).numeral 1)) := by
  have e : project a = project b := cancel 5 (Option.some.inj h)
  cases a with
  | none =>
    cases b with
    | none => exact (ne rfl).elim
    | some b => exact Or.inl ⟨rfl,congrArg some e.symm⟩
  | some a =>
    cases b with
    | none => exact Or.inr ⟨rfl,congrArg some e⟩
    | some b => exact (ne (congrArg some e)).elim

end Extension
end Period32.Power
