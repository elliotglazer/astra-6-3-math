import Exceptional

/-! The bounded transition of F17. The induction keeps the bounds on the
column and action input even though the final diagonal needs less. -/
namespace Laver.Dynamics.Diagonal

def Transition (w x : Nat) : Prop :=
  ∃ b β z, 1 ≤ b ∧ b ≤ 2^w-2 ∧ β < w ∧ x < z ∧ z ≤ 2^w-2 ∧
    act (256*w) b β = w ∧ w ≤ act (256*w) x β ∧ table (256*w) x b = z

def Ready (w x : Nat) : Prop :=
  table (256*w) x (2^(w-1)) = 0 ∨ Transition w x

def CasesAt (s : Nat) : Prop :=
  let w := 256^s
  ∀ x, 1 ≤ x → x ≤ 2^w-2 → Ready w x ∨ x = 2^w-2^(256^(s-1))

end Laver.Dynamics.Diagonal
