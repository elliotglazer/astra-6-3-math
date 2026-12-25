import Transitions

namespace Laver.Dynamics.Diagonal

/-- A transition from the table of Lemma 13, at the 256-bit cap. -/
def SmallStep (y : Nat) : Prop :=
  ∃ b β z, 1 ≤ b ∧ b ≤ 65534 ∧ β < 16 ∧ y < z ∧ z ≤ 65534 ∧
    act 256 b β = 16 ∧ 16 ≤ act 256 y β ∧ table 256 y b = z

end Laver.Dynamics.Diagonal
