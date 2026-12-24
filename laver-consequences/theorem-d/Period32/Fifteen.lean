import Period32.Residual

/-! Enumerate the layer with fifteen leaves, ordering the trees by size.
A projected mismatch, a residual pair or an ordinary comparison suffices. -/
namespace Period32.Power.Fifteen
open Q5Bounds LDTerm
open private same from Period32.Seven

def covered (i : Nat) (a b : LDTerm) :=
  (Search.sample a != Search.sample b) ||
    ((extra i).any fun t ↦ same a t.1 && same b t.2) ||
    Search.comparePair 11 a b

def block (i : Nat) := (Check.trees 14 i).all fun a ↦
  (Check.trees 14 (13-i)).all (covered i a)

-- Bound peak memory by checking one block at a time.
set_option Elab.async false

theorem block2 : block 2 = true := by decide +kernel
theorem block3 : block 3 = true := by decide +kernel
theorem block4 : block 4 = true := by decide +kernel
theorem block5 : block 5 = true := by decide +kernel
theorem block6 : block 6 = true := by decide +kernel

end Period32.Power.Fifteen
