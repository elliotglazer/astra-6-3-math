import Period32.Layers

/-! Enumerate all pairs of total length fourteen with at least three leaves
on each side. Isolate a short list of comparisons for separate proofs. -/
namespace Period32.Power.Fourteen
open Q5Bounds LDTerm
open private same same_iff from Period32.Seven

scoped infixl:70 " ◇ " => Q5Bounds.LDTerm.app

def num : Nat → LDTerm
  | 0 => gen
  | 1 => gen
  | n+2 => num (n+1) ◇ gen

def s := num 4 ◇ num 2
def w := num 3 ◇ num 2
def r := num 5 ◇ comb 2
def p := comb 2 ◇ (comb 2 ◇ gen)
def q := (gen ◇ (comb 2 ◇ gen ◇ gen)) ◇ gen

def extra : List (LDTerm × LDTerm) :=
  [(comb 2, r ◇ comb 2), (comb 2, r ◇ gen ◇ num 2),
   (comb 3, gen ◇ (w ◇ gen ◇ gen ◇ gen ◇ gen)),
   (comb 4, s ◇ comb 2), (comb 4, num 6 ◇ comb 2), (comb 5, r),
   (gen ◇ (gen ◇ (num 2 ◇ num 2)), r), (gen ◇ (gen ◇ num 4), r),
   (gen ◇ (num 2 ◇ comb 2), r), (num 2 ◇ comb 3, r), (p,q), (q,p)]

def covered (a b : LDTerm) :=
  (Search.sample a != Search.sample b) || (extra.any fun t ↦ same a t.1 && same b t.2) ||
    Search.comparePair 10 a b

def block (i : Nat) := (Check.trees 13 i).all fun a ↦
  (Check.trees 13 (12-i)).all (covered a)

-- Serialize these independent kernel reductions to limit peak memory.
set_option Elab.async false

theorem block2 : block 2 = true := by decide +kernel
theorem block3 : block 3 = true := by decide +kernel
theorem block4 : block 4 = true := by decide +kernel
theorem block5 : block 5 = true := by decide +kernel
theorem block6 : block 6 = true := by decide +kernel

end Period32.Power.Fourteen
