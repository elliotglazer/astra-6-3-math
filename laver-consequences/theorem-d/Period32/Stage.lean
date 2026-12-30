import Period32.Finish
import Period32.Level

/-! Consequences of the sufficiency of the return test at any one length.
The iteration graph allows statements at an individual crossing. -/
namespace Period32.Power
open Q5Bounds LDTerm

namespace Stage
variable {n m : Nat} {X : Type} {op : X → X → X} {x : X}

theorem periodic (stage : Stage n) (ld : LD op)
    (ret : ∃ j : Nat, 0 < j ∧ (fun y ↦ op y x)^[j] x = x) :
    Tests op x (n+3) ↔ NoReturn op x n := by
  rw [cyclicReturns ld ret]
  obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make ret
  obtain ⟨t,_⟩ := Orbit.restrict ld cyc
  obtain ⟨d,_,rfl⟩ := Cyclic.binary t
  change Tests op (c 1) (n+3) ↔
    (app (comb n) gen).eval op (c 1) ≠ gen.eval op (c 1)
  rw [cycleTests ld cyc,stage_iff stage,Ne,cycleEq ld cyc,restore]
  rfl

theorem sizes (stage : Stage n) :
    Fits (n+3) m ↔ ∃ d, Chain n d ∧ 2^d ≤ m := by
  refine ⟨chainOfTest,?_⟩
  rintro ⟨d,p,lo⟩
  exact (standardFits (stage d ((p.live_iff d).mpr le_rfl))).enlarge lo

theorem minimum (stage : Stage n) {d : Nat} (p : Chain n d) :
    Minimum (n+3) (2^d) := by
  refine ⟨stage.sizes.mpr ⟨_,p,le_rfl⟩,?_⟩
  intro s test
  obtain ⟨j,le,h⟩ := restrictFits test
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((p.live_iff _).mp (necessary h))).trans le

theorem exactMinimum (stage : Stage n) :
    Minimum (n+3) m ↔ ∃ d, Chain n d ∧ m = 2^d := by
  constructor
  · intro ok
    obtain ⟨d,p,le⟩ := chainOfTest ok.1
    exact ⟨d,p,Nat.le_antisymm (ok.2 _ (stage.minimum p).1) le⟩
  · rintro ⟨d,p,rfl⟩
    exact stage.minimum p

end Stage

/-- For lengths of at least five, the unrestricted test is equivalent to
distinguishing two equal-length mixed combs whenever the stage holds. -/
theorem Stage.pair {k : Nat} (stage : Stage (k+2)) {X : Type}
    {op : X → X → X} {x : X} (ld : LD op)
    (ret : ∃ j : Nat, 0 < j ∧ (fun y ↦ op y x)^[j] x = x) :
    Tests op x (k+2+3) ↔
    (Spine.word (Spine.allLeft (k+2))).eval op x ≠ (Spine.word (Spine.twoRight k)).eval op x :=
  (stage.periodic ld ret).trans
    ((Spine.separate_iff ld ret k).symm.trans (Spine.singlePair ld ret k))

end Period32.Power
