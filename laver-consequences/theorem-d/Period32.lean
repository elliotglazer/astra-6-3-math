import Period32.Dictionary
import Period32.Interleave
import Period32.ThroughFifteen
import Period32.Rigidity
import Period32.Tail
import Period32.Small
import Period32.Bounds
import Period32.Orbit
import Period32.Consistency

/-! A finite equation with a large first counterexample and long refutations. -/
namespace Period32
open Q5Bounds Q5 Q5.Lower TheoremD TheoremE.Charge
open LaverWA0 WholenessProof YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

def Fails (s : Nat) := ∃ t : FiniteTable s, t.mul 1 16 ≠ 0

theorem firstFailure (h : Hit) :
    Fails (2^q5 h) ∧ ∀ s, Fails s → 2^q5 h ≤ s := by
  refine ⟨⟨tables _,(single _).mpr (q5_spec h).1⟩,?_⟩
  rintro s ⟨t,ne⟩
  obtain ⟨d,_,rfl⟩ := Cyclic.binary t
  exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt fun lt ↦
    Nat.not_lt_of_ge ((single t).mp ne) ((q5_spec h).2 d lt))

/-- Exact minimum over all left-distributive operations, with no
finiteness assumption on the ambient type. -/
theorem firstReturn (h : Hit) :
    BadReturn (2^q5 h) ∧ ∀ n, BadReturn n → 2^q5 h ≤ n := by
  obtain ⟨⟨t,ne⟩,le⟩ := firstFailure h
  refine ⟨Orbit.ofTable t ne,?_⟩
  rintro n ⟨pos,A,op,ld,x,ret,bad⟩
  obtain ⟨s,c,cyc,rfl,minimal⟩ := Orbit.make (op:=op) (x:=x) ⟨n,pos,ret⟩
  have fails : Fails s := by
    apply Classical.byContradiction
    intro hn
    apply bad
    apply Orbit.ofCycle ld cyc
    exact fun u ↦ Classical.byContradiction fun v ↦ hn ⟨u,v⟩
  exact (le s fails).trans (minimal n pos ret)

/-- The premise can itself be expressed entirely in finite algebra. -/
theorem algebraic (failure : ∃ s, Fails s) :
    (∃ w, witnessed matrix w) ∧
    (∀ d : HilbertDerivation ZFCsuperhuge [] barrier.neg,
      2^second 2047 * second 2047 < proofSize d) ∧
    (∀ d : HilbertDerivation (Deduction.plus ZFCsuperhuge barrier) [] .falsum,
      second 2048 < proofSize d ∧ (second 2047 < height d ∨ second 2047 < width d)) := by
  obtain ⟨s,t,ne⟩ := failure
  obtain ⟨n,_,rfl⟩ := Cyclic.binary t
  have h : Hit := ⟨n,(single t).mp ne⟩
  exact ⟨exact_iff.mpr h,fun d ↦ (refutation h d).1,contradiction h⟩

end Period32

namespace Period32.Power.Spine
open Q5Bounds Q5

/-- Through fifteen occurrences the two mixed combs also certify the
test for arbitrary equations at the same point. -/
theorem pairTest {k : Nat} (bound : k + 2 ≤ 12) {X : Type}
    {op : X → X → X} {x : X} (ld : LD op)
    (ret : ∃ j : Nat, 0 < j ∧ (fun y ↦ op y x)^[j] x = x) :
    Tests op x (k+2+3) ↔
    (word (allLeft (k+2))).eval op x ≠ (word (twoRight k)).eval op x :=
  (stages15 bound).pair ld ret

/-- The sixteen six-leaf mixed combs have the same size spectrum as
the test for all equations through seven occurrences. -/
theorem sixLeaves {m : Nat} : LevelSize 4 m ↔ Fits 7 m :=
  sizes.trans (sizes14 (n:=4) (by decide)).symm

theorem sixLeafMinimum (h : Hit) :
    LevelSize 4 (2^q5 h) ∧ ∀ m, LevelSize 4 m → 2^q5 h ≤ m :=
  ⟨sixLeaves.mpr (minSeven h).1, fun m ok ↦ (minSeven h).2 m (sixLeaves.mp ok)⟩

end Period32.Power.Spine
