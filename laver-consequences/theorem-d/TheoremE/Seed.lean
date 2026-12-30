import TheoremE.Certificate
import TheoremE.Instructions
import TheoremE.Realize

/-! Generate the initial argument stack by a second finite chain. The only
numeral depending on the chosen hierarchy index in this description is n. -/

namespace TheoremE.Machine
open Q5Bounds.Q5.Lower.Hierarchy

def Push (x y : Nat) := ∃ i k,
  x = pair i k ∧ y = pair (i+1) (applyTo (op i) k)

def pushCode : Represents Push := by
  intro Γ B s m n x y
  let i := (here s).up
  let k := here s.push
  let src := node i k
  let dst := node (i.add (lit _ 1)) (mkApplyTo (mkOp i) k)
  exact someVal (someVal ((x.up.up.eq src).and (y.up.up.eq dst)))

theorem stack_iff (n i k : Nat) :
    Loop Push i (pair 0 (stack n 0)) (pair i k) ↔ k = stack n i := by
  have step (j : Nat) : Push (pair j (stack n j)) (pair (j+1) (stack n (j+1))) :=
    ⟨j,stack n j,rfl,rfl⟩
  constructor
  · intro h
    obtain ⟨f,first,last,moves⟩ := h.trace
    have aux (j) (le : j ≤ i) : f j = pair j (stack n j) := by
      induction j with
      | zero => exact first
      | succ j ih =>
        obtain ⟨a,b,eq,next⟩ := moves j le
        obtain ⟨rfl,rfl⟩ := pair_eq.mp ((ih (by omega)).symm.trans eq)
        exact next
    exact (pair_eq.mp (last.symm.trans (aux i le_rfl))).2
  · rintro rfl
    exact loopOf (fun j ↦ pair j (stack n j)) i (fun j _ ↦ step j)

theorem computed (n y : Nat) :
    (∃ k, Loop Push n (pair 0 (stack n 0)) (pair n k) ∧
      Run (ret (op n) k) (ret y 0)) ↔ y = fastEpsilon n := by
  constructor
  · rintro ⟨k,h,g⟩
    rw [(stack_iff ..).mp h] at g
    exact result g (epsilonRun n)
  · rintro rfl
    exact ⟨_,(stack_iff ..).mpr rfl,epsilonRun n⟩

def start (n : Nat) : Start (fastEpsilon n) := by
  intro Γ B s out y
  let index := lit s n
  let init := node (lit s 0) (mkApplyTo (lit s 0) (mkApplyTo index (lit s 0)))
  let k := here s
  let builds := iterate pushCode index.up init.up (node index.up k)
  let beginState := mkRet (mkOp index.up) k
  let endState := mkRet y (lit _ 0)
  let run := someVal (iterate edgeCode (here s.push) beginState.up endState.up.up)
  exact (someVal (builds.and run)).rest (fun z ↦ computed n (out z))

end TheoremE.Machine
