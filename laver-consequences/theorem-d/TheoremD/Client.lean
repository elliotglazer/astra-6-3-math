import TheoremD.Project
import Q5Bounds.Q5.Lower.UniformBound

/-! Reconnect the uniform compiler to a supplied seed. The proof uses the
program before its table is chosen (FiniteReflection), and the initialization
and evaluation steps from Graph and Reduction at the lower order. -/

namespace TheoremD
open Q5Bounds Q5 Q5.Lower FiniteTable
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open MovePullFunding (Base)
open private programAt from Q5Bounds.Q5.Lower.FiniteReflection

variable {m L V rank child d : Nat}

/-- The published compiler's installation procedure needs only the indicated lift. -/
theorem prepare (wide : rank+2 ≤ V) (sub : child+2 ≤ V)
    (input : LiftData tables m (last V (d+11) + 1) (rank+2)) :
    ∃ t : Base m V, Ready tables t ⟨rank+2, by omega⟩ rank child d := by
  let j : Fin (V+1) := ⟨rank+2, by omega⟩
  have lo : 2 ≤ j.val := by change 2 ≤ rank+2; omega
  obtain ⟨s,p,w,q,r,J,G,funds,win,relay⟩ := initialise (j := j) (d := d+11) input lo
  obtain ⟨t,u,a,fs,run,_,rows,key,fit,slot,_,plan,crit,_⟩ := funds.install wide sub
  exact ⟨t,run,s.coords,a,p,w,q,r,_,_,J,u,key,fit,
    publish win relay rows crit (fit 0),slot,plan⟩

theorem run {p : Matrix} {j : Fin (V+1)} {code : Op}
    (program : ProgramAt p V d rank child j code) (hp : RawEndpoint.Bounded p)
    (wide : 12 ≤ V) (fits : formulaRank (NumericalEndpoint.translate p) + 1 ≤ V)
    (point : j.val = rank+2) (sub : child+2 ≤ V)
    (input : LiftData tables m (last V (cutCost d 18 + 11) + 1) (rank+2)) :
    ∃ n, n < m ∧ witnessed p n := by
  have ok : rank+2 ≤ V := by omega
  obtain ⟨s, ready⟩ := prepare (d := cutCost d 18) ok sub input
  rw [← show j = ⟨rank+2, by omega⟩ from Fin.ext point] at ready
  apply Clock.witness (C := fun t ↦ Services tables t j rank child (cutCost d 18))
    hp wide fits ready.1 ready.2
  · exact fun services rows ↦ services.keep rows
  · exact fun t E keep money services k caller ↦
      ⟨code, [k], program _ t E keep money services k caller⟩

private theorem withinBill (le : d ≤ capCost L) :
    last (capCost L) (cutCost d 18 + 11) + 1 ≤ bill L := by
  unfold bill last cutCost
  omega

private theorem break_lt {s t} (le : s ≤ V) : s < last V t + 1 := by
  unfold last
  omega

/-- The same script works with an arbitrary funded allowance. -/
theorem fromScript {a : Sentence language} {R : GuardedInput.Relation}
    {T : Theory WholenessProof.lang} (hm : PeriodAtLeast32 (tables m))
    (seed : Seed tables m (theta tables m 7) (bill L))
    (test : Fixed.Reads T R) (ready : FiniteTest.Install a L)
    (D : Fixed.Proof a R) (small : RawKernel.cost D ≤ Replay.localLimit L - 6) :
    WitnessBound T (ceiling tables m) L := by
  intro p hp proof charge
  obtain ⟨rank, child, j, code, wide, fits, point, sub, depth, program⟩ :=
    programAt (FiniteTest.install_reply ready D small) test.1
      (Fixed.width D small) hp proof charge (test.2 hp proof)
  apply run program hp wide fits point sub
  exact diagram hm (seed.trim (withinBill depth)) (by omega)
    (break_lt (point ▸ Nat.le_of_lt_succ j.isLt))

end TheoremD
