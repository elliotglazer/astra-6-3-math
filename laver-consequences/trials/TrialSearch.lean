import ProofSearch
import HugeStandard

/-! The search assertion in Theorem 13, for Hu's PA syntax. The same
enumerator gives proof trees for the two single-witness comparisons. -/
namespace LTF.GROWTH.LocalTrial.Trace.Tape
open Laver.Arith (BForm PA)
open Search
variable {q : WitnessBlock 1} {p : BForm 2}

/-- Index zero corresponds to trial length one. -/
def trialSearch (h : HugeProof q) : Found (fun i ↦ q.noBad (i+1)) :=
  Search.find _ (by
    obtain ⟨n,pos,d⟩ := hugeStandard h
    exact ⟨n-1,by rwa [Nat.sub_add_cancel pos]⟩)

def trialLength (h : HugeProof q) := (trialSearch h).index + 1

theorem trialChecked (h : HugeProof q) :
    0 < trialLength h ∧
    check (trialSearch h).tree [] (q.noBad (trialLength h)) = true ∧
    PA (q.noBad (trialLength h)) :=
  ⟨Nat.succ_pos _,(trialSearch h).checked,(trialSearch h).proved⟩

def tailSearch (h : HugeProof (.witness (.matrix p))) (ltables : Laver.LT) :
    Found (fun c ↦ comparison c p) :=
  Search.find _ (hugeTail h ltables)

def exclusionSearch {c : Nat} (h : HugeProof (.witness (.matrix p))) (ltables : Laver.LT)
    (truth : ∀ k, c ≤ k → TrueAt p k) : Found (fun _ ↦ comparison c p) :=
  Search.find _ ⟨0,hugeExclusion h ltables truth⟩

#print axioms trialSearch
#print axioms trialChecked
#print axioms tailSearch
#print axioms exclusionSearch
end LTF.GROWTH.LocalTrial.Trace.Tape
