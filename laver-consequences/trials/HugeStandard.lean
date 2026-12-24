import ProofConversion
import SourceGraph
import LTF.Transfer.Forward

/-! Theorem 13 for Hu's huge-cardinal proof predicate. Neither the input
nor the conversion requires unbounded Laver periods. -/
namespace LTF.GROWTH.LocalTrial.Trace.Tape
open scoped LTF.HUGE.Finite
open Laver.Arith (PA BForm)
open LTF.A.Model
variable {q : WitnessBlock 1}

/-- A standard proof of the translated totality assertion in Hu's scheme
of positive finite orders of hugeness. -/
def HugeProof (p : WitnessBlock 1) : Prop :=
  Transfer.Proves (M := Nat) HUGE.prfHuge (inputCode p) (rawSentence p)

/-- Equivalently the user may supply any conclusion accepted by the
ordinary arithmetic translation graph, with its proof. -/
theorem hugeProof_iff : HugeProof q ↔
    ∃ f : Nat, Transfer.Graph (inputCode q) f ∧ Transfer.Proves HUGE.prfHuge (inputCode q) f := by
  refine ⟨fun h ↦ ⟨_,sourceGraph q,h⟩,?_⟩
  rintro ⟨f,g,h⟩
  rw [← sourceUnique g] at h
  exact h

theorem hugeCertificate (h : HugeProof q) : ∃ n, 0 < n ∧ Certificate q.one n := by
  obtain ⟨d,proof⟩ := converted (q := q) (Transfer.toEmbeddings _ _ (sourceGraph q) h)
  exact convertedCertificate proof

/-- The length is standard. Each existential variable is bounded separately
by the trial level in the PA conclusion. -/
theorem hugeStandard (h : HugeProof q) : ∃ n, 0 < n ∧ PA (q.noBad n) := by
  obtain ⟨n,pos,cert⟩ := hugeCertificate h
  exact ⟨n,pos,WitnessBlock.standard cert⟩

/-- In the one-witness case we can also use the original matrix directly. -/
theorem hugeSingle {p : BForm 2} (h : HugeProof (.witness (.matrix p))) :
    ∃ n, 0 < n ∧ Certificate p n := by
  obtain ⟨n,pos,cert⟩ := hugeCertificate h
  refine ⟨n,pos,fun M _ _ e ok x fit ↦ ?_⟩
  exact ((WitnessBlock.noBadAt _ _).mp (sound (WitnessBlock.standard cert) _)) e ok x fit

theorem hugeTail {p : BForm 2} (h : HugeProof (.witness (.matrix p))) (ltables : Laver.LT) :
    ∃ c, PA (comparison c p) := by
  obtain ⟨n,pos,cert⟩ := hugeSingle h
  obtain ⟨u,orbit⟩ := seed ltables (depth n (max 6 n))
  exact ⟨_,tail pos (by omega) (Nat.le_max_right 6 n) orbit cert⟩

theorem hugeExclusion {p : BForm 2} {c : Nat} (h : HugeProof (.witness (.matrix p)))
    (ltables : Laver.LT) (truth : ∀ k, c ≤ k → TrueAt p k) : PA (comparison c p) := by
  obtain ⟨_,pos,cert⟩ := hugeSingle h
  exact exclusion ltables pos cert truth

#print axioms hugeProof_iff
#print axioms hugeStandard
#print axioms hugeTail
#print axioms hugeExclusion
end LTF.GROWTH.LocalTrial.Trace.Tape
