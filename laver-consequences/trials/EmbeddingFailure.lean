import ArithmeticFailure
import CriticalOrbit
import TrialSentence

/-! The single-witness trial certificate for Hu's embedding theory.
The proof checker and the interpretation of arithmetic are Hu's. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model
open Laver.Arith (BForm PA)
variable {M : Type} [Ops M] [IsPA M] {p : BForm 2} {x l : M}

theorem teCountermodel {η : Fin 33 → M} (hi : Infinite l) (ok : Trial.Realizes η l)
    (fit : Trial.Fits η x) (no : ¬ Reaches p x η) :
    ∃ (X : Type) (r : X → X → Prop),
      B.Satisfies r (.te B.embedding) ∧ ¬ B.Valid r (totalFormula p) := by
  obtain ⟨X,r,o,_,_,bad⟩ := countermodel hi ok fit no
  exact ⟨X,r,o.motion.embedding o.laws o.zf,bad⟩

theorem teCertificate {d : Nat}
    (proof : B.Prf (.te B.embedding) d (totalFormula p).code = true) :
    ∃ n, 0 < n ∧ Certificate p n := by
  apply extraction.mpr
  intro A _ _ l hi η ok _ x fit
  apply Classical.byContradiction
  intro miss
  obtain ⟨X,r,model,bad⟩ := teCountermodel hi ok fit miss
  exact bad (B.prf_sound model proof)

/-- Theorem 13 for a single witness and a proof in the embedding theory. -/
theorem teStandard {d : Nat}
    (proof : B.Prf (.te B.embedding) d (totalFormula p).code = true) :
    ∃ n, 0 < n ∧ PA (Sentence.noBad n p) := by
  obtain ⟨n,pos,cert⟩ := teCertificate proof
  exact ⟨n,pos,(Sentence.provable n p).mpr cert⟩

theorem teTail {d : Nat}
    (proof : B.Prf (.te B.embedding) d (totalFormula p).code = true)
    (ltables : Laver.LT) : ∃ c, PA (comparison c p) := by
  obtain ⟨n,pos,cert⟩ := teCertificate proof
  obtain ⟨u,h⟩ := seed ltables (depth n (max 6 n))
  exact ⟨_,tail pos (by omega) (Nat.le_max_right 6 n) h cert⟩

theorem teExclusion {d c : Nat}
    (proof : B.Prf (.te B.embedding) d (totalFormula p).code = true)
    (ltables : Laver.LT) (truth : ∀ k, c ≤ k → TrueAt p k) : PA (comparison c p) := by
  obtain ⟨_,pos,cert⟩ := teCertificate proof
  exact exclusion ltables pos cert truth

#print axioms teCountermodel
#print axioms teCertificate
#print axioms teStandard
#print axioms teTail
#print axioms teExclusion
end LTF.GROWTH.LocalTrial.Trace
