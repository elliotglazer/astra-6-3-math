import MatrixConversion
import TargetFailure
import LTF.HUGE.Natural

/-! Convert a proof of the actual translated sentence, with any finite
existential prefix, to a tape in the B checker. Hu supplies the local binder
rules, proof replay and the correctness of that checker. -/
namespace LTF.GROWTH.LocalTrial.Trace.Tape
open A.Model
open B.FromTape
open B.FromTape.Witness.Walk.Restricted
open B.FromTape.Translate.ArithmeticSlots (append)
variable {M : Type} [Ops M] [IsPA M] {n : Nat} {q : WitnessBlock 1}

theorem prefixLink (p : WitnessBlock n) :
    Carry (num n : M) (rawPrefix p) (wire (targetPrefix p)) := by
  induction p with
  | matrix p => exact matrixLink _
  | @witness n p ih =>
    rw [numeral n] at ih
    rw [rawPrefix,targetPrefix,someCode,bothCode,numberCode,num_add n 3]
    exact ih.more

theorem importProof (h : Transfer.Proves (M := M) LaverReflection.prfTE
    (inputCode q) (rawSentence q)) :
    ∃ e : M, I.References.Checked e (num (target q).code) := by
  have pre := prefixLink (M := M) q
  rw [numeral 0] at pre
  have out := pre.finish
  rw [← wireNum,target,allCode,impCode,numberCode 0]
  rw [show (num 3 : M) = add (num 0) (num 3) from num_add 0 3]
  exact append h out.1 out.2

open scoped LTF.HUGE.Finite

/-- In the standard model the checked predicate reads the same proof
and conclusion numbers as the Boolean verifier. -/
theorem checkedAt (d f : Nat) :
    I.References.Checked d (num f) ↔ B.Prf (.te B.embedding) d f = true :=
  (HUGE.Finite.standardSat _ B.prfTE).trans (B.prfTE_spec _)

theorem converted (h : Transfer.Proves (M := Nat) LaverReflection.prfTE
    (inputCode q) (rawSentence q)) :
    ∃ d, B.Prf (.te B.embedding) d (target q).code = true := by
  obtain ⟨d,hd⟩ := importProof h
  exact ⟨d,(checkedAt d (target q).code).mp hd⟩

theorem embeddingStandard (h : Transfer.Proves (M := Nat) LaverReflection.prfTE
    (inputCode q) (rawSentence q)) :
    ∃ n, 0 < n ∧ Laver.Arith.PA (q.noBad n) := by
  obtain ⟨d,hd⟩ := converted h
  exact convertedStandard hd

#print axioms importProof
#print axioms converted
#print axioms embeddingStandard
end LTF.GROWTH.LocalTrial.Trace.Tape
