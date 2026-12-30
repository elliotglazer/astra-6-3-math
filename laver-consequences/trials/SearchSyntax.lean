import Finite
import LTF.A.HoldsComplete
import LTF.A.HoldsSound

/-! Compile ordinary bounded arithmetic into the evaluator used in Hu's
numerical requests. Soundness and completeness hold for arbitrary PA
assignments, including tuples of nonstandard parameters. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model
open Laver.Arith (Term BForm)
variable {n : Nat} {M : Type} [Ops M] [IsPA M]

def requestTerm : Term n → A.Tm n
  | .var i => .var i
  | .num k => .num k
  | .add t u => .add (requestTerm t) (requestTerm u)
  | .mul t u => .mul (requestTerm t) (requestTerm u)
  | .pow t u => .pow (requestTerm t) (requestTerm u)

def request : {n : Nat} → BForm n → A.Bd n
  | _, .eq t u => .eq (requestTerm t) (requestTerm u)
  | _, .lt t u => .lt (requestTerm t) (requestTerm u)
  | _, .neg q => .imp (request q) .bot
  | _, .and q r => .conj (request q) (request r)
  | _, .imp q r => .imp (request q) (request r)
  | _, .all t q => .all (requestTerm t) (request q)
  | _, .ex t q => .ex (requestTerm t) (request q)

theorem requestVal (e : Fin n → M) (t : Term n) : tv e (requestTerm t) = val e t := by
  induction t <;> simp [requestTerm,val, *]

theorem requestSat (e : Fin n → M) (q : BForm n) :
    bv e (request q) ↔ sat e q.toForm := by
  induction q with
  | eq | lt => simp [request,BForm.toForm,sat,requestVal]
  | neg _ ih => simp [request,BForm.toForm,sat,ih]
  | and _ _ ih jh => simp only [request,BForm.toForm,sat_and,bv_conj,ih,jh]
  | imp _ _ ih jh => simp only [request,BForm.toForm,sat,bv_imp,ih,jh]
  | all t q ih =>
    simp only [request,bv_all,requestVal,BForm.toForm,sat,val_lift,ih]
    rfl
  | ex t q ih =>
    simp only [request,bv_ex,requestVal,BForm.toForm,sat_ex,sat_and,ih]
    apply exists_congr
    intro y
    simp only [sat,val_lift]
    rfl

theorem requestTruth (e : Fin n → M) (q : BForm n) :
    Holds (num (request q).code) (pack e) ↔ sat e q.toForm :=
  Iff.trans ⟨holds_sound e _,holds_complete e _⟩ (requestSat e q)

#print axioms requestTruth
end LTF.GROWTH.LocalTrial.Trace
