import TrialSentence

/-! A block of existential witnesses, each with the same strict upper
bound. The auxiliary single witness is a common upper bound, so the
argument never needs a tuple code below the trial level. -/
namespace LTF.GROWTH.LocalTrial
open LTF.A.Model
open Laver.Arith (Term Form BForm Sub PA)

inductive WitnessBlock : Nat → Type where
  | matrix {n} (p : BForm n) : WitnessBlock n
  | witness {n} (q : WitnessBlock (n+1)) : WitnessBlock n

namespace WitnessBlock
variable {M : Type} [Ops M] {m n : Nat}

private def substB {n m} (σ : Sub n m) : BForm n → BForm m
  | .eq x y => .eq (x.sub σ) (y.sub σ)
  | .lt x y => .lt (x.sub σ) (y.sub σ)
  | .neg p => .neg (substB σ p)
  | .imp p q => .imp (substB σ p) (substB σ q)
  | .and p q => .and (substB σ p) (substB σ q)
  | .all t p => .all (t.sub σ) (substB σ.up p)
  | .ex t p => .ex (t.sub σ) (substB σ.up p)

private theorem substAt (σ : Sub n m) (p : BForm n) :
    (substB σ p).toForm = p.toForm.sub σ := by
  induction p generalizing m <;>
    simp only [substB,BForm.toForm,Form.ex,Form.and,Form.sub,Term.sub, *,A.Outer.lift_sub] <;> rfl

def unbounded {n} : WitnessBlock n → Form n
  | .matrix p => p.toForm
  | .witness q => .ex q.unbounded

def bounded {n m} (σ : Sub n m) (t : Term m) : WitnessBlock n → BForm m
  | .matrix p => substB σ p
  | .witness q => .ex t (bounded σ.up t.lift q)

def Below {n} (e : Fin n → M) (t : M) : WitnessBlock n → Prop
  | .matrix p => sat e p.toForm
  | .witness q => ∃ y, lt y t ∧ Below (ext y e) t q

theorem boundedAt (e : Fin m → M) (σ : Sub n m) (t : Term m) (q : WitnessBlock n) :
    sat e (q.bounded σ t).toForm ↔ q.Below (fun i ↦ val e (σ i)) (val e t) := by
  induction q generalizing m with
  | matrix p => rw [bounded,substAt,sat_sub,Below]
  | witness q ih =>
    rw [bounded,BForm.toForm,sat_ex,Below]
    apply exists_congr
    intro y
    rw [sat_and,sat,ih,val_lift]
    apply and_congr Iff.rfl
    have env : (fun i ↦ val (ext y e) (σ.up i)) = ext y (fun i ↦ val e (σ i)) := by
      funext i
      refine Fin.cases rfl (fun j ↦ ?_) i
      exact val_lift e y (σ j)
    rw [env]

theorem mono [IsPA M] {s t : M} (h : le s t) (q : WitnessBlock n) (e : Fin n → M)
    (b : q.Below e s) : q.Below e t := by
  induction q with
  | matrix => exact b
  | witness q ih =>
    obtain ⟨y,hy,r⟩ := b
    exact ⟨y,lt_of_lt_of_le hy h,ih _ r⟩

def one (q : WitnessBlock 1) : BForm 2 :=
  q.bounded (fun _ ↦ .var 1) (.add (.var 0) (.num 1))

theorem oneAt (q : WitnessBlock 1) (x z : M) :
    result q.one x z ↔ q.Below (ext x Fin.elim0) (S z) := by
  rw [result,one,boundedAt]
  have e : (fun _ : Fin 1 ↦ x) = ext x Fin.elim0 := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  exact e ▸ Iff.rfl

/-- Every witness has its own binder. Each is tested against the level
in slot 26 of the trial, shifted once for the input. -/
def noBad (q : WitnessBlock 1) (l : Nat) : Form 0 :=
  D.Internal.close <| Form.imp (Sentence.realizes l) <| .all <|
    .imp (Sentence.fits (.var 27) (.var 26) (.var 31) (.var 29) (.var 24) (.var 0))
      (q.bounded (fun _ ↦ .var 0) (.var 27)).toForm

theorem noBadAt [IsPA M] (l : Nat) (q : WitnessBlock 1) :
    sat (M := M) Fin.elim0 (q.noBad l) ↔
    ∀ e : Fin 33 → M, Trial.Realizes e (num l) →
      ∀ x, Trial.Fits e x → q.Below (ext x Fin.elim0) (e 26) := by
  rw [noBad,Sentence.closeAt]
  simp only [sat,Sentence.realizesAt,Sentence.fitsAt,boundedAt,val]
  apply forall_congr'; intro e
  apply imp_congr Iff.rfl
  apply forall_congr'; intro x
  apply imp_congr Iff.rfl
  have env : (fun _ : Fin 1 ↦ x) = ext x Fin.elim0 := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  change q.Below (fun _ ↦ x) (e 26) ↔ _
  rw [env]

theorem standard {q : WitnessBlock 1} {l : Nat} (cert : Certificate q.one l) : PA (q.noBad l) := by
  apply completeness
  intro M _ _
  apply (noBadAt l q).mpr
  intro e ok x fit
  obtain ⟨z,hz,body⟩ := cert M e ok x fit
  exact mono (succ_le_of_lt hz) q _ ((q.oneAt x z).mp body)

#print axioms noBadAt
#print axioms standard
end WitnessBlock
end LTF.GROWTH.LocalTrial
