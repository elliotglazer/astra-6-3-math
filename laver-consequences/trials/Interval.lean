import TupleStandard

/-! Internal induction gives a common labeled bound for an interval.
Agreement applies to the whole bounded universal, including inputs in
the PA model for which there need be no label. -/
namespace LTF.GROWTH.LocalTrial
open LTF.A.Model
open Laver.Arith (Form BForm Term)

namespace WitnessBlock
variable {M : Type} [Ops M] [IsPA M]

/-- With slots z and i, test all inputs below t(i) with bound z+1. -/
def interval (q : WitnessBlock 1) (t : Term 1) : BForm 2 :=
  .all t.lift (q.bounded (fun _ ↦ .var 0) (.add (.var 1) (.num 1)))

def Covers (q : WitnessBlock 1) (b z : M) :=
  ∀ x, lt x b → q.Below (fun _ ↦ x) (S z)

omit [IsPA M] in
theorem intervalAt (q : WitnessBlock 1) (t : Term 1) (e : Fin 1 → M) (z : M) :
    sat (ext z e) (q.interval t).toForm ↔ q.Covers (val e t) z := by
  simp only [interval,Covers,BForm.toForm,sat,val,val_lift,boundedAt,ext_zero]
  <;> rfl

theorem extend (q : WitnessBlock 1) {b z w : M} (old : q.Covers b z)
    (new : q.Below (fun _ ↦ b) (S w)) : q.Covers (S b) z ∨ q.Covers (S b) w := by
  by_cases h : lt z w
  · right
    intro x hx
    rcases lt_succ.mp hx with low | rfl
    · exact q.mono (le_of_lt (succ_lt_succ h)) _ (old x low)
    · exact new
  · left
    intro x hx
    rcases lt_succ.mp hx with low | rfl
    · exact old x low
    · rcases le_of_not_lt h with low | rfl
      · exact q.mono (le_of_lt (succ_lt_succ low)) _ new
      · exact new
end WitnessBlock

namespace Trace
open B.ArithGraph (Sat extendVal)
open B.Fm (setAt)
open TOP2.Branch
variable {X M : Type} [Ops M] [IsPA M] {r : X → X → Prop}
  {p : BForm 2} {x : M} {q : WitnessBlock 1}

/-- An arithmetic formula in just the upper endpoint. -/
def covered (q : WitnessBlock 1) : Form 1 := .ex (q.interval (.var 0)).toForm

omit [IsPA M] in
theorem coveredAt {f : Numbers r → M} (ok : Agreement f) (q : WitnessBlock 1)
    (i : Numbers r) :
    Sat r (fun _ ↦ i.val) (covered q) ↔ ∃ z, q.Covers (f i) (f z) := by
  rw [covered,satEx]
  apply exists_congr
  intro z
  let e : Fin 2 → Numbers r := extendVal z (fun _ : Fin 1 ↦ i)
  have h := ok e (q.interval (.var 0))
  have raw : (fun j ↦ (e j).val) = extendVal z.val (fun _ : Fin 1 ↦ i.val) := by
    funext j
    exact Fin.cases rfl (fun _ ↦ rfl) j
  have lab : f ∘ e = ext (f z) (fun _ : Fin 1 ↦ f i) := by
    funext j
    exact Fin.cases rfl (fun _ ↦ rfl) j
  rw [raw,lab,WitnessBlock.intervalAt] at h
  exact h

theorem atLabel {f : Numbers r → M} (ok : Agreement f) (good : B.Valid r (blockFormula q))
    (i : Numbers r) : ∃ z, q.Below (fun _ ↦ f i) (S (f z)) := by
  have h := (B.ArithGraph.holds_formula (.all q.unbounded) id).mp (good (fun _ ↦ i.val))
  have eq : extendVal i.val (B.ArithGraph.env (fun _ ↦ i.val) (id : Fin 0 → Fin 0)) =
      (fun _ : Fin 1 ↦ i.val) := by
    funext j
    exact Fin.cases rfl (fun k ↦ Fin.elim0 k) j
  have hit := h i.val i.property
  rw [eq] at hit
  exact collectLabel ok i (fun _ : Fin 1 ↦ i) q hit

theorem intervalBound (o : Output r p x) (ok : Agreement o.numbers.value)
    (good : B.Valid r (blockFormula q)) (i : Numbers r) :
    ∃ z, q.Covers (o.numbers.value i) (o.numbers.value z) := by
  let P (v : X) := Sat r (fun _ ↦ v) (covered q)
  have test (v : X) :
      B.Fm.Holds r (setAt (fun _ ↦ i.val) 0 v) (B.translate (covered q)) ↔ P v := by
    rw [B.translate,B.ArithGraph.holds_formula]
    have eq : B.ArithGraph.env (setAt (fun _ ↦ i.val) 0 v) (id : Fin 1 → Fin 1) =
        (fun _ ↦ v) := by
      funext j
      exact Fin.cases rfl (fun k ↦ Fin.elim0 k) j
    rw [eq]
  apply (coveredAt ok q i).mp
  apply omegaInduction o.laws (o.motion.lower.isInductive o.laws) _ _ test _ _ i i.property
  · intro v hv
    let a : Numbers r := ⟨v,Grow.zeroAt hv⟩
    apply (coveredAt ok q a).mpr
    refine ⟨a,?_⟩
    rw [o.numbers.zero a hv]
    exact fun _ lt ↦ (not_lt_zero _ lt).elim
  · intro v nv old w hw
    let a : Numbers r := ⟨v,nv⟩
    let b : Numbers r := ⟨w,Grow.nextAt nv hw⟩
    obtain ⟨z,hz⟩ := (coveredAt ok q a).mp old
    obtain ⟨y,hy⟩ := atLabel ok good a
    apply (coveredAt ok q b).mpr
    rw [o.numbers.succ a b hw]
    rcases q.extend hz hy with h | h
    · exact ⟨z,h⟩
    · exact ⟨y,h⟩

#print axioms intervalBound
end Trace
end LTF.GROWTH.LocalTrial
