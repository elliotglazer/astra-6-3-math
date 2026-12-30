import TupleStandard
import SourceSyntax
import TargetSemantics

/-! Read the quantified target of the converted proof directly in the trial
model. This avoids any identification of formulas using different bound names. -/
namespace LTF.GROWTH.LocalTrial.Trace.Tape
open LTF.A.Model
open B.ArithGraph
open B.Fm (Holds setAt)
open Laver.Arith (PA BForm)
variable {X M : Type} [Ops M] [IsPA M] {r : X → X → Prop} {n : Nat}
  {p : BForm 2} {x : M} {q : WitnessBlock 1}

theorem readPrefix (a : Labeling r p x) (zf : B.Satisfies r .zf)
    (plus : Computes a.value add (AddGraph r)) (times : Computes a.value mul (MulGraph r))
    (power : Computes a.value pow (PowGraph r)) (b : WitnessBlock n)
    {e : Fin n → Numbers r} {s : Nat → X} (h : Align e s)
    (ok : Holds r s (targetPrefix b)) :
    Sat r (fun i ↦ (e i).val) b.unbounded := by
  induction b generalizing s with
  | matrix c => exact (matrixSat a zf plus times power h c).mp ok
  | @witness n b ih =>
    obtain ⟨y,hy⟩ := (B.holds_exF ..).mp ok
    obtain ⟨num,body⟩ := (B.holds_andF ..).mp hy
    obtain ⟨v,eq⟩ := (numberSat _ n).mp num
    simp [setAt] at eq
    subst y
    apply (satEx ..).mpr
    refine ⟨v,?_⟩
    have env : extendVal v.val (fun i ↦ (e i).val) = (fun i ↦ (extendVal v e i).val) := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [env]
    exact ih (h.push v) body

theorem targetImplies (a : Labeling r p x) (zf : B.Satisfies r .zf)
    (plus : Computes a.value add (AddGraph r)) (times : Computes a.value mul (MulGraph r))
    (power : Computes a.value pow (PowGraph r)) (ok : B.Valid r (target q)) :
    B.Valid r (blockFormula q) := by
  intro σ
  apply (holds_formula (.all q.unbounded) id).mpr
  intro i hi
  let v : Numbers r := ⟨i,hi⟩
  have empty : Align (r := r) Fin.elim0 σ := fun j ↦ Fin.elim0 j
  have yes : Holds r (setAt σ 3 i) (targetPrefix q) :=
    ok σ i ((numberSat _ 0).mpr ⟨v,rfl⟩)
  have envEq : extendVal i (env σ (id : Fin 0 → Fin 0)) =
      (fun j ↦ (extendVal v Fin.elim0 j).val) := by
    funext j
    exact Fin.cases rfl (fun k ↦ Fin.elim0 k) j
  rw [envEq]
  exact readPrefix a zf plus times power q (empty.push v) yes

theorem convertedCertificate {d : Nat}
    (proof : B.Prf (.te B.embedding) d (target q).code = true) :
    ∃ n, 0 < n ∧ Certificate q.one n := by
  apply extraction.mpr
  intro A _ _ l hi η ok _ x fit
  apply Classical.byContradiction
  intro miss
  obtain ⟨X,r,o,agree,plus,times,power⟩ := arithmeticModel hi ok fit miss
  have good := B.prf_sound (o.motion.embedding o.laws o.zf) proof
  exact blockRefuted o.numbers agree (targetImplies o.numbers o.zf plus times power good)

theorem convertedStandard {d : Nat}
    (proof : B.Prf (.te B.embedding) d (target q).code = true) :
    ∃ n, 0 < n ∧ PA (q.noBad n) := by
  obtain ⟨n,pos,cert⟩ := convertedCertificate proof
  exact ⟨n,pos,WitnessBlock.standard cert⟩

#print axioms targetImplies
#print axioms convertedStandard
end LTF.GROWTH.LocalTrial.Trace.Tape
