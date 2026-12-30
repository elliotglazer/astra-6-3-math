import Calculations
import Plots
import ValueTransfer

/-! A single failed trial refutes the translated totality assertion in a ZF
model. A checked proof in pure ZF therefore suffices for a standard length.
EmbeddingFailure extends this to Hu’s full embedding scheme. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model
open LTF.B.ArithGraph (Sat extendVal)
open Laver.Arith (BForm PA)
variable {X M : Type} [Ops M] [IsPA M] {r : X → X → Prop}
  {p : BForm 2} {x l : M}

def totalFormula (p : BForm 2) := B.translate (.all (.ex p.toForm))

def Agreement (f : Numbers r → M) :=
  ∀ {n : Nat} (e : Fin n → Numbers r) (q : BForm n),
    Sat r (fun i ↦ (e i).val) q.toForm ↔ sat (f ∘ e) q.toForm

omit [IsPA M] in
theorem Labeling.missing (a : Labeling r p x) (ok : Agreement a.value) :
    ∃ i : Numbers r, a.value i = x ∧
      ∀ y : Numbers r, ¬ Sat r (extendVal y.val (extendVal i.val Fin.elim0)) p.toForm := by
  obtain ⟨i,e⟩ := a.input
  obtain ⟨t,_,low,no⟩ := a.bound
  refine ⟨i,e,fun y hit ↦ no ⟨_,low y,?_⟩⟩
  let σ : Fin 2 → Numbers r := extendVal y (extendVal i Fin.elim0)
  have env : (fun j ↦ (σ j).val) = extendVal y.val (extendVal i.val Fin.elim0) := by
    funext j
    match j with
    | 0 | 1 => rfl
  have labels : a.value ∘ σ = ext (a.value y) (ext x Fin.elim0) := by
    funext j
    match j with
    | 0 => rfl
    | 1 => exact e
  rw [← env] at hit
  unfold result
  rw [← labels]
  exact (ok σ p).mp hit

omit [IsPA M] in
theorem Labeling.refutes (a : Labeling r p x) (ok : Agreement a.value) :
    ¬ B.Valid r (totalFormula p) := by
  obtain ⟨i,_,miss⟩ := a.missing ok
  intro good
  have yes := (B.ArithGraph.holds_formula (.all (.ex p.toForm)) id).mp
    (good (fun _ ↦ i.val))
  have env : B.ArithGraph.env (fun _ ↦ i.val) (id : Fin 0 → Fin 0) = Fin.elim0 :=
    funext (fun j ↦ Fin.elim0 j)
  rw [env] at yes
  exact yes i.val i.property (fun y hy ↦ miss ⟨y,hy⟩)

open B.ArithGraph (AddGraph MulGraph PowGraph)

theorem arithmeticModel {η : Fin 33 → M} (hi : Infinite l) (ok : Trial.Realizes η l)
    (fit : Trial.Fits η x) (no : ¬ Reaches p x η) :
    ∃ (X : Type) (r : X → X → Prop) (o : Output r p x),
      Agreement o.numbers.value ∧
      Computes o.numbers.value add (AddGraph r) ∧
      Computes o.numbers.value mul (MulGraph r) ∧
      Computes o.numbers.value pow (PowGraph r) := by
  obtain ⟨D,k,v,F,hd,hk,g,marks,obs⟩ := capture hi ok fit no
  obtain ⟨b,u,sample⟩ := readNumbers hk obs
  let d : Scored k (bit v) := ⟨hk,g.1⟩
  have raw := ground d g
  let w := raw.inner (d.motion hd marks)
  have laws := raw.universeLaws (d.cls start)
  have zf := laws.zf w.initial
  have moved : w.j w.a ≠ w.a := by
    intro e
    have c := w.climbs
    rw [e] at c
    exact raw.base.noPair c c
  let a := sample.labeling d raw marks.1
  obtain ⟨plus,times,power⟩ := sample.plots d raw marks.1 obs.1 obs.2.1
  obtain ⟨add,mul,pow⟩ := a.arithmetic laws (w.lower.isInductive laws) zf plus times power
  have agreement : Agreement a.value :=
    fun e q ↦ a.transfer zf (sample.search d raw marks.1 laws) add mul pow e q
  exact ⟨_,_,⟨laws,zf,w,moved,a⟩,agreement,add,mul,pow⟩

theorem countermodel {η : Fin 33 → M} (hi : Infinite l) (ok : Trial.Realizes η l)
    (fit : Trial.Fits η x) (no : ¬ Reaches p x η) :
    ∃ (X : Type) (r : X → X → Prop) (o : Output r p x),
      o.motion.Internal ∧ Agreement o.numbers.value ∧ ¬ B.Valid r (totalFormula p) := by
  obtain ⟨X,r,o,agree,_⟩ := arithmeticModel hi ok fit no
  exact ⟨X,r,o,o.motion.internal o.laws o.zf,agree,o.numbers.refutes agree⟩

theorem certificate (valid : ∀ (X : Type) (r : X → X → Prop), B.Satisfies r .zf →
    ∀ w : Motion r, w.Internal → B.Valid r (totalFormula p)) :
    ∃ n, 0 < n ∧ Certificate p n := by
  apply extraction.mpr
  intro A _ _ l hi η ok _ x fit
  apply Classical.byContradiction
  intro miss
  obtain ⟨X,r,o,m,_,no⟩ := countermodel hi ok fit miss
  exact no (valid X r o.zf o.motion m)

theorem zfCertificate {d : Nat} (proof : B.Prf .zf d (totalFormula p).code = true) :
    ∃ n, 0 < n ∧ Certificate p n :=
  certificate (fun _ _ zf _ _ ↦ B.prf_sound zf proof)

/-- The cutoff can be chosen without assuming the comparison at any input. -/
theorem zfTail {d : Nat} (proof : B.Prf .zf d (totalFormula p).code = true)
    (ltables : Laver.LT) : ∃ c, PA (comparison c p) := by
  obtain ⟨n,pos,cert⟩ := zfCertificate proof
  obtain ⟨u,h⟩ := seed ltables (depth n (max 6 n))
  exact ⟨_,tail pos (by omega) (Nat.le_max_right 6 n) h cert⟩

theorem zfExclusion {d c : Nat} (proof : B.Prf .zf d (totalFormula p).code = true)
    (ltables : Laver.LT) (truth : ∀ k, c ≤ k → TrueAt p k) : PA (comparison c p) := by
  obtain ⟨_,pos,cert⟩ := zfCertificate proof
  exact exclusion ltables pos cert truth

#print axioms countermodel
#print axioms zfCertificate
#print axioms zfTail
#print axioms zfExclusion
end LTF.GROWTH.LocalTrial.Trace
