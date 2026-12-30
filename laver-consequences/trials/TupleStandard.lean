import WitnessBlock
import EmbeddingFailure

/-! Standard-length extraction for an arbitrary finite existential block.
The source proof has its original, unbounded quantifiers. The target PA
sentence bounds every component separately by the trial level. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model
open LTF.B.ArithGraph (Sat extendVal)
open Laver.Arith (Form PA)
variable {X M : Type} [Ops M] [IsPA M] {r : X → X → Prop} {n : Nat}
  {t x l : M} {q : WitnessBlock 1}

def blockFormula (q : WitnessBlock 1) := B.translate (.all q.unbounded)

/-- Collect the labels of the witnesses under a single strict bound in
the PA model. A spare label covers the case of an empty block. -/
theorem collectLabel {f : Numbers r → M} (ok : Agreement f)
    (spare : Numbers r) (e : Fin n → Numbers r)
    (p : WitnessBlock n) (hit : Sat r (fun i ↦ (e i).val) p.unbounded) :
    ∃ z, p.Below (f ∘ e) (S (f z)) := by
  induction p with
  | matrix a => exact ⟨spare,(ok e a).mp hit⟩
  | witness p ih =>
    have ex {k : Nat} (σ : Fin k → X) (a : Form (k+1)) :
        Sat r σ (.ex a) ↔ ∃ y : Numbers r, Sat r (extendVal y.val σ) a := by
      simp [Form.ex,Sat,Subtype.exists]
    obtain ⟨y,hy⟩ := (ex _ _).mp hit
    have env : (fun i ↦ (extendVal y e i).val) =
        extendVal y.val (fun i ↦ (e i).val) := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [← env] at hy
    obtain ⟨z,b⟩ := ih (extendVal y e) hy
    have labels : f ∘ extendVal y e = ext (f y) (f ∘ e) := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [labels] at b
    by_cases h : lt (f z) (f y)
    · have inc := le_trans (succ_le_of_lt h) (le_of_lt (lt_succ_self (f y)))
      exact ⟨y,f y,lt_succ_self _,p.mono inc _ b⟩
    · exact ⟨z,f y,lt_succ.mpr (le_of_not_lt h),b⟩

theorem collect {f : Numbers r → M} (ok : Agreement f)
    (low : ∀ y, lt (f y) t) (spare : Numbers r) (e : Fin n → Numbers r)
    (p : WitnessBlock n) (hit : Sat r (fun i ↦ (e i).val) p.unbounded) :
    ∃ z, lt z t ∧ p.Below (f ∘ e) (S z) := by
  obtain ⟨z,yes⟩ := collectLabel ok spare e p hit
  exact ⟨_,low z,yes⟩

theorem blockRefuted (a : Labeling r q.one x) (ok : Agreement a.value) :
    ¬ B.Valid r (blockFormula q) := by
  obtain ⟨i,hi⟩ := a.input
  obtain ⟨s,_,low,miss⟩ := a.bound
  intro good
  have yes := (B.ArithGraph.holds_formula (.all q.unbounded) id).mp (good (fun _ ↦ i.val))
  have env : B.ArithGraph.env (fun _ ↦ i.val) (id : Fin 0 → Fin 0) = Fin.elim0 :=
    funext (fun j ↦ Fin.elim0 j)
  rw [env] at yes
  have h : Sat r (fun _ : Fin 1 ↦ i.val) q.unbounded := by
    have eq : (fun _ : Fin 1 ↦ i.val) = extendVal i.val Fin.elim0 := by
      funext j
      exact Fin.cases rfl (fun k ↦ Fin.elim0 k) j
    rw [eq]
    exact yes i.val i.property
  obtain ⟨z,hz,b⟩ := collect ok low i (fun _ : Fin 1 ↦ i) q h
  apply miss
  refine ⟨z,hz,(q.oneAt x z).mpr ?_⟩
  have eq : a.value ∘ (fun _ : Fin 1 ↦ i) = ext x Fin.elim0 := by
    funext j
    exact Fin.cases hi (fun k ↦ Fin.elim0 k) j
  rwa [eq] at b

theorem teBlockCertificate {d : Nat}
    (proof : B.Prf (.te B.embedding) d (blockFormula q).code = true) :
    ∃ n, 0 < n ∧ Certificate q.one n := by
  apply extraction.mpr
  intro A _ _ l hi η ok _ x fit
  apply Classical.byContradiction
  intro miss
  obtain ⟨X,r,o,_,agree,_⟩ := countermodel hi ok fit miss
  exact blockRefuted o.numbers agree (B.prf_sound (o.motion.embedding o.laws o.zf) proof)

/-- Theorem 13 after passage to a proof in Hu's embedding theory. -/
theorem teTupleStandard {d : Nat}
    (proof : B.Prf (.te B.embedding) d (blockFormula q).code = true) :
    ∃ n, 0 < n ∧ PA (q.noBad n) := by
  obtain ⟨n,pos,cert⟩ := teBlockCertificate proof
  exact ⟨n,pos,WitnessBlock.standard cert⟩

#print axioms collect
#print axioms blockRefuted
#print axioms teBlockCertificate
#print axioms teTupleStandard
end LTF.GROWTH.LocalTrial.Trace
