import PlotSpec

/-! Bounded arithmetic transfer along an ordered labeling with bounded search. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model LTF.B.ArithGraph Laver.Arith

variable {X M : Type} [Ops M] [IsPA M] {r : X → X → Prop} {p : BForm 2} {x : M}
  {n : Nat}

private theorem labeledNum (l : Labeling r p x) (k : Nat) {a : X} (h : B.IsNum r k a) :
    ∃ ha : InOmega r a, l.value ⟨a,ha⟩ = num k := by
  induction k generalizing a with
  | zero =>
    exact ⟨(TOP3.Critical.natural _).mpr (fun _ base _ ↦ base a h),l.zero _ h⟩
  | succ k ih =>
    obtain ⟨b,hb,s⟩ := h
    obtain ⟨v,eq⟩ := ih hb
    have w : InOmega r a := (TOP3.Critical.natural _).mpr fun t base step ↦
      step b ((TOP3.Critical.natural _).mp v t base step) a s
    exact ⟨w,by rw [l.succ ⟨b,v⟩ _ s,eq,A.Model.numeral]⟩

private theorem twoValues {a b : X} {P : X → X → Prop} :
    (∃ u v, u = a ∧ v = b ∧ P u v) ↔ P a b := by
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact h
  exact fun h ↦ ⟨a,b,rfl,rfl,h⟩

theorem termValue (l : Labeling r p x) (zf : B.Satisfies r .zf)
    (plus : Computes l.value add (AddGraph r)) (times : Computes l.value mul (MulGraph r))
    (power : Computes l.value pow (PowGraph r)) (e : Fin n → Numbers r) (t : Term n) :
    ∃ z : Numbers r, l.value z = val (l.value ∘ e) t ∧
      ∀ v, TV r (fun i ↦ (e i).val) t v ↔ v = z.val := by
  induction t with
  | var i => exact ⟨e i,rfl,fun _ ↦ eq_comm⟩
  | num k =>
    letI : Nonempty X := ⟨l.input.choose.val⟩
    obtain ⟨a,h⟩ := B.isNum_exists zf k
    obtain ⟨v,eq⟩ := labeledNum l k h
    exact ⟨⟨a,v⟩,eq,fun _ ↦ ⟨fun g ↦ B.isNum_unique zf g h,fun g ↦ g.symm ▸ h⟩⟩
  | add t u ih jh | mul t u ih jh | pow t u ih jh =>
    obtain ⟨a,ea,ha⟩ := ih
    obtain ⟨b,eb,hb⟩ := jh
    simp only [val,TV,ha,hb,twoValues,← ea,← eb]
    first | exact plus a b | exact times a b | exact power a b

theorem satAnd (σ : Fin n → X) (a b : Form n) :
    Sat r σ (.and a b) ↔ Sat r σ a ∧ Sat r σ b := by
  simp [Form.and,Sat]

theorem satEx (σ : Fin n → X) (a : Form (n+1)) :
    Sat r σ (.ex a) ↔ ∃ y : Numbers r, Sat r (extendVal y.val σ) a := by
  simp [Form.ex,Sat,Subtype.exists]

theorem belowTerm (σ : Fin n → X) (t : Term n) (y z : X)
    (h : ∀ v, TV r σ t v ↔ v = z) :
    Sat r (extendVal y σ) (.lt (.var 0) t.lift) ↔ r y z := by
  simp only [Sat,TV,tv_lift,h,extendVal,Fin.cases_zero]
  constructor
  · rintro ⟨_,_,rfl,rfl,mem⟩
    assumption
  exact fun h ↦ ⟨y,z,rfl,rfl,h⟩

private theorem pushValue {Y : Type} (f : Numbers r → Y) (e : Fin n → Numbers r)
    (y : Numbers r) : f ∘ extendVal y e = extendVal (f y) (f ∘ e) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem satAll (σ : Fin n → X) (a : Form (n+1)) :
    Sat r σ (.all a) ↔ ∀ y : Numbers r, Sat r (extendVal y.val σ) a := by
  simp [Sat,Subtype.forall]

theorem Labeling.transfer (l : Labeling r p x) (zf : B.Satisfies r .zf)
    (search : Search l.value) (plus : Computes l.value add (AddGraph r))
    (times : Computes l.value mul (MulGraph r)) (power : Computes l.value pow (PowGraph r))
    {n : Nat} (e : Fin n → Numbers r) (q : BForm n) :
    Sat r (fun i ↦ (e i).val) q.toForm ↔ sat (l.value ∘ e) q.toForm := by
  induction q with
  | eq t u | lt t u =>
    obtain ⟨a,ea,ha⟩ := termValue l zf plus times power e t
    obtain ⟨b,eb,hb⟩ := termValue l zf plus times power e u
    simp only [BForm.toForm,Sat,sat,ha,hb,twoValues,← ea,← eb]
    first
    | exact (l.lt a b).symm
    | exact Iff.trans ⟨Subtype.ext,congrArg Subtype.val⟩ (l.eq a b).symm
  | neg _ ih => simp only [BForm.toForm,Sat,sat,ih]
  | imp _ _ ih jh => simp only [BForm.toForm,Sat,sat,ih,jh]
  | and _ _ ih jh => simp only [BForm.toForm,satAnd,sat_and,ih,jh]
  | all t q ih | ex t q ih =>
    obtain ⟨z,ez,hz⟩ := termValue l zf plus times power e t
    have body (y : Numbers r) :
        Sat r (extendVal y.val (fun i ↦ (e i).val)) q.toForm ↔
        sat (ext (l.value y) (l.value ∘ e)) q.toForm := by
      have h := ih (extendVal y e)
      change Sat r (Subtype.val ∘ extendVal y e) q.toForm ↔ _ at h
      rw [pushValue,pushValue] at h
      exact h
    have low (y : X) := belowTerm _ _ y _ hz
    simp only [BForm.toForm,satAll,satEx,satAnd,sat_ex,sat_and]
    simp only [Sat.eq_4,low,body,sat,val,val_lift,ext_zero,← ez]
    first
    | exact ⟨fun ⟨y,m,h⟩ ↦ ⟨l.value y,(l.lt y z).mpr m,h⟩,search e z q⟩
    | constructor
      · intro h a ha
        apply Classical.byContradiction
        intro bad
        obtain ⟨y,m,no⟩ := search e z (.neg q) ⟨a,ha,bad⟩
        exact no (h y m)
      exact fun h y m ↦ h _ ((l.lt y z).mpr m)

#print axioms Labeling.transfer
end LTF.GROWTH.LocalTrial.Trace
