import TraceZF
import InnerNumbers

/-! The two outputs of a failed trial belong to a single model. Elementarity
is for external syntax. Labeling describes order, zero and successor only. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model (Ops IsPA bit lt_irrefl)
open LTF.B.Fm (Holds setAt)
open Laver.Arith (BForm)
variable {X : Type} {r : X → X → Prop} {M : Type} [Ops M] [IsPA M]
  {x l : M} {p : BForm 2}

theorem Submodel.full {z : X} (s : Submodel r z) (u : UniverseLaws r)
    {a b : X} (ha : r a z) (hb : G.Sub r b a) : r b z := by
  let f := B.Fm.all 2 (B.ZFHelpers.iffF (.mem 2 0) (.all 3 (.imp (.mem 3 2) (.mem 3 1))))
  have test (w) : Holds r (setAt (fun _ ↦ a) 0 w) f ↔ ∀ t, r t w ↔ G.Sub r t a := by
    simp [f,Holds,B.holds_iffF,setAt,G.Sub]
  obtain ⟨w,hw⟩ := u.power a
  obtain ⟨q,hq,ok⟩ := s.reflect (σ := fun _ ↦ a) (fun _ ↦ ha) 0 f ⟨w,(test w).mpr hw⟩
  exact s.transitive _ _ (((test q).mp ok b).mpr hb) hq

namespace Motion
variable (w : Motion r)

def onLower (x : {t // r t w.b}) : {t // r t (w.j w.b)} :=
  ⟨w.j x.val,(w.elt (.mem 0 1) (fun i ↦ if i = 0 then x.val else w.b)).mp x.property⟩

theorem restriction (f : B.Fm) (σ : Nat → {t // r t w.b}) :
    Holds (fun a b ↦ r a.val b.val) σ f ↔
      Holds (fun a b ↦ r a.val b.val) (w.onLower ∘ σ) f :=
  (w.lower.elementary f σ).trans ((w.elt f _).trans
    (w.upper.elementary f (w.onLower ∘ σ)).symm)

end Motion

structure Output (r : X → X → Prop) (p : BForm 2) (x : M) where
  laws : UniverseLaws r
  zf : B.Satisfies r .zf
  motion : Motion r
  moved : motion.j motion.a ≠ motion.a
  numbers : Labeling r p x

def Realized (p : BForm 2) (x : M) :=
  ∃ (X : Type) (r : X → X → Prop), Nonempty (Output r p x)

theorem fromFailure {η : Fin 33 → M} (hi : Infinite l) (ok : Trial.Realizes η l)
    (fit : Trial.Fits η x) (no : ¬ Reaches p x η) : Realized p x := by
  obtain ⟨D,k,v,F,hd,hk,g,marks,o⟩ := capture hi ok fit no
  obtain ⟨b,u,sample⟩ := readNumbers hk o
  let d : Scored k (bit v) := ⟨hk,g.1⟩
  have raw := ground d g
  let w := raw.inner (d.motion hd marks)
  have laws := raw.universeLaws (d.cls start)
  refine ⟨_,_,⟨laws,laws.zf w.initial,w,?_,sample.labeling d raw marks.1⟩⟩
  intro e
  have a := w.climbs
  rw [e] at a
  exact raw.base.noPair a a

theorem model {η : Fin 33 → M} (hi : Infinite l) (ok : Trial.Realizes η l)
    (fit : Trial.Fits η x) :
    ∃ (X : Type) (r : X → X → Prop), B.Satisfies r .zf ∧
      ∃ w : Motion r, w.j w.a ≠ w.a := by
  let f : BForm 2 := .lt (.num 0) (.num 0)
  have no : ¬ Reaches f x η := fun ⟨_,_,h⟩ ↦ lt_irrefl _ h
  obtain ⟨X,r,⟨o⟩⟩ := fromFailure hi ok fit no
  exact ⟨X,r,o.zf,o.motion,o.moved⟩

theorem obstruction (total : Total p) (bad : ¬ ∃ n, 0 < n ∧ Certificate p n) :
    ∃ (A : Type) (_ : Ops A) (_ : IsPA A) (v : A), Infinite v ∧ Realized p v := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply extraction.mpr
  intro A ops pa l hi η ok _ x fit
  apply Classical.byContradiction
  intro miss
  exact no ⟨A,ops,pa,x,input_large total hi ok miss,fromFailure hi ok fit miss⟩

#print axioms Submodel.full
#print axioms Motion.restriction
#print axioms obstruction
end LTF.GROWTH.LocalTrial.Trace
