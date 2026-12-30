import Counter

/-! The graph makes the fixed-point predicate available to separation on b,
even though the ambient shift is external. This fixes nonstandard naturals. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.B (Fm)
open LTF.B.Fm (setAt Holds)
open LTF.B.ArithGraph (InOmega)
open LTF.B.ZFHelpers
open LTF.TOP2.Branch
variable {X : Type} {r : X → X → Prop} {z : X}

def diagonalF : Fm :=
  let double (a b c : Nat) := Fm.all 5 (iffF (.mem 5 c) (orF (.eq 5 a) (.eq 5 b)))
  exF 2 (andF (.mem 2 1) (exF 3 (exF 4
    (andF (double 0 0 3) (andF (double 0 0 4) (double 3 4 2))))))

theorem diagonal_iff (x g : X) :
    Holds r (setAt (fun _ ↦ g) 0 x) diagonalF ↔ G.Reads r g x x := by
  simp only [diagonalF,B.holds_exF,B.holds_andF,B.holds_iffF,B.holds_orF,Holds,
    setAt,↓reduceIte,G.Reads,G.OP,G.Double]
  <;> simp

theorem Submodel.isInductive (s : Submodel r z) (u : UniverseLaws r) : Grow.Inductive r z := by
  obtain ⟨a,ha⟩ := s.inhabited
  constructor
  · intro x hx
    obtain ⟨v,hv,h⟩ := s.reflect (σ := fun _ ↦ a) (fun _ ↦ ha) 4 (B.emptyAt 4)
      ⟨x,(B.holds_emptyAt 4).mpr hx⟩
    have e := u.ext x v (fun t ↦ iff_of_false (hx t) ((B.holds_emptyAt ..).mp h t))
    exact e.symm ▸ hv
  intro x hx y hy
  obtain ⟨v,hv,h⟩ := s.reflect (σ := fun _ ↦ x) (fun _ ↦ hx) 5 (B.succAt 4 5)
    ⟨y,(B.holds_succAt ..).mpr hy⟩
  have e := u.ext y v (fun t ↦ (hy t).trans (((B.holds_succAt ..).mp h) t).symm)
  exact e.symm ▸ hv

namespace Motion
variable (w : Motion r) (u : UniverseLaws r)

theorem fixed_iff {x : X} (h : r x w.b) : G.Reads r w.g x x ↔ w.j x = x := by
  constructor
  · rintro ⟨p,hp,op⟩
    obtain ⟨y,_,pair⟩ := w.exactGraph _ hp
    obtain ⟨e,f⟩ := G.op_unique op pair
    rw [e]
    exact f.symm.trans e
  intro e
  obtain ⟨p,hp,op⟩ := w.total x h
  rw [e] at op
  exact ⟨p,hp,op⟩

theorem preservesSucc {x y : X} (s : B.IsSucc r x y) : B.IsSucc r (w.j x) (w.j y) := by
  have h := w.elt (B.succAt 0 1) (fun i ↦ if i = 0 then x else y)
  rw [B.holds_succAt,B.holds_succAt] at h
  exact h.mp s

include u in
theorem fixes {x : X} (n : InOmega r x) : w.j x = x := by
  obtain ⟨q,hq⟩ := u.sep diagonalF (fun _ ↦ w.g) w.b
  have spec (y : X) : r y q ↔ r y w.b ∧ w.j y = y := by
    simp only [hq,diagonal_iff]
    exact and_congr_right (fun h ↦ w.fixed_iff h)
  have ind := w.lower.isInductive u
  apply ((spec x).mp _).2
  apply (TOP3.Critical.natural x).mp n
  · intro y hy
    have test := w.elt (B.emptyAt 0) (fun _ ↦ y)
    rw [B.holds_emptyAt,B.holds_emptyAt] at test
    exact (spec y).mpr ⟨ind.1 y hy,u.ext _ _ (fun t ↦ iff_of_false (test.mp hy t) (hy t))⟩
  intro y hy t st
  obtain ⟨m,e⟩ := (spec y).mp hy
  have moved := w.preservesSucc st
  rw [e] at moved
  exact (spec t).mpr ⟨ind.2 _ m _ st,u.ext _ _ (fun v ↦ (moved v).trans (st v).symm)⟩

include u in
theorem fixesSubset {x : X} (all : ∀ y, r y x → InOmega r y) : w.j x = x := by
  let f := Fm.all 0 (.imp (.mem 0 1) (B.ArithGraph.natural (m := 2) 0).body)
  have test (a : X) : Holds r (fun _ ↦ a) f ↔ ∀ y, r y a → InOmega r y := by
    simp only [f,Holds,B.ArithGraph.holds_natural]
    exact Iff.rfl
  have im := (test (w.j x)).mp ((w.elt f (fun _ ↦ x)).mp ((test x).mpr all))
  apply u.ext
  intro y
  have e : r y x ↔ r (w.j y) (w.j x) :=
    w.elt (.mem 0 1) (fun i ↦ if i = 0 then y else x)
  constructor
  · intro h
    rw [w.fixes u (im y h)] at e
    exact e.mpr h
  intro h
  rw [w.fixes u (all y h)] at e
  exact e.mp h

#print axioms fixes
#print axioms fixesSubset
end Motion
end LTF.GROWTH.LocalTrial.Trace
