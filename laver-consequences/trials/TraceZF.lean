import SegmentZF

/-! A genuine ZF model with a nontrivial elementary self-map from a single
nonstandard trial. This is ordinary external satisfaction in Hu's B syntax. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.B (Valid Fm ZAx)
open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers
open LTF.B (emptyAt succAt)
variable {X : Type} {r : X → X → Prop} {z : X}

namespace UniverseLaws
variable (u : UniverseLaws r) (s : Submodel r z)
include u s

theorem union : Valid r ZAx.union.form := by
  apply s.closed
  intro τ old
  apply s.forallOld old
  intro a ha
  let f := exF 3 (andF (.mem 3 1) (.mem 0 3))
  obtain ⟨b,hb⟩ := u.sep f (fun _ ↦ a) z
  apply (B.holds_exF ..).mpr
  refine ⟨b,fun x ↦ (B.holds_iffF ..).mpr ?_⟩
  have e : r x b ↔ r x z ∧ ∃ y, r y a ∧ r x y := by
    simpa [f,B.holds_exF,B.holds_andF,Holds,setAt] using hb x
  have inside : (∃ y, r y a ∧ r x y) → r x z := by
    rintro ⟨y,hy,hx⟩
    exact s.transitive _ _ hx (s.transitive _ _ hy ha)
  simpa [B.holds_exF,B.holds_andF,Holds,setAt] using e.trans (and_iff_right_of_imp inside)

theorem infinity : Valid r ZAx.infinity.form := by
  intro σ
  obtain ⟨a,ha⟩ := s.inhabited
  obtain ⟨e,he⟩ := u.null
  have step (x : X) : ∃ y, B.IsSucc r x y := by
    obtain ⟨p,hp⟩ := u.two x x
    obtain ⟨y,hy⟩ := u.join x p
    exact ⟨y,fun v ↦ (hy v).trans (or_congr Iff.rfl ((hp v).trans (by simp)))⟩
  obtain ⟨v,hv,empty⟩ := s.reflect (σ := fun _ ↦ a) (fun _ ↦ ha) 4 (emptyAt 4)
    ⟨e,(B.holds_emptyAt 4).mpr he⟩
  rw [ZAx.form,B.holds_exF]
  refine ⟨z,(B.holds_andF ..).mpr ⟨?_,?_⟩⟩
  · exact (B.holds_exF ..).mpr ⟨v,(B.holds_andF ..).mpr
      ⟨(B.holds_emptyAt ..).mpr ((B.holds_emptyAt ..).mp empty),hv⟩⟩
  intro x hx
  obtain ⟨y,hy⟩ := step x
  obtain ⟨w,hw,suc⟩ := s.reflect (σ := fun _ ↦ x) (fun _ ↦ hx) 5 (succAt 4 5)
    ⟨y,(B.holds_succAt ..).mpr hy⟩
  exact (B.holds_exF ..).mpr ⟨w,(B.holds_andF ..).mpr
    ⟨(B.holds_succAt ..).mpr ((B.holds_succAt ..).mp suc),hw⟩⟩

theorem zf : B.Satisfies r .zf where
  scheme _ h := by cases h
  zf a := by
    cases a with
    | ext =>
      intro σ x y h
      exact u.ext x y (fun v ↦ (B.holds_iffF ..).mp (h v))
    | empty =>
      intro σ
      obtain ⟨x,hx⟩ := u.null
      exact (B.holds_exF ..).mpr ⟨x,(B.holds_emptyAt ..).mpr hx⟩
    | pair =>
      intro σ x y
      obtain ⟨p,hp⟩ := u.two x y
      refine (B.holds_exF ..).mpr ⟨p,fun v ↦ (B.holds_iffF ..).mpr ?_⟩
      rw [B.holds_orF]
      exact hp v
    | union => exact u.union s
    | power =>
      intro σ x
      obtain ⟨p,hp⟩ := u.power x
      exact (B.holds_exF ..).mpr ⟨p,fun v ↦ (B.holds_iffF ..).mpr (hp v)⟩
    | infinity => exact u.infinity s
    | foundation =>
      intro σ x nonempty
      have ex : ∃ y, r y x := by
        apply Classical.byContradiction
        intro no
        exact nonempty ((B.holds_emptyAt ..).mpr (fun y hy ↦ no ⟨y,hy⟩))
      obtain ⟨y,hy⟩ := ex
      obtain ⟨v,hv,minimal⟩ := u.founded x y hy
      exact (B.holds_exF ..).mpr ⟨v,(B.holds_andF ..).mpr
        ⟨hv,fun t ht tx ↦ minimal t tx ht⟩⟩
    | sep p => exact TOP2.Branch.Merge.ofSlices (u.sep p)
    | repl p => exact u.repl s p

end UniverseLaws

#print axioms UniverseLaws.zf
end LTF.GROWTH.LocalTrial.Trace
