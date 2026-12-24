import Ambient

/-! One elementary segment supplies ordinary ZF in the ambient structure.
For replacement, its elements contain every output at old inputs by
uniqueness. The segment itself bounds the separation forming the image. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.B (Fm ZAx Valid)
open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers
variable {X : Type} {r : X → X → Prop} {z : X} {σ : Nat → X}

def Old (r : X → X → Prop) (z : X) (σ : Nat → X) := ∀ i, r (σ i) z

theorem Old.put (old : Old r z σ) {x : X} (h : r x z) (i : Nat) : Old r z (setAt σ i x) := by
  intro j
  unfold setAt
  split
  · exact h
  exact old _

namespace Submodel
variable (s : Submodel r z)
include s

theorem forallOld (old : Old r z σ) (i : Nat) (f : Fm)
    (h : ∀ x, r x z → Holds r (setAt σ i x) f) : Holds r σ (.all i f) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,hx,no⟩ := s.test σ old i f bad
  exact no (h x hx)

theorem reflect (old : Old r z σ) (i : Nat) (f : Fm)
    (h : ∃ x, Holds r (setAt σ i x) f) : ∃ x, r x z ∧ Holds r (setAt σ i x) f := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy,a⟩ := s.test σ old i (.neg f) (fun u ↦ u x hx)
  exact ⟨y,hy,Classical.byContradiction a⟩

theorem bind (p : Fm) (ok : ∀ τ, Old r z τ → Holds r τ p) (n : Nat) :
    ∀ τ, Old r z τ → Holds r τ (bindBelow p n) := by
  induction n with
  | zero => exact ok
  | succ n ih =>
    intro τ old
    rw [bindBelow]
    split
    · exact s.forallOld old _ _ (fun x hx ↦ ih _ (old.put hx _))
    exact ih _ old

theorem closed (a : ZAx) (ok : ∀ τ, Old r z τ → Holds r τ a.form) : Valid r a.form := by
  obtain ⟨x,hx⟩ := s.inhabited
  intro τ
  exact (Fm.holds_congr a.form (s := fun _ ↦ x) (t := τ)
    (fun i hi ↦ by rw [a.closed i] at hi; contradiction)).mp (ok _ (fun _ ↦ hx))

theorem uniqueOld (old : Old r z σ) (p : Fm) (h : Holds r σ (uniqueOutput p))
    {y : X} (hit : Holds r (setAt σ 1 y) p) : r y z := by
  let t := span p + 4
  obtain ⟨a,ha⟩ := (B.holds_exF ..).mp h
  have data := (B.holds_andF ..).mp ha
  obtain ⟨u,hu,pu⟩ := s.reflect old 1 p ⟨a,data.1⟩
  obtain ⟨b,hb⟩ := (B.holds_exF ..).mp data.2
  have uniq := ((B.holds_andF ..).mp hb).2
  have only (v : X) (hv : Holds r (setAt σ 1 v) p) : v = b := by
    have same : Holds r (setAt (setAt (setAt σ 1 a) t b) 1 v) p := by
      refine (Fm.holds_congr p ?_).mp hv
      intro i hi
      have ne : i ≠ t := by
        rintro rfl
        rw [above (by unfold t; omega)] at hi
        contradiction
      by_cases e : i = 1 <;> simp [setAt,e,ne]
    have e := uniq v same
    change setAt (setAt (setAt σ 1 a) t b) 1 v 1 =
      setAt (setAt (setAt σ 1 a) t b) 1 v t at e
    simpa [setAt,t] using e
  rwa [(only y hit).trans (only u pu).symm]

end Submodel

namespace UniverseLaws
variable (u : UniverseLaws r) (s : Submodel r z)
include u s

theorem repl (p : Fm) : Valid r (ZAx.repl p).form := by
  apply s.closed
  apply s.bind (replacement p) _ (span (replacement p))
  intro τ old
  let i := span p + 2
  let j := i + 1
  have i0 : i ≠ 0 := by unfold i; omega
  have i1 : i ≠ 1 := by unfold i; omega
  have j0 : j ≠ 0 := by unfold j; omega
  have j1 : j ≠ 1 := by unfold j i; omega
  have ij : i ≠ j := by unfold j; omega
  apply s.forallOld old
  intro a ha
  let α := setAt τ i a
  let q := exF 0 (andF (.mem 0 i) p)
  intro fn
  have range (y : X) (hy : Holds r (setAt α 1 y) q) : r y z := by
    obtain ⟨x,hx⟩ := (B.holds_exF ..).mp hy
    obtain ⟨xa,px⟩ := (B.holds_andF ..).mp hx
    have hxa : r x a := by simpa [Holds,setAt,α,i0,i1] using xa
    have hxz := s.transitive _ _ hxa ha
    apply s.uniqueOld ((old.put ha i).put hxz 0) p (fn x (by simp [Holds,setAt,hxa]))
    refine (Fm.holds_congr p ?_).mp px
    intro l _
    by_cases h : l = 0 <;> by_cases g : l = 1 <;> simp [α,setAt,h,g]
  obtain ⟨b,hb⟩ := u.sep (q.subCA 1 0) α z
  apply (B.holds_exF ..).mpr
  refine ⟨b,fun y ↦ (B.holds_iffF ..).mpr ?_⟩
  have read : r y b ↔ Holds r (setAt α 1 y) q := by
    refine (hb y).trans ((and_iff_right_of_imp ?_).trans ?_)
    · intro ok
      apply range y
      apply (Fm.holds_congr q ?_).mp ((Fm.holds_subCA ..).mp ok)
      intro l free
      have ne : l ≠ 0 := by rintro rfl; simp [q,exF,Fm.free] at free
      simp [setAt,ne]
    apply (Fm.holds_subCA ..).trans
    apply Fm.holds_congr
    intro l free
    have ne : l ≠ 0 := by rintro rfl; simp [q,exF,Fm.free] at free
    simp [setAt,ne]
  have eq : Holds r (setAt (setAt α j b) 1 y) (.mem 1 j) ↔ r y b := by
    simp [Holds,setAt,j1]
  refine eq.trans (read.trans (Fm.holds_congr q ?_))
  intro l free
  have ne : l ≠ j := by
    rintro rfl
    have pj : p.free j = false := above (by unfold j i; omega)
    simp [q,exF,andF,Fm.free,pj,j0,Ne.symm ij] at free
  change setAt α 1 y l = setAt (setAt α j b) 1 y l
  simp [setAt,ne]

end UniverseLaws
#print axioms Submodel.uniqueOld
#print axioms UniverseLaws.repl
end LTF.GROWTH.LocalTrial.Trace
