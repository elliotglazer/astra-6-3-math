import InnerMotion
import LTF.DESCENT.TrialRoots
import LTF.TOP2.BranchJointFull
import LTF.TOP2.BranchPower

/-! The six root families and four auxiliary sentences on the very same
truth sequence. The matching quotient uses Hu's five separation matrices. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model LTF.DESCENT.Trial LTF.TOP2.Branch
open LTF.TOP3.Command.Heredity.Expiry
open LTF.B (Valid ZAx Fm)
open LTF.B.Fm (Holds setAt)
variable {M : Type} [Ops M] [IsPA M] {k : M} {V : M → Prop} {X : Type} {r : X → X → Prop}

structure Raw (r : X → X → Prop) : Prop where
  roots : ∀ z, Required z → Valid r z.form
  asymmetric : ∀ x y, r x y → ¬ r y x
  cover : Valid r Shelter.formula
  box : Valid r Boxes.formula
  power : Valid r Merge.powerTest
  gather : Valid r (Collects.formula (Merge.pull Merge.crop))

theorem Scored.raw (d : Scored k V) (roots : RootTests k V) (ap : Apart k V)
    (extras : Extra [Shelter.formula,Boxes.formula,Merge.powerTest,
      Collects.formula (Merge.pull Merge.crop)] k V) : Raw d.mem := by
  have ask (f : Fm) (hf : f ∈ [Shelter.formula,Boxes.formula,Merge.powerTest,
      Collects.formula (Merge.pull Merge.crop)]) : Valid d.mem f :=
    d.valid f (fun e ↦ extras f hf _ (small d.high _ _))
  refine ⟨d.axioms roots,?_,ask _ (.head _),ask _ (.tail _ (.head _)),
    ask _ (.tail _ (.tail _ (.head _))),ask _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
  intro x y
  obtain ⟨a,rfl⟩ := d.rep x
  obtain ⟨b,rfl⟩ := d.rep y
  exact ap _ _ (addr d.high 1 a b) (addr d.high 1 b a)

namespace Raw
variable (s : Raw r)
include s

theorem sep (p : Fm) : Valid r (ZAx.sep p).form := s.roots _ trivial

theorem rows : G.Rows r := by
  have two (x y : X) : ∃ p, G.Double r x y p := by
    have h := s.roots .pair trivial (fun _ ↦ x) x y
    simp [B.holds_exF,B.Fm.Holds,B.holds_iffF,B.holds_orF,B.Fm.setAt] at h
    exact h
  have join (x : X) : ∃ a, ∀ z, r z a ↔ ∃ y, r y x ∧ r z y := by
    have h := s.roots .union trivial (fun _ ↦ x) x
    simp [B.holds_exF,B.holds_iffF,B.holds_andF,B.Fm.Holds,B.Fm.setAt] at h
    exact h
  exact ⟨two,Bill.join two join,Shelter.cover s.cover,Boxes.box s.box⟩

theorem base : Merge.Base r := Merge.base s.rows s.asymmetric (fun f _ ↦ s.sep f)

theorem separates (f : Fm) (σ : Nat → s.base.World) :
    G.Slice s.base.mem (fun x ↦ Holds s.base.mem (setAt σ 0 x) f) :=
  s.base.pulledSlice f (s.sep _) σ

theorem regular : Regular s.base.mem := by
  refine ⟨s.base.operations,fun _ _ h ↦ s.base.extensional h,?_⟩
  intro a
  obtain ⟨z,h⟩ := s.separates (well 0) (fun _ ↦ a) a
  exact ⟨z,fun x ↦ (h x).trans (and_congr Iff.rfl (well_iff _ 0))⟩

theorem empty (a : X) : ∃ x, ∀ y, ¬ s.base.mem y x := by
  have h := s.roots .empty trivial (fun _ ↦ a)
  simp only [ZAx.form,B.holds_exF,B.holds_emptyAt,B.Fm.setAt,↓reduceIte] at h
  obtain ⟨x,hx⟩ := h
  exact ⟨_,s.base.empty hx⟩

theorem bound : Grow.Power s.base.mem :=
  s.base.power s.power (s.base.collects (Collects.read s.gather))

noncomputable def inner (w : Motion r) : Motion (edge s.base.mem) :=
  (w.quotient s.base).inner s.regular (s.empty w.a)

#print axioms regular
#print axioms inner
end Raw
end LTF.GROWTH.LocalTrial.Trace
