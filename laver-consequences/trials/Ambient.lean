import Capture
import LTF.TOP2.BranchMergeSeparation

/-! Ambient set operations on the internally well-founded part.
The upper bound on subsets needs Hu's fourth auxiliary test. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.B (Fm Valid ZAx)
open LTF.B.Fm (Holds setAt)
variable {X : Type} {r : X → X → Prop}

structure UniverseLaws (r : X → X → Prop) : Prop where
  ext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y
  founded : ∀ x y, r y x → ∃ z, r z x ∧ ∀ u, r u x → ¬ r u z
  null : ∃ x, ∀ y, ¬ r y x
  two : ∀ x y, ∃ z, G.Double r x y z
  join : ∀ x y, G.Row r (fun u ↦ r u x ∨ r u y)
  power : ∀ x, G.Row r (fun y ↦ G.Sub r y x)
  sep : ∀ f σ, G.Slice r (fun x ↦ Holds r (setAt σ 0 x) f)

namespace Raw
variable (s : Raw r)
include s

theorem powerRows (a : s.base.World) :
    G.Row s.base.mem (fun b ↦ G.Sub s.base.mem b a) := by
  obtain ⟨u,hu⟩ := s.bound a
  obtain ⟨v,hv⟩ := s.separates (.all 2 (.imp (.mem 2 0) (.mem 2 1))) (fun _ ↦ a) u
  refine ⟨v,fun z ↦ ?_⟩
  have e : s.base.mem z v ↔ s.base.mem z u ∧ G.Sub s.base.mem z a := by
    simpa [Holds,setAt,G.Sub] using hv z
  exact e.trans (and_iff_right_of_imp (hu z))

theorem innerPower (a : Inner s.base.mem) :
    G.Row (edge s.base.mem) (fun b ↦ G.Sub (edge s.base.mem) b a) := by
  obtain ⟨p,hp⟩ := s.powerRows a.val
  have wp := G.W.up (r := s.base.mem) (x := p) fun y hy ↦
    G.W.up fun z hz ↦ a.property.down ((hp y).mp hy z hz) s.regular.rows
  refine ⟨⟨p,wp⟩,fun y ↦ (hp y.val).trans ?_⟩
  exact ⟨fun h z hz ↦ h z.val hz,fun h z hz ↦ h ⟨z,y.property.down hz s.regular.rows⟩ hz⟩

theorem universeLaws (a : X) : UniverseLaws (edge s.base.mem) := by
  have b := s.regular
  refine ⟨b.extensional,b.foundation,?_,?_,?_,s.innerPower,?_⟩
  · obtain ⟨x,h⟩ := s.empty a
    exact ⟨⟨x,G.W.up (fun y h' ↦ (h y h').elim)⟩,fun y ↦ h y.val⟩
  · intro x y
    obtain ⟨z,h⟩ := b.rows.two x.val y.val
    exact ⟨⟨z,Regular.double h x.property y.property⟩,Regular.restrictDouble h⟩
  · intro x y
    obtain ⟨z,h⟩ := b.rows.join x.val y.val
    refine ⟨b.part z,fun u ↦ (b.mem ..).trans (h u.val)⟩
  intro f σ x
  obtain ⟨z,h⟩ := s.separates (rel f) (Subtype.val ∘ σ) x.val
  refine ⟨b.part z,fun y ↦ (b.mem ..).trans ((h y.val).trans (and_congr Iff.rfl ?_))⟩
  dsimp only
  rw [relative,liftSet]

#print axioms universeLaws
end Raw
end LTF.GROWTH.LocalTrial.Trace
