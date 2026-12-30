import TraceAxioms
import LTF.TOP2.BranchMergePull
import LTF.TOP2.BranchMergeCuts

/-! Descent of the standard trace through Hu's extensional quotient.
All three elementary segments and the actual graph are preserved. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model LTF.TOP2.Branch
open LTF.TOPJOIN (Marks)
open LTF.B (Fm)
variable {X : Type} {r : X → X → Prop}

def steps (j : X → X) (a : X) (n : Nat) : X :=
  Nat.rec (motive := fun _ ↦ X) a (fun _ ↦ j) n

structure Motion (r : X → X → Prop) where
  j : X → X
  elt : ∀ (f : Fm) (σ : Nat → X), Fm.Holds r σ f ↔ Fm.Holds r (j ∘ σ) f
  a : X
  b : X
  g : X
  initial : Submodel r a
  lower : Submodel r b
  upper : Submodel r (j b)
  climbs : r a (j a)
  grows : r b (j b)
  orbit : ∀ n, r (steps j a n) b
  total : ∀ x, r x b → ∃ p, r p g ∧ G.OP r x (j x) p
  exactGraph : ∀ p, r p g → ∃ x, r x b ∧ G.OP r x (j x) p

def Scored.motion {M : Type} [Ops M] [IsPA M] {D k : M} {V : M → Prop}
    (d : Scored k V) (h : Infinite D) (m : Marks D k V) : Motion d.mem where
  j := d.jump m.1
  elt := d.elementary m.1
  a := d.cls start
  b := d.cls cut
  g := d.cls store
  initial := d.submodel (by rw [start_eq]; exact m.2.1)
  lower := d.submodel (by rw [cut_eq]; exact m.2.2.1)
  upper := d.submodel (z := move cut) (by rw [move_eq,cut_eq]; exact m.2.2.2.1)
  climbs := d.climbs m
  grows := d.grows m
  orbit n := by unfold steps; rw [d.iterate m]; exact d.orbit m h n
  total := d.total m
  exactGraph := d.exactly m

variable (L : Merge.Base r)

theorem Submodel.quotient {z : X} (s : Submodel r z) :
    Submodel L.mem (L.cls z) := by
  obtain ⟨p,hp⟩ := s.inhabited
  refine ⟨⟨_,L.edge hp⟩,?_,?_⟩
  · intro x y a b
    obtain ⟨u,hu,rfl⟩ := L.mem_cls.mp b
    obtain ⟨v,hv,rfl⟩ := L.mem_cls.mp a
    exact L.edge (s.transitive _ _ hv hu)
  intro σ h i f miss
  have names (j : Nat) := L.mem_cls.mp (h j)
  let ρ := fun j ↦ (names j).choose
  have eq : L.cls ∘ ρ = σ := funext fun j ↦ (names j).choose_spec.2
  rw [← eq] at miss ⊢
  have bad := mt (L.atPull (.all i f) ρ).mp miss
  obtain ⟨x,hx,no⟩ := s.test ρ (fun j ↦ (names j).choose_spec.1) i (Merge.pull f) bad
  exact ⟨_,L.edge hx,by rw [← L.update]; exact mt (L.atPull f _).mpr no⟩

namespace Motion
variable (w : Motion r)

theorem equality (x y : X) : L.cls x = L.cls y ↔ L.cls (w.j x) = L.cls (w.j y) := by
  let σ : Nat → X := fun i ↦ if i = 0 then x else y
  let f := Fm.eq 0 1
  exact (L.atPull f σ).symm.trans ((w.elt _ σ).trans (L.atPull f _))

def induced : L.World → L.World :=
  Quotient.lift (fun x ↦ L.cls (w.j x))
    (fun x y e ↦ (w.equality L x y).mp (L.eq_cls.mpr e))

theorem induced_cls (x : X) : w.induced L (L.cls x) = L.cls (w.j x) := rfl

theorem elementary (f : Fm) (σ : Nat → L.World) :
    Fm.Holds L.mem σ f ↔ Fm.Holds L.mem (w.induced L ∘ σ) f := by
  obtain ⟨ρ,rfl⟩ := L.assign σ
  exact (L.atPull f ρ).symm.trans ((w.elt _ ρ).trans (L.atPull f _))

def quotient : Motion L.mem where
  j := w.induced L
  elt := w.elementary L
  a := L.cls w.a
  b := L.cls w.b
  g := L.cls w.g
  initial := w.initial.quotient L
  lower := w.lower.quotient L
  upper := w.upper.quotient L
  climbs := L.edge w.climbs
  grows := L.edge w.grows
  orbit n := by
    have e : steps (w.induced L) (L.cls w.a) n = L.cls (steps w.j w.a n) := by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (w.induced L) ih
    rw [e]
    exact L.edge (w.orbit n)
  total x hx := by
    obtain ⟨u,hu,rfl⟩ := L.mem_cls.mp hx
    obtain ⟨p,a,b⟩ := w.total u hu
    exact ⟨_,L.edge a,L.op b⟩
  exactGraph p hp := by
    obtain ⟨v,hv,rfl⟩ := L.mem_cls.mp hp
    obtain ⟨x,a,b⟩ := w.exactGraph v hv
    exact ⟨_,L.edge a,L.op b⟩

theorem nontrivial (asym : ∀ x y, r x y → ¬ r y x) : w.j w.a ≠ w.a := by
  intro e
  have a := w.climbs
  rw [e] at a
  exact asym _ _ a a

#print axioms Scored.motion
#print axioms quotient
end Motion
end LTF.GROWTH.LocalTrial.Trace
