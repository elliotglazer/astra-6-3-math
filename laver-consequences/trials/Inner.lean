import MoveWorld
import LTF.TOP2.QuotientTransfer

/-! Restrict standard formulas to Hu's internally well-founded part.
This need not be externally well-founded. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
open LTF.TOP2.Quotient.Code (good holds_good)
variable {X : Type} {r : X → X → Prop}

abbrev Inner (r : X → X → Prop) := {x // G.W r x}
def edge (r : X → X → Prop) (x y : Inner r) := r x.val y.val

def well (i : Nat) := (good (m := i+1) ⟨i,Nat.lt_succ_self i⟩).body

theorem well_iff (σ : Nat → X) (i : Nat) : Holds r σ (well i) ↔ G.W r (σ i) :=
  holds_good (m := i+1) ⟨i,Nat.lt_succ_self i⟩

def rel : Fm → Fm
  | .eq i j => .eq i j
  | .mem i j => .mem i j
  | .neg f => .neg (rel f)
  | .imp f g => .imp (rel f) (rel g)
  | .all i f => .all i (.imp (well i) (rel f))

theorem liftSet (σ : Nat → Inner r) (i : Nat) (x : Inner r) :
    Subtype.val ∘ setAt σ i x = setAt (Subtype.val ∘ σ) i x.val := by
  funext j
  simp only [Function.comp_apply,setAt]
  split <;> rfl

theorem relative (f : Fm) (σ : Nat → Inner r) :
    Holds (edge r) σ f ↔ Holds r (Subtype.val ∘ σ) (rel f) := by
  induction f generalizing σ with
  | eq i j => exact ⟨fun h ↦ congrArg Subtype.val h,Subtype.ext⟩
  | mem => exact Iff.rfl
  | neg f ih => exact not_congr (ih _)
  | imp f g ih jh => exact imp_congr (ih _) (jh _)
  | all i f ih =>
    simp only [rel,Holds,well_iff,show ∀ a : X, setAt (Subtype.val ∘ σ) i a i = a by
      intro a; simp [setAt]]
    constructor
    · intro ok x wx
      have h := (ih _).mp (ok ⟨x,wx⟩)
      rw [liftSet] at h
      exact h
    intro ok x
    rw [ih,liftSet]
    exact ok x.val x.property

structure Regular (r : X → X → Prop) : Prop where
  rows : G.Rows r
  ext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y
  trim : G.Slice r (G.W r)

namespace Regular
variable (b : Regular r)

noncomputable def part (x : X) : Inner r :=
  ⟨(b.trim x).choose,G.W.up fun y hy ↦ (((b.trim x).choose_spec y).mp hy).2⟩

theorem read (x y : X) : r y (b.part x).val ↔ r y x ∧ G.W r y :=
  (b.trim x).choose_spec y

theorem mem (x : X) (y : Inner r) : edge r y (b.part x) ↔ r y.val x :=
  (b.read x y.val).trans (and_iff_left y.property)

include b in
theorem extensional (x y : Inner r) (h : ∀ z, edge r z x ↔ edge r z y) : x = y := by
  apply Subtype.ext
  apply b.ext
  intro z
  exact ⟨fun e ↦ (h ⟨z,x.property.down e b.rows⟩).mp e,
    fun e ↦ (h ⟨z,y.property.down e b.rows⟩).mpr e⟩

include b in
theorem foundation (x y : Inner r) (hit : edge r y x) :
    ∃ z, edge r z x ∧ ∀ u, edge r u x → ¬ edge r u z := by
  apply Classical.byContradiction
  intro no
  apply y.property
  refine ⟨x.val,hit,fun v hv ↦ ?_⟩
  apply Classical.byContradiction
  intro empty
  exact no ⟨⟨v,x.property.down hv b.rows⟩,hv,fun u a c ↦ empty ⟨u.val,a,c⟩⟩

theorem segment {z : X} (s : Submodel r z) (zero : ∃ x, ∀ y, ¬ r y x) :
    Submodel (edge r) (b.part z) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨x,empty⟩ := zero
    obtain ⟨p,hp⟩ := s.inhabited
    have miss : ¬ Holds r (fun _ ↦ p) (.all 0 (.neg (.all 1 (.neg (.mem 1 0))))) :=
      fun h ↦ h x empty
    obtain ⟨y,hy,test⟩ := s.test _ (fun _ ↦ hp) _ _ miss
    have ey : ∀ t, ¬ r t y := Classical.byContradiction test
    have wy : G.W r y := G.W.up (fun t ht ↦ (ey t ht).elim)
    exact ⟨⟨y,wy⟩,(b.mem ..).mpr hy⟩
  · intro x y hx hy
    exact (b.mem ..).mpr (s.transitive _ _ hx ((b.mem ..).mp hy))
  intro σ h i f no
  have bad := mt (relative _ σ).mpr no
  obtain ⟨x,hx,miss⟩ := s.test (Subtype.val ∘ σ) (fun j ↦ (b.mem ..).mp (h j)) i
    (.imp (well i) (rel f)) bad
  have ex := Classical.not_imp.mp miss
  have wx : G.W r x := by
    have a := (well_iff ..).mp ex.1
    simpa only [setAt,↓reduceIte] using a
  refine ⟨⟨x,wx⟩,(b.mem ..).mpr hx,?_⟩
  rw [relative,liftSet]
  exact ex.2

end Regular
#print axioms relative
#print axioms Regular.segment
end LTF.GROWTH.LocalTrial.Trace
