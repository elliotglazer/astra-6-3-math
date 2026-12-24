import Inner

/-! Transfer of the marked segments and the coded graph to the internally
well-founded part. A segment is represented there by its filtered row. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
variable {X : Type} {r : X → X → Prop}

def filtered : Fm :=
  .all 2 (B.ZFHelpers.iffF (.mem 2 1) (B.ZFHelpers.andF (.mem 2 0) (well 2)))

theorem filtered_iff (σ : Nat → X) : Holds r σ filtered ↔
    ∀ y, r y (σ 1) ↔ r y (σ 0) ∧ G.W r y := by
  simp only [filtered,Holds,B.holds_iffF,B.holds_andF,well_iff,setAt]
  simp

namespace Regular
variable (b : Regular r)

theorem filter_eq (σ : Nat → X) : Holds r σ filtered ↔ σ 1 = (b.part (σ 0)).val := by
  rw [filtered_iff]
  exact ⟨fun h ↦ b.ext _ _ (fun y ↦ (h y).trans (b.read _ _).symm),
    fun e y ↦ e.symm ▸ b.read _ y⟩

theorem closed {z : X} (s : Submodel r z) (x : X) (h : r x z) : r (b.part x).val z := by
  have miss : ¬ Holds r (fun _ ↦ x) (.all 1 (.neg filtered)) :=
    fun f ↦ f (b.part x).val ((b.filter_eq _).mpr rfl)
  obtain ⟨y,hy,p⟩ := s.test _ (fun _ ↦ h) _ _ miss
  have eq : y = (b.part x).val := (b.filter_eq _).mp (Classical.byContradiction p)
  exact eq ▸ hy

def closeF : Fm := .all 0 (.imp (.mem 0 3) (.all 1 (.imp filtered (.mem 1 3))))

theorem close_iff (σ : Nat → X) : Holds r σ closeF ↔
    ∀ x, r x (σ 3) → r (b.part x).val (σ 3) := by
  simp [closeF,Holds,b.filter_eq,setAt]

end Regular

namespace Motion
variable (w : Motion r) (b : Regular r)

theorem well_move (x : X) : G.W r x ↔ G.W r (w.j x) :=
  (well_iff (r := r) (fun _ ↦ x) 0).symm.trans ((w.elt _ _).trans (well_iff _ 0))

def restrict (x : Inner r) : Inner r := ⟨w.j x.val,(w.well_move _).mp x.property⟩

theorem commutes (x : X) : w.restrict (b.part x) = b.part (w.j x) := by
  let σ := setAt (fun _ ↦ x) 1 (b.part x).val
  have a := (w.elt filtered σ).mp ((b.filter_eq _).mpr rfl)
  exact Subtype.ext ((b.filter_eq _).mp a)

theorem inside (f : Fm) (σ : Nat → Inner r) :
    Holds (edge r) σ f ↔ Holds (edge r) (w.restrict ∘ σ) f :=
  (relative f σ).trans ((w.elt _ _).trans (relative f (w.restrict ∘ σ)).symm)

theorem rises : edge r (b.part w.a) (w.restrict (b.part w.a)) := by
  rw [w.commutes,b.mem]
  have h := (w.elt Regular.closeF (fun _ ↦ w.a)).mp
    ((b.close_iff _).mpr (b.closed w.initial))
  exact (b.close_iff _).mp h _ w.climbs

end Motion

namespace Regular
variable (b : Regular r)

theorem double {x y z : X} (d : G.Double r x y z) (hx : G.W r x) (hy : G.W r y) :
    G.W r z := by
  apply G.W.up
  intro u hu
  rcases (d u).mp hu with rfl|rfl
  · exact hx
  exact hy

theorem pair {x y p : X} (h : G.OP r x y p) (hx : G.W r x) (hy : G.W r y) :
    G.W r p := by
  obtain ⟨u,v,f,g,a⟩ := h
  exact double a (double f hx hx) (double g hx hy)


theorem restrictDouble {x y z : Inner r} (h : G.Double r x.val y.val z.val) :
    G.Double (edge r) x y z := by
  intro u
  exact (h u.val).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)

theorem restrictPair {x y p : Inner r} (h : G.OP r x.val y.val p.val) :
    G.OP (edge r) x y p := by
  obtain ⟨u,v,f,g,a⟩ := h
  exact ⟨⟨u,double f x.property x.property⟩,⟨v,double g x.property y.property⟩,
    restrictDouble f,restrictDouble g,restrictDouble a⟩

include b
theorem firstWell {x y p : X} (h : G.OP r x y p) (hp : G.W r p) : G.W r x := by
  obtain ⟨u,v,f,g,a⟩ := h
  have hu := hp.down ((a u).mpr (.inl rfl)) b.rows
  exact hu.down ((f x).mpr (.inl rfl)) b.rows

end Regular

namespace Motion
variable (w : Motion r) (b : Regular r)

noncomputable def inner (zero : ∃ x, ∀ y, ¬ r y x) : Motion (edge r) where
  j := w.restrict
  elt := w.inside
  a := b.part w.a
  b := b.part w.b
  g := b.part w.g
  initial := b.segment w.initial zero
  lower := b.segment w.lower zero
  upper := by rw [w.commutes]; exact b.segment w.upper zero
  climbs := w.rises b
  grows := by rw [w.commutes,b.mem]; exact b.closed w.upper _ w.grows
  orbit n := by
    have e : steps w.restrict (b.part w.a) n = b.part (steps w.j w.a n) := by
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg w.restrict ih).trans (w.commutes b _)
    rw [e,b.mem]
    exact b.closed w.lower _ (w.orbit n)
  total x hx := by
    obtain ⟨p,h,g⟩ := w.total _ ((b.mem ..).mp hx)
    have hp := Regular.pair g x.property (w.restrict x).property
    exact ⟨⟨p,hp⟩,(b.mem ..).mpr h,Regular.restrictPair g⟩
  exactGraph p hp := by
    obtain ⟨x,h,g⟩ := w.exactGraph _ ((b.mem ..).mp hp)
    exact ⟨⟨x,b.firstWell g p.property⟩,(b.mem ..).mpr h,Regular.restrictPair g⟩

#print axioms inner
end Motion
end LTF.GROWTH.LocalTrial.Trace
