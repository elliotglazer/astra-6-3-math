import PeanoPunctures.Refinement
import PeanoPunctures.Embedding

/-!
# From marked crossings and tuple records to spectra

This is the counting part of the planar argument. The hypotheses on ambient
homeomorphisms, good points and records still have to be realized together.
-/

open Set Cardinal unitInterval Function MeasureTheory TopologicalSpace

namespace PeanoPunctures.Grid

variable {X L : Type} [MetricSpace X] [CompactSpace X]

/-- The first coordinate is the lower representative of a point of the
completed order. Fixing the second coordinate is enough for separation. -/
theorem spectrum_of_crossings
    (color : I → I → L) (j : Point × Point → X) (hj : Injective j)
    (good : ∀ z, GoodDeletion {j z})
    (recognize : ∀ H : X ≃ₜ X, ∃ g : Point × Point ≃ₜ Point × Point,
      (∀ z, H (j z) = j (g z)) ∧ PreservesPairs collapse g ∧
      ∀ a, collapse a.1 ∈ rationals → collapse a.2 ∈ rationals →
        label color (Prod.map collapse collapse (g a)) =
          label color (Prod.map collapse collapse a))
    {ι : Type} (hi : #ι = ℵ₁) (rep : ι → I)
    (sep : ∀ i t, ∀ f : I ≃o I, PreservesColor rationals color f → f (rep i) = rep t → i = t)
    [MeasurableSpace X] [BorelSpace X]
    (k : ℕ) {n : ℕ} {Y : Type} [MetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {E : Setoid Y}
    (hb : #(Quotient E) ≤ ℵ₁) (ht : Thin E)
    (analytic : AnalyticSet {p : Y × Y | E.r p.1 p.2})
    (u : Fin n → (Fin (k+1) → X) → Y) (hu : ∀ i, Measurable (u i))
    (refine : CountableRefinement (tupleOrbit X (k+1))
      (fun x i ↦ Quotient.mk E (u i x))) :
    #(Quotient (tupleOrbit X (k+1))) = ℵ₁ ∧
    (∀ P : Set (Fin (k+1) → X), P.Nonempty → Perfect P →
      ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ (tupleOrbit X (k+1)).r a b) ∧
    #(Quotient (complementType X (k+1))) = ℵ₁ ∧
      ∀ P : Set (Fin (k+1) → X), P.Nonempty → Perfect P →
        ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ Nonempty (↥((range a)ᶜ) ≃ₜ ↥((range b)ᶜ)) := by
  let z (i : ι) : Point × Point := (side rationals (rep i) false, side rationals 0 false)
  have upper := refine.bound hb
  have thin := thin_of_finite_records ht analytic u hu refine
  suffices eq : #(Quotient (complementType X (k+1))) = ℵ₁ by
    exact ⟨le_antisymm upper (eq.ge.trans (complement_count_le _ _)), thin, eq,
      complement_thin thin⟩
  refine complement_count_eq_aleph_one hi (fun i ↦ j (z i)) (fun i ↦ good _) ?_ k upper
  intro i t H h
  obtain ⟨g, hg, hp, hl⟩ := recognize H
  obtain ⟨f, ⟨hf, act⟩, _⟩ := rational_rigidity color g hp hl
  have e : g (z i) = z t := hj ((hg _).symm.trans h)
  have eq := act (z i)
  rw [e] at eq
  exact sep i t f hf (congrArg Prod.fst eq).symm

end PeanoPunctures.Grid
