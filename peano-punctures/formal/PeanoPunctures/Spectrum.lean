import PeanoPunctures.Orbits
import Mathlib.Topology.Perfect
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Conditional puncture spectrum

Count classes on unordered finite sets. For the perfect-set statement use the ambient
tuple space, with injective tuples as codes for sets of a prescribed size.
-/

open Set Cardinal

namespace PeanoPunctures

variable (X : Type) [TopologicalSpace X] (n : ℕ)

/-- Diagonal action on ordered tuples, including tuples with repetitions. -/
def tupleOrbit : Setoid (Fin n → X) where
  r a b := ∃ H : X ≃ₜ X, ∀ i, H (a i) = b i
  iseqv := by
    refine ⟨fun _ ↦ ⟨Homeomorph.refl X, fun _ ↦ rfl⟩, ?_, ?_⟩
    · rintro a b ⟨H, h⟩
      exact ⟨H.symm, fun i ↦ by rw [← h i, H.symm_apply_apply]⟩
    · rintro a b c ⟨H, h⟩ ⟨G, g⟩
      exact ⟨H.trans G, fun i ↦ (congrArg G (h i)).trans (g i)⟩

/-- Codes for unordered deletions. -/
abbrev Deletion := {s : Set X // s.Finite ∧ s.ncard = n}

/-- Arbitrary homeomorphisms of complements, with no extension assumption. -/
def complementType : Setoid (Deletion X n) where
  r a b := Nonempty (↥(a.valᶜ) ≃ₜ ↥(b.valᶜ))
  iseqv := ⟨fun _ ↦ ⟨Homeomorph.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩

variable {X n}

theorem tupleOrbit.complements {a b : Fin n → X} (hab : (tupleOrbit X n).r a b) :
    Nonempty (↥((range a)ᶜ) ≃ₜ ↥((range b)ᶜ)) := by
  obtain ⟨H, h⟩ := hab
  refine ⟨H.subtype fun x ↦ not_congr ?_⟩
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (h i).symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, H.injective ((h i).trans hi)⟩

omit [TopologicalSpace X] in
private theorem enumerate (s : Deletion X n) : ∃ a : Fin n → X, range a = s.val := by
  let := s.property.1.fintype
  have hc := s.property.2
  rw [ncard_def, ← coe_fintypeCard] at hc
  have he : Fintype.card s.val = n := by simpa only [ENat.toNat_natCast] using hc
  let e := (Fintype.equivFinOfCardEq he).symm
  refine ⟨fun i ↦ (e i).val, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (e i).property
  · intro x hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    exact ⟨i, congrArg Subtype.val hi⟩

/-- Choosing one enumeration per complement type gives the cardinal upper bound.
No regularity of that choice is needed. -/
theorem complement_count_le (X : Type) [TopologicalSpace X] (n : ℕ) :
    #(Quotient (complementType X n)) ≤ #(Quotient (tupleOrbit X n)) := by
  choose a ha using fun q : Quotient (complementType X n) ↦ enumerate q.out
  apply mk_le_of_injective (f := fun q ↦ Quotient.mk (tupleOrbit X n) (a q))
  intro q r h
  have he := tupleOrbit.complements (Quotient.exact h)
  rw [ha, ha] at he
  exact q.out_eq.symm.trans ((Quotient.sound he).trans r.out_eq)

/-- Every nonempty perfect family of injective tuple codes contains distinct codes
with homeomorphic complements, provided the corresponding tuple action is thin. -/
theorem complement_thin
    (thin : ∀ P : Set (Fin n → X), P.Nonempty → Perfect P →
      ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ (tupleOrbit X n).r a b)
    (P : Set (Fin n → X)) (hne : P.Nonempty) (hp : Perfect P) :
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ Nonempty (↥((range a)ᶜ) ≃ₜ ↥((range b)ᶜ)) := by
  obtain ⟨a, ha, b, hb, hne', hab⟩ := thin P hne hp
  exact ⟨a, ha, b, hb, hne', tupleOrbit.complements hab⟩

/-- Theorem 2.4, cardinality transfer. Only the lower bound needs good points. -/
theorem complement_count_eq_aleph_one [T2Space X] [CompactSpace X]
    {ι : Type} (hι : #ι = ℵ₁) (p : ι → X) (good : ∀ i, GoodDeletion {p i})
    (sep : ∀ i j, ∀ H : X ≃ₜ X, H (p i) = p j → i = j)
    (k : ℕ) (upper : #(Quotient (tupleOrbit X (k + 1))) ≤ ℵ₁) :
    #(Quotient (complementType X (k + 1))) = ℵ₁ := by
  have : Infinite ι := Cardinal.infinite_iff.mpr (hι.symm ▸ aleph0_lt_aleph_one.le)
  obtain ⟨d, hd, hsep⟩ := finite_complement_lower_bound p good sep k
  refine le_antisymm ((complement_count_le _ _).trans upper) ?_
  rw [← hι]
  exact mk_le_of_injective (f := fun i ↦ Quotient.mk (complementType X (k + 1)) ⟨d i, hd i⟩)
    fun i j h ↦ hsep i j (Quotient.exact h)

end PeanoPunctures
