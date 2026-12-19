import PeanoPunctures.Extension
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# From point orbits to finite complements

The lower bound at the end of Theorem 2.4 of *Punctures of Peano continua*.
All point orbits here are under the full ambient homeomorphism group.
-/

open Set Topology

namespace PeanoPunctures

variable {X : Type*} [TopologicalSpace X] [T2Space X] {s t : Set X}

/-- For a finite deletion it suffices to check the local condition one point at a time. -/
theorem goodDeletion_of_singletons (hs : s.Finite)
    (h : ∀ x ∈ s, GoodDeletion {x}) : GoodDeletion s := by
  intro x hx u hu
  have ho := (show (s \ {x}).Finite from hs.sdiff).isClosed.isOpen_compl
  obtain ⟨v, hv, hsub, hc⟩ := h x hx x rfl _ (Filter.inter_mem hu (ho.mem_nhds (x := x) (by simp)))
  refine ⟨v, hv, hsub.trans inter_subset_left, ?_⟩
  have he : v \ s = v \ {x} := by
    ext y
    constructor
    · exact fun hy ↦ ⟨hy.1, fun he ↦ hy.2 ((mem_singleton_iff.mp he).symm ▸ hx)⟩
    · exact fun hy ↦ ⟨hy.1, fun hys ↦ (hsub hy.1).2 ⟨hys, hy.2⟩⟩
  rwa [he]

variable [CompactSpace X]

/-- On good finite sets, complement type is precisely the ambient orbit of the
unordered set. The extension need not preserve a chosen enumeration. -/
theorem complement_homeomorph_iff (hfs : s.Finite) (hft : t.Finite)
    (hs : GoodDeletion s) (ht : GoodDeletion t) :
    Nonempty (↥(sᶜ) ≃ₜ ↥(tᶜ)) ↔ ∃ H : X ≃ₜ X, ∀ x, x ∈ s ↔ H x ∈ t := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨H, he, _⟩ := existsUnique_extension hfs hft hs ht e
    refine ⟨H, fun x ↦ ⟨fun hx ↦ ?_, fun ht' ↦ ?_⟩⟩
    · by_contra h
      obtain ⟨a, ha⟩ := e.surjective ⟨H x, h⟩
      have heq : H a = H x := (he a).trans (congrArg Subtype.val ha)
      exact a.property (H.injective heq ▸ hx)
    · by_contra h
      exact (e ⟨x, h⟩).property ((he ⟨x, h⟩) ▸ ht')
  · rintro ⟨H, hH⟩
    exact ⟨H.subtype fun x ↦ not_congr (hH x)⟩

open Cardinal

/-- Any infinite family of inequivalent good points yields just as many pairwise
nonhomeomorphic complements at every positive finite deletion size. -/
theorem finite_complement_lower_bound {ι : Type} [Infinite ι] (p : ι → X)
    (good : ∀ i, GoodDeletion {p i})
    (sep : ∀ i j, ∀ H : X ≃ₜ X, H (p i) = p j → i = j) (k : ℕ) :
    ∃ d : ι → Set X, (∀ i, (d i).Finite ∧ (d i).ncard = k + 1) ∧
      ∀ i j, Nonempty (↥((d i)ᶜ) ≃ₜ ↥((d j)ᶜ)) → i = j := by
  have hcard : #(Fin k ⊕ ι) = #ι := by
    rw [mk_sum, lift_id, lift_id, mk_fintype, Fintype.card_fin]
    exact Cardinal.add_eq_right (aleph0_le_mk ι) (natCast_le_aleph0.trans (aleph0_le_mk ι))
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let a := fun l : Fin k ↦ p (e (.inl l))
  let b := fun i : ι ↦ p (e (.inr i))
  have ha : Function.Injective a := fun l m h ↦
    Sum.inl_injective (e.injective (sep _ _ (Homeomorph.refl X) h))
  have avoid (i : ι) (H : X ≃ₜ X) : H (b i) ∉ range a := by
    rintro ⟨l, hl⟩
    exact Sum.inr_ne_inl (e.injective (sep _ _ H hl.symm))
  let d := fun i ↦ insert (b i) (range a)
  have hf (i) : (d i).Finite := (finite_range a).insert _
  have hg (i) : GoodDeletion (d i) := by
    apply goodDeletion_of_singletons (hf i)
    rintro x (rfl | ⟨l, rfl⟩)
    · exact good _
    · exact good _
  refine ⟨d, fun i ↦ ⟨hf i, ?_⟩, ?_⟩
  · have hi : b i ∉ range a := avoid i (Homeomorph.refl X)
    unfold d
    rw [ncard_insert_of_notMem hi, ncard_range_of_injective ha]
    simp
  · intro i j hij
    obtain ⟨H, hH⟩ := (complement_homeomorph_iff (hf i) (hf j) (hg i) (hg j)).mp hij
    have heq : H (b i) = b j := ((hH _).mp (mem_insert _ _)).resolve_right (avoid i H)
    exact Sum.inr_injective (e.injective (sep _ _ H heq))

end PeanoPunctures
