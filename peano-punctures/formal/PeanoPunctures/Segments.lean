import PeanoPunctures.Recognition

/-!
# The open segments between crossings

A connected subset off the crossings cannot change direction. Its transverse
coordinate is constant and its other coordinate cannot leave its initial gap.
-/

open Set

namespace PeanoPunctures.Grid

private theorem direction {t : Set Plane} (hc : IsPreconnected t)
    (ht : t ⊆ grid \ crossings) :
    (∀ p ∈ t, p.1 ∉ axis) ∨ (∀ p ∈ t, p.2 ∉ axis) := by
  by_contra! h
  obtain ⟨⟨p, hp, hx⟩, q, hq, hy⟩ := h
  have ho := axis_compact.isClosed.isOpen_compl
  have hcover : t ⊆ Prod.fst ⁻¹' axisᶜ ∪ Prod.snd ⁻¹' axisᶜ := by
    intro z hz
    by_cases h : z.1 ∈ axis
    · exact Or.inr fun h' ↦ (ht hz).2 ⟨h, h'⟩
    · exact Or.inl h
  obtain ⟨z, hz, hx', hy'⟩ := hc _ _ (ho.preimage continuous_fst)
    (ho.preimage continuous_snd) hcover
    ⟨q, hq, fun h ↦ (ht hq).2 ⟨h, hy⟩⟩ ⟨p, hp, fun h ↦ (ht hp).2 ⟨hx, h⟩⟩
  exact (ht hz).1.elim (fun h ↦ hx' h.1) (fun h ↦ hy' h.2)

private theorem on_segment {t : Set Plane} (hc : IsPreconnected t)
    {p z : Plane} (hp : p ∈ t) (hz : z ∈ t)
    {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hu : ∀ a ∈ t, f a ∉ axis) (hv : MapsTo g t axis)
    {r : rationals} (hr : f p ∈ gap r) : f z ∈ gap r ∧ g z = g p := by
  have hnot : ∀ y ∈ f '' t, y ∉ axis := by
    rintro _ ⟨a, ha, rfl⟩
    exact hu a ha
  exact ⟨stay_in_gap (hc.image _ hf.continuousOn) hnot (mem_image_of_mem _ hp)
    hr (mem_image_of_mem _ hz), axis_disconnected _ hv.image_subset
      (hc.image _ hg.continuousOn) (mem_image_of_mem _ hz) (mem_image_of_mem _ hp)⟩

theorem horizontal_component {p : Plane} {r : rationals} (hx : p.1 ∈ gap r) (hy : p.2 ∈ axis) :
    connectedComponentIn (grid \ crossings) p = gap r ×ˢ {p.2} := by
  have hs : gap r ×ˢ {p.2} ⊆ grid \ crossings := by
    rintro z ⟨hz, he⟩
    have ha : z.2 ∈ axis := (mem_singleton_iff.mp he) ▸ hy
    exact ⟨Or.inr ⟨(gap_subset _ hz).1, ha⟩, fun h ↦ (gap_subset _ hz).2 h.1⟩
  have hp : p ∈ gap r ×ˢ {p.2} := ⟨hx, rfl⟩
  refine Subset.antisymm ?_ ((isPreconnected_Ioo.prod isPreconnected_singleton).subset_connectedComponentIn
    hp hs)
  have ht := connectedComponentIn_subset (grid \ crossings) p
  have hm := mem_connectedComponentIn (hs hp)
  have hc := isPreconnected_connectedComponentIn (F := grid \ crossings) (x := p)
  have hu := (direction hc ht).resolve_right (fun h ↦ h p hm hy)
  exact fun z hz ↦ on_segment hc hm hz continuous_fst continuous_snd hu
    (fun a ha ↦ (ht ha).1.elim (fun h ↦ (hu a ha h.1).elim) And.right) hx

theorem vertical_component {p : Plane} {r : rationals} (hx : p.1 ∈ axis) (hy : p.2 ∈ gap r) :
    connectedComponentIn (grid \ crossings) p = {p.1} ×ˢ gap r := by
  have hs : {p.1} ×ˢ gap r ⊆ grid \ crossings := by
    rintro z ⟨he, hz⟩
    have ha : z.1 ∈ axis := (mem_singleton_iff.mp he) ▸ hx
    exact ⟨Or.inl ⟨ha, (gap_subset _ hz).1⟩, fun h ↦ (gap_subset _ hz).2 h.2⟩
  have hp : p ∈ {p.1} ×ˢ gap r := ⟨rfl, hy⟩
  refine Subset.antisymm ?_ ((isPreconnected_singleton.prod isPreconnected_Ioo).subset_connectedComponentIn
    hp hs)
  have ht := connectedComponentIn_subset (grid \ crossings) p
  have hm := mem_connectedComponentIn (hs hp)
  have hc := isPreconnected_connectedComponentIn (F := grid \ crossings) (x := p)
  have hu := (direction hc ht).resolve_left (fun h ↦ h p hm hx)
  intro z hz
  exact (on_segment hc hm hz continuous_snd continuous_fst hu
    (fun a ha ↦ (ht ha).1.elim And.left (fun h ↦ (hu a ha h.2).elim)) hy).symm

/-- Every component of the grid minus the locally connected locus is an open segment. -/
theorem segment_classification {p : Plane} (hp : p ∈ grid \ crossings) :
    ∃ r, connectedComponentIn (grid \ crossings) p = gap r ×ˢ {p.2} ∨
      connectedComponentIn (grid \ crossings) p = {p.1} ×ˢ gap r := by
  rcases hp.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · obtain ⟨r, hr, _⟩ := (mem_gap_iff _).mp ⟨hy, fun h ↦ hp.2 ⟨hx, h⟩⟩
    exact ⟨r, Or.inr (vertical_component hx hr)⟩
  · obtain ⟨r, hr, _⟩ := (mem_gap_iff _).mp ⟨hx, fun h ↦ hp.2 ⟨h, hy⟩⟩
    exact ⟨r, Or.inl (horizontal_component hr hy)⟩

end PeanoPunctures.Grid
