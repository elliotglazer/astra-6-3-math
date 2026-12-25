import PeanoPunctures.CantorAxis
import PeanoPunctures.Rectangles

/-!
# Recognizing the intersections of grid lines

The pointwise local connectedness test uses the relative neighborhood filter on
the grid. At a crossing every small box is connected by two-segment paths. Away
from the crossings a connected neighborhood would isolate a point of the axis.
-/

open Set Topology Metric

namespace PeanoPunctures.Grid

abbrev Plane := ℝ × ℝ

def crossings : Set Plane := axis ×ˢ axis

/-- A basis of connected neighborhoods in the subspace topology. -/
def LocallyConnectedAtIn {X : Type*} [TopologicalSpace X] (s : Set X) (p : X) : Prop :=
  ∀ U ∈ 𝓝[s] p, ∃ V ∈ 𝓝[s] p, V ⊆ U ∧ V ⊆ s ∧ IsConnected V

theorem axis_disconnected : IsTotallyDisconnected axis := by
  intro t ht hc x hx y hy
  have aux {a b : ℝ} (ha : a ∈ t) (hb : b ∈ t) (h : a < b) : False := by
    obtain ⟨p, rfl⟩ := ht ha
    obtain ⟨q, rfl⟩ := ht hb
    obtain ⟨r, hr⟩ := gap_between h
    obtain ⟨z, hz⟩ := gap_nonempty r
    exact (gap_subset r hz).2 (ht (hc.ordConnected.out ha hb (Ioo_subset_Icc_self (hr hz))))
  exact le_antisymm (le_of_not_gt (aux hy hx)) (le_of_not_gt (aux hx hy))

private theorem box_connected {u v : Set ℝ} (hu : IsPreconnected u) (hv : IsPreconnected v)
    {p : Plane} (hp : p ∈ crossings) (h : p ∈ u ×ˢ v) :
    IsConnected ((u ×ˢ v) ∩ grid) := by
  have hu' := (hu.ordConnected.inter (ordConnected_Icc (a := (0 : ℝ)) (b := 1))).isPreconnected
  have hv' := (hv.ordConnected.inter (ordConnected_Icc (a := (0 : ℝ)) (b := 1))).isPreconnected
  have hV {x} (hx : x ∈ u) (ha : x ∈ axis) :
      {x} ×ˢ (v ∩ Icc 0 1) ⊆ (u ×ˢ v) ∩ grid := by
    rintro ⟨a, b⟩ ⟨hax, hb⟩
    change a = x at hax
    subst a
    exact ⟨⟨hx, hb.1⟩, Or.inl ⟨ha, hb.2⟩⟩
  have hH {y} (hy : y ∈ v) (ha : y ∈ axis) :
      (u ∩ Icc 0 1) ×ˢ {y} ⊆ (u ×ˢ v) ∩ grid := by
    rintro ⟨a, b⟩ ⟨hx, hby⟩
    change b = y at hby
    subst b
    exact ⟨⟨hx.1, hy⟩, Or.inr ⟨hx.2, ha⟩⟩
  have hx := axis_subset hp.1
  have hy := axis_subset hp.2
  refine ⟨⟨p, h, Or.inl ⟨hp.1, hy⟩⟩, isPreconnected_of_forall p ?_⟩
  rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, (⟨ha', hb'⟩ | ⟨ha', hb'⟩)⟩
  · refine ⟨_, union_subset (hH h.2 hp.2) (hV ha ha'), Or.inl ⟨⟨h.1, hx⟩, rfl⟩,
      Or.inr ⟨rfl, hb, hb'⟩, ?_⟩
    exact (hu'.prod isPreconnected_singleton).union (a, p.2)
      ⟨⟨ha, axis_subset ha'⟩, rfl⟩ ⟨rfl, h.2, hy⟩ (isPreconnected_singleton.prod hv')
  · refine ⟨_, union_subset (hV h.1 hp.1) (hH hb hb'), Or.inl ⟨rfl, h.2, hy⟩,
      Or.inr ⟨⟨ha, ha'⟩, rfl⟩, ?_⟩
    exact (isPreconnected_singleton.prod hv').union (p.1, b)
      ⟨rfl, hb, axis_subset hb'⟩ ⟨⟨h.1, hx⟩, rfl⟩ (hu'.prod isPreconnected_singleton)

private theorem ball_box (p : Plane) (r : ℝ) :
    ball p r = ball p.1 r ×ˢ ball p.2 r := by
  ext q
  simp [mem_ball, Prod.dist_eq, max_lt_iff]

theorem locallyConnectedAtIn_of_crossing {p : Plane} (hp : p ∈ crossings) :
    LocallyConnectedAtIn grid p := by
  intro U hU
  obtain ⟨r, hr, hs⟩ := mem_nhdsWithin_iff.mp hU
  refine ⟨_, mem_nhdsWithin_iff.mpr ⟨r, hr, Subset.rfl⟩, hs, inter_subset_right, ?_⟩
  have hm := mem_ball_self (x := p) hr
  rw [ball_box] at hm ⊢
  apply box_connected _ _ hp hm <;> rw [Real.ball_eq_Ioo] <;> exact isPreconnected_Ioo

private theorem axis_variation {p : Plane} {V : Set Plane} (hv : V ∈ 𝓝[grid] p)
    (hc : IsConnected V) (f : Plane → ℝ) (hf : Continuous f) (ha : f p ∈ axis)
    (g : ℝ → Plane) (hg : Continuous g) (hgp : g (f p) = p)
    (hfg : ∀ t, f (g t) = t) (hgrid : MapsTo g axis grid) :
    ¬ MapsTo f V axis := by
  intro hfV
  obtain ⟨W, hw, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hv
  have hpre : g ⁻¹' W ∈ 𝓝 (f p) := hg.continuousAt.preimage_mem_nhds (hgp.symm ▸ hw)
  obtain ⟨t, ⟨ht, ht'⟩, hne⟩ := preperfect_iff_nhds.mp axis_perfect.acc _ ha _ hpre
  have hpV := hs (show p ∈ W ∩ grid from
    ⟨mem_of_mem_nhds hw, hgp ▸ hgrid ha⟩)
  have hgt := hs (show g t ∈ W ∩ grid from ⟨ht, hgrid ht'⟩)
  exact hne ((hfg t).symm.trans (axis_disconnected _ hfV.image_subset
    (hc.isPreconnected.image f hf.continuousOn) (mem_image_of_mem _ hgt)
    (mem_image_of_mem _ hpV)))

theorem locallyConnectedAtIn_iff {p : Plane} (hp : p ∈ grid) :
    LocallyConnectedAtIn grid p ↔ p ∈ crossings := by
  refine ⟨fun h ↦ ?_, locallyConnectedAtIn_of_crossing⟩
  have ho := axis_compact.isClosed.isOpen_compl
  rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · refine ⟨hx, ?_⟩
    by_contra hn
    obtain ⟨V, hv, hs, ht, hc⟩ := h (Prod.snd ⁻¹' axisᶜ)
      (mem_nhdsWithin_of_mem_nhds ((ho.preimage continuous_snd).mem_nhds hn))
    apply axis_variation hv hc Prod.fst continuous_fst hx (fun a ↦ (a, p.2))
      (by fun_prop) rfl (fun _ ↦ rfl) (fun _ ha ↦ Or.inl ⟨ha, hy⟩)
    exact fun _ hz ↦ (ht hz).elim And.left (fun h' ↦ (hs hz h'.2).elim)
  · refine ⟨?_, hy⟩
    by_contra hn
    obtain ⟨V, hv, hs, ht, hc⟩ := h (Prod.fst ⁻¹' axisᶜ)
      (mem_nhdsWithin_of_mem_nhds ((ho.preimage continuous_fst).mem_nhds hn))
    apply axis_variation hv hc Prod.snd continuous_snd hy (fun b ↦ (p.1, b))
      (by fun_prop) rfl (fun _ ↦ rfl) (fun _ hb ↦ Or.inr ⟨hx, hb⟩)
    exact fun _ hz ↦ (ht hz).elim (fun h' ↦ (hs hz h'.1).elim) And.right

/-- The test is intrinsic even though the relative neighborhoods were written in
the ambient space. No extension of the homeomorphism outside the grid is used. -/
theorem LocallyConnectedAtIn.map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} (e : s ≃ₜ t) {x : s} (h : LocallyConnectedAtIn s x.val) :
    LocallyConnectedAtIn t (e x).val := by
  intro U hU
  rw [← map_nhds_subtype_val, ← e.map_nhds_eq, Filter.map_map] at hU
  let W := (Subtype.val ∘ e) ⁻¹' U
  have hw : W ∈ 𝓝 x := Filter.mem_map.mp hU
  obtain ⟨V, hv, hs, ht, hc⟩ := h _ (map_nhds_subtype_val x ▸
    Filter.image_mem_map (m := Subtype.val) hw)
  let B := (Subtype.val : s → X) ⁻¹' V
  have hb : B ∈ 𝓝 x := Filter.mem_map.mp (by rwa [map_nhds_subtype_val])
  have he : Subtype.val '' B = V :=
    image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact ht)
  have hbc : IsConnected B := by
    refine ⟨⟨x, mem_of_mem_nhds hb⟩, IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
    rw [he]
    exact hc.isPreconnected
  refine ⟨(Subtype.val ∘ e) '' B, ?_, ?_, ?_,
    hbc.image _ (continuous_subtype_val.comp e.continuous).continuousOn⟩
  · rw [← map_nhds_subtype_val, ← e.map_nhds_eq, Filter.map_map]
    exact Filter.image_mem_map hb
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hbw, heq⟩ := hs ha
    exact Subtype.val_injective heq ▸ hbw
  · rintro _ ⟨a, _, rfl⟩
    exact (e a).property

theorem preserves_crossings (e : grid ≃ₜ grid) (x : grid) :
    x.val ∈ crossings ↔ (e x).val ∈ crossings := by
  rw [← locallyConnectedAtIn_iff x.property, ← locallyConnectedAtIn_iff (e x).property]
  exact ⟨fun h ↦ h.map e, fun h ↦ by simpa using h.map e.symm⟩

end PeanoPunctures.Grid
