import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Regular

/-!
# Extending homeomorphisms across finite deletions

The cluster-set argument of §1 of *Punctures of Peano continua*, used on the grid in
Theorem 2.4. Compact Hausdorff spaces suffice. We separate one possible cluster value
from the other deleted points instead of choosing nested metric balls.
-/

open Filter Set Topology

namespace PeanoPunctures

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- At each deleted point there are arbitrarily small neighborhoods whose surviving
part is connected and nonempty. No condition is imposed at the surviving points. -/
def GoodDeletion (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ u ∈ 𝓝 x, ∃ v ∈ 𝓝 x, v ⊆ u ∧ IsConnected (v \ s)

variable {s : Set X} {t : Set Y}

theorem GoodDeletion.dense_compl (hs : GoodDeletion s) : Dense sᶜ := by
  intro x
  by_cases hx : x ∈ s
  · apply mem_closure_iff_nhds.mpr
    intro u hu
    obtain ⟨v, _, hv, ⟨y, hy, hys⟩, _⟩ := hs x hx u hu
    exact ⟨y, hv hy, hys⟩
  · exact subset_closure hx

variable [T2Space X] [T2Space Y] [CompactSpace Y]

/-- A nontrivial filter with a preconnected basis and finitely many possible cluster
points in a compact Hausdorff space converges. -/
theorem exists_limit_of_finite_cluster (l : Filter Y) [l.NeBot] (ht : t.Finite)
    (hcluster : ∀ y, ClusterPt y l → y ∈ t)
    (hb : ∀ u ∈ l, ∃ v ∈ l, v ⊆ u ∧ IsPreconnected v) :
    ∃ y, l ≤ 𝓝 y := by
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace l
  refine ⟨y, le_nhds_of_unique_clusterPt fun z hz ↦ ?_⟩
  by_contra hne
  obtain ⟨u, v, hu, hv, htu, hyv, hd⟩ :=
    (show (t \ {y}).Finite from ht.sdiff).isCompact.separation_of_notMem (x := y) (by simp)
  have hlt : l ≤ 𝓝ˢ t :=
    isCompact_univ.le_nhdsSet_of_clusterPt univ_mem fun w _ ↦ hcluster w
  have hcover : t ⊆ u ∪ v := by
    intro w hw
    by_cases h : w = y
    · exact Or.inr (h ▸ hyv)
    · exact Or.inl (htu ⟨hw, h⟩)
  obtain ⟨a, ha, has, hc⟩ := hb _ (hlt ((hu.union hv).mem_nhdsSet.mpr hcover))
  obtain ⟨p, hpv, hpa⟩ := clusterPt_iff_nonempty.mp hy (hv.mem_nhds hyv) ha
  have hzu := htu ⟨hcluster z hz, hne⟩
  obtain ⟨q, hqu, hqa⟩ := clusterPt_iff_nonempty.mp hz (hu.mem_nhds hzu) ha
  rcases hc.subset_or_subset hu hv hd has with h | h
  · exact Set.disjoint_left.mp hd (h hpa) hpv
  · exact Set.disjoint_left.mp hd hqu (h hqa)

omit [T2Space Y] [CompactSpace Y] in
/-- Approaching a puncture cannot accumulate over a surviving target point, since
the inverse is continuous there. -/
private theorem cluster_mem (e : ↥(sᶜ) ≃ₜ ↥(tᶜ)) {x : X} (hx : x ∈ s) (y : Y)
    (hy : ClusterPt y (map (Subtype.val ∘ e) (comap Subtype.val (𝓝 x)))) : y ∈ t := by
  by_contra h
  let b : ↥(tᶜ) := ⟨y, h⟩
  have hne : (e.symm b).val ≠ x := fun he ↦ (e.symm b).property (he.symm ▸ hx)
  have hd := ((continuous_subtype_val.comp e.symm.continuous).tendsto b).disjoint
    (disjoint_nhds_nhds.mpr hne)
    (show Tendsto (Subtype.val ∘ e.symm) (map e (comap Subtype.val (𝓝 x))) (𝓝 x) by
      rw [tendsto_map'_iff]
      simpa [Function.comp_def] using
        (show Tendsto (Subtype.val : ↥(sᶜ) → X) (comap Subtype.val (𝓝 x)) (𝓝 x) from map_comap_le))
  rw [show 𝓝 b = comap Subtype.val (𝓝 y) from nhds_subtype_eq_comap,
    disjoint_comap_iff_map', map_map] at hd
  exact hy.neBot.ne (disjoint_iff_inf_le.mp hd |>.antisymm bot_le)

theorem GoodDeletion.continuous_extension (hs : GoodDeletion s) (ht : t.Finite)
    (e : ↥(sᶜ) ≃ₜ ↥(tᶜ)) :
    Continuous (hs.dense_compl.extend (Subtype.val ∘ e)) := by
  apply hs.dense_compl.continuous_extend
  intro x
  have hc := continuous_subtype_val.comp e.continuous
  by_cases hx : x ∈ s
  · have := hs.dense_compl.isDenseInducing_val.comap_nhds_neBot x
    apply exists_limit_of_finite_cluster _ ht (cluster_mem e hx)
    intro u hu
    obtain ⟨w, hw, hwu⟩ := mem_comap.mp (mem_map.mp hu)
    obtain ⟨v, hv, hvw, hconn⟩ := hs x hx w hw
    let a := (Subtype.val : ↥(sᶜ) → X) ⁻¹' v
    have ha : IsPreconnected a := by
      apply IsInducing.subtypeVal.isPreconnected_image.mp
      simpa [a, image_preimage_eq_inter_range, sdiff_eq] using! hconn.isPreconnected
    exact ⟨_, image_mem_map (mem_comap.mpr ⟨v, hv, Subset.rfl⟩),
      image_subset_iff.mpr ((preimage_mono hvw).trans hwu), ha.image _ hc.continuousOn⟩
  · exact ⟨_, nhds_subtype_eq_comap (h := show x ∈ sᶜ from hx) ▸ hc.tendsto ⟨x, hx⟩⟩

variable [CompactSpace X]

/-- A homeomorphism of two finite complements extends uniquely if both deletions
have connected punctured neighborhoods at arbitrarily small scales. -/
theorem existsUnique_extension (hfs : s.Finite) (hft : t.Finite)
    (hs : GoodDeletion s) (ht : GoodDeletion t) (e : ↥(sᶜ) ≃ₜ ↥(tᶜ)) :
    ∃! H : X ≃ₜ Y, ∀ a : ↥(sᶜ), H a = (e a).val := by
  let f := hs.dense_compl.extend (Subtype.val ∘ e)
  let g := ht.dense_compl.extend (Subtype.val ∘ e.symm)
  have hf : Continuous f := hs.continuous_extension hft e
  have hg : Continuous g := ht.continuous_extension hfs e.symm
  have fe : ∀ a : ↥(sᶜ), f a = (e a).val :=
    hs.dense_compl.extend_eq (continuous_subtype_val.comp e.continuous)
  have ge : ∀ b : ↥(tᶜ), g b = (e.symm b).val :=
    ht.dense_compl.extend_eq (continuous_subtype_val.comp e.symm.continuous)
  have gf : g ∘ f = id := by
    apply hs.dense_compl.isDenseInducing_val.dense.equalizer (hg.comp hf) continuous_id
    ext a
    simp [fe, ge]
  have fg : f ∘ g = id := by
    apply ht.dense_compl.isDenseInducing_val.dense.equalizer (hf.comp hg) continuous_id
    ext b
    simp [ge, fe]
  refine ⟨⟨⟨f, g, congrFun gf, congrFun fg⟩, hf, hg⟩, fe, ?_⟩
  intro H hH
  have he : ⇑H = f := by
    apply hs.dense_compl.isDenseInducing_val.dense.equalizer H.continuous hf
    funext a
    exact (hH a).trans (fe a).symm
  exact Homeomorph.ext (congrFun he)

end PeanoPunctures
