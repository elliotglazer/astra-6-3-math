import PeanoPunctures.Gaps

/-!
# The planar grid and its complementary rectangles

Everything here lives in the real plane. The complement is taken inside the closed
unit square, so there is no unbounded exterior component.
-/

open Set

namespace PeanoPunctures.Grid

noncomputable section

def square : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

def grid : Set (ℝ × ℝ) := (axis ×ˢ Icc 0 1) ∪ (Icc 0 1 ×ˢ axis)

def rectangle (i : rationals × rationals) : Set (ℝ × ℝ) := gap i.1 ×ˢ gap i.2

theorem axis_subset : axis ⊆ Icc 0 1 := range_subset_iff.mpr coord_mem

theorem grid_compact : IsCompact grid :=
  (axis_compact.prod isCompact_Icc).union (isCompact_Icc.prod axis_compact)

theorem grid_connected : IsConnected grid := by
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hI : IsConnected (Icc (0 : ℝ) 1) := isConnected_Icc zero_le_one
  have hv (x : ℝ) : IsConnected ({x} ×ˢ Icc (0 : ℝ) 1) :=
    isConnected_singleton.prod hI
  have hh (y : ℝ) : IsConnected (Icc (0 : ℝ) 1 ×ˢ {y}) :=
    hI.prod isConnected_singleton
  refine ⟨⟨(0, 0), Or.inl ⟨zero_mem_axis, h₀⟩⟩, isPreconnected_of_forall (0, 0) ?_⟩
  rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩)
  · have hu := IsConnected.union
      (show ((Icc (0 : ℝ) 1 ×ˢ {0}) ∩ ({x} ×ˢ Icc (0 : ℝ) 1)).Nonempty from
        ⟨(x, 0), ⟨axis_subset hx, rfl⟩, rfl, h₀⟩) (hh 0) (hv x)
    refine ⟨_, ?_, Or.inl ⟨h₀, rfl⟩, Or.inr ⟨rfl, hy⟩, hu.isPreconnected⟩
    exact union_subset (fun _ h ↦ Or.inr ⟨h.1, h.2 ▸ zero_mem_axis⟩)
      (fun _ h ↦ Or.inl ⟨h.1 ▸ hx, h.2⟩)
  · have hu := IsConnected.union
      (show (({0} ×ˢ Icc (0 : ℝ) 1) ∩ (Icc (0 : ℝ) 1 ×ˢ {y})).Nonempty from
        ⟨(0, y), ⟨rfl, axis_subset hy⟩, h₀, rfl⟩) (hv 0) (hh y)
    refine ⟨_, ?_, Or.inl ⟨rfl, h₀⟩, Or.inr ⟨hx, rfl⟩, hu.isPreconnected⟩
    exact union_subset (fun _ h ↦ Or.inl ⟨h.1 ▸ zero_mem_axis, h.2⟩)
      (fun _ h ↦ Or.inr ⟨h.1, h.2 ▸ hy⟩)

theorem off_grid {p : ℝ × ℝ} :
    p ∈ square \ grid ↔ p.1 ∈ Icc 0 1 \ axis ∧ p.2 ∈ Icc 0 1 \ axis := by
  simp only [square, grid, mem_sdiff, mem_prod, mem_union]
  tauto

theorem rectangle_subset (i) : rectangle i ⊆ square \ grid :=
  fun _ h ↦ off_grid.mpr ⟨gap_subset _ h.1, gap_subset _ h.2⟩

theorem rectangle_connected (i) : IsConnected (rectangle i) :=
  (isConnected_Ioo (endpoint_lt i.1)).prod (isConnected_Ioo (endpoint_lt i.2))

theorem mem_rectangle_iff (p : ℝ × ℝ) :
    p ∈ square \ grid ↔ ∃! i, p ∈ rectangle i := by
  constructor
  · intro h
    obtain ⟨r, hr, _⟩ := (mem_gap_iff _).mp (off_grid.mp h).1
    obtain ⟨s, hs, _⟩ := (mem_gap_iff _).mp (off_grid.mp h).2
    exact ⟨(r, s), ⟨hr, hs⟩, fun _ hi ↦ Prod.ext (gap_unique hi.1 hr) (gap_unique hi.2 hs)⟩
  · rintro ⟨i, hi, _⟩
    exact rectangle_subset i hi

theorem stay_in_gap {s : Set ℝ} (hc : IsPreconnected s) (hs : ∀ x ∈ s, x ∉ axis)
    {x : ℝ} {r} (hx : x ∈ s) (hr : x ∈ gap r) : s ⊆ gap r := by
  intro y hy
  constructor
  · by_contra! h
    exact hs _ (hc.ordConnected.out hy hx ⟨h, hr.1.le⟩) ⟨side rationals r.val false, rfl⟩
  · by_contra! h
    exact hs _ (hc.ordConnected.out hx hy ⟨hr.2.le, h⟩) ⟨side rationals r.val true, rfl⟩

/-- The pair labels index actual connected components, not just a partition. -/
theorem component_eq_rectangle {p : ℝ × ℝ} {i} (hp : p ∈ rectangle i) :
    connectedComponentIn (square \ grid) p = rectangle i := by
  refine Subset.antisymm ?_ ((rectangle_connected i).isPreconnected.subset_connectedComponentIn
    hp (rectangle_subset i))
  have h := mem_connectedComponentIn (rectangle_subset i hp)
  have hc := isPreconnected_connectedComponentIn (F := square \ grid) (x := p)
  have hs := connectedComponentIn_subset (square \ grid) p
  intro z hz
  constructor
  · apply stay_in_gap (hc.image Prod.fst continuous_fst.continuousOn) _
      (mem_image_of_mem _ h) hp.1 (mem_image_of_mem _ hz)
    rintro _ ⟨w, hw, rfl⟩
    exact (off_grid.mp (hs hw)).1.2
  · apply stay_in_gap (hc.image Prod.snd continuous_snd.continuousOn) _
      (mem_image_of_mem _ h) hp.2 (mem_image_of_mem _ hz)
    rintro _ ⟨w, hw, rfl⟩
    exact (off_grid.mp (hs hw)).2.2

end
end PeanoPunctures.Grid
