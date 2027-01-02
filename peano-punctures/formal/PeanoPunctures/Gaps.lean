import PeanoPunctures.Embedding

/-!
# The complementary intervals

Between two distinct quotient values there is always another cut. Consequently
the only adjacent pairs in the compact image are the two sides of a marked point.
-/

open Set unitInterval

namespace PeanoPunctures.Grid

noncomputable section

def gap (r : rationals) : Set ℝ := Ioo (endpoint r false) (endpoint r true)

theorem gap_nonempty (r : rationals) : (gap r).Nonempty := nonempty_Ioo.mpr (endpoint_lt r)

theorem gap_ordered {r s : rationals} (h : r < s) :
    endpoint r true < endpoint s false :=
  coord_lt (a := side rationals r.val true) (b := side rationals s.val false) h

theorem gap_unique {x : ℝ} {r s : rationals} (hr : x ∈ gap r) (hs : x ∈ gap s) : r = s := by
  rcases lt_trichotomy r s with h | h | h
  · exact ((hr.2.trans (gap_ordered h)).not_ge hs.1.le).elim
  · exact h
  · exact ((hs.2.trans (gap_ordered h)).not_ge hr.1.le).elim

theorem gap_subset (r : rationals) : gap r ⊆ Icc 0 1 \ axis := by
  intro x hx
  have h₀ : 0 ≤ endpoint r false := (coord_mem _).1
  have h₁ : endpoint r true ≤ 1 := (coord_mem _).2
  refine ⟨⟨h₀.trans hx.1.le, hx.2.le.trans h₁⟩, ?_⟩
  rintro ⟨p, rfl⟩
  rcases lt_trichotomy (collapse p) r.val with h | h | h
  · exact hx.1.not_ge (coord_lt (b := side rationals r.val false) h).le
  · have hp := fiber_side p
    rw [h] at hp
    rcases hp with hp | hp
    · exact hx.1.ne (congrArg coord hp.symm)
    · exact hx.2.ne (congrArg coord hp)
  · exact hx.2.not_ge (coord_lt (a := side rationals r.val true) h).le

theorem adjacent {p q : Point} (hpq : coord p < coord q)
    (h : ∀ z : Point, coord p < coord z → coord z < coord q → False) :
    ∃ r : rationals, coord p = endpoint r false ∧ coord q = endpoint r true := by
  have he : collapse p = collapse q := by
    rcases lt_trichotomy (collapse p) (collapse q) with hl | he | hg
    · obtain ⟨x, hx, hy⟩ := exists_between hl
      exact (h (side rationals x false) (coord_lt hx) (coord_lt hy)).elim
    · exact he
    · exact (hpq.not_ge (coord_lt hg).le).elim
  have hne : q ≠ p := fun e ↦ hpq.ne (congrArg coord e.symm)
  let r : rationals := ⟨collapse p, (collapse_marks rationals p).mpr ⟨q, hne, he.symm⟩⟩
  refine ⟨r, ?_⟩
  have hq := fiber_side q
  rw [← he] at hq
  rcases fiber_side p with hp | hp <;> rcases hq with hq | hq
  · exact (hne (hq.trans hp.symm)).elim
  · exact ⟨congrArg coord hp, congrArg coord hq⟩
  · have hl := endpoint_lt r
    exact (hpq.not_ge (by rw [hp, hq]; exact hl.le)).elim
  · exact (hne (hq.trans hp.symm)).elim

/-- Every omitted point is in exactly one named gap, including the cases near 0 and 1. -/
theorem mem_gap_iff (x : ℝ) : x ∈ Icc 0 1 \ axis ↔ ∃! r : rationals, x ∈ gap r := by
  constructor
  · rintro ⟨⟨h₀, h₁⟩, hx⟩
    obtain ⟨a, ⟨⟨p, rfl⟩, ha⟩, hmax⟩ :=
      (axis_compact.inter_right (isClosed_Iic (a := x))).exists_isGreatest
        ⟨0, zero_mem_axis, h₀⟩
    obtain ⟨b, ⟨⟨q, rfl⟩, hb⟩, hmin⟩ :=
      (axis_compact.inter_right (isClosed_Ici (a := x))).exists_isLeast
        ⟨1, one_mem_axis, h₁⟩
    have hp : coord p < x := lt_of_le_of_ne ha fun e ↦ hx ⟨p, e⟩
    have hq : x < coord q := lt_of_le_of_ne hb fun e ↦ hx ⟨q, e.symm⟩
    obtain ⟨r, hr, hs⟩ := adjacent (hp.trans hq) (by
      intro z hz hw
      rcases le_total (coord z) x with h | h
      · exact hz.not_ge (hmax ⟨⟨z, rfl⟩, h⟩)
      · exact hw.not_ge (hmin ⟨⟨z, rfl⟩, h⟩))
    have hgap : x ∈ gap r := ⟨hr ▸ hp, hs ▸ hq⟩
    exact ⟨r, hgap, fun _ h ↦ gap_unique h hgap⟩
  · rintro ⟨r, hr, _⟩
    exact gap_subset r hr

end
end PeanoPunctures.Grid
