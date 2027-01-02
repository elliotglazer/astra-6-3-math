import PeanoPunctures.Gaps
import Mathlib.Topology.Perfect

/-!
# The grid axis is a Cantor set

An isolated point away from the boundary would have to be both a left and a right
endpoint. At the two ends of the interval even one such identification is impossible.
-/

open Set Topology unitInterval

namespace PeanoPunctures.Grid

theorem endpoint_pos (r : rationals) : 0 < endpoint r false := by
  have h : 0 < collapse (side rationals r.val false) := r.property.1
  obtain ⟨p, hp⟩ := zero_mem_axis
  have hz : collapse p = 0 := by
    by_contra hne
    have hl := coord_lt (a := side rationals 0 false) (b := p)
      (lt_of_le_of_ne (show (0 : I) ≤ collapse p from (collapse p).property.1) (Ne.symm hne))
    exact hl.not_ge (hp ▸ (coord_mem _).1)
  exact hp ▸ coord_lt (a := p) (b := side rationals r.val false) (hz ▸ h)

theorem endpoint_lt_one (r : rationals) : endpoint r true < 1 := by
  have h : collapse (side rationals r.val true) < 1 := r.property.2.1
  obtain ⟨p, hp⟩ := one_mem_axis
  have hz : collapse p = 1 := by
    by_contra hne
    have hl := coord_lt (a := p) (b := side rationals 1 true)
      (lt_of_le_of_ne (show collapse p ≤ (1 : I) from (collapse p).property.2) hne)
    exact hl.not_ge (hp ▸ (coord_mem _).2)
  exact hp ▸ coord_lt (a := side rationals r.val true) (b := p) (hz ▸ h)

theorem axis_perfect : Perfect axis := by
  refine ⟨axis_compact.isClosed, preperfect_iff_nhds.mpr ?_⟩
  rintro _ ⟨p, rfl⟩ U hu
  obtain ⟨l, u, ⟨hl, hu'⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  by_contra hiso
  have isolated (q : Point) (h : coord q ∈ Ioo l u) : coord q = coord p :=
    by_contra fun hn ↦ hiso ⟨coord q, ⟨hsub h, ⟨q, rfl⟩⟩, hn⟩
  have left : coord p = 0 ∨ ∃ r, coord p = endpoint r true := by
    by_cases h : coord p = 0
    · exact Or.inl h
    have h₀ : 0 ≤ l := by
      by_contra! hneg
      obtain ⟨z, hz⟩ := zero_mem_axis
      have hz' := isolated z (by rw [hz]; exact ⟨hneg, (coord_mem p).1.trans_lt hu'⟩)
      exact h (hz'.symm.trans hz)
    obtain ⟨_, ⟨⟨a, rfl⟩, ha⟩, hmax⟩ :=
      (axis_compact.inter_right (isClosed_Iic (a := l))).exists_isGreatest
        ⟨0, zero_mem_axis, h₀⟩
    obtain ⟨r, _, hr⟩ := adjacent (lt_of_le_of_lt ha hl) (by
      intro z hx hy
      have hz : l < coord z := lt_of_not_ge fun hle ↦ hx.not_ge (hmax ⟨⟨z, rfl⟩, hle⟩)
      exact hy.ne (isolated z ⟨hz, hy.trans hu'⟩))
    exact Or.inr ⟨r, hr⟩
  have right : coord p = 1 ∨ ∃ r, coord p = endpoint r false := by
    by_cases h : coord p = 1
    · exact Or.inl h
    have h₁ : u ≤ 1 := by
      by_contra! hpos
      obtain ⟨z, hz⟩ := one_mem_axis
      have hz' := isolated z (by rw [hz]; exact ⟨hl.trans_le (coord_mem p).2, hpos⟩)
      exact h (hz'.symm.trans hz)
    obtain ⟨_, ⟨⟨b, rfl⟩, hb⟩, hmin⟩ :=
      (axis_compact.inter_right (isClosed_Ici (a := u))).exists_isLeast
        ⟨1, one_mem_axis, h₁⟩
    obtain ⟨r, hr, _⟩ := adjacent (lt_of_lt_of_le hu' hb) (by
      intro z hx hy
      have hz : coord z < u := lt_of_not_ge fun hle ↦ hy.not_ge (hmin ⟨⟨z, rfl⟩, hle⟩)
      exact hx.ne (isolated z ⟨hl.trans hx, hz⟩).symm)
    exact Or.inr ⟨r, hr⟩
  rcases left with h | ⟨r, hr⟩ <;> rcases right with k | ⟨s, hs⟩
  · exact zero_ne_one (h.symm.trans k)
  · exact (endpoint_pos s).ne (h.symm.trans hs)
  · exact (endpoint_lt_one r).ne (hr.symm.trans k)
  · have he := coord_injective (a₁ := side rationals r.val true)
      (a₂ := side rationals s.val false) (hr.symm.trans hs)
    have hrs : r = s := Subtype.ext (congrArg collapse he)
    subst s
    exact (endpoint_lt r).ne (hs.symm.trans hr)

/-- Distinct axis points always enclose a complementary gap. -/
theorem gap_between {p q : Point} (hpq : coord p < coord q) :
    ∃ r, gap r ⊆ Ioo (coord p) (coord q) := by
  rcases lt_trichotomy (collapse p) (collapse q) with h | h | h
  · obtain ⟨x, hx, hx₁, hx₂⟩ := rationals_dense.exists_between h
    let r : rationals := ⟨x, hx⟩
    have hl : coord p < endpoint r false :=
      coord_lt (a := p) (b := side rationals x false) hx₁
    have hu : endpoint r true < coord q :=
      coord_lt (a := side rationals x true) (b := q) hx₂
    exact ⟨r, fun _ hz ↦ ⟨hl.trans hz.1, hz.2.trans hu⟩⟩
  · have hne : q ≠ p := fun e ↦ hpq.ne (congrArg coord e.symm)
    let r : rationals := ⟨collapse p, (collapse_marks rationals p).mpr ⟨q, hne, h.symm⟩⟩
    have hq := fiber_side q
    rw [← h] at hq
    rcases fiber_side p with hp | hp <;> rcases hq with hq | hq
    · exact (hne (hq.trans hp.symm)).elim
    · exact ⟨r, by rw [hp, hq]; exact Subset.rfl⟩
    · exact (hpq.not_ge (by rw [hp, hq]; exact (endpoint_lt r).le)).elim
    · exact (hne (hq.trans hp.symm)).elim
  · exact (hpq.not_ge (coord_lt h).le).elim

theorem axis_interior : interior axis = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨y, hy, hy'⟩ := exists_between hu
  obtain ⟨p, rfl⟩ := interior_subset hx
  obtain ⟨q, rfl⟩ := hsub (show y ∈ Ioo l u from ⟨hl.trans hy, hy'⟩)
  obtain ⟨r, hr⟩ := gap_between hy
  obtain ⟨z, hz⟩ := gap_nonempty r
  exact (gap_subset r hz).2 (hsub ⟨hl.trans (hr hz).1, (hr hz).2.trans hy'⟩)

end PeanoPunctures.Grid
