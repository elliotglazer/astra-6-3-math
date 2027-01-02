import Transfer

/-! The finite extremal theorem, including failure of existence when an iterate is missing. -/
namespace Laver.Dynamics

variable {n s r m : Nat}

theorem period_mono {i j : Nat} (h : i ≤ j) : period i ≤ period j := by
  unfold period
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rcases rowPeriod_double j 1 with eq | eq <;> rw [eq] <;> omega

theorem first_hit_of_reaches {k : Nat} (reach : 2^k ≤ period s) : ∃ m, FirstHit k m := by
  obtain ⟨m, hit, min⟩ := least (P := fun i ↦ 2^k ≤ period i) ⟨s, reach⟩
  exact ⟨m, fun i ↦ ⟨min i, fun h ↦ Nat.le_trans hit (period_mono h)⟩⟩

theorem threshold_exists_iff : R s 1 r ≠ 0 ↔ ∃ m, Threshold r m ∧ m ≤ s := by
  constructor
  · induction r generalizing s with
    | zero => exact fun h ↦ ⟨1, .start, (R_start _).mp h⟩
    | succ r ih =>
      intro h
      obtain ⟨k, hk, le⟩ := ih (s := f s) (fun e ↦ h ((R_down s r).mpr e))
      have hit : 2^k ≤ period s := by
        rw [(f_spec s).2]; exact Nat.pow_le_pow_right (by decide) le
      obtain ⟨m, hm⟩ := first_hit_of_reaches hit
      exact ⟨m, .step hk hm, (hm s).mp hit⟩
  · rintro ⟨m, hm, le⟩
    exact (threshold_test hm s).mpr le

theorem threshold_unique {k : Nat} (h : Threshold r m) (g : Threshold r k) : m = k := by
  have le {i j} (x : Threshold r i) (y : Threshold r j) : i ≤ j :=
    (threshold_test x j).mp ((threshold_test y j).mpr (Nat.le_refl j))
  exact Nat.le_antisymm (le h g) (le g h)

/-- All generator-free witnesses of size n, with r+1 strict image drops. -/
def Realizes (n r : Nat) : Prop :=
  ∃ S : Shelf n, S.Faithful ∧ S.Monogenic ∧
    ∃ f : Fin n → Fin n, S.Endo f ∧ Chain f r

theorem spectrum : Realizes n r ↔ ∃ s m, n = 2^s ∧ Threshold r m ∧ m ≤ s := by
  constructor
  · rintro ⟨S, hf, hm, g, he, hc⟩
    obtain ⟨s, eq, ⟨p⟩⟩ := classify S hf hm
    obtain ⟨y, rfl, _⟩ := endomorphisms hf hm g he
    obtain ⟨a, rfl⟩ := p.onto y
    have hd := (p.chain a r).mp hc
    have h1 := R_from_row (drop_nonzero hd) a.isLt ((drop_iff a r).mp hd)
    obtain ⟨m, hit, le⟩ := threshold_exists_iff.mp h1
    exact ⟨s, m, eq, hit, le⟩
  · rintro ⟨s, m, rfl, hit, le⟩
    obtain ⟨a, ha⟩ := (minimum_level hit s).mpr le
    exact ⟨standard s, standard_faithful s, standard_monogenic s,
      (standard s).mul a, (standard s).ld a, ((standardPresentation s).chain a r).mpr ha⟩

/-- The exact minimum is a power of two. Conversely any finite minimum gives the iterate. -/
theorem exact_minimum :
    (Realizes n r ∧ ∀ k, Realizes k r → n ≤ k) ↔ ∃ m, Threshold r m ∧ n = 2^m := by
  constructor
  · rintro ⟨w, lower⟩
    obtain ⟨s, m, eq, h, le⟩ := spectrum.mp w
    have u := lower (2^m) (spectrum.mpr ⟨m, m, rfl, h, Nat.le_refl _⟩)
    exact ⟨m, h, Nat.le_antisymm u (by rw [eq]; exact Nat.pow_le_pow_right (by decide) le)⟩
  · rintro ⟨m, h, rfl⟩
    refine ⟨spectrum.mpr ⟨m, m, rfl, h, Nat.le_refl _⟩, ?_⟩
    intro k w
    obtain ⟨s, i, rfl, g, le⟩ := spectrum.mp w
    rw [threshold_unique h g]
    exact Nat.pow_le_pow_right (by decide) le

theorem unique_witness (h : Threshold r m) (S : Shelf (2^m))
    (hf : S.Faithful) (hm : S.Monogenic) :
    ∃ g, S.Endo g ∧ Chain g r ∧ ∀ f, S.Endo f → Chain f r → f = g := by
  obtain ⟨s, eq, ⟨p⟩⟩ := classify S hf hm
  have ms : m = s := Nat.le_antisymm
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq eq))
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq eq.symm))
  subst s
  obtain ⟨a, ha⟩ := (minimum_level h m).mpr (Nat.le_refl _)
  refine ⟨S.mul (p.e a), S.ld _, (p.chain a r).mpr ha, ?_⟩
  intro f he hc
  obtain ⟨y, rfl, _⟩ := endomorphisms hf hm f he
  obtain ⟨b, rfl⟩ := p.onto y
  have ba : b = a := Fin.ext ((unique_at_minimum h b ((p.chain b r).mp hc)).trans
    (unique_at_minimum h a ha).symm)
  rw [ba]

theorem shelves_iff_LT : (∀ r, ∃ n, Realizes n r) ↔ LT := by
  constructor
  · intro hall k
    obtain ⟨n, h⟩ := hall k
    obtain ⟨s, m, _, hit, le⟩ := spectrum.mp h
    exact ⟨s, R_period ((threshold_test hit s).mpr le)⟩
  · intro h r
    obtain ⟨s, _, hn⟩ := LT_orbit h r
    obtain ⟨m, hm, le⟩ := threshold_exists_iff.mp hn
    exact ⟨2^s, spectrum.mpr ⟨s, m, rfl, hm, le⟩⟩

/-- The entire height tail is determined by the period of the preceding row. -/
theorem height_distribution (h : Threshold r m) (a : A s) :
    Chain (row a) r ↔ 2^m ≤ rowPeriod s (a.val + (2^s - 1)) := by
  let b := a.val + (2^s - 1)
  have p : table s b 1 = a.val := by
    rw [table_one, Nat.add_assoc, Nat.sub_add_cancel (Nat.two_pow_pos _),
      Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  have eq := R_image s b 1 r
  rw [p] at eq
  obtain ⟨k, le, per⟩ := rowPeriod_power s b
  change Chain ((standard s).mul ((standardPresentation s).e a)) r ↔ 2^m ≤ rowPeriod s b
  rw [(standardPresentation s).chain, drop_iff, eq, Ne, zero_iff, per,
    Nat.dvd_iff_mod_eq_zero, R_project le, ← Ne, threshold_test h,
    Nat.pow_le_pow_iff_right (by decide)]

end Laver.Dynamics
