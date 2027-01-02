import PeanoPunctures.Descent

/-!
# A compact model of the endpoint quotient

A point over x records on which side of each marked coordinate it lies.
Only the bit indexed by x itself can be chosen freely. The two choices there
represent the two ends of a gap. No embedding in the plane is assumed.
-/

open Function Set unitInterval

namespace PeanoPunctures.Grid

/-- The inequalities are weak on both sides, so the admissible cuts form a closed set. -/
def cuts (s : Set I) : Set (I × (s → Bool)) :=
  {p | ∀ r : s, (p.2 r = true ∧ r.val ≤ p.1) ∨ (p.2 r = false ∧ p.1 ≤ r.val)}

theorem cuts_closed (s : Set I) : IsClosed (cuts s) := by
  unfold cuts
  rw [ofPred_forall]
  apply isClosed_iInter
  intro r
  have he (b : Bool) : IsClosed {p : I × (s → Bool) | p.2 r = b} :=
    isClosed_eq ((continuous_apply r).comp continuous_snd) continuous_const
  have h₁ : IsClosed {p : I × (s → Bool) | r.val ≤ p.1} := isClosed_le (by fun_prop) (by fun_prop)
  have h₂ : IsClosed {p : I × (s → Bool) | p.1 ≤ r.val} := isClosed_le (by fun_prop) (by fun_prop)
  exact ((he true).inter h₁).union ((he false).inter h₂)

instance (s : Set I) : CompactSpace (cuts s) :=
  isCompact_iff_compactSpace.mp (cuts_closed s).isCompact

variable {s : Set I}

/-- Collapse the bits and retain the point of the completed order. -/
def collapse (p : cuts s) : I := p.val.1

theorem collapse_continuous : Continuous (collapse (s := s)) :=
  continuous_fst.comp continuous_subtype_val

/-- The lower and upper representatives over x. -/
noncomputable def side (s : Set I) (x : I) (b : Bool) : cuts s := by
  refine ⟨(x, fun r ↦ if r.val = x then b else decide (r.val < x)), ?_⟩
  intro r
  change ((if r.val = x then b else decide (r.val < x)) = true ∧ r.val ≤ x) ∨ _
  rcases lt_trichotomy r.val x with h | h | h
  · exact Or.inl ⟨by simp [h.ne, h], h.le⟩
  · cases b <;> simp [h]
  · exact Or.inr ⟨by simp [h.ne', h.not_gt], h.le⟩

theorem collapse_surjective : Surjective (collapse (s := s)) :=
  fun x ↦ ⟨side s x false, rfl⟩

private theorem fixed_bit (a : cuts s) (r : s) (hr : r.val ≠ collapse a) :
    a.val.2 r = decide (r.val < collapse a) := by
  rcases a.property r with h | h
  · simp [h.1, lt_of_le_of_ne (show r.val ≤ collapse a from h.2) hr]
  · simp [h.1, (show collapse a ≤ r.val from h.2).not_gt]

theorem fiber_side (a : cuts s) :
    a = side s (collapse a) false ∨ a = side s (collapse a) true := by
  suffices ∃ b, a = side s (collapse a) b by
    obtain ⟨b, hb⟩ := this
    cases b
    · exact Or.inl hb
    · exact Or.inr hb
  classical
  refine ⟨if h : collapse a ∈ s then a.val.2 ⟨collapse a, h⟩ else false, ?_⟩
  apply Subtype.ext
  refine Prod.ext rfl ?_
  funext r
  by_cases hr : r.val = collapse a
  · have h : collapse a ∈ s := hr ▸ r.property
    have he : (⟨collapse a, h⟩ : s) = r := Subtype.ext hr.symm
    simp [side, hr, h, he]
  · simpa only [side, ite_eq_right hr] using fixed_bit a r hr

theorem sides_ne {x : I} (hx : x ∈ s) : side s x false ≠ side s x true := by
  intro he
  have h := congrArg (fun p : cuts s ↦ p.val.2 ⟨x, hx⟩) he
  simp [side] at h

theorem collapse_marks (s : Set I) : Marks (collapse (s := s)) s := by
  intro a
  constructor
  · intro h
    rcases fiber_side a with he | he
    · exact ⟨side s (collapse a) true, fun hh ↦ sides_ne h (he.symm.trans hh.symm), rfl⟩
    · exact ⟨side s (collapse a) false, fun hh ↦ sides_ne h (hh.trans he), rfl⟩
  · rintro ⟨b, hne, h⟩
    by_contra ha
    apply hne
    apply Subtype.ext
    refine Prod.ext h ?_
    funext r
    have hr : r.val ≠ collapse a := fun he ↦ ha (he ▸ r.property)
    rw [fixed_bit b r (h.symm ▸ hr), fixed_bit a r hr, h]

/-- Rigidity for the compact model with exactly the interior rational points split. -/
theorem rational_rigidity {L : Type*} (color : I → I → L)
    (H : cuts rationals × cuts rationals ≃ₜ cuts rationals × cuts rationals)
    (hp : PreservesPairs collapse H)
    (hl : ∀ a, collapse a.1 ∈ rationals → collapse a.2 ∈ rationals →
      label color (Prod.map collapse collapse (H a)) =
        label color (Prod.map collapse collapse a)) :
    ∃! f : I ≃o I, PreservesColor rationals color f ∧
      ∀ a, Prod.map collapse collapse (H a) = (f (collapse a.1), f (collapse a.2)) :=
  hp.rigid collapse_continuous collapse_surjective (collapse_marks rationals)
    rationals_countable rationals_dense hl

end PeanoPunctures.Grid
