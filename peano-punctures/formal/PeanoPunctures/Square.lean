import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rigidity on the quotient square

The grid argument of §2 of *Punctures of Peano continua* after identifying gap endpoints.
The input distinguishes the two unions of lines. It does not prescribe a permutation of
individual lines. The label at a crossing records the order comparison and arbitrary extra
data. Only values on crossings matter.
-/

open Set unitInterval

namespace PeanoPunctures.Grid

/-- Interior rational points, excluding the two ends of the completed order. -/
def rationals : Set I := {x | 0 < x ∧ x < 1 ∧ ∃ r : ℚ, (r : ℝ) = x.val}

theorem rationals_countable : rationals.Countable :=
  ((countable_range (fun r : ℚ ↦ (r : ℝ))).preimage
    (Subtype.val_injective : Function.Injective (Subtype.val : I → ℝ))).mono
      fun _ hx ↦ hx.2.2

theorem rationals_dense : Dense rationals := by
  apply dense_of_exists_between
  intro a b hab
  obtain ⟨q, ha, hb⟩ := exists_rat_btwn (show a.val < b.val from hab)
  have h₀ := lt_of_le_of_lt a.property.1 ha
  have h₁ := lt_of_lt_of_le hb b.property.2
  exact ⟨⟨q, h₀.le, h₁.le⟩, ⟨h₀, h₁, q, rfl⟩, ha, hb⟩

variable {s : Set I}

/-- The two families are distinguished separately, ruling out interchange of axes. -/
def PreservesLines (s : Set I) (H : I × I ≃ₜ I × I) : Prop :=
  ∀ x y, (x ∈ s ↔ (H (x, y)).1 ∈ s) ∧ (y ∈ s ↔ (H (x, y)).2 ∈ s)

private theorem constant_on_fibers (hc : s.Countable) (hd : Dense s)
    (f : I → I → I) (h₁ : ∀ y, Continuous fun x ↦ f x y) (h₂ : ∀ x, Continuous (f x))
    (hm : ∀ x ∈ s, ∀ y, f x y ∈ s) (x y : I) : f x y = f x 0 := by
  have he : EqOn (fun a ↦ f a y) (fun a ↦ f a 0) s := by
    intro a ha
    have hsub : range (f a) ⊆ s := range_subset_iff.mpr (hm a ha)
    exact hc.isTotallyDisconnected _ hsub (isPreconnected_range (h₂ a))
      (mem_range_self y) (mem_range_self 0)
  exact he.closure (h₁ y) (h₁ 0) (hd x)

/-- Every homeomorphism preserving both line families splits into two interval
homeomorphisms. Connectedness and countability force constancy along each marked
line, then density determines the map even on the boundary of the square. -/
theorem PreservesLines.split (hc : s.Countable) (hd : Dense s)
    {H : I × I ≃ₜ I × I} (h : PreservesLines s H) :
    ∃ f g : I ≃ₜ I, ∀ x y, H (x, y) = (f x, g y) := by
  let f := fun x : I ↦ (H (x, 0)).1
  let g := fun y : I ↦ (H (0, y)).2
  have he (x y : I) : H (x, y) = (f x, g y) := by
    apply Prod.ext
    · exact constant_on_fibers hc hd (fun a b ↦ (H (a, b)).1)
        (by fun_prop) (by fun_prop) (fun a ha b ↦ (h a b).1.mp ha) x y
    · exact constant_on_fibers hc hd (fun b a ↦ (H (a, b)).2)
        (by fun_prop) (by fun_prop) (fun b hb a ↦ (h a b).2.mp hb) y x
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have heq : H (x, 0) = H (y, 0) := by rw [he, he, hxy]
      exact congrArg Prod.fst (H.injective heq)
    · intro x
      obtain ⟨⟨a, b⟩, hab⟩ := H.surjective (x, 0)
      rw [he] at hab
      exact ⟨a, congrArg Prod.fst hab⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y hxy
      have heq : H (0, x) = H (0, y) := by rw [he, he, hxy]
      exact congrArg Prod.snd (H.injective heq)
    · intro y
      obtain ⟨⟨a, b⟩, hab⟩ := H.surjective (0, y)
      rw [he] at hab
      exact ⟨b, congrArg Prod.snd hab⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    (show Continuous f by unfold f; fun_prop),
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg)
    (show Continuous g by unfold g; fun_prop), he⟩

variable {L : Type*}

/-- The extra color can encode arbitrary binary data. Its extension away from
marked crossings is irrelevant. -/
noncomputable def label (color : I → I → L) (p : I × I) : Ordering × L :=
  (compare p.1 p.2, color p.1 p.2)

/-- The action on the completed order must restrict to a permutation of the marked
coordinates preserving the given colors. -/
def PreservesColor (s : Set I) (color : I → I → L) (f : I ≃o I) : Prop :=
  (∀ x, x ∈ s ↔ f x ∈ s) ∧ ∀ x ∈ s, ∀ y ∈ s, color (f x) (f y) = color x y

/-- Diagonal labels force the two factors to coincide. Strict comparison at just
one ordered pair of marked points rules out the decreasing orientation. -/
theorem PreservesLines.rigid (hc : s.Countable) (hd : Dense s)
    {H : I × I ≃ₜ I × I} (h : PreservesLines s H) {color : I → I → L}
    (hl : ∀ x ∈ s, ∀ y ∈ s, label color (H (x, y)) = label color (x, y)) :
    ∃ f : I ≃o I, PreservesColor s color f ∧ ∀ x y, H (x, y) = (f x, f y) := by
  obtain ⟨f, g, he⟩ := h.split hc hd
  have heq : EqOn f g s := by
    intro x hx
    have hdg := hl x hx x hx
    rw [he] at hdg
    exact compare_eq_iff_eq.mp ((congrArg Prod.fst hdg).trans (compare_eq_iff_eq.mpr rfl))
  have hfg : f = g :=
    Homeomorph.ext fun x ↦ heq.closure f.continuous g.continuous (hd x)
  subst g
  have hlabel (x) (hx : x ∈ s) (y) (hy : y ∈ s) :
      label color (f x, f y) = label color (x, y) := by
    rw [← he]
    exact hl x hx y hy
  have hmono : StrictMono f := by
    rcases f.continuous.strictMono_of_inj f.injective with hm | hm
    · exact hm
    obtain ⟨x, hx, _, hx₁⟩ := hd.exists_between (show (0 : I) < 1 from zero_lt_one)
    obtain ⟨y, hy, hxy, _⟩ := hd.exists_between hx₁
    have hlt : f x < f y :=
      compare_lt_iff_lt.mp ((congrArg Prod.fst (hlabel x hx y hy)).trans
        (compare_lt_iff_lt.mpr hxy))
    exact (hlt.not_ge (hm hxy).le).elim
  refine ⟨hmono.orderIsoOfSurjective f f.surjective, ⟨?_, ?_⟩, he⟩
  · intro x
    have hx := (h x 0).1
    rw [he] at hx
    exact hx
  · exact fun x hx y hy ↦ congrArg Prod.snd (hlabel x hx y hy)

/-- Exact characterization on the quotient square. The reverse implication here
does not yet lift through the Cantor quotient or extend over the marked disks. -/
theorem square_iff (hc : s.Countable) (hd : Dense s) (H : I × I ≃ₜ I × I)
    (color : I → I → L) :
    (PreservesLines s H ∧ ∀ x ∈ s, ∀ y ∈ s, label color (H (x, y)) = label color (x, y)) ↔
      ∃ f : I ≃o I, PreservesColor s color f ∧ ∀ x y, H (x, y) = (f x, f y) := by
  constructor
  · exact fun h ↦ h.1.rigid hc hd h.2
  rintro ⟨f, ⟨hf, hcolor⟩, he⟩
  constructor
  · intro x y
    rw [he]
    exact ⟨hf x, hf y⟩
  · intro x hx y hy
    rw [he]
    apply Prod.ext
    · change compare (f x) (f y) = compare x y
      rcases lt_trichotomy x y with h | rfl | h
      · rw [compare_lt_iff_lt.mpr (f.strictMono h), compare_lt_iff_lt.mpr h]
      · rw [compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr rfl]
      · rw [compare_gt_iff_gt.mpr (f.strictMono h), compare_gt_iff_gt.mpr h]
    · exact hcolor x hx y hy

end PeanoPunctures.Grid
