import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.Linarith

/-!
# Boundary control in the dense-disk lemma

Given the displacement control in the conclusion of the tame open set
theorem, we prove that extension by the identity is a homeomorphism.
The argument works in any metric space.
-/

open Set Filter Topology Metric

namespace PeanoPunctures.Boundary

variable {X ι κ : Type*} [MetricSpace X] {O : Set X} {p : X}

/-- A relation carries points near p uniformly near p. -/
def Controlled (p : X) (R : X → X → Prop) : Prop :=
  ∀ U ∈ 𝓝 p, ∀ᶠ x in 𝓝 p, ∀ y, R x y → y ∈ U

theorem Controlled.comp {R S : X → X → Prop} (h : Controlled p R) (g : Controlled p S) :
    Controlled p (Relation.Comp R S) := by
  intro U hU
  filter_upwards [h _ (g U hU)] with x hx
  rintro y ⟨z, hz, hy⟩
  exact hx z hz y hy

/-- Two points belong to a common cover ball. The radius bound suffices
even if the complement is empty. -/
def Near (O : Set X) (x y : X) : Prop :=
  ∃ c ∈ O, ∃ r : ℝ, (∀ z ∉ O, 10*r ≤ dist c z) ∧ x ∈ ball c r ∧ y ∈ ball c r

theorem near_control (hp : p ∉ O) : Controlled p (Near O) := by
  intro U hU
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [ball_mem_nhds p (half_pos hε)] with x hx
  rintro y ⟨c, _, r, hr, hx', hy⟩
  apply h
  rw [mem_ball] at hx hx' hy ⊢
  linarith [hr p hp, dist_triangle y c p, dist_triangle c x p, dist_comm c x]

def NullFamily (K : ι → Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → {i | ∃ x ∈ K i, ∃ y ∈ K i, ε ≤ dist x y}.Finite

def Same (K : ι → Set X) (x y : X) : Prop := ∃ i, x ∈ K i ∧ y ∈ K i

theorem same_control (K : ι → Set X) (hn : NullFamily K)
    (hc : ∀ i, IsClosed (K i)) (hp : ∀ i, p ∉ K i) : Controlled p (Same K) := by
  intro U hU
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp hU
  have avoid := (eventually_all_finite (hn _ (half_pos hε))
    (p := fun i x ↦ x ∉ K i) (l := 𝓝 p)).mpr fun i _ ↦
      (hc i).isOpen_compl.mem_nhds (hp i)
  filter_upwards [ball_mem_nhds p (half_pos hε), avoid] with x hx ha
  rintro y ⟨i, hxi, hyi⟩
  have hsmall : dist y x < ε/2 :=
    lt_of_not_ge fun hlarge ↦ ha i ⟨y, hyi, x, hxi, hlarge⟩ hxi
  apply h
  rw [mem_ball] at hx ⊢
  linarith [dist_triangle y x p]

/-- Both points are in the star of a single member of K. -/
def Star (O : Set X) (K : ι → Set X) :=
  Relation.Comp (Near O) (Relation.Comp (Same K) (Near O))

/-- The intermediate point may be chosen in the intersection of two stars. -/
def Linked (O : Set X) (K : ι → Set X) (L : κ → Set X) :=
  let R := fun x y ↦ Star O K x y ∨ Star O L x y
  Relation.Comp R R

theorem linked_control (hp : p ∉ O)
    {K : ι → Set X} {L : κ → Set X}
    (hk : Controlled p (Same K)) (hl : Controlled p (Same L)) :
    Controlled p (Linked O K L) := by
  have b := near_control hp
  have r : Controlled p (fun x y ↦ Star O K x y ∨ Star O L x y) := by
    intro U hU
    filter_upwards [b.comp (hk.comp b) U hU, b.comp (hl.comp b) U hU] with x h g
    exact fun y hy ↦ hy.elim (h y) (g y)
  exact r.comp r

open scoped Classical in
noncomputable def patch (h : O ≃ₜ O) (x : X) : X := if hx : x ∈ O then h ⟨x,hx⟩ else x

private theorem undo (h : O ≃ₜ O) (x : X) : patch h.symm (patch h x) = x := by
  by_cases hx : x ∈ O
  · simp [patch, hx, (h ⟨x,hx⟩).property]
  · simp [patch, hx]

private theorem continuous_patch (ho : IsOpen O) (h : O ≃ₜ O)
    (ctrl : ∀ p ∉ O, Controlled p (fun x y ↦ x ∈ O ∧ patch h x = y)) :
    Continuous (patch h) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ O
  · have hcon : ContinuousOn (patch h) O := by
      rw [continuousOn_iff_continuous_domRestrict]
      have e : O.domRestrict (patch h) = fun x : O ↦ (h x).val := by
        funext x
        simp [Set.domRestrict, patch, x.property]
      rw [e]
      exact continuous_subtype_val.comp h.continuous
    exact hcon.continuousAt (ho.mem_nhds hp)
  · intro U hU
    rw [show patch h p = p by simp [patch, hp]] at hU
    change ∀ᶠ x in 𝓝 p, patch h x ∈ U
    filter_upwards [hU, ctrl p hp U hU] with x hx hc
    by_cases hxo : x ∈ O
    · exact hc _ ⟨hxo, rfl⟩
    · simpa [patch, hxo] using hx

private theorem star_symm {I : Type*} {F : I → Set X} {x y : X} (hs : Star O F x y) : Star O F y x := by
  obtain ⟨a, ⟨c,hc,r,hr,hx,ha⟩, b, ⟨i,hai,hbi⟩, d,hd,s,hs',hb,hy⟩ := hs
  exact ⟨b, ⟨d,hd,s,hs',hy,hb⟩, a, ⟨i,hbi,hai⟩, c,hc,r,hr,ha,hx⟩

/-- Extend a controlled homeomorphism, with its inverse, across the entire complement. -/
theorem extend (ho : IsOpen O) (h : O ≃ₜ O)
    (K : ι → Set X) (L : κ → Set X)
    (nk : NullFamily K) (nl : NullFamily L)
    (ck : ∀ i, IsClosed (K i)) (cl : ∀ i, IsClosed (L i))
    (sk : ∀ i, K i ⊆ O) (sl : ∀ i, L i ⊆ O)
    (move : ∀ x : O, Linked O K L x (h x)) :
    ∃ H : X ≃ₜ X, (∀ x : O, H x = h x) ∧ ∀ x ∉ O, H x = x := by
  have ctrl (p : X) (hp : p ∉ O) := linked_control hp
    (same_control K nk ck fun i hi ↦ hp (sk i hi))
    (same_control L nl cl fun i hi ↦ hp (sl i hi))
  refine ⟨⟨⟨patch h, patch h.symm, undo h, undo h.symm⟩, continuous_patch ho h ?_,
    continuous_patch ho h.symm ?_⟩, ?_, ?_⟩
  · intro p hp U hU
    filter_upwards [ctrl p hp U hU] with x hx
    rintro _ ⟨hxo, rfl⟩
    apply hx
    simpa [patch, hxo] using move ⟨x,hxo⟩
  · intro p hp U hU
    filter_upwards [ctrl p hp U hU] with x hx
    rintro _ ⟨hxo, rfl⟩
    have m := move (h.symm ⟨x,hxo⟩)
    rw [h.apply_symm_apply] at m
    obtain ⟨z, hz, hz'⟩ := m
    rw [show patch h.symm x = (h.symm ⟨x,hxo⟩).val by simp [patch, hxo]]
    exact hx _ ⟨z, hz'.imp star_symm star_symm, hz.imp star_symm star_symm⟩
  · intro x
    change patch h x = _
    simp [patch, x.property]
  · intro x hx
    change patch h x = _
    simp [patch, hx]

end PeanoPunctures.Boundary
