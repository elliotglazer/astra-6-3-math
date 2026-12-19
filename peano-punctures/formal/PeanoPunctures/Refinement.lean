import PeanoPunctures.Analytic
import PeanoPunctures.Category

/-!
# Countable refinement for thin analytic equivalence relations

The domain and target carry compatible complete metrics. We use the Borel
structure only for the coarse map. The fine relation can be arbitrary.
-/

open Set Function TopologicalSpace MeasureTheory

namespace PeanoPunctures

def Thin {X : Type} [TopologicalSpace X] (E : Setoid X) : Prop :=
  ∀ P : Set X, P.Nonempty → Perfect P → ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ E.r a b

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]

private theorem perfect_in_range {g : (ℕ → Bool) → X} (hc : Continuous g) (hi : Injective g) :
    ∃ P : Set X, Perfect P ∧ P.Nonempty ∧ P ⊆ range g :=
  exists_perfect_nonempty_of_isClosed_of_not_countable (isCompact_range hc).isClosed
    (cantor_uncountable hi)

theorem Thin.cantor {E : Setoid Y} (thin : Thin E)
    (g : (ℕ → Bool) → Y) (hc : Continuous g) :
    ∃ a b, a ≠ b ∧ Quotient.mk E (g a) = Quotient.mk E (g b) := by
  by_cases hi : Injective g
  · obtain ⟨P,hp,hn,sub⟩ := perfect_in_range hc hi
    obtain ⟨x,hx,y,hy,ne,h⟩ := thin P hn hp
    obtain ⟨a,rfl⟩ := sub hx
    obtain ⟨b,rfl⟩ := sub hy
    exact ⟨a,b,fun e ↦ ne (congrArg g e),Quotient.sound h⟩
  · unfold Injective at hi
    push Not at hi
    obtain ⟨a,b,e,ne⟩ := hi
    exact ⟨a,b,ne,congrArg (Quotient.mk E) e⟩

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

omit [SecondCountableTopology X] in
private theorem homogeneous_compact [CompactSpace X] {E : Setoid Y}
    (thin : Thin E) (analytic : AnalyticSet {p : Y × Y | E.r p.1 p.2})
    {f : X → Y} (hf : Measurable f) : Homogeneous (Quotient.mk E ∘ f) := by
  refine homogeneous_of_thin f _ ?_ ?_ thin.cantor
  · intro P hp V ho
    exact (ho.measurableSet.preimage (hf.comp measurable_subtype_coe)).baireMeasurableSet
  · intro P hp
    let : CompactSpace P := isCompact_iff_compactSpace.mp hp.closed.isCompact
    have m := hf.comp (measurable_subtype_coe (p := fun x ↦ x ∈ P))
    have e : {p : P × P | Quotient.mk E (f p.1) = Quotient.mk E (f p.2)} =
        Prod.map (fun x : P ↦ f x) (fun x : P ↦ f x) ⁻¹' {p : Y × Y | E.r p.1 p.2} := by
      ext p
      exact ⟨Quotient.exact, Quotient.sound⟩
    rw [e]
    exact analytic_baire (analytic_preimage (m.prodMap m) analytic)

/-- Single-coordinate perfect thinning, including noncompact domains. -/
theorem Thin.homogeneous [CompleteSpace X] {E : Setoid Y}
    (thin : Thin E) (analytic : AnalyticSet {p : Y × Y | E.r p.1 p.2})
    {f : X → Y} (hf : Measurable f) : Homogeneous (Quotient.mk E ∘ f) := by
  intro P hn hp
  obtain ⟨g,sub,hg,hi⟩ := hp.exists_nat_bool_injection hn
  let K := range g
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_range hg)
  let v : (ℕ → Bool) → K := fun x ↦ ⟨g x,mem_range_self _⟩
  obtain ⟨T,ht,nt,_⟩ := perfect_in_range (g := v)
    (hg.subtype_mk _) (fun _ _ e ↦ hi (congrArg Subtype.val e))
  obtain ⟨Q,_,nq,hq,he⟩ := homogeneous_compact thin analytic
    (hf.comp (measurable_subtype_coe (p := fun x ↦ x ∈ K))) T nt ht
  obtain ⟨k,hk,hc,hki⟩ := hq.exists_nat_bool_injection nq
  obtain ⟨R,hr,nr,sr⟩ := perfect_in_range (continuous_subtype_val.comp hc)
    (Subtype.val_injective.comp hki)
  refine ⟨R, sr.trans (range_subset_iff.mpr fun i ↦ sub (k i).property), nr, hr, ?_⟩
  intro a ha b hb
  obtain ⟨i,rfl⟩ := sr ha
  obtain ⟨j,rfl⟩ := sr hb
  exact he _ (hk (mem_range_self _)) _ (hk (mem_range_self _))

/-- Lemma 10. Each inverse image of an E-class meets at most countably
many F-classes. Measurability of the chosen class numbers is unnecessary. -/
theorem thin_of_countable_refinement [CompleteSpace X] {E : Setoid Y} {F : Setoid X}
    (thin : Thin E) (analytic : AnalyticSet {p : Y × Y | E.r p.1 p.2})
    {f : X → Y} (hf : Measurable f)
    (h : CountableRefinement F (Quotient.mk E ∘ f)) : Thin F :=
  h.thin (thin.homogeneous analytic hf)

/-- The same argument applies to a finite list of records with a common
target. In particular, coordinatewise equivalence on a finite power is thin. -/
theorem thin_of_finite_records [CompleteSpace X] {E : Setoid Y} {F : Setoid X} {n : ℕ}
    (thin : Thin E) (analytic : AnalyticSet {p : Y × Y | E.r p.1 p.2})
    (f : Fin n → X → Y) (hf : ∀ i, Measurable (f i))
    (h : CountableRefinement F (fun x i ↦ Quotient.mk E (f i x))) : Thin F :=
  h.thin (homogeneous_finite fun i ↦ thin.homogeneous analytic (hf i))

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem Thin.finite_power [CompleteSpace Y] {E : Setoid Y}
    (thin : Thin E) (analytic : AnalyticSet {p : Y × Y | E.r p.1 p.2}) (n : ℕ) :
    ∀ P : Set (Fin n → Y), P.Nonempty → Perfect P →
      ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ ∀ i, E.r (a i) (b i) := by
  borelize Y
  intro P hn hp
  have h : Homogeneous (fun x : Fin n → Y ↦ fun i ↦ Quotient.mk E (x i)) :=
    homogeneous_finite fun i ↦ thin.homogeneous analytic (measurable_pi_apply i)
  obtain ⟨Q,sub,⟨x,hx⟩,hq,he⟩ := h P hn hp
  obtain ⟨y,⟨_,hy⟩,ne⟩ := preperfect_iff_nhds.mp hq.acc x hx univ Filter.univ_mem
  exact ⟨y,sub hy,x,sub hx,ne,fun i ↦ Quotient.exact (congrFun (he y hy x hx) i)⟩

end PeanoPunctures
