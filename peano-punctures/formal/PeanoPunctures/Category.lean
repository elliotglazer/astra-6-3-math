import PeanoPunctures.Avoidance
import PeanoPunctures.Records
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Category arguments for coarse records

We use the Baire property on the parameter square. For analytic relations
the theorem giving this property is a separate input.
-/

open Set Filter Topology TopologicalSpace Function

namespace PeanoPunctures

variable {X Y : Type} [MetricSpace X] [CompactSpace X] [TopologicalSpace Y]
  [SecondCountableTopology Y]

/-- The residual-set direction of Kuratowski–Ulam. -/
theorem residual_sections {R : Set (X × X)} (h : R ∈ residual _) :
    ∀ᶠ x in residual X, {y | (x,y) ∈ R} ∈ residual X := by
  obtain ⟨S,sub,hg,hd⟩ := mem_residual.mp h
  obtain ⟨D,ho,rfl⟩ := hg.eq_iInter_nat
  obtain ⟨B,hb,_,basis⟩ := exists_countable_basis X
  have aux (n : ℕ) : ∀ᶠ x in residual X, Dense {y | (x,y) ∈ D n} := by
    simp only [basis.dense_iff, eventually_countable_ball hb]
    intro U hu
    by_cases ne : U.Nonempty
    · have eq : {x | U.Nonempty → (U ∩ {y | (x,y) ∈ D n}).Nonempty} =
          Prod.fst '' (D n ∩ (univ ×ˢ U)) := by
        ext x
        constructor
        · intro hx
          obtain ⟨y,hy,hy'⟩ := hx ne
          exact ⟨(x,y), ⟨hy', trivial, hy⟩, rfl⟩
        · rintro ⟨⟨a,b⟩, ⟨ha,_,hb'⟩, rfl⟩ _
          exact ⟨b,hb',ha⟩
      rw [Filter.Eventually, eq]
      apply residual_of_dense_open (isOpenMap_fst _ ((ho n).inter (isOpen_univ.prod (basis.isOpen hu))))
      rw [dense_iff_inter_open]
      intro V hv vn
      obtain ⟨⟨a,b⟩,⟨ha,hb'⟩,h'⟩ := (hd.mono (iInter_subset D n)).inter_open_nonempty _
        (hv.prod (basis.isOpen hu)) (vn.prod ne)
      exact ⟨a,ha,(a,b),⟨h',trivial,hb'⟩,rfl⟩
    · exact Eventually.of_forall fun _ hn ↦ (ne hn).elim
  filter_upwards [eventually_countable_forall.mpr aux] with x hx
  change ∀ᶠ y in residual X, (x,y) ∈ R
  have all (n) : ∀ᶠ y in residual X, (x,y) ∈ D n :=
    residual_of_dense_open ((ho n).preimage (continuous_const.prodMk continuous_id)) (hx n)
  filter_upwards [eventually_countable_forall.mpr all] with y hy
  exact sub (mem_iInter.mpr hy)

omit [CompactSpace X] in
theorem continuous_on_residual (f : X → Y)
    (h : ∀ V, IsOpen V → BaireMeasurableSet (f ⁻¹' V)) :
    ∃ S ∈ residual X, ContinuousOn f S := by
  obtain ⟨B,hb,_,basis⟩ := exists_countable_basis Y
  choose U ho he using fun V (hv : V ∈ B) ↦ (h V (basis.isOpen hv)).residualEq_isOpen
  let S := {x | ∀ V, ∀ hv : V ∈ B, x ∈ f ⁻¹' V ↔ x ∈ U V hv}
  refine ⟨S, (eventually_countable_ball hb).mpr (fun V hv ↦ eventuallyEqSet_iff.mp (he V hv)),
    basis.continuousOn_iff.mpr fun V hv ↦ ⟨U V hv, ho V hv, ?_⟩⟩
  ext x
  exact ⟨fun hx ↦ ⟨(hx.2 V hv).mp hx.1, hx.2⟩, fun hx ↦ ⟨(hx.2 V hv).mpr hx.1, hx.2⟩⟩

/-- A residual relation holds on all ordered pairs of distinct parameters
in a Cantor family inside any given nonempty open set. -/
theorem residual_cantor {U : Set X} (o : IsOpen U) (ne : U.Nonempty)
    {R : Set (X × X)} (h : R ∈ residual _) :
    ∃ g : (ℕ → Bool) → X, Continuous g ∧ range g ⊆ U ∧
      ∀ a b, a ≠ b → (g a,g b) ∈ R := by
  obtain ⟨S,sub,hg,hd⟩ := mem_residual.mp h
  obtain ⟨D,ho,rfl⟩ := hg.eq_iInter_nat
  obtain ⟨g,c,r,hg⟩ := Avoidance.cantor o ne D ho (fun n ↦ hd.mono (iInter_subset D n))
  exact ⟨g,c,r,fun a b hab ↦ sub (mem_iInter.mpr (hg a b hab))⟩

private theorem other (a : ℕ → Bool) : ∃ b, a ≠ b :=
  ⟨fun i ↦ !(a i), fun h ↦ by simpa using congrFun h 0⟩

theorem nonmeagre_pullback [Nonempty X] (f : X → Y) (E : Y → Y → Prop)
    (h : ∀ V, IsOpen V → BaireMeasurableSet (f ⁻¹' V))
    (thin : ∀ g : (ℕ → Bool) → Y, Continuous g → ∃ a b, a ≠ b ∧ E (g a) (g b)) :
    ¬IsMeagre {p : X × X | E (f p.1) (f p.2)} := by
  obtain ⟨S,hs,hc⟩ := continuous_on_residual f h
  intro hm
  have d : Prod.fst ⁻¹' S ∈ residual (X × X) :=
    tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst hs
  obtain ⟨g,c,_,hg⟩ := residual_cantor isOpen_univ univ_nonempty (inter_mem d hm)
  have mem (x) : g x ∈ S := by
    obtain ⟨y,ne⟩ := other x
    exact (hg x y ne).1
  obtain ⟨a,b,ne,he⟩ := thin (f ∘ g) (hc.comp_continuous c mem)
  exact (hg a b ne).2 he

/-- A nonmeagre relation with the Baire property has a section that is
residual on some nonempty open set. -/
theorem large_section {R : Set (X × X)} (hb : BaireMeasurableSet R)
    (hn : ¬IsMeagre R) :
    ∃ x U, IsOpen U ∧ U.Nonempty ∧ {y | y ∈ U → (x,y) ∈ R} ∈ residual X := by
  obtain ⟨V,ho,he⟩ := hb.residualEq_isOpen
  have e := eventuallyEqSet_iff.mp he
  have ne : V.Nonempty := by
    by_contra h
    apply hn
    exact e.mono fun p hp hr ↦ h ⟨p,hp.mp hr⟩
  have hsec := residual_sections (R := {p | p ∈ R ↔ p ∈ V}) e
  obtain ⟨x,⟨⟨a,b⟩,hv,rfl⟩,hx⟩ := (dense_of_mem_residual hsec).inter_open_nonempty _
    (isOpenMap_fst V ho) (ne.image _)
  refine ⟨a, {y | (a,y) ∈ V}, ho.preimage (continuous_const.prodMk continuous_id),
    ⟨b,hv⟩, ?_⟩
  exact mem_of_superset hx fun y hy ↦ hy.mpr

/- A perfect parameter set has no relatively isolated points, hence the
complement of the diagonal is dense in its square. -/
omit [CompactSpace X] in
private theorem off_diagonal {P : Set X} (hp : Perfect P) :
    Dense {p : P × P | p.1 ≠ p.2} := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨⟨x,y⟩,hu⟩
  by_cases he : x = y
  · subst y
    have h : {y : P | (x,y) ∈ U} ∈ 𝓝 x :=
      (ho.preimage (continuous_const.prodMk continuous_id)).mem_nhds hu
    rw [nhds_subtype, Filter.mem_comap] at h
    obtain ⟨V,hv,hs⟩ := h
    obtain ⟨z,⟨hz,hp'⟩,ne⟩ := preperfect_iff_nhds.mp hp.acc x.val x.property V hv
    exact ⟨(x,⟨z,hp'⟩), hs hz, fun e ↦ ne (congrArg Subtype.val e.symm)⟩
  · exact ⟨(x,y),hu,he⟩

omit [MetricSpace X] [CompactSpace X] in
theorem cantor_uncountable {v : (ℕ → Bool) → X} (vi : Injective v) :
    ¬(range v).Countable := by
  classical
  intro hc
  obtain ⟨num,hi⟩ := countable_iff_exists_injOn.mp hc
  apply cantor_injective (fun s ↦ num (v (fun i ↦ decide (i ∈ s))))
  intro s t he
  ext i
  simpa using congrFun (vi (hi (mem_range_self _) (mem_range_self _) he)) i

theorem homogeneous_of_thin {B : Type} (f : X → Y) (q : Y → B)
    (h : ∀ P : Set X, Perfect P → ∀ V, IsOpen V →
      BaireMeasurableSet {x : P | f x ∈ V})
    (hb : ∀ P : Set X, Perfect P →
      BaireMeasurableSet {p : P × P | q (f p.1) = q (f p.2)})
    (thin : ∀ g : (ℕ → Bool) → Y, Continuous g → ∃ a b, a ≠ b ∧ q (g a) = q (g b)) :
    Homogeneous (q ∘ f) := by
  classical
  intro P hn hp
  let : Nonempty P := hn.to_subtype
  let : CompactSpace P := isCompact_iff_compactSpace.mp hp.closed.isCompact
  have hm := nonmeagre_pullback (fun x : P ↦ f x) (fun y z ↦ q y = q z) (h P hp) thin
  obtain ⟨x,U,o,ne,hs⟩ := large_section (hb P hp) hm
  have a : Prod.fst ⁻¹' {y : P | y ∈ U → q (f x) = q (f y)} ∈ residual (P × P) :=
    tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst hs
  have d := residual_of_dense_open (isOpen_ne_fun continuous_fst continuous_snd) (off_diagonal hp)
  obtain ⟨g,c,r,hg⟩ := residual_cantor o ne (inter_mem a d)
  let v (i) := (g i).val
  have vi : Injective v := by
    intro i j he
    by_contra ij
    exact (hg i j ij).2 (Subtype.ext he)
  have unc := cantor_uncountable vi
  have cl : IsClosed (range v) := (isCompact_range (continuous_subtype_val.comp c)).isClosed
  obtain ⟨Q,per,non,sub⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable cl unc
  have fixed (i) : q (f x) = q (f (v i)) := by
    obtain ⟨j,hij⟩ := other i
    exact (hg i j hij).1 (r (mem_range_self _))
  refine ⟨Q, sub.trans (range_subset_iff.mpr fun i ↦ (g i).property), non, per, ?_⟩
  intro y hy z hz
  obtain ⟨i,rfl⟩ := sub hy
  obtain ⟨j,rfl⟩ := sub hz
  exact (fixed i).symm.trans (fixed j)

end PeanoPunctures
