import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.BaireMeasurable

/-!
# The Baire property of analytic sets

For each finite prefix take the closed set of points near which the
corresponding image is never meagre. Outside a meagre exceptional set
these envelopes cover their parent. Following a branch then gives an
actual preimage by continuity.
-/

open Set Filter Topology Function TopologicalSpace PiNat MeasureTheory

namespace PeanoPunctures

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]

private def envelope (s : Set X) : Set X :=
  {x | ∀ U ∈ countableBasis X, x ∈ U → ¬IsMeagre (s ∩ U)}

private theorem envelope_closed (s : Set X) : IsClosed (envelope s) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  change ¬∀ U ∈ countableBasis X, x ∈ U → ¬IsMeagre (s ∩ U) at hx
  push Not at hx
  obtain ⟨U,hu,hx,hm⟩ := hx
  exact mem_of_superset (((isBasis_countableBasis X).isOpen hu).mem_nhds hx)
    fun _ hy hy' ↦ hy' U hu hy hm

private theorem envelope_covers (s : Set X) :
    ∀ᶠ x in residual X, x ∈ s → x ∈ envelope s := by
  have h : ∀ᶠ x in residual X, ∀ U ∈ countableBasis X, IsMeagre (s ∩ U) → x ∉ s ∩ U := by
    refine (eventually_countable_ball (countable_countableBasis X)).mpr fun U _ ↦ ?_
    by_cases hm : IsMeagre (s ∩ U)
    · exact (show ∀ᶠ x in residual X, x ∉ s ∩ U from hm).mono fun _ hx _ ↦ hx
    · exact Eventually.of_forall fun _ h ↦ (hm h).elim
  exact h.mono fun x hx hs U hu xu hm ↦ hx U hu hm ⟨hs,xu⟩

private theorem envelope_le_closure {s t : Set X} (h : ∀ᶠ x in residual X, x ∈ s → x ∈ t) :
    envelope s ⊆ closure t := by
  intro x hx
  rw [mem_closure_iff]
  intro U ho hu
  obtain ⟨V,hv,xv,sub⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hu ho
  by_contra bad
  apply hx V hv xv
  exact h.mono fun y hy h' ↦ bad ⟨y,sub h'.2,hy h'.1⟩

private theorem envelope_children (s : ℕ → Set X) :
    ∀ᶠ x in residual X, x ∈ envelope (⋃ i, s i) → ∃ i, x ∈ envelope (s i) := by
  have hb : BaireMeasurableSet (⋃ i, envelope (s i)) :=
    .iUnion fun i ↦ .of_compl (envelope_closed _).isOpen_compl.baireMeasurableSet
  obtain ⟨U,ho,he⟩ := hb.residualEq_isOpen
  have e := eventuallyEqSet_iff.mp he
  have sub : envelope (⋃ i, s i) ⊆ closure U := by
    apply envelope_le_closure
    filter_upwards [eventually_countable_forall.mpr (fun i ↦ envelope_covers (s i)), e] with x hx hu
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact hu.mp (mem_iUnion.mpr ⟨i,hx i hi⟩)
  filter_upwards [eventuallyEqSet_iff.mp (closure_residualEq ho.isLocallyClosed), e] with x hx hu
  exact fun h ↦ mem_iUnion.mp (hu.mpr (hx.mp (sub h)))

private def piece (f : (ℕ → ℕ) → X) (n : ℕ) (l : List ℕ) : Set X :=
  f '' {a | res a n = l}

omit [TopologicalSpace X] [SecondCountableTopology X] in
private theorem split_piece (f : (ℕ → ℕ) → X) (n : ℕ) (l : List ℕ) :
    piece f n l = ⋃ i, piece f (n+1) (i :: l) := by
  ext x
  simp only [piece, mem_image, mem_ofPred_eq, mem_iUnion, res_succ, List.cons.injEq]
  exact ⟨fun ⟨a,h,e⟩ ↦ ⟨a n,a,⟨rfl,h⟩,e⟩, fun ⟨_,a,⟨_,h⟩,e⟩ ↦ ⟨a,h,e⟩⟩

theorem analytic_baire [T2Space X] {s : Set X} (hs : AnalyticSet s) :
    BaireMeasurableSet s := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f,hf,rfl⟩
  · exact isOpen_empty.baireMeasurableSet
  have h : ∀ᶠ x in residual X, ∀ n l, x ∈ envelope (piece f n l) →
      ∃ i, x ∈ envelope (piece f (n+1) (i :: l)) := by
    refine eventually_countable_forall.mpr fun n ↦ eventually_countable_forall.mpr fun l ↦ ?_
    rw [split_piece f n l]
    exact envelope_children _
  have hb : BaireMeasurableSet (envelope (range f)) :=
    .of_compl (envelope_closed _).isOpen_compl.baireMeasurableSet
  apply hb.congr
  rw [eventuallyEqSet_iff]
  filter_upwards [h, envelope_covers (range f)] with x hx incl
  refine ⟨fun hroot ↦ ?_, incl⟩
  let P (n : ℕ) := {l : List ℕ // x ∈ envelope (piece f n l)}
  have start : x ∈ envelope (piece f 0 []) := by
    simpa [piece, PiNat.res] using hroot
  choose pick hpick using fun n (l : P n) ↦ hx n l.val l.property
  let path : ∀ n, P n := Nat.rec (motive := P) ⟨[],start⟩
    (fun n l ↦ ⟨pick n l :: l.val,hpick n l⟩)
  let a (n : ℕ) := pick n (path n)
  have pref (n : ℕ) : res a n = (path n).val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [res_succ, ih]
  refine ⟨a, ?_⟩
  by_contra ne
  obtain ⟨U,V,ou,ov,hu,hv,dis⟩ := t2_separation ne
  obtain ⟨_,⟨b,n,rfl⟩,ha,sub⟩ :=
    (isTopologicalBasis_cylinders (fun _ ↦ ℕ)).exists_subset_of_mem_open
      (show a ∈ f ⁻¹' U from hu) (ou.preimage hf)
  rw [← mem_cylinder_iff_eq.mp ha, cylinder_eq_res, pref] at sub
  have hc : x ∈ closure (piece f n (path n).val) :=
    envelope_le_closure (Eventually.of_forall fun _ h ↦ h) (path n).property
  obtain ⟨_,hy,c,hc',rfl⟩ := mem_closure_iff.mp hc V ov hv
  exact Set.disjoint_left.mp dis (sub hc') hy

omit [SecondCountableTopology X] in
/-- Pulling an analytic set back by a Borel map amounts to projecting a
Borel equality test on the domain times Baire space. -/
theorem analytic_preimage [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [T2Space Y] [SecondCountableTopology Y] {f : X → Y} (hf : Measurable f)
    {s : Set Y} (hs : AnalyticSet s) : AnalyticSet (f ⁻¹' s) := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨g,hg,rfl⟩
  · simpa using (analyticSet_empty (α := X))
  let G : Set (X × (ℕ → ℕ)) := {p | f p.1 = g p.2}
  have hm : MeasurableSet G :=
    measurableSet_eq_fun (hf.comp measurable_fst) (hg.measurable.comp measurable_snd)
  have e : f ⁻¹' range g = Prod.fst '' G := by
    ext x
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨(x,a),ha.symm,rfl⟩
    · rintro ⟨⟨x,a⟩,ha,rfl⟩
      exact ⟨a,Eq.symm ha⟩
  rw [e]
  exact hm.analyticSet.image_of_continuous continuous_fst

end PeanoPunctures
