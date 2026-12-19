import PeanoPunctures.Square

/-!
# From endpoint identifications to the square

For a continuous surjection q from a compact space C onto the interval, identify
points of C × C one coordinate at a time along the fibers of q. In the Cantor grid
the nontrivial pairs are the ends of horizontal and vertical open segments.
-/

open Function Topology unitInterval

namespace PeanoPunctures.Grid

/-- Descend a homeomorphism preserving and reflecting fibers along a compact quotient.
The section used to construct the descended function need not be continuous. -/
theorem descend {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [CompactSpace A]
    [T2Space B] {π : A → B} (hc : Continuous π) (hs : Surjective π) (H : A ≃ₜ A)
    (hf : ∀ a b, π a = π b ↔ π (H a) = π (H b)) :
    ∃! F : B ≃ₜ B, ∀ a, F (π a) = π (H a) := by
  let f := fun b ↦ π (H (surjInv hs b))
  have he (a) : f (π a) = π (H a) := (hf _ _).mp (surjInv_eq hs _)
  have hq := IsQuotientMap.of_surjective_continuous hs hc
  have hcont : Continuous f := by
    apply hq.continuous_iff.mpr
    rw [show f ∘ π = π ∘ H from funext he]
    exact hc.comp H.continuous
  have hb : Bijective f := by
    constructor
    · intro a b h
      have hab := (hf (surjInv hs a) (surjInv hs b)).mpr h
      simpa only [surjInv_eq] using hab
    · intro b
      obtain ⟨a, rfl⟩ := hs b
      exact ⟨π (H.symm a), by rw [he, H.apply_symm_apply]⟩
  have := hs.compactSpace hc
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hcont, he, ?_⟩
  intro G hg
  apply Homeomorph.ext
  intro b
  obtain ⟨a, rfl⟩ := hs b
  exact (hg a).trans (he a).symm

variable {C : Type*} {q : C → I}

/-- A horizontal identification allows the first coordinate to vary within a fiber. -/
def Horizontal (q : C → I) (a b : C × C) : Prop :=
  q a.1 = q b.1 ∧ a.2 = b.2

/-- A vertical identification allows the second coordinate to vary within a fiber. -/
def Vertical (q : C → I) (a b : C × C) : Prop :=
  a.1 = b.1 ∧ q a.2 = q b.2

/-- Two steps suffice to generate the whole product equivalence relation. -/
theorem fiber_iff (q : C → I) (a b : C × C) :
    Prod.map q q a = Prod.map q q b ↔ ∃ c, Horizontal q a c ∧ Vertical q c b := by
  constructor
  · intro h
    exact ⟨(b.1, a.2), ⟨congrArg Prod.fst h, rfl⟩, rfl, congrArg Prod.snd h⟩
  · rintro ⟨c, ⟨h₁, h₂⟩, h₃, h₄⟩
    exact Prod.ext (h₁.trans (congrArg q h₃)) ((congrArg q h₂).trans h₄)

/-- Being on a marked line means admitting a distinct partner. -/
def Marks (q : C → I) (s : Set I) : Prop :=
  ∀ x, q x ∈ s ↔ ∃ y, y ≠ x ∧ q y = q x

variable {s : Set I}

theorem Marks.horizontal (hm : Marks q s) (a : C × C) :
    q a.1 ∈ s ↔ ∃ b, b ≠ a ∧ Horizontal q b a := by
  rw [hm]
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨(x, a.2), fun h ↦ hx (congrArg Prod.fst h), he, rfl⟩
  · rintro ⟨b, hb, h₁, h₂⟩
    exact ⟨b.1, fun h ↦ hb (Prod.ext h h₂), h₁⟩

theorem Marks.vertical (hm : Marks q s) (a : C × C) :
    q a.2 ∈ s ↔ ∃ b, b ≠ a ∧ Vertical q b a := by
  rw [hm]
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨(a.1, y), fun h ↦ hy (congrArg Prod.snd h), rfl, he⟩
  · rintro ⟨b, hb, h₁, h₂⟩
    exact ⟨b.2, fun h ↦ hb (Prod.ext h₁ h), h₂⟩

variable [TopologicalSpace C] {H : C × C ≃ₜ C × C}

/-- The side distinctions on the grid induce exactly these two invariances. -/
structure PreservesPairs (q : C → I) (H : C × C ≃ₜ C × C) : Prop where
  horizontal : ∀ a b, Horizontal q a b ↔ Horizontal q (H a) (H b)
  vertical : ∀ a b, Vertical q a b ↔ Vertical q (H a) (H b)

theorem PreservesPairs.fibers (hp : PreservesPairs q H) (a b : C × C) :
    Prod.map q q a = Prod.map q q b ↔ Prod.map q q (H a) = Prod.map q q (H b) := by
  rw [fiber_iff, fiber_iff]
  constructor
  · rintro ⟨c, hac, hcb⟩
    exact ⟨H c, (hp.horizontal _ _).mp hac, (hp.vertical _ _).mp hcb⟩
  · rintro ⟨d, had, hdb⟩
    obtain ⟨c, rfl⟩ := H.surjective d
    exact ⟨c, (hp.horizontal _ _).mpr had, (hp.vertical _ _).mpr hdb⟩

theorem PreservesPairs.lines (hp : PreservesPairs q H) (hm : Marks q s) (hs : Surjective q)
    {F : I × I ≃ₜ I × I} (he : ∀ a, F (Prod.map q q a) = Prod.map q q (H a)) :
    PreservesLines s F := by
  have partner (r : C × C → C × C → Prop) (hr : ∀ a b, r a b ↔ r (H a) (H b)) (a) :
      (∃ b, b ≠ a ∧ r b a) ↔ ∃ b, b ≠ H a ∧ r b (H a) := by
    constructor
    · rintro ⟨b, hb, hba⟩
      exact ⟨H b, H.injective.ne hb, (hr _ _).mp hba⟩
    · rintro ⟨d, hd, hda⟩
      obtain ⟨b, rfl⟩ := H.surjective d
      exact ⟨b, fun h ↦ hd (congrArg H h), (hr _ _).mpr hda⟩
  intro x y
  obtain ⟨a, ha⟩ := hs.prodMap hs (x, y)
  have hxy := he a
  rw [ha] at hxy
  rw [hxy, ← show q a.1 = x from congrArg Prod.fst ha,
    ← show q a.2 = y from congrArg Prod.snd ha]
  exact ⟨(hm.horizontal a).trans ((partner _ hp.horizontal a).trans (hm.horizontal (H a)).symm),
    (hm.vertical a).trans ((partner _ hp.vertical a).trans (hm.vertical (H a)).symm)⟩

/-- From the two endpoint relations and labels on crossing fibers, recover the
unique increasing action on the completed order, simultaneously on both axes. -/
theorem PreservesPairs.rigid [CompactSpace C] (hp : PreservesPairs q H)
    (hc : Continuous q) (hs : Surjective q) (hm : Marks q s)
    (hcount : s.Countable) (hd : Dense s) {L : Type*} {color : I → I → L}
    (hl : ∀ a, q a.1 ∈ s → q a.2 ∈ s →
      label color (Prod.map q q (H a)) = label color (Prod.map q q a)) :
    ∃! f : I ≃o I, PreservesColor s color f ∧
      ∀ a, Prod.map q q (H a) = (f (q a.1), f (q a.2)) := by
  obtain ⟨F, he, _⟩ := descend (hc.prodMap hc) (hs.prodMap hs) H hp.fibers
  have hlines := hp.lines hm hs he
  have hlabel : ∀ x ∈ s, ∀ y ∈ s, label color (F (x, y)) = label color (x, y) := by
    intro x hx y hy
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    exact (congrArg (label color) (he (a, b))).trans (hl (a, b) hx hy)
  obtain ⟨f, hf, hF⟩ := hlines.rigid hcount hd hlabel
  have ha (a) : Prod.map q q (H a) = (f (q a.1), f (q a.2)) :=
    (he a).symm.trans (hF _ _)
  refine ⟨f, ⟨hf, ha⟩, ?_⟩
  rintro g ⟨_, hg⟩
  apply OrderIso.ext
  funext x
  obtain ⟨a, rfl⟩ := hs x
  exact congrArg Prod.fst ((hg (a, a)).symm.trans (ha _))

end PeanoPunctures.Grid
