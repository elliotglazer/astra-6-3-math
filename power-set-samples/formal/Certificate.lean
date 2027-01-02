import Domination
import Mathlib.Tactic.MkIffOfInductiveProp

/-! **Certificates.** A certificate for a list has a relation on pairs of labels
at each level, which stands for equality of types, and conditions that quantify
over labels only. It makes sense in every model of arithmetic, for lists of
nonstandard length too. In the natural numbers it gives a passing list. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples

/-- Sizes, labels, rows, numberings of the upper labels, and relations on pairs. -/
structure CRel (N : Type u) where
  n : N → N → Prop
  D : N → N → Prop
  E : N → N → Prop
  G : N → N → N → Prop
  Q : N → N → N → N → N → Prop

/-- A certificate for samples `0, ..., d` with delay `s` in the clause on twins. All
its quantifiers are bounded by `b`. -/
@[mk_iff]
structure Cert {N : Type u} [CommSemiring N] [LinearOrder N] (s : ℕ) (b d : N) (K : CRel N) : Prop where
  size : ∀ i, i < b → i ≤ d → ∃ v, v < b ∧ K.n i v
  size_fun : ∀ i, i < b → ∀ v, v < b → ∀ w, w < b → K.n i v → K.n i w → v = w
  start : ∀ v, v < b → K.n 0 v → 0 < v ∧ d ≤ v
  room : ∀ v, v < b → K.n d v → v + v < b
  grow : ∀ i, i < b → i < d → ∀ v, v < b → ∀ w, w < b → K.n i v → K.n (i+1) w → v < w
  low : ∀ i, i < b → i ≤ d → ∀ v, v < b → K.n i v → ∀ x, x < b → 1 ≤ x → x ≤ v → K.D i x
  mem : ∀ i, i < b → i ≤ d → ∀ v, v < b → K.n i v → ∀ w, w < b → K.n d w → ∀ x, x < b → K.D i x →
    (1 ≤ x ∧ x ≤ w + w) ∧ (x ≤ v ∨ w < x)
  mono : ∀ i, i < b → i < d → ∀ x, x < b → K.D i x → K.D (i+1) x
  one : ∀ w, w < b → K.n d w → K.D 0 (w+1)
  row_lt : ∀ t, t < b → ∀ x, x < b → K.E t x → 1 ≤ x ∧ x < t
  num : ∀ i, i < b → i ≤ d → ∀ v, v < b → K.n i v → ∀ w, w < b → K.n d w → ∀ k, k < b → k < v →
    ∃ x, x < b ∧ (K.G i k x ∧ (K.D i x ∧ w < x))
  num_onto : ∀ i, i < b → i ≤ d → ∀ v, v < b → K.n i v → ∀ w, w < b → K.n d w → ∀ x, x < b → K.D i x → w < x →
    ∃ k, k < b ∧ (k < v ∧ K.G i k x)
  num_inj : ∀ i, i < b → i ≤ d → ∀ k, k < b → ∀ x, x < b → ∀ k', k' < b → ∀ x', x' < b → K.G i k x → K.G i k' x' →
    (k = k' ↔ x = x')
  refl : ∀ i, i < b → i ≤ d → ∀ x, x < b → ∀ y, y < b → K.D i x → K.D i y → K.Q i x y x y
  symm : ∀ i, i < b → i ≤ d → ∀ x, x < b → ∀ y, y < b → ∀ x', x' < b → ∀ y', y' < b → K.Q i x y x' y' → K.Q i x' y' x y
  trans : ∀ i, i < b → i ≤ d → ∀ x, x < b → ∀ y, y < b → ∀ x', x' < b → ∀ y', y' < b → ∀ x'', x'' < b → ∀ y'', y'' < b →
    K.Q i x y x' y' → K.Q i x' y' x'' y'' → K.Q i x y x'' y''
  base : ∀ i, i < b → i ≤ d → ∀ x, x < b → ∀ y, y < b → ∀ x', x' < b → ∀ y', y' < b → K.Q i x y x' y' →
    ((x < y ↔ x' < y') ∧ (y < x ↔ y' < x')) ∧ ((K.E x y ↔ K.E x' y') ∧ (K.E y x ↔ K.E y' x'))
  wit : ∀ i, i < b → i + 2 ≤ d → ∀ x, x < b → ∀ y, y < b → ∀ x', x' < b → ∀ y', y' < b →
    ((K.D (i+1) x ∧ K.D (i+1) y) ∧ (K.D (i+1) x' ∧ K.D (i+1) y')) → (K.D i x ∨ K.D i y) → K.Q (i+1) x y x' y' →
    ∀ z', z' < b → K.D (i+2) z' → ∃ z, z < b ∧ (K.D (i+2) z ∧ (K.Q (i+2) x z x' z' ∧ K.Q (i+2) z y z' y'))
  first : ∀ i, i < b → i + 2 ≤ d → ∀ a, a < b → K.D i a → ∀ x, x < b → K.D (i+2) x →
    ∃ m, m < b ∧ (K.D (i+1) m ∧ (m ≤ x ∧ K.Q (i+2) m a x a))
  empty : ∀ i, i < b → i + 2 ≤ d → ∃ t, t < b ∧ ((K.D (i+1) t ∧ ∀ c, c < b → K.D i c → c < t) ∧
    ∀ x, x < b → K.D (i+2) x → ¬K.E t x)
  row : ∀ i, i < b → i + 2 ≤ d → ∀ a, a < b → K.D i a → ∀ t, t < b → K.D (i+1) t → ∀ y, y < b → K.D (i+2) y →
    (∀ x, x < b → K.D (i+2) x → ∀ x', x' < b → K.D (i+2) x' → K.Q (i+2) x a x' a → K.E t x → K.E t x') →
    (∀ x, x < b → K.D (i+2) x → (K.E t x ∨ K.Q (i+2) x a y a) → ∃ c, c < b ∧ (K.D i c ∧ x ≤ c)) →
    ∃ t', t' < b ∧ ((K.D (i+1) t' ∧ ∀ c, c < b → K.D i c → c < t') ∧
      ∀ x, x < b → K.D (i+2) x → (K.E t' x ↔ K.E t x ∨ K.Q (i+2) x a y a))
  twins : ∀ i, i < b → i + 2 ≤ d → ∀ a, a < b → K.D i a → ∀ x, x < b → K.D (i+2) x →
    (∃ g, g < b ∧ (K.D (i+1) g ∧ ∀ y, y < b → K.D (i+2) y → K.Q (i+2) y a x a → y ≤ g)) ∨
    ∃ u, u < b ∧ ∃ v, v < b ∧ ((K.D (i+1) u ∧ K.D (i+1) v) ∧ (K.Q (i+2) u a x a ∧ K.Q (i+2) v a x a) ∧ ¬u = v ∧
      ∀ j, j < b → j ≤ d → j ≤ i + 2 + (s : N) → ∀ k, k < b → K.D j k → (∃ c, c < b ∧ (K.D i c ∧ k ≤ c)) → (K.E u k ↔ K.E v k))

/-! ### In the natural numbers -/

namespace Cert
variable {s b d : ℕ} {K : CRel ℕ} (h : Cert s b d K) (hd : d < b)
include h hd

/-- **A certificate gives a passing list.** -/
theorem exists_choice : ∃ C : Choice d, C.Even ∧ C.Passes s ∧ d ≤ C.n 0 ∧ C.n d ≤ b := by
  have sz : ∀ i, ∃ v, i ≤ d → v < b ∧ K.n i v := fun i => by
    by_cases hi : i ≤ d
    · obtain ⟨v, hv⟩ := h.size i (by omega) hi; exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun k => absurd k hi⟩
  choose n hn using sz
  have nb : ∀ {i}, i ≤ d → n i < b := fun hi => (hn _ hi).1
  have nn : ∀ {i}, i ≤ d → K.n i (n i) := fun hi => (hn _ hi).2
  have rm : n d + n d < b := h.room _ (nb le_rfl) (nn le_rfl)
  let C : Choice d :=
    { n := n
      pos := (h.start _ (nb (Nat.zero_le d)) (nn (Nat.zero_le d))).1
      grow := fun {i} hi => h.grow i (by omega) hi _ (nb hi.le) _ (nb hi) (nn hi.le) (nn hi)
      Up := fun i x => i ≤ d ∧ x < b ∧ K.D i x ∧ n d < x
      up := fun {i x} ⟨hi, xb, hx, l⟩ => ⟨l, by
        have := (h.mem i (by omega) hi _ (nb hi) (nn hi) _ (nb le_rfl) (nn le_rfl) x xb hx).1.2; omega⟩
      up_mono := fun {i x} hi ⟨_, xb, hx, l⟩ => ⟨hi, xb, h.mono i (by omega) hi x xb hx, l⟩
      up_first := ⟨Nat.zero_le d, by
        have := (h.start _ (nb (Nat.zero_le d)) (nn (Nat.zero_le d))).1
        have : 0 < n d := by
          by_contra q
          have q : n d = 0 := by omega
          have o := h.one _ (nb le_rfl) (nn le_rfl)
          have := (h.mem 0 (by omega) (Nat.zero_le d) _ (nb (Nat.zero_le d)) (nn (Nat.zero_le d)) _ (nb le_rfl) (nn le_rfl)
            (n d + 1) (by have := nb (Nat.zero_le d); omega) o).1.2
          omega
        omega, h.one _ (nb le_rfl) (nn le_rfl), Nat.lt_succ_self _⟩
      E := fun t x => (t < b ∧ x < b) ∧ K.E t x
      E_lt := fun {t x} ⟨⟨tb, xb⟩, e⟩ => h.row_lt t tb x xb e }
  have nle : ∀ {i}, i ≤ d → n i ≤ n d := fun hi => C.n_mono hi le_rfl
  have D_iff : ∀ {i x}, i ≤ d → (C.D i x ↔ x < b ∧ K.D i x) := fun {i x} hi => by
    unfold Choice.D
    rw [min_eq_left hi]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨_, xb, hx, _⟩)
      · have h2 : x ≤ n i := h2
        have := nb hi
        exact ⟨by omega, h.low i (by omega) hi _ (nb hi) (nn hi) x (by omega) h1 h2⟩
      · exact ⟨xb, hx⟩
    · rintro ⟨xb, hx⟩
      obtain ⟨⟨h1, _⟩, h2 | h2⟩ := h.mem i (by omega) hi _ (nb hi) (nn hi) _ (nb le_rfl) (nn le_rfl) x xb hx
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨hi, xb, hx, h2⟩
  have E_iff : ∀ {t x}, t < b → x < b → (C.E t x ↔ K.E t x) := fun ht hx => and_iff_right ⟨ht, hx⟩
  -- visible tables respect the relations on pairs with a member of the sample before
  have inv : ∀ {i A}, C.Vis i A → ∀ j, i = j + 1 → ∀ x y x' y', C.D i x → C.D i y → C.D i x' → C.D i y' →
      (C.D j x ∨ C.D j y) → (C.D j x' ∨ C.D j y') → K.Q i x y x' y' → A x y = A x' y' := by
    intro i A hA
    induction hA with
    | ext e _ ih =>
      intro j ej x y x' y' hx hy hx' hy' p p' q
      rw [← e x y hx hy, ← e x' y' hx' hy']; exact ih j ej x y x' y' hx hy hx' hy' p p' q
    | const c _ => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
    | lt hi =>
      intro j ej x y x' y' hx hy hx' hy' _ _ q
      have := h.base _ (by omega) hi x ((D_iff hi).1 hx).1 y ((D_iff hi).1 hy).1 x' ((D_iff hi).1 hx').1 y' ((D_iff hi).1 hy').1 q
      exact congrArg bit (propext this.1.1)
    | gt hi =>
      intro j ej x y x' y' hx hy hx' hy' _ _ q
      have := h.base _ (by omega) hi x ((D_iff hi).1 hx).1 y ((D_iff hi).1 hy).1 x' ((D_iff hi).1 hx').1 y' ((D_iff hi).1 hy').1 q
      exact congrArg bit (propext this.1.2)
    | matrix hi =>
      intro j ej x y x' y' hx hy hx' hy' _ _ q
      have a := ((D_iff hi).1 hx).1; have a1 := ((D_iff hi).1 hy).1
      have a2 := ((D_iff hi).1 hx').1; have a3 := ((D_iff hi).1 hy').1
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := h.base _ (by omega) hi x a y a1 x' a2 y' a3 q
      rw [← E_iff a a1, ← E_iff a2 a3] at b3
      rw [← E_iff a1 a, ← E_iff a3 a2] at b4
      have e : x = y ↔ x' = y' := by omega
      simp only [e, b3, b4]
    | add _ _ h k =>
      intro j ej x y x' y' hx hy hx' hy' p p' q
      dsimp only
      rw [h j ej x y x' y' hx hy hx' hy' p p' q, k j ej x y x' y' hx hy hx' hy' p p' q]
    | smul c _ h =>
      intro j ej x y x' y' hx hy hx' hy' p p' q
      dsimp only
      rw [h j ej x y x' y' hx hy hx' hy' p p' q]
    | @prod i A B S hi _ _ sp hA hB =>
      intro j ej
      have half : ∀ x y x' y', C.D i x → C.D i y → C.D i x' → C.D i y' → (C.D j x ∨ C.D j y) → K.Q i x y x' y' →
          S x y ≤ S x' y' := by
        intro x y x' y' hx hy hx' hy' p q
        subst ej
        obtain ⟨⟨z', hz', ez⟩, _⟩ := sp x' y' hx' hy'
        have gx := (D_iff hi.le).1 hx; have gy := (D_iff hi.le).1 hy
        have gx' := (D_iff hi.le).1 hx'; have gy' := (D_iff hi.le).1 hy'
        have gz' := (D_iff hi).1 hz'
        obtain ⟨z, zb, hz, q1, q2⟩ := h.wit j (by omega) (by omega) x gx.1 y gy.1 x' gx'.1 y' gy'.1 ⟨⟨gx.2, gy.2⟩, gx'.2, gy'.2⟩
          (p.imp (fun h => ((D_iff (by omega)).1 h).2) fun h => ((D_iff (by omega)).1 h).2) q z' gz'.1 gz'.2
        have dz : C.D (j+1+1) z := (D_iff hi).2 ⟨zb, hz⟩
        rw [ez, ← hA (j+1) rfl x z x' z' (C.D_mono hx) dz (C.D_mono hx') hz' (.inl hx) (.inl hx') q1,
          ← hB (j+1) rfl z y z' y' dz (C.D_mono hy) hz' (C.D_mono hy') (.inr hy) (.inr hy') q2]
        exact (sp x y hx hy).2 z dz
      intro x y x' y' hx hy hx' hy' p p' q
      refine le_antisymm (half x y x' y' hx hy hx' hy' p q) (half x' y' x y hx' hy' hx hy p' ?_)
      exact h.symm i (by omega) hi.le x ((D_iff hi.le).1 hx).1 y ((D_iff hi.le).1 hy).1 x' ((D_iff hi.le).1 hx').1 y'
        ((D_iff hi.le).1 hy').1 q
  have up2 : ∀ {i x}, C.D i x → C.D (i+2) x := fun h => C.D_mono (C.D_mono h)
  -- faces are closed under the relation
  have face : ∀ {i A a x y}, i + 2 ≤ d → C.D i a → C.Vis (i+2) A → C.tables.Face (i+2) A a x → C.D (i+2) y →
      K.Q (i+2) y a x a → C.tables.Face (i+2) A a y := fun {i A a x y} hi ha hA hx hy q => ⟨hy, fun z hz => by
    rw [inv hA (i+1) rfl y a x a hy (up2 ha) hx.1 (up2 ha) (.inr (C.D_mono ha)) (.inr (C.D_mono ha)) q]; exact hx.2 z hz⟩
  refine ⟨C, fun i hi => ?_, ⟨fun {i A a} hi ha hA ⟨x, hx⟩ => ?_, fun {i A a} hi ha hA k => ?_, fun {i} hi => ?_,
    fun {i A a} hi ha hA ab L Y nd hL hY six x hx => ?_⟩, (h.start _ (nb (Nat.zero_le d)) (nn (Nat.zero_le d))).2, (nb le_rfl).le⟩
  · -- the numbering of the upper labels
    have c : ∀ k, ∃ x, k < n i → x < b ∧ K.G i k x ∧ K.D i x ∧ n d < x := fun k => by
      by_cases hk : k < n i
      · obtain ⟨x, hx⟩ := h.num i (by omega) hi _ (nb hi) (nn hi) _ (nb le_rfl) (nn le_rfl) k (hk.trans (nb hi)) hk
        exact ⟨x, fun _ => hx⟩
      · exact ⟨0, fun k => absurd k hk⟩
    choose f hf using c
    have e : {x | C.Up i x} = f '' (Finset.range (n i) : Set ℕ) := by
      ext x
      constructor
      · rintro ⟨_, xb, hx, l⟩
        obtain ⟨k, kb, hk, g⟩ := h.num_onto i (by omega) hi _ (nb hi) (nn hi) _ (nb le_rfl) (nn le_rfl) x xb hx l
        have := hf k hk
        exact ⟨k, Finset.mem_coe.2 (Finset.mem_range.2 hk), (h.num_inj i (by omega) hi k kb _ this.1 k kb x xb this.2.1 g).1 rfl⟩
      · rintro ⟨k, hk, rfl⟩
        have hk := Finset.mem_range.1 (Finset.mem_coe.1 hk)
        exact ⟨hi, (hf k hk).1, (hf k hk).2.2⟩
    rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
    intro k hk k' hk' e
    have hk := Finset.mem_range.1 (Finset.mem_coe.1 hk)
    have hk' := Finset.mem_range.1 (Finset.mem_coe.1 hk')
    have := nb hi
    exact (h.num_inj i (by omega) hi k (by omega) _ (hf k hk).1 k' (by omega) _ (hf k' hk').1 (hf k hk).2.1 (hf k' hk').2.1).2 e
  · -- first members
    obtain ⟨x, hx, l⟩ : ∃ x, C.tables.Face (i+2) A a x ∧ ∀ y, C.tables.Face (i+2) A a y → x ≤ y :=
      ⟨Nat.find ⟨x, hx⟩, Nat.find_spec ⟨x, hx⟩, fun y hy => Nat.find_min' _ hy⟩
    have ga := (D_iff (by omega)).1 ha; have gx := (D_iff hi).1 hx.1
    obtain ⟨m, mb, hm, le, q⟩ := h.first i (by omega) hi a ga.1 ga.2 x gx.1 gx.2
    have dm : C.D (i+1) m := (D_iff (by omega)).2 ⟨mb, hm⟩
    have := l m (face hi ha hA hx (C.D_mono dm) q)
    obtain rfl : m = x := by omega
    exact ⟨m, dm, hx, l⟩
  · -- rows, one class at a time
    have ga := (D_iff (by omega)).1 ha
    have fin : ∀ Z : Finset ℕ, (∀ x ∈ Z, C.tables.Face (i+2) A a x) → ∃ t, C.D (i+1) t ∧ (∀ c, C.D i c → c < t) ∧
        ∀ x, C.D (i+2) x → (C.E t x ↔ ∃ y ∈ Z, K.Q (i+2) x a y a) := by
      intro Z
      induction Z using Finset.induction_on with
      | empty =>
        intro _
        obtain ⟨t, tb, ⟨ht, l⟩, r⟩ := h.empty i (by omega) hi
        refine ⟨t, (D_iff (by omega)).2 ⟨tb, ht⟩, fun c hc => ?_, fun x hx => ?_⟩
        · have gc := (D_iff (by omega)).1 hc; exact l c gc.1 gc.2
        · have gx := (D_iff hi).1 hx
          refine iff_of_false (fun e => r x gx.1 gx.2 e.2) ?_
          rintro ⟨y, hy, _⟩; exact absurd hy (Finset.notMem_empty y)
      | insert y Z _ ih =>
        intro hZ
        obtain ⟨t, ht, _, r⟩ := ih fun x hx => hZ x (Finset.mem_insert_of_mem hx)
        have fy := hZ y (Finset.mem_insert_self ..)
        have gt := (D_iff (by omega)).1 ht; have gy := (D_iff hi).1 fy.1
        have r' : ∀ x, x < b → K.D (i+2) x → (K.E t x ↔ ∃ y ∈ Z, K.Q (i+2) x a y a) := fun x xb hx =>
          (E_iff gt.1 xb).symm.trans (r x ((D_iff hi).2 ⟨xb, hx⟩))
        have zb : ∀ z ∈ Z, z < b := fun z hz => ((D_iff hi).1 (hZ z (Finset.mem_insert_of_mem hz)).1).1
        obtain ⟨t', tb', ⟨ht', l'⟩, k'⟩ := h.row i (by omega) hi a ga.1 ga.2 t gt.1 gt.2 y gy.1 gy.2 (fun x xb hx x' xb' hx' q e => by
            obtain ⟨z, hz, q'⟩ := (r' x xb hx).1 e
            exact (r' x' xb' hx').2 ⟨z, hz, h.trans _ (by omega) hi x' xb' a ga.1 x xb a ga.1 z (zb z hz) a ga.1
              (h.symm _ (by omega) hi x xb a ga.1 x' xb' a ga.1 q) q'⟩) (fun x xb hx e => by
            have fx : C.tables.Face (i+2) A a x := by
              rcases e with e | q
              · obtain ⟨z, hz, q⟩ := (r' x xb hx).1 e
                exact face hi ha hA (hZ z (Finset.mem_insert_of_mem hz)) ((D_iff hi).2 ⟨xb, hx⟩) q
              · exact face hi ha hA fy ((D_iff hi).2 ⟨xb, hx⟩) q
            obtain ⟨c, hc, l⟩ := k x fx
            have gc := (D_iff (by omega)).1 hc
            exact ⟨c, gc.1, gc.2, l⟩)
        refine ⟨t', (D_iff (by omega)).2 ⟨tb', ht'⟩, fun c hc => ?_, fun x hx => ?_⟩
        · have gc := (D_iff (by omega)).1 hc; exact l' c gc.1 gc.2
        · have gx := (D_iff hi).1 hx
          rw [E_iff tb' gx.1, k' x gx.1 gx.2, r' x gx.1 gx.2]
          constructor
          · rintro (⟨z, hz, q⟩ | q)
            · exact ⟨z, Finset.mem_insert_of_mem hz, q⟩
            · exact ⟨y, Finset.mem_insert_self .., q⟩
          · rintro ⟨z, hz, q⟩
            rcases Finset.mem_insert.1 hz with rfl | hz
            · exact .inr q
            · exact .inl ⟨z, hz, q⟩
    obtain ⟨t, ht, l, r⟩ := fin ((Finset.range b).filter fun x => C.tables.Face (i+2) A a x) fun x hx => (Finset.mem_filter.1 hx).2
    refine ⟨t, ht, l, fun x hx => (r x hx).trans ⟨?_, fun f => ?_⟩⟩
    · rintro ⟨y, hy, q⟩; exact face hi ha hA (Finset.mem_filter.1 hy).2 hx q
    · have gx := (D_iff hi).1 hx
      have g2 := (D_iff hi).1 (up2 ha)
      exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_range.2 gx.1, f⟩, h.refl _ (by omega) hi x gx.1 a g2.1 gx.2 g2.2⟩
  · obtain ⟨t, tb, ⟨ht, l⟩, r⟩ := h.empty i (by omega) hi
    refine ⟨t, (D_iff (by omega)).2 ⟨tb, ht⟩, fun c hc => ?_, fun x hx e => ?_⟩
    · have gc := (D_iff (by omega)).1 hc; exact l c gc.1 gc.2
    · have gx := (D_iff hi).1 hx; exact r x gx.1 gx.2 e.2
  · -- twins
    have ga := (D_iff (by omega)).1 ha; have gx := (D_iff hi).1 hx.1
    rcases h.twins i (by omega) hi a ga.1 ga.2 x gx.1 gx.2 with ⟨g, gb, hg, l⟩ | ⟨u, ub, v, vb, ⟨hu, hv⟩, ⟨qu, qv⟩, ne, e⟩
    · have g2 := (D_iff hi).1 (up2 ha)
      exact ⟨g, (D_iff (by omega)).2 ⟨gb, hg⟩, l x gx.1 gx.2 (h.refl _ (by omega) hi x gx.1 a g2.1 gx.2 g2.2)⟩
    · have du : C.D (i+1) u := (D_iff (by omega)).2 ⟨ub, hu⟩
      have dv : C.D (i+1) v := (D_iff (by omega)).2 ⟨vb, hv⟩
      refine (Existence.no_twins six nd ((hY u).2 ⟨du, face hi ha hA hx (C.D_mono du) qu⟩)
        ((hY v).2 ⟨dv, face hi ha hA hx (C.D_mono dv) qv⟩) ne fun k hk => ?_).elim
      obtain ⟨hk, c, hc, l⟩ := (hL k).1 hk
      have gc := (D_iff (by omega)).1 hc
      have hk : C.D (min (i+2+s) d) k := by
        unfold Choice.D at hk ⊢; rwa [min_assoc, min_self]
      have gk := (D_iff (min_le_right _ _)).1 hk
      rw [E_iff ub gk.1, E_iff vb gk.1]
      exact e _ (lt_of_le_of_lt (min_le_right _ _) hd) (min_le_right _ _) (by simp)
        k gk.1 gk.2 ⟨c, gc.1, gc.2, l⟩
end Cert
end Samples
