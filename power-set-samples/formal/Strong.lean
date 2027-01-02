import Classes

/-! What the interpretation of set theory uses about a chain. `Clauses` and
`Edges` derive it from two different finite rules. -/

open Classical

namespace Samples

/-- The rows of a family are nested below `h`, and different rows differ there,
not counting `a`. If `s = 0` the difference must also be found by an available
relation, which selects members of the larger row missing from the smaller. -/
structure Chain.Differ {U : Type u} (C : Chain U) (s : Nat) (Row : U → U → Prop) (Φ : U → Prop)
    (a h : U) : Prop where
  nested : ∀ t t', Φ t → Φ t' →
    (∀ k, ¬C.lt h k → Row t k → Row t' k) ∨ ∀ k, ¬C.lt h k → Row t' k → Row t k
  apart : ∀ t t', Φ t → Φ t' → (¬∀ k, ¬k = a → (Row t k ↔ Row t' k)) →
    ∃ k, ¬C.lt h k ∧ ¬(Row t k ↔ Row t' k)
  wit : 1 ≤ s ∨ ∃ W, C.Avail W ∧ ∀ t t', Φ t → Φ t' → (∀ k, ¬C.lt h k → Row t k → Row t' k) →
    (∃ k, ¬C.lt h k ∧ Row t' k ∧ ¬Row t k) →
    (∃ k, W k t') ∧ ∀ k, W k t' → ¬C.lt h k ∧ Row t' k ∧ ¬Row t k

/-- A relation `Row` on a chain satisfying two principles. Bounded classes
are rows of arbitrarily late labels. A family of rows is bounded if its rows
are nested and differ below some `h`. Membership of `z 0`, and nonmembership of
the other labels `z i`, can be used by the finite rule to mark the family. The
number `s` is the delay, and Power Set needs `1 ≤ s`. -/
structure SetRows {U : Type u} (C : Chain U) (s : Nat) where
  Row : U → U → Prop
  avail_Row : C.Avail (fun t x => Row t x)
  Row_lt : ∀ {t x}, Row t x → C.lt x t
  limit : ∃ w z, C.lt z w ∧ ∀ x, C.lt x w → ∃ y, C.lt x y ∧ C.lt y w
  late : ∀ {A : U → Prop}, C.Avail (fun x _ => A x) → ∀ {b}, (∀ x, A x → ¬C.lt b x) →
    ∀ h, ∃ t, C.lt h t ∧ ∀ x, Row t x ↔ A x
  bounded : ∀ {Φ : U → Prop}, C.Def C.Pt (fun e : Fin 1 → U => Φ (e 0)) →
    ∀ {z : Fin 6 → U}, (∀ i, C.Pt (z i)) → (∀ i j, z i = z j → i = j) →
    ∀ {h}, C.Pt h → (∀ i, C.lt h (z i)) →
    (∀ t t', (∀ k, ¬k = z 0 → (Row t k ↔ Row t' k)) → Φ t → Φ t') →
    (∀ t, Φ t → ∀ i, i ≠ 0 → ¬Row t (z i)) →
    C.Differ s Row Φ (z 0) h → ∃ g, ∀ t, Φ t → ∀ k, Row t k → ¬C.lt g k

/-- A chain with such rows. -/
structure SetChain (U : Type u) (s : Nat) extends Chain U, SetRows toChain s

namespace Chain
variable {U : Type u} {C : Chain U}

theorem le_trans {x y z : U} (h : ¬C.lt y x) (k : ¬C.lt z y) : ¬C.lt z x := fun l => by
  rcases C.tri z y with e | e | e
  · exact k e
  · exact h (e ▸ l)
  · exact h (C.trans e l)
theorem lt_of_le_lt {x y z : U} (h : ¬C.lt y x) (k : C.lt y z) : C.lt x z := by
  rcases C.tri x y with e | e | e
  · exact C.trans e k
  · exact e ▸ k
  · exact absurd e h
theorem lt_of_lt_le {x y z : U} (h : C.lt x y) (k : ¬C.lt z y) : C.lt x z := by
  rcases C.tri y z with e | e | e
  · exact C.trans h e
  · exact e ▸ h
  · exact absurd e k
theorem lt_le {x y : U} (h : C.lt x y) : ¬C.lt y x := fun k => C.irrefl _ (C.trans h k)

/-- A nonempty trace of an available section is a face. -/
theorem face {R : U → U → Prop} {j a : _} (n : Nat) (ne : ∃ x, C.D j x ∧ R x a) (x : U) :
    (C.at_ n).Face j (fun x y => bit (R x y)) a x ↔ C.D j x ∧ R x a := by
  obtain ⟨m, hm, am⟩ := ne
  unfold Tables.Face
  rw [C.D_eq]
  refine and_congr_right fun _ => ⟨fun k => ?_, fun k z _ => ?_⟩
  · have := k m hm
    rcases bit_cases (R x a) with ⟨r, _⟩ | ⟨_, e⟩
    · exact r
    · dsimp only at this; rw [bit_true am, e] at this; omega
  · dsimp only; rw [bit_true k]
    rcases bit_cases (R z a) with ⟨_, e⟩ | ⟨_, e⟩ <;> omega

theorem le_top {D : U → Prop} {c x} (h : ∀ x, D x → ¬C.lt c x) (hx : D x) {y} (l : ¬C.lt x y) :
    ¬C.lt c y := fun k => by
  rcases C.tri c x with e | e | e
  · exact h x hx e
  · exact l (e ▸ k)
  · exact l (C.trans e k)

/-- A row given by an available class on one sample is given by it everywhere. -/
theorem row_ext {A : U → Prop} (hA : C.Avail (fun x _ => A x)) {i t} (ht : C.D (i+1) t)
    (r : ∀ x, C.D (i+2) x → (C.E t x ↔ A x)) : ∀ x, C.E t x ↔ A x := by
  intro x
  apply Classical.byContradiction
  intro n
  have hX : C.Avail (fun x t => ¬(C.E t x ↔ A x)) := Def.avail <| by
    refine .not (.bi (.mem (.var 1) (.var 0)) (.rel hA (.var 0) (.var 0)))
  obtain ⟨y, hy, k, _⟩ := hX.least ht ⟨x, n⟩
  exact k (r y hy)

/-- From definitions without parameters to all definitions. -/
theorem late_of {Row : U → U → Prop} (hR : C.Avail (fun t x => Row t x))
    (late : ∀ {A : U → Prop}, C.Avail (fun x _ => A x) → ∀ {b}, (∀ x, A x → ¬C.lt b x) →
      ∀ h, ∃ t, C.lt h t ∧ ∀ x, Row t x ↔ A x)
    {A : U → Prop} (hA : C.Def Any (fun e : Fin 1 → U => A (e 0))) {b : U}
    (hb : ∀ x, A x → ¬C.lt b x) (h : U) : ∃ t, C.lt h t ∧ ∀ x, Row t x ↔ A x := by
  have hRow := hR
  obtain ⟨R, d, hT, r⟩ := hA.section
  apply Classical.byContradiction
  intro none
  let Off : U → Prop := fun c => (∃ b, ∀ x, R x c → ¬C.lt b x) ∧
    ∃ h, ∀ t, C.lt h t → ¬∀ x, Row t x ↔ R x c
  have hO : C.Def C.Pt (fun e : Fin 1 → U => Off (e 0)) := by
    show C.Def C.Pt (fun e : Fin 1 → U => (∃ b, ∀ x, R x (e 0) → ¬C.lt b x) ∧
      ∃ h, ∀ t, C.lt h t → ¬∀ x, Row t x ↔ R x (e 0))
    dfn
  obtain ⟨c, hc, ⟨⟨b0, b1⟩, h0, no⟩, _⟩ := hO.least_pt ⟨d, ⟨b, fun x k => hb x ((r x).1 k)⟩,
    h, fun t l k => none ⟨t, l, fun x => (k x).trans (r x)⟩⟩
  have hU : C.Avail (fun x _ => R x c) := Def.avail (by
    exact .rel hT (.var 0) (.con hc))
  obtain ⟨t, l, k⟩ := late hU b1 h0
  exact no t l k

/-- Two different rows of the family, both indexed in `D j`, differ on the
sample `s+1` stages later. -/
theorem Differ.at {s : Nat} {Row : U → U → Prop} (hR : C.Avail (fun t x => Row t x))
    {Φ : U → Prop} {a h : U} (hh : C.Pt h) (d : C.Differ s Row Φ a h) {j} (hj : 3 ≤ j) {t t' : U}
    (ht : C.D j t) (ht' : C.D j t') (f : Φ t) (f' : Φ t')
    (ne : ¬∀ k, ¬k = a → (Row t k ↔ Row t' k)) :
    (∃ k, C.D (j+1+s) k ∧ ¬C.lt h k ∧ ¬(Row t k ↔ Row t' k)) ∧
      ((∀ k, ¬C.lt h k → Row t k → Row t' k) ∨ ∀ k, ¬C.lt h k → Row t' k → Row t k) := by
  have step : ∀ {t t'}, C.D j t → C.D j t' → Φ t → Φ t' →
      (∀ k, ¬C.lt h k → Row t k → Row t' k) → (∃ k, ¬C.lt h k ∧ Row t' k ∧ ¬Row t k) →
      ∃ k, C.D (j+1+s) k ∧ ¬C.lt h k ∧ Row t' k ∧ ¬Row t k := by
    intro t t' ht ht' f f' sub ⟨k, lk, r, n⟩
    rcases d.wit with hs | ⟨W, hW, w⟩
    · have h1 : C.Avail (fun k t => ¬C.lt h k ∧ Row t k) :=
        Def.avail (.and (.not (.lt (.con hh) (.var 0))) (.rel hR (.var 1) (.var 0)))
      have h2 : C.Avail (fun k t => ¬Row t k) := Def.avail (.not (.rel hR (.var 1) (.var 0)))
      obtain ⟨k, hk, q, n⟩ := h1.two_steps h2 hj ht' ht ⟨k, ⟨lk, r⟩, n⟩
      exact ⟨k, mono (by omega) hk, q.1, q.2, n⟩
    · obtain ⟨e, all⟩ := w t t' f f' sub ⟨k, lk, r, n⟩
      obtain ⟨m, hm, wm, _⟩ := hW.least ht' e
      exact ⟨m, mono (by omega) hm, all m wm⟩
  have o := d.nested t t' f f'
  obtain ⟨k, lk, n⟩ := d.apart t t' f f' ne
  refine ⟨?_, o⟩
  rcases o with o | o
  · obtain ⟨k, hk, lk, r, n⟩ := step ht ht' f f' o ⟨k, lk, Classical.byContradiction fun q =>
      n ⟨o k lk, fun e => Classical.byContradiction fun m => q ⟨e, m⟩⟩⟩
    exact ⟨k, hk, lk, fun e => n (e.2 r)⟩
  · obtain ⟨k, hk, lk, r, n⟩ := step ht' ht f' f o ⟨k, lk, Classical.byContradiction fun q =>
      n ⟨fun e => Classical.byContradiction fun m => q ⟨e, m⟩, o k lk⟩⟩
    exact ⟨k, hk, lk, fun e => n (e.1 r)⟩

end Chain

namespace SetChain
open Chain
variable {U : Type u} {s : Nat} {C : SetChain U s}

theorem late_unary {A : U → Prop} (hA : C.Avail (fun x _ => A x)) {b : U}
    (hb : ∀ x, A x → ¬C.lt b x) (h : U) : ∃ t, C.lt h t ∧ ∀ x, C.Row t x ↔ A x := C.late hA hb h

/-- Every bounded class definable with parameters is a row beyond any label. -/
theorem late_row {A : U → Prop} (hA : C.Def Any (fun e : Fin 1 → U => A (e 0))) {b : U}
    (hb : ∀ x, A x → ¬C.lt b x) (h : U) : ∃ t, C.lt h t ∧ ∀ x, C.Row t x ↔ A x :=
  late_of C.avail_Row C.late hA hb h

end SetChain

macro_rules
  | `(tactic| dfn_atom) =>
    `(tactic| (with_reducible refine Chain.Def.rel (SetRows.avail_Row _) ?_ ?_) <;> dfn_term)

end Samples
