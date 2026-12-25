import TwoSteps

/-! Infinite chains of samples, such as the standard stages of a nonstandard
list. Available relations are closed under composition, and ordered pairs have
codes. -/

open Classical

namespace Samples

/-- The conditions of `Rule` at every natural stage, with the samples covering
the labels. The samples may be infinite. -/
structure Chain (U : Type u) where
  /-- The truncation at each depth. -/
  at_ : Nat → Rule U
  depth : ∀ n, (at_ n).d = n
  lt : U → U → Prop
  E : U → U → Prop
  D : Nat → U → Prop
  Vis : Nat → (U → U → Int) → Prop
  lt_eq : ∀ n, (at_ n).lt = lt
  E_eq : ∀ n, (at_ n).E = E
  D_eq : ∀ n, (at_ n).D = D
  Vis_eq : ∀ n, (at_ n).Vis = Vis
  cover : ∀ x, ∃ i, D i x

namespace Chain
variable {U : Type u} (C : Chain U)

/-- Visible with its transpose at every stage. -/
def Avail (R : U → U → Prop) : Prop := ∀ n i, (C.at_ n).V i (fun x y => bit (R x y))

variable {C}

theorem avail_of {R : U → U → Prop}
    (h : ∀ m, ∃ n i, m ≤ i ∧ i ≤ n ∧ (C.at_ n).V i (fun x y => bit (R x y))) : C.Avail R := by
  intro n i
  obtain ⟨n', i', hi, hn, v⟩ := h i
  have := v.restrict_bit hi (by rw [C.depth]; exact hn)
  unfold Tables.V at this ⊢
  rw [C.Vis_eq] at this ⊢
  exact this

theorem Avail.flip {R : U → U → Prop} (h : C.Avail R) : C.Avail (fun x y => R y x) :=
  fun n i => (h n i).flip
theorem Avail.not {R : U → U → Prop} (h : C.Avail R) : C.Avail (fun x y => ¬R x y) :=
  avail_of fun m => ⟨m, m, by omega, by omega, Tables.V.not (by rw [C.depth]; omega) (h m m)⟩
theorem Avail.and {R Q : U → U → Prop} (h : C.Avail R) (k : C.Avail Q) :
    C.Avail (fun x y => R x y ∧ Q x y) :=
  avail_of fun m => ⟨m+5, m, by omega, by omega,
    Tables.V.and (by rw [C.depth]; omega) (h _ _) (k _ _)⟩
theorem Avail.iff {R Q : U → U → Prop} (h : C.Avail R) (e : ∀ x y, R x y ↔ Q x y) :
    C.Avail Q := by
  have : R = Q := funext fun x => funext fun y => propext (e x y)
  exact this ▸ h
theorem avail_lt : C.Avail C.lt :=
  avail_of fun m => ⟨m, m, by omega, by omega, by
    have := Tables.V.lt (S := (C.at_ m).toTables) (i := m) (by rw [C.depth]; omega)
    rwa [C.lt_eq] at this⟩
theorem avail_eq : C.Avail (fun x y => x = y) :=
  avail_of fun m => ⟨m, m, by omega, by omega, Tables.V.eq (by rw [C.depth]; omega)⟩
theorem avail_E : C.Avail (fun t x => C.E t x) :=
  avail_of fun m => ⟨m, m, by omega, by omega, by
    have := ((C.at_ m).vis_E (i := m) (by rw [C.depth]; omega)).flip
    rwa [C.E_eq] at this⟩

theorem mono {i j x} (h : i ≤ j) (k : C.D i x) : C.D j x := by
  rw [← C.D_eq 0] at k ⊢; exact (C.at_ 0).mono_le h k
theorem irrefl (x : U) : ¬C.lt x x := by rw [← C.lt_eq 0]; exact (C.at_ 0).irrefl x
theorem trans {x y z : U} (h : C.lt x y) (k : C.lt y z) : C.lt x z := by
  rw [← C.lt_eq 0] at h k ⊢; exact (C.at_ 0).trans h k
theorem tri (x y : U) : C.lt x y ∨ x = y ∨ C.lt y x := by
  rw [← C.lt_eq 0]; exact (C.at_ 0).tri x y
theorem E_lt {t x} (h : C.E t x) : C.lt x t := by
  rw [← C.lt_eq 0]; rw [← C.E_eq 0] at h; exact (C.at_ 0).E_lt h
theorem common (x y : U) : ∃ i, 3 ≤ i ∧ C.D i x ∧ C.D i y := by
  obtain ⟨i, hi⟩ := C.cover x
  obtain ⟨j, hj⟩ := C.cover y
  exact ⟨i+j+3, by omega, mono (by omega) hi, mono (by omega) hj⟩

/-- A nonempty available section has a least point, one stage past its anchor. -/
theorem Avail.least {R : U → U → Prop} (h : C.Avail R) {i a} (ha : C.D i a)
    (k : ∃ x, R x a) : ∃ m, C.D (i+1) m ∧ R m a ∧ ∀ z, R z a → ¬C.lt z m := by
  obtain ⟨x, hx⟩ := k
  have one : ∀ n, C.D n x → ∃ m, C.D (i+1) m ∧ R m a ∧
      ∀ z, C.D (i+2+n) z → R z a → ¬C.lt z m := by
    intro n hn
    have := Rule.least (S := C.at_ (i+2+n)) (i := i) (j := i+2+n) (R := R) (x := x) (a := a)
      (by omega) (by rw [C.depth]; omega)
    rw [C.D_eq, C.lt_eq] at this
    exact this ha (h _ _) (mono (by omega) hn) hx
  -- a least point in `D (i+1)` for one late sample is least for all
  obtain ⟨n, hn⟩ := C.cover x
  obtain ⟨m, hm, r, l⟩ := one n hn
  refine ⟨m, hm, r, fun z rz hz => ?_⟩
  obtain ⟨n', hn'⟩ := C.cover z
  obtain ⟨m', hm', r', l'⟩ := one (n+n') (mono (by omega) hn)
  have a1 := l' z (mono (by omega) hn') rz
  have a2 := l m' (mono (by omega) hm') r'
  rcases C.tri m m' with e | e | e
  · exact a1 (C.trans hz e)
  · exact a1 (e ▸ hz)
  · exact a2 e

/-- Two sections with a common point have one two stages later. -/
theorem Avail.two_steps {R Q : U → U → Prop} (h : C.Avail R) (k : C.Avail Q) {j a b}
    (hj : 3 ≤ j) (ha : C.D j a) (hb : C.D j b) (s : ∃ z, R z a ∧ Q z b) :
    ∃ z, C.D (j+2) z ∧ R z a ∧ Q z b := by
  obtain ⟨z, s⟩ := s
  obtain ⟨l, hl⟩ := C.cover z
  have := Rule.two_steps (S := C.at_ (l+13)) (j := j) (l := l) (R := R) (Q := Q) (a := a) (b := b)
    hj (by rw [C.depth]; omega) (h _ _) (k _ _)
  rw [C.D_eq] at this
  exact this ha hb ⟨z, hl, s⟩

/-- Available relations are closed under composition. -/
theorem Avail.comp {R Q : U → U → Prop} (h : C.Avail R) (k : C.Avail Q) :
    C.Avail (fun x y => ∃ z, R x z ∧ Q z y) :=
  avail_of fun m => ⟨m+9, m+3, by omega, by omega,
    (Tables.V.comp (m := m+3) (by rw [C.depth]; omega) (h _ _) (k _ _)).congr
      fun x y hx hy => by
        rw [C.D_eq] at hx hy ⊢
        refine congrArg bit (propext ⟨fun ⟨z, _, r⟩ => ⟨z, r⟩, fun s => ?_⟩)
        obtain ⟨z, hz, r⟩ := h.flip.two_steps k (j := m+3) (by omega) hx hy s
        exact ⟨z, mono (by omega) hz, r⟩⟩

theorem avail_true : C.Avail (fun _ _ => True) :=
  (avail_eq.not.and avail_eq).not.iff fun _ _ => ⟨fun _ => trivial, fun _ h => h.1 h.2⟩

/-- First and second row members, over all labels. -/
def Fst (C : Chain U) (y t : U) : Prop := C.E t y ∧ ¬∃ w, C.lt w y ∧ C.E t w
def Rest (C : Chain U) (y t : U) : Prop := C.E t y ∧ ¬C.Fst y t
def Snd (C : Chain U) (y t : U) : Prop := C.Rest y t ∧ ¬∃ w, C.lt w y ∧ C.Rest w t

theorem avail_firstOf {R : U → U → Prop} (h : C.Avail R) :
    C.Avail (fun y t => R y t ∧ ¬∃ w, C.lt w y ∧ R w t) :=
  h.and (avail_lt.flip.comp h).not
theorem avail_Fst : C.Avail C.Fst := avail_firstOf avail_E.flip
theorem avail_Rest : C.Avail C.Rest := avail_E.flip.and avail_Fst.not
theorem avail_Snd : C.Avail C.Snd := avail_firstOf avail_Rest

theorem first_unique {R : U → U → Prop} {x y t} (h : R x t ∧ ¬∃ w, C.lt w x ∧ R w t)
    (k : R y t ∧ ¬∃ w, C.lt w y ∧ R w t) : x = y := by
  rcases C.tri x y with l | l | l
  · exact absurd ⟨x, l, h.1⟩ k.2
  · exact l
  · exact absurd ⟨y, l, k.1⟩ h.2

theorem exists_Fst (y : U) : ∃ t, C.Fst y t := by
  obtain ⟨i, hi⟩ := C.cover y
  obtain ⟨t, ht, e, l⟩ := by
    have := Rule.singleton (S := C.at_ (i+3)) (i := i) (y := y) (by rw [C.depth]; omega)
    unfold Rule.Fst Rule.FirstOf at this
    rw [C.depth, C.D_eq, C.E_eq, C.lt_eq] at this
    exact this hi
  refine ⟨t, e, fun ⟨w, lw, ew⟩ => ?_⟩
  obtain ⟨m, hm, em, lm⟩ := avail_E.flip.least ht ⟨w, ew⟩
  rcases C.tri m w with g | g | g
  · exact l m (mono (by omega) hm) em (C.trans g lw)
  · exact l m (mono (by omega) hm) em (g ▸ lw)
  · exact lm w ew g

/-- **Lemma 2(1)** on a chain. The code has `b` and `a` as its true first two
row members. -/
theorem pair_code {j a b} (hj : 3 ≤ j) (ha : C.D j a) (hb : C.D j b) (h : C.lt b a) :
    ∃ t, C.D (j+2) t ∧ C.Fst b t ∧ C.Snd a t := by
  obtain ⟨t, ht, ⟨e, l⟩, ⟨e', n⟩, l'⟩ := by
    have := Rule.pair_code (S := C.at_ (j+14)) (j := j) (a := a) (b := b) hj
      (by rw [C.depth]; omega)
    unfold Rule.Snd Rule.Rest Rule.Fst Rule.FirstOf at this
    rw [C.depth, C.D_eq, C.E_eq, C.lt_eq] at this
    exact this ha hb h
  have f : C.Fst b t := by
    refine ⟨e, fun ⟨w, lw, ew⟩ => ?_⟩
    obtain ⟨m, hm, em, lm⟩ := avail_E.flip.least ht ⟨w, ew⟩
    rcases C.tri m w with g | g | g
    · exact l m (mono (by omega) hm) em (C.trans g lw)
    · exact l m (mono (by omega) hm) em (g ▸ lw)
    · exact lm w ew g
  refine ⟨t, ht, f, ⟨e', fun g => g.2 ⟨b, h, e⟩⟩, fun ⟨w, lw, rw'⟩ => ?_⟩
  obtain ⟨m, hm, em, lm⟩ := avail_Rest.least ht ⟨w, rw'⟩
  have la : C.lt m a := by
    rcases C.tri m w with g | g | g
    · exact C.trans g lw
    · exact g ▸ lw
    · exact absurd g (lm w rw')
  refine l' m (mono (by omega) hm) ⟨em.1, fun g => em.2 ?_⟩ la
  have : m = b := by
    rcases C.tri m b with k | k | k
    · exact absurd k (l m (mono (by omega) hm) em.1)
    · exact k
    · exact absurd k (g.2 b (mono (by omega) hb) e)
  exact this ▸ f

/-- The two projections of a code. -/
def Left (C : Chain U) (x c : U) : Prop := ∃ s, C.Fst x s ∧ C.Fst s c
def Right (C : Chain U) (x c : U) : Prop := ∃ s, C.Fst x s ∧ C.Snd s c

theorem avail_Left : C.Avail C.Left := avail_Fst.comp avail_Fst
theorem avail_Right : C.Avail C.Right := avail_Fst.comp avail_Snd

theorem Left.unique {x y c : U} (h : C.Left x c) (k : C.Left y c) : x = y := by
  obtain ⟨s, a, b⟩ := h
  obtain ⟨t, d, e⟩ := k
  have := first_unique (R := fun y t => C.E t y) b e
  subst this; exact first_unique (R := fun y t => C.E t y) a d
theorem Right.unique {x y c : U} (h : C.Right x c) (k : C.Right y c) : x = y := by
  obtain ⟨s, a, b⟩ := h
  obtain ⟨t, d, e⟩ := k
  have := first_unique b e
  subst this; exact first_unique (R := fun y t => C.E t y) a d

/-- Every ordered pair has a code. -/
theorem exists_pair (x y : U) : ∃ c, C.Left x c ∧ C.Right y c := by
  obtain ⟨a, ha⟩ := C.exists_Fst x
  have code : ∀ {a b}, C.lt b a → ∃ t, C.Fst b t ∧ C.Snd a t := by
    intro a b h
    obtain ⟨j, hj, h1, h2⟩ := C.common a b
    obtain ⟨t, _, r⟩ := pair_code hj h1 h2 h
    exact ⟨t, r⟩
  -- a label above `a` with first row member `y`
  have : ∃ b, C.Fst y b ∧ C.lt a b := by
    rcases C.tri y a with h | h | h
    · obtain ⟨b, f, g⟩ := code h
      exact ⟨b, f, C.E_lt g.1.1⟩
    · obtain ⟨b, f⟩ := C.exists_Fst y
      exact ⟨b, f, h ▸ C.E_lt f.1⟩
    · obtain ⟨b, f⟩ := C.exists_Fst y
      exact ⟨b, f, C.trans h (C.E_lt f.1)⟩
  obtain ⟨b, hb, l⟩ := this
  obtain ⟨c, f, g⟩ := code l
  exact ⟨c, ⟨a, ha, f⟩, ⟨b, hb, g⟩⟩

end Chain
end Samples
