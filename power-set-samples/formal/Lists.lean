import Axioms
import Cycle
import Rules
import Edges

/-! The finite lists of the papers, and chains obtained from lists of
unbounded length by an ultraproduct. -/

open Classical

namespace Samples
open Tables

/-- A choice of sizes, upper labels and rows for a list of length `d+1`. The
labels are `1, ..., 2 * n d`. A sample has all lower labels up to `n i` and some
upper labels, among them the first. The papers also fix the number of upper
labels, which is not needed. -/
structure Choice (d : Nat) where
  n : Nat → Nat
  pos : 0 < n 0
  grow : ∀ {i}, i < d → n i < n (i+1)
  Up : Nat → Nat → Prop
  up : ∀ {i x}, Up i x → n d < x ∧ x ≤ 2 * n d
  up_mono : ∀ {i x}, i < d → Up i x → Up (i+1) x
  up_first : Up 0 (n d + 1)
  E : Nat → Nat → Prop
  E_lt : ∀ {t x}, E t x → 1 ≤ x ∧ x < t

namespace Choice
variable {d : Nat} (C : Choice d)

/-- Sample `i`, or the last one if `i > d`. -/
def D (i x : Nat) : Prop := (1 ≤ x ∧ x ≤ C.n (min i d)) ∨ C.Up (min i d) x

/-- The integer tables generated from constants, both strict orders and the
nonincidence matrix by linear operations and one-stage products. -/
inductive Vis (C : Choice d) : Nat → (Nat → Nat → Int) → Prop
  | ext {i A B} : (∀ x y, C.D i x → C.D i y → A x y = B x y) → Vis C i A → Vis C i B
  | const {i} (c : Int) : i ≤ d → Vis C i (fun _ _ => c)
  | lt {i} : i ≤ d → Vis C i (fun x y => bit (x < y))
  | gt {i} : i ≤ d → Vis C i (fun x y => bit (y < x))
  | matrix {i} : i ≤ d → Vis C i (fun x y => if x = y then (4 * C.n d : Nat) else
      bit (¬(C.E y x ∨ C.E x y)))
  | add {i A B} : Vis C i A → Vis C i B → Vis C i (fun x y => A x y + B x y)
  | smul {i A} (c : Int) : Vis C i A → Vis C i (fun x y => c * A x y)
  | prod {i A B T} : i < d → Vis C (i+1) A → Vis C (i+1) B →
      (∀ x y, C.D i x → C.D i y → (∃ z, C.D (i+1) z ∧ T x y = A x z + B z y) ∧
        ∀ z, C.D (i+1) z → T x y ≤ A x z + B z y) → Vis C i T

theorem n_mono {i j} (h : i ≤ j) (hj : j ≤ d) : C.n i ≤ C.n j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (C.grow (by omega)))

theorem D_le {i x} (h : C.D i x) : x ≤ 2 * C.n d := by
  rcases h with h | h
  · have := C.n_mono (Nat.min_le_right i d) (Nat.le_refl _); omega
  · exact (C.up h).2

theorem D_pos {i x} (h : C.D i x) : 1 ≤ x := by
  rcases h with h | h
  · exact h.1
  · have := (C.up h).1; omega

theorem D_mono {i x} (h : C.D i x) : C.D (i+1) x := by
  unfold D at *
  by_cases k : i < d
  · have e : min i d = i := by omega
    have e' : min (i+1) d = i+1 := by omega
    rw [e] at h; rw [e']
    rcases h with h | h
    · have := C.grow k; exact .inl (by omega)
    · exact .inr (C.up_mono k h)
  · have e : min (i+1) d = min i d := by omega
    rw [e]; exact h

def tables : Tables Nat where
  lt := (· < ·)
  irrefl := Nat.lt_irrefl
  trans := Nat.lt_trans
  tri := Nat.lt_trichotomy
  d := d
  D := C.D
  mono := C.D_mono
  p := 1
  q := C.n d + 1
  p_mem := .inl (by have := C.pos; rw [Nat.zero_min]; omega)
  q_mem := .inr (by rw [Nat.zero_min]; exact C.up_first)
  p_lt_q := by have := C.pos; have := C.n_mono (Nat.zero_le d) (Nat.le_refl _); omega
  p_le := fun h => by have := C.D_pos h; omega
  Vis := C.Vis
  ext := .ext
  const := .const
  add := .add
  smul := .smul
  vis_lt := .lt
  vis_gt := .gt
  prod := .prod

def incidence : Incidence Nat := { C.tables with
  E := C.E
  E_lt := fun h => (C.E_lt h).2
  diag := (4 * C.n d : Nat)
  matrix := fun h => .ext (fun x y _ _ => by
    by_cases e : x = y
    · rw [ite_eq_left e, ite_eq_left e]
    · rw [ite_eq_right e, ite_eq_right e]) (.matrix h) }

/-- First occurrence, and rows for faces within their anchor. Both rules give
these conditions. -/
structure Basic : Prop where
  first : ∀ {i A a}, i + 2 ≤ d → C.D i a → C.Vis (i+2) A →
    (∃ x, C.tables.Face (i+2) A a x) →
    ∃ m, C.D (i+1) m ∧ C.tables.Face (i+2) A a m ∧ ∀ x, C.tables.Face (i+2) A a x → m ≤ x
  row : ∀ {i A a}, i + 2 ≤ d → C.D i a → C.Vis (i+2) A →
    (∃ x, C.tables.Face (i+2) A a x) → (∀ x, C.tables.Face (i+2) A a x → x ≤ a) →
    ∃ t, C.D (i+1) t ∧ ∀ x, C.D (i+2) x → (C.E t x ↔ C.tables.Face (i+2) A a x)

/-- The diameter-edge condition on faces with a triangular certificate. The
geometry is in `Simplex`. -/
def EdgeCert (r s : Nat) : Prop := ∀ {i A b}, i + 2 ≤ d → C.D i b → C.Vis (i+2) A →
  (∃ x, C.tables.Face (i+2) A b x) →
  Nested (· < ·) C.E (C.D (i+r+1+s)) (fun t => C.D (i+r) t ∧ C.tables.Face (i+2) A b t) b →
  ∃ g, C.D (i+1) g ∧ ∀ x, C.tables.Face (i+2) A b x → x < g

/-- The three tests for tables in the class `W`, with delay `s` in (b). Faces
are sets of maximizers of integer columns in `W`, together with the empty set. -/
structure Tests (W : Nat → (Nat → Nat → Int) → Prop) (s : Nat) : Prop where
  first : ∀ {i A a}, i + 2 ≤ d → C.D i a → W (i+2) A →
    (∃ x, C.tables.Face (i+2) A a x) →
    ∃ m, C.D (i+1) m ∧ C.tables.Face (i+2) A a m ∧ ∀ x, C.tables.Face (i+2) A a x → m ≤ x
  row : ∀ {i A a}, i + 2 ≤ d → C.D i a → W (i+2) A →
    (∀ x, C.tables.Face (i+2) A a x → ∃ c, C.D i c ∧ x ≤ c) →
    ∃ t, C.D (i+1) t ∧ (∀ c, C.D i c → c < t) ∧
      ∀ x, C.D (i+2) x → (C.E t x ↔ C.tables.Face (i+2) A a x)
  empty : ∀ {i}, i + 2 ≤ d →
    ∃ t, C.D (i+1) t ∧ (∀ c, C.D i c → c < t) ∧ ∀ x, C.D (i+2) x → ¬C.E t x
  six : ∀ {i A a}, i + 2 ≤ d → C.D i a → W (i+2) A →
    (∀ x, C.tables.Face (i+2) A a x → ∀ c, C.D i c → c < x) →
    ∀ K Y : List Nat, Y.Nodup → (∀ k, k ∈ K ↔ C.D (i+2+s) k ∧ ∃ c, C.D i c ∧ k ≤ c) →
      (∀ t, t ∈ Y ↔ C.D (i+1) t ∧ C.tables.Face (i+2) A a t) → Cycle.SixVertex C.E K Y →
      ∀ x, C.tables.Face (i+2) A a x → ∃ g, C.D (i+1) g ∧ x ≤ g

/-- The list passes the tests for the six-vertex rule. -/
abbrev Passes (s : Nat) : Prop := C.Tests C.Vis s

theorem Tests.basic {C : Choice d} {s} (h : C.Passes s) : C.Basic where
  first := h.first
  row hi ha hA _ b :=
    let ⟨t, ht, _, r⟩ := h.row hi ha hA fun x hx => ⟨_, ha, b x hx⟩
    ⟨t, ht, r⟩

/-- A nonempty set of labels has a member of least cost. -/
theorem exists_least {P : Nat → Prop} (f : Nat → Int) :
    ∀ N, (∀ x, P x → x ≤ N) → (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  intro N
  induction N generalizing P with
  | zero =>
    rintro h ⟨x, hx⟩
    exact ⟨x, hx, fun y hy => by
      have a := h x hx; have b := h y hy
      have : x = y := by omega
      subst this; exact Int.le_refl _⟩
  | succ N ih =>
    intro h ⟨x, hx⟩
    by_cases k : ∃ x, P x ∧ x ≤ N
    · obtain ⟨m, hm, l⟩ := ih (P := fun x => P x ∧ x ≤ N) (fun _ h => h.2) k
      by_cases q : P (N+1) ∧ f (N+1) < f m
      · refine ⟨N+1, q.1, fun y hy => ?_⟩
        by_cases e : y ≤ N
        · have := l y ⟨hy, e⟩; omega
        · have : y = N+1 := by have := h y hy; omega
          subst this; exact Int.le_refl _
      · refine ⟨m, hm.1, fun y hy => ?_⟩
        by_cases e : y ≤ N
        · exact l y ⟨hy, e⟩
        · have : y = N+1 := by have := h y hy; omega
          subst this
          have : ¬f (N+1) < f m := fun l => q ⟨hy, l⟩
          omega
    · refine ⟨x, hx, fun y hy => ?_⟩
      have a : x = N+1 := by
        have := h x hx; have : ¬x ≤ N := fun l => k ⟨x, hx, l⟩; omega
      have b : y = N+1 := by
        have := h y hy; have : ¬y ≤ N := fun l => k ⟨y, hy, l⟩; omega
      rw [a, b]; exact Int.le_refl _

theorem one_mem (i : Nat) : C.D i 1 :=
  C.tables.mono_le (Nat.zero_le i) C.tables.p_mem

/-- The product of two visible tables. -/
theorem exists_prod {i A B} (hi : i < d) (hA : C.Vis (i+1) A) (hB : C.Vis (i+1) B) :
    ∃ S, C.Vis i S ∧ ∀ x y, (∃ z, C.D (i+1) z ∧ S x y = A x z + B z y) ∧
      ∀ z, C.D (i+1) z → S x y ≤ A x z + B z y := by
  have h : ∀ x y, ∃ z, C.D (i+1) z ∧ ∀ w, C.D (i+1) w → A x z + B z y ≤ A x w + B w y :=
    fun x y => exists_least (fun z => A x z + B z y) _ (fun _ => C.D_le) ⟨1, C.one_mem _⟩
  have k : ∀ x y, (∃ z, C.D (i+1) z ∧ A x (h x y).choose + B (h x y).choose y = A x z + B z y) ∧
      ∀ z, C.D (i+1) z → A x (h x y).choose + B (h x y).choose y ≤ A x z + B z y :=
    fun x y => ⟨⟨_, (h x y).choose_spec.1, rfl⟩, (h x y).choose_spec.2⟩
  exact ⟨fun x y => A x (h x y).choose + B (h x y).choose y, .prod hi hA hB fun x y _ _ => k x y, k⟩

theorem exists_face (i A a) : ∃ m, C.tables.Face i A a m := by
  obtain ⟨m, hm, l⟩ := exists_least (P := C.D i) (fun z => - A z a) _ (fun _ => C.D_le) ⟨1, C.one_mem i⟩
  exact ⟨m, hm, fun z hz => by have := l z hz; omega⟩

theorem exists_top (i) : ∃ m, C.D i m ∧ ∀ x, C.D i x → x ≤ m := by
  obtain ⟨m, hm, l⟩ := exists_least (P := C.D i) (fun z => - (z : Int)) _ (fun _ => C.D_le) ⟨1, C.one_mem i⟩
  exact ⟨m, hm, fun z hz => by have := l z hz; omega⟩

/-- Clause (b) for a certified face, at the anchor `max F`. -/
theorem Tests.certified {C : Choice d} {W s} (h : C.Tests W s) {i A c} (hi : i + 2 ≤ d)
    (hc : C.D i c) (tc : ∀ x, C.D i x → ¬c < x) (hA : W (i+2) A)
    (ab : ∀ x, C.tables.Face (i+2) A c x → c < x)
    (cert : Certificate (· < ·) C.E (fun k => C.D (i+2+s) k ∧ ¬c < k)
      (fun t => C.D (i+1) t ∧ C.tables.Face (i+2) A c t)) :
    ∀ x, C.tables.Face (i+2) A c x → ∃ g, C.D (i+1) g ∧ ¬g < x := by
  let mk (P : Nat → Prop) : List Nat := (List.range (2 * C.n d + 1)).filter fun x => decide (P x)
  have hmk : ∀ {P : Nat → Prop}, (∀ x, P x → x ≤ 2 * C.n d) → ∀ x, x ∈ mk P ↔ P x := by
    intro P h x
    simp only [mk, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun k => ⟨by have := h x k; omega, k⟩⟩
  have hK := hmk (P := fun k => C.D (i+2+s) k ∧ ¬c < k) fun _ h => C.D_le h.1
  have hY := hmk (P := fun t => C.D (i+1) t ∧ C.tables.Face (i+2) A c t) fun _ h => C.D_le h.1
  have nd : (mk fun t => C.D (i+1) t ∧ C.tables.Face (i+2) A c t).Nodup :=
    List.nodup_range.filter _
  have six := h.six hi hc hA (fun x hx b hb => by have := ab x hx; have := tc b hb; omega) _ _ nd
    (fun k => (hK k).trans (and_congr_right fun _ => ⟨fun l => ⟨c, hc, by omega⟩,
      fun ⟨b, hb, l⟩ => by have := tc b hb; omega⟩)) hY
    (Cycle.relations nd (lt := (· < ·)) (by
      have e1 : (· ∈ mk fun k => C.D (i+2+s) k ∧ ¬c < k) = _ := funext fun k => propext (hK k)
      have e2 : (· ∈ mk fun t => C.D (i+1) t ∧ C.tables.Face (i+2) A c t) = _ :=
        funext fun k => propext (hY k)
      rw [e1, e2]; exact cert))
  exact fun x hx => (six x hx).imp fun g k => ⟨k.1, by omega⟩

end Choice

/-- A nonprincipal ultrafilter on `Nat`. -/
structure Ultra where
  big : (Nat → Prop) → Prop
  mono : ∀ {P Q : Nat → Prop}, (∀ k, P k → Q k) → big P → big Q
  and : ∀ {P Q : Nat → Prop}, big P → big Q → big (fun k => P k ∧ Q k)
  or_not : ∀ P : Nat → Prop, big P ∨ big (fun k => ¬P k)
  proper : ¬big (fun _ => False)
  tail : ∀ m, big (fun k => m ≤ k)

namespace Ultra
variable (F : Ultra) {P Q : Nat → Prop}

theorem all (h : ∀ k, P k) : F.big P := F.mono (fun k _ => h k) (F.tail 0)
theorem big_and : F.big (fun k => P k ∧ Q k) ↔ F.big P ∧ F.big Q :=
  ⟨fun h => ⟨F.mono (fun _ h => h.1) h, F.mono (fun _ h => h.2) h⟩, fun h => F.and h.1 h.2⟩
theorem big_not : F.big (fun k => ¬P k) ↔ ¬F.big P :=
  ⟨fun h k => F.proper (F.mono (fun _ h => h.1 h.2) (F.and h k)), fun h => (F.or_not P).resolve_left h⟩
theorem big_imp : F.big (fun k => P k → Q k) ↔ (F.big P → F.big Q) := by
  refine ⟨fun h k => F.mono (fun _ h => h.1 h.2) (F.and h k), fun h => ?_⟩
  rcases F.or_not P with k | k
  · exact F.mono (fun _ h _ => h) (h k)
  · exact F.mono (fun _ h l => absurd l h) k
theorem big_or : F.big (fun k => P k ∨ Q k) ↔ F.big P ∨ F.big Q := by
  refine ⟨fun h => ?_, fun h => h.elim (F.mono fun _ => .inl) (F.mono fun _ => .inr)⟩
  rcases F.or_not P with k | k
  · exact .inl k
  · exact .inr (F.mono (fun _ h => h.1.resolve_left h.2) (F.and h k))
theorem big_iff : F.big (fun k => P k ↔ Q k) ↔ (F.big P ↔ F.big Q) := by
  have : (fun k => P k ↔ Q k) = fun k => (P k → Q k) ∧ (Q k → P k) :=
    funext fun _ => propext iff_iff_implies_and_implies
  rw [this, F.big_and, F.big_imp, F.big_imp]
  exact iff_iff_implies_and_implies.symm
theorem mp (h : F.big P) (k : ∀ n, P n → Q n) : F.big Q := F.mono k h
theorem const {p : Prop} (h : F.big fun _ => p) : p :=
  Classical.byContradiction fun n => F.proper (F.mono (fun _ => n) h)
theorem big_fin : ∀ {n} {P : Fin n → Nat → Prop}, F.big (fun k => ∀ i, P i k) ↔ ∀ i, F.big (P i)
  | 0, _ => ⟨fun _ i => i.elim0, fun _ => F.all fun _ i => i.elim0⟩
  | n+1, P => by
    refine ⟨fun h i => F.mono (fun _ h => h i) h, fun h => ?_⟩
    exact F.mono (fun k h i => Fin.cases h.1 h.2 i)
      (F.and (h 0) ((big_fin (P := fun i => P i.succ)).2 fun i => h i.succ))
theorem big_fin_ex {n} {P : Fin n → Nat → Prop} : F.big (fun k => ∃ i, P i k) ↔ ∃ i, F.big (P i) := by
  refine ⟨fun h => Classical.byContradiction fun n => ?_, fun ⟨i, h⟩ => F.mono (fun _ h => ⟨i, h⟩) h⟩
  have := F.big_fin.2 fun i => F.big_not.2 fun k => n ⟨i, k⟩
  exact F.proper (F.mono (fun _ h => let ⟨i, k⟩ := h.1; h.2 i k) (F.and h this))

end Ultra

/-- Lists of unbounded length. -/
structure Lists where
  d : Nat → Nat
  long : ∀ k, k ≤ d k
  C : ∀ k, Choice (d k)

namespace Lists
variable (L : Lists) (F : Ultra)

def eqv : Setoid (Nat → Nat) where
  r f g := F.big fun k => f k = g k
  iseqv := ⟨fun _ => F.all fun _ => rfl, F.mono fun _ => Eq.symm,
    fun h k => F.mono (fun _ h => h.1.trans h.2) (F.and h k)⟩

/-- A representative of a class. -/
noncomputable def rep (q : Quotient (eqv F)) : Nat → Nat := (Quotient.exists_rep q).choose
theorem rep_eq (q : Quotient (eqv F)) : Quotient.mk _ (rep F q) = q := (Quotient.exists_rep q).choose_spec

/-- Classes of choice functions with values in one standard sample. -/
abbrev Point := {q : Quotient (eqv F) // ∃ i, F.big fun k => (L.C k).D i (rep F q k)}

variable {L F}
noncomputable def Point.at_ (x : L.Point F) : Nat → Nat := rep F x.1

variable (L F)
def D (i : Nat) (x : L.Point F) : Prop := F.big fun k => (L.C k).D i (x.at_ k)
def lt (x y : L.Point F) : Prop := F.big fun k => x.at_ k < y.at_ k
def E (t x : L.Point F) : Prop := F.big fun k => (L.C k).E (t.at_ k) (x.at_ k)
variable {L F}

theorem point (f : Nat → Nat) {i} (h : F.big fun k => (L.C k).D i (f k)) :
    ∃ x : L.Point F, F.big fun k => x.at_ k = f k := by
  have e : F.big fun k => rep F (Quotient.mk (eqv F) f) k = f k :=
    Quotient.exact (rep_eq F (Quotient.mk (eqv F) f))
  exact ⟨⟨_, i, F.mono (fun k h => by
    have := h.1; rw [← h.2] at this; exact this) (F.and h e)⟩, e⟩

theorem big_eq {x y : L.Point F} : (F.big fun k => x.at_ k = y.at_ k) ↔ x = y := by
  refine ⟨fun h => Subtype.ext ?_, fun h => h ▸ F.all fun _ => rfl⟩
  rw [← rep_eq F x.1, ← rep_eq F y.1]
  exact Quotient.sound (s := eqv F) h

theorem big_ex {i} {P : Nat → Nat → Prop} :
    (F.big fun k => ∃ x, (L.C k).D i x ∧ P k x) ↔ ∃ x, L.D F i x ∧ F.big fun k => P k (x.at_ k) := by
  constructor
  · intro h
    let f k := if h : ∃ x, (L.C k).D i x ∧ P k x then h.choose else 0
    have hf : F.big fun k => (L.C k).D i (f k) ∧ P k (f k) := F.mono (fun k h => by
      have e : f k = h.choose := dite_eq_left h
      rw [e]; exact h.choose_spec) h
    obtain ⟨x, hx⟩ := point f (F.big_and.1 hf).1
    have := F.mono (fun k h => (by rw [h.2]; exact h.1 : (L.C k).D i (x.at_ k) ∧ P k (x.at_ k)))
      (F.and hf hx)
    exact ⟨x, F.big_and.1 this⟩
  · rintro ⟨x, a, b⟩
    exact F.mono (fun k h => ⟨x.at_ k, h⟩) (F.and a b)

theorem big_all {i} {P : Nat → Nat → Prop} :
    (F.big fun k => ∀ x, (L.C k).D i x → P k x) ↔ ∀ x, L.D F i x → F.big fun k => P k (x.at_ k) := by
  constructor
  · exact fun h x hx => F.mono (fun k h => h.1 _ h.2) (F.and h hx)
  · intro h
    refine Classical.byContradiction fun n => ?_
    obtain ⟨x, hx, k⟩ := (big_ex (P := fun k x => ¬P k x)).1 (F.mono (fun k h => by
      obtain ⟨x, h⟩ := Classical.not_forall.mp h
      exact ⟨x, Classical.not_imp.mp h⟩) (F.big_not.2 n))
    exact F.big_not.1 k (h x hx)

theorem deep (i : Nat) : F.big fun k => i ≤ L.d k :=
  F.mono (fun k h => Nat.le_trans h (L.long k)) (F.tail i)

/-- A table with standard values, given by tables on the lists in the classes `W`. -/
def Repr (L : Lists) (F : Ultra) (W : Nat → Nat → (Nat → Nat → Int) → Prop) (i : Nat) (A : L.Point F → L.Point F → Int)
    (B : Nat → Nat → Nat → Int) : Prop :=
  (F.big fun k => W k i (B k)) ∧
    ∀ x y, L.D F i x → L.D F i y → F.big fun k => B k (x.at_ k) (y.at_ k) = A x y
variable (L F) in
def Vis (i : Nat) (A : L.Point F → L.Point F → Int) : Prop :=
  ∃ B, L.Repr F (fun k => (L.C k).Vis) i A B

theorem mono {i} {x : L.Point F} (h : L.D F i x) : L.D F (i+1) x :=
  F.mono (fun k => (L.C k).D_mono) h
theorem mono2 {i} {x : L.Point F} (h : L.D F i x) : L.D F (i+2) x := mono (mono h)

/-- Relations defined pointwise from visible bits are visible. -/
theorem repr_bit {W : Nat → Nat → (Nat → Nat → Int) → Prop} {i} {R : Nat → Nat → Nat → Prop}
    (h : F.big fun k => W k i fun x y => bit (R k x y)) :
    L.Repr F W i (fun x y => bit (F.big fun k => R k (x.at_ k) (y.at_ k))) fun k x y => bit (R k x y) := by
  refine ⟨h, fun x y _ _ => ?_⟩
  rcases bit_cases (F.big fun k => R k (x.at_ k) (y.at_ k)) with ⟨r, e⟩ | ⟨r, e⟩
  · dsimp only; rw [e]; exact F.mono (fun _ => bit_true) r
  · dsimp only; rw [e]; exact F.mono (fun _ => bit_false) (F.big_not.2 r)

theorem vis_bit {i} {R : Nat → Nat → Nat → Prop}
    (h : F.big fun k => (L.C k).Vis i fun x y => bit (R k x y)) :
    L.Vis F i fun x y => bit (F.big fun k => R k (x.at_ k) (y.at_ k)) := ⟨_, repr_bit h⟩

/-- Faces are computed on the lists. -/
theorem face {W j A B} (h : L.Repr F W j A B) {a : L.Point F} (ha : L.D F j a) (x : L.Point F) :
    (L.D F j x ∧ ∀ z, L.D F j z → A z a ≤ A x a) ↔
      F.big fun k => (L.C k).tables.Face j (B k) (a.at_ k) (x.at_ k) := by
  constructor
  · rintro ⟨hx, l⟩
    obtain ⟨m, hm, fm⟩ := (big_ex (L := L) (F := F) (i := j)
      (P := fun k m => ∀ z, (L.C k).D j z → B k z (a.at_ k) ≤ B k m (a.at_ k))).1
      (F.all fun k => (L.C k).exists_face j (B k) (a.at_ k))
    refine F.mono ?_ (F.and hx (F.and fm (F.and (h.2 x a hx ha) (h.2 m a hm ha))))
    rintro k ⟨hx, fm, e, e'⟩
    exact ⟨hx, fun z hz => by have := fm z hz; have := l m hm; omega⟩
  · intro f
    refine ⟨F.mono (fun _ h => h.1) f, fun z hz => F.const ?_⟩
    have hx : L.D F j x := F.mono (fun _ h => h.1) f
    refine F.mono ?_ (F.and hz (F.and f (F.and (h.2 x a hx ha) (h.2 z a hz ha))))
    rintro k ⟨hz, f, e, e'⟩
    have := f.2 _ hz; omega

theorem exists_first : ∃ p : L.Point F, F.big fun k => p.at_ k = 1 :=
  point (fun _ => 1) (i := 0) (F.all fun k => (L.C k).one_mem 0)
theorem exists_upper : ∃ w : L.Point F, F.big fun k => w.at_ k = (L.C k).n (L.d k) + 1 :=
  point _ (i := 0) (F.all fun k => (L.C k).tables.q_mem)

/-- Transfer of a request answered in the next sample. -/
theorem request {i} {P : Nat → Nat → Prop}
    (h : F.big fun k => ∃ x, (L.C k).D i x ∧ P k x) :
    ∃ x, L.D F i x ∧ F.big fun k => P k (x.at_ k) := big_ex.1 h

theorem rows' (hb : ∀ k, (L.C k).Basic) {i A B a} (h : L.Repr F (fun k => (L.C k).Vis) (i+2) A B) (ha : L.D F i a)
    (ne : ∃ x, L.D F (i+2) x ∧ ∀ z, L.D F (i+2) z → A z a ≤ A x a)
    (b : ∀ x, (L.D F (i+2) x ∧ ∀ z, L.D F (i+2) z → A z a ≤ A x a) → ¬L.lt F a x) :
    ∃ t, L.D F (i+1) t ∧
      ∀ x, L.D F (i+2) x → (L.E F t x ↔ (L.D F (i+2) x ∧ ∀ z, L.D F (i+2) z → A z a ≤ A x a)) := by
  have low : F.big fun k => ∀ x, (L.C k).D (i+2) x →
      (L.C k).tables.Face (i+2) (B k) (a.at_ k) x → ¬a.at_ k < x :=
    big_all.2 fun x _ => F.big_imp.2 fun f =>
      F.big_not.2 (b x ((face h (mono2 ha) x).2 f))
  obtain ⟨x, hx⟩ := ne
  obtain ⟨t, ht, r⟩ := request (F.mp (F.and (deep (L := L) (i+2)) (F.and ha (F.and h.1
      (F.and low ((face h (mono2 ha) x).1 hx)))))
    fun k ⟨d, ha, v, low, f⟩ =>
      (hb k).row d ha v ⟨_, f⟩ fun x hx => Nat.le_of_not_lt (low x hx.1 hx))
  exact ⟨t, ht, fun x hx => (F.big_iff.1 (big_all.1 r x hx)).trans
    (face h (mono2 ha) x).symm⟩

theorem rows {W : Nat → Nat → (Nat → Nat → Int) → Prop} {s} (hp : ∀ k, (L.C k).Tests (W k) s) {i A B a} (h : L.Repr F W (i+2) A B) (ha : L.D F i a)
    (b : ∀ x, (L.D F (i+2) x ∧ ∀ z, L.D F (i+2) z → A z a ≤ A x a) →
      ∃ c, L.D F i c ∧ ¬L.lt F c x) :
    ∃ t, L.D F (i+1) t ∧ (∀ c, L.D F i c → L.lt F c t) ∧
      ∀ x, L.D F (i+2) x → (L.E F t x ↔ (L.D F (i+2) x ∧ ∀ z, L.D F (i+2) z → A z a ≤ A x a)) := by
  have low : F.big fun k => ∀ x, (L.C k).D (i+2) x →
      (L.C k).tables.Face (i+2) (B k) (a.at_ k) x → ∃ c, (L.C k).D i c ∧ ¬c < x :=
    big_all.2 fun x _ => F.big_imp.2 fun f => by
      obtain ⟨c, hc, l⟩ := b x ((face h (mono2 ha) x).2 f)
      exact big_ex.2 ⟨c, hc, F.big_not.2 l⟩
  obtain ⟨t, ht, r⟩ := request (F.mp (F.and (deep (L := L) (i+2)) (F.and ha (F.and h.1 low)))
    fun k ⟨d, ha, v, low⟩ =>
      (hp k).row d ha v fun x hx => (low x hx.1 hx).imp fun c h => ⟨h.1, by omega⟩)
  obtain ⟨r1, r2⟩ := F.big_and.1 r
  exact ⟨t, ht, big_all.1 r1, fun x hx => (F.big_iff.1 (big_all.1 r2 x hx)).trans
    (face h (mono2 ha) x).symm⟩

theorem lt_irrefl (x : L.Point F) : ¬L.lt F x x := fun h => F.proper (F.mono (fun _ => Nat.lt_irrefl _) h)
theorem lt_trans {x y z : L.Point F} (h : L.lt F x y) (k : L.lt F y z) : L.lt F x z :=
  F.mono (fun _ h => Nat.lt_trans h.1 h.2) (F.and h k)
theorem lt_tri (x y : L.Point F) : L.lt F x y ∨ x = y ∨ L.lt F y x := by
  have := F.big_or.1 (F.all fun k => Nat.lt_trichotomy (x.at_ k) (y.at_ k))
  exact this.imp id fun h => (F.big_or.1 h).imp big_eq.1 id
theorem E_lt {t x : L.Point F} (h : L.E F t x) : L.lt F x t := F.mono (fun k h => ((L.C k).E_lt h).2) h

variable (L F) in
noncomputable def p : L.Point F := exists_first.choose
variable (L F) in
noncomputable def q : L.Point F := exists_upper.choose
theorem p_spec : F.big fun k => (L.p F).at_ k = 1 := exists_first.choose_spec
theorem q_spec : F.big fun k => (L.q F).at_ k = (L.C k).n (L.d k) + 1 := exists_upper.choose_spec
theorem p_mem : L.D F 0 (L.p F) := F.mono (fun k h => by rw [h]; exact (L.C k).one_mem 0) p_spec
theorem q_mem : L.D F 0 (L.q F) := F.mono (fun k h => by rw [h]; exact (L.C k).tables.q_mem) q_spec
theorem p_lt_q : L.lt F (L.p F) (L.q F) :=
  F.mono (fun k h => by rw [h.1, h.2]; exact (L.C k).tables.p_lt_q) (F.and p_spec q_spec)
theorem p_le {i} {x : L.Point F} (hx : L.D F i x) : ¬L.lt F x (L.p F) :=
  F.big_not.1 (F.mono (fun k h => by
    have := (L.C k).D_pos h.1; have e : (L.p F).at_ k = 1 := h.2; omega) (F.and hx p_spec))

variable (L F) in
noncomputable def rule (hb : ∀ k, (L.C k).Basic) (n : Nat) : Rule (L.Point F) where
  lt := L.lt F
  irrefl := lt_irrefl
  trans := lt_trans
  tri := lt_tri
  d := n
  D := L.D F
  mono := mono
  p := L.p F
  q := L.q F
  p_mem := p_mem
  q_mem := q_mem
  p_lt_q := p_lt_q
  p_le := p_le
  Vis := L.Vis F
  ext := fun e ⟨B, v, h⟩ => ⟨B, v, fun x y hx hy => e x y hx hy ▸ h x y hx hy⟩
  const {i} c _ := ⟨fun _ _ _ => c, F.mono (fun _ => .const c) (deep i), fun _ _ _ _ => F.all fun _ => rfl⟩
  add := fun ⟨B, v, h⟩ ⟨B', v', h'⟩ => ⟨fun k x y => B k x y + B' k x y,
    F.mono (fun _ h => .add h.1 h.2) (F.and v v'), fun x y hx hy =>
      F.mono (fun _ h => by dsimp only; rw [h.1, h.2]) (F.and (h x y hx hy) (h' x y hx hy))⟩
  smul := fun c ⟨B, v, h⟩ => ⟨fun k x y => c * B k x y, F.mono (fun _ h => .smul c h) v,
    fun x y hx hy => F.mono (fun _ h => by dsimp only; rw [h]) (h x y hx hy)⟩
  vis_lt {i} _ := vis_bit (F.mono (fun _ => .lt) (deep i))
  vis_gt {i} _ := vis_bit (F.mono (fun _ => .gt) (deep i))
  prod := by
    rintro i A A' S _ ⟨B, v, h⟩ ⟨B', v', h'⟩ sp
    let Q k (S : Nat → Nat → Int) := (L.C k).Vis i S ∧ ∀ x y,
      (∃ z, (L.C k).D (i+1) z ∧ S x y = B k x z + B' k z y) ∧
        ∀ z, (L.C k).D (i+1) z → S x y ≤ B k x z + B' k z y
    let P k := if q : ∃ S, Q k S then q.choose else fun _ _ => 0
    have hP : F.big fun k => Q k (P k) := F.mono (fun k h => by
      have q : ∃ S, Q k S := (L.C k).exists_prod h.1 h.2.1 h.2.2
      have e : P k = q.choose := dite_eq_left q
      rw [e]; exact q.choose_spec) (F.and (deep (i+1)) (F.and v v'))
    refine ⟨P, F.mono (fun _ h => h.1) hP, fun x y hx hy => ?_⟩
    obtain ⟨⟨z, hz, e⟩, l⟩ := sp x y hx hy
    obtain ⟨m, hm, em⟩ := big_ex.1 (F.mono (fun k h => (h.2 (x.at_ k) (y.at_ k)).1) hP)
    have := l m hm
    refine F.mono ?_ (F.and hP (F.and em (F.and hz (F.and (F.and (h x z (mono hx) hz) (h' z y hz (mono hy)))
      (F.and (h x m (mono hx) hm) (h' m y hm (mono hy)))))))
    rintro k ⟨q, em, hz, ⟨a, b⟩, c, d⟩
    have := (q.2 (x.at_ k) (y.at_ k)).2 _ hz
    omega
  E := L.E F
  E_lt := E_lt
  vis_E {i} _ := by
    have v := F.mono (fun k h => (L.C k).incidence.vis_E (i := i) h) (deep (L := L) (F := F) (i+5))
    exact ⟨vis_bit (F.mono (fun _ h => h.1) v), vis_bit (F.mono (fun _ h => h.2) v)⟩
  first := by
    rintro i A a _ ha ⟨⟨B, h⟩, _⟩ ⟨x, hx⟩
    have fx := (face h (mono2 ha) x).1 hx
    obtain ⟨m, hm, r⟩ := request (F.mp (F.and (deep (L := L) (i+2)) (F.and ha (F.and h.1 fx)))
      fun k ⟨d, ha, v, f⟩ => (hb k).first d ha v ⟨_, f⟩)
    obtain ⟨r1, r2⟩ := F.big_and.1 r
    exact ⟨m, hm, (face h (mono2 ha) m).2 r1, fun x hx => F.big_not.1 (F.mono (fun k h => by
      have := h.1 _ h.2; omega) (F.and r2 ((face h (mono2 ha) x).1 hx)))⟩
  row := by
    rintro i A a _ ha ⟨⟨B, h⟩, _⟩ ne b
    exact rows' hb h ha ne b

/-- Certificates pass to the lists. -/
theorem certificate {W i j A B c} (h : L.Repr F W (i+1) A B) (hc : L.D F (i+1) c)
    (cert : Certificate (L.lt F) (L.E F) (fun k => L.D F j k ∧ ¬L.lt F c k)
      (fun t => L.D F i t ∧ L.D F (i+1) t ∧ ∀ z, L.D F (i+1) z → A z c ≤ A t c)) :
    F.big fun k => Certificate (· < ·) (L.C k).E
      (fun x => (L.C k).D j x ∧ ¬c.at_ k < x)
      (fun t => (L.C k).D i t ∧ (L.C k).tables.Face (i+1) (B k) (c.at_ k) t) := by
  obtain ⟨z, y, zi, hz, hy, edge, split, h0, nest⟩ := cert
  have fc := face h hc
  have a1 : F.big fun k => ∀ i j, (z i).at_ k = (z j).at_ k → i = j :=
    F.big_fin.2 fun i => F.big_fin.2 fun j => F.big_imp.2 fun e =>
      F.all fun _ => zi i j (big_eq.1 e)
  have a2 : F.big fun k => ∀ i, (L.C k).D j ((z i).at_ k) ∧ ¬c.at_ k < (z i).at_ k :=
    F.big_fin.2 fun i => F.and (hz i).1 (F.big_not.2 (hz i).2)
  have a3 := F.big_fin.2 fun i => F.and (hy i).1 ((fc _).1 (hy i).2)
  have a4 : F.big fun k => ∀ i, ∀ x, (L.C k).D j x → ¬c.at_ k < x →
      ((L.C k).E ((y i).at_ k) x ↔ x = (z i).at_ k ∨ x = (z (i+1)).at_ k) :=
    F.big_fin.2 fun i => big_all.2 fun x hx => F.big_imp.2 fun l => F.big_iff.2 <|
      (edge i x ⟨hx, F.big_not.1 l⟩).trans
        ((or_congr big_eq.symm big_eq.symm).trans F.big_or.symm)
  have a5 : F.big fun k => ∀ t, (L.C k).D i t → (L.C k).tables.Face (i+1) (B k) (c.at_ k) t →
      (∃ i, t = (y i).at_ k) ∨ ∀ i, ¬(L.C k).E t ((z i).at_ k) :=
    big_all.2 fun t ht => F.big_imp.2 fun f => F.big_or.2 <|
      (split t ⟨ht, (fc t).2 f⟩).imp (fun ⟨i, e⟩ => F.big_fin_ex.2 ⟨i, big_eq.2 e⟩)
        fun n => F.big_fin.2 fun i => F.big_not.2 (n i)
  have a6 : F.big fun k => ∀ t, (L.C k).D i t → ∀ t', (L.C k).D i t' →
      (L.C k).tables.Face (i+1) (B k) (c.at_ k) t → (L.C k).tables.Face (i+1) (B k) (c.at_ k) t' →
      (∀ i, ¬(L.C k).E t ((z i).at_ k)) → (∀ i, ¬(L.C k).E t' ((z i).at_ k)) → t ≠ t' →
      (∃ x, (L.C k).D j x ∧ ¬c.at_ k < x ∧ ¬h0.at_ k < x ∧ ¬((L.C k).E t x ↔ (L.C k).E t' x)) ∧
        ((∀ x, (L.C k).D j x → ¬c.at_ k < x → ¬h0.at_ k < x → (L.C k).E t x → (L.C k).E t' x) ∨
          ∀ x, (L.C k).D j x → ¬c.at_ k < x → ¬h0.at_ k < x → (L.C k).E t' x → (L.C k).E t x) := by
    refine big_all.2 fun t ht => big_all.2 fun t' ht' => F.big_imp.2 fun f => F.big_imp.2 fun f' =>
      F.big_imp.2 fun n => F.big_imp.2 fun n' => F.big_imp.2 fun ne => F.big_and.2 ?_
    obtain ⟨⟨x, ⟨hx, l⟩, l', d⟩, o⟩ := nest t t' ⟨ht, (fc t).2 f⟩ ⟨ht', (fc t').2 f'⟩
      (fun i => F.big_not.1 (F.big_fin.1 n i)) (fun i => F.big_not.1 (F.big_fin.1 n' i))
      fun e => F.big_not.1 ne (big_eq.2 e)
    refine ⟨big_ex.2 ⟨x, hx, F.and (F.big_not.2 l) (F.and (F.big_not.2 l')
      (F.big_not.2 fun e => d (F.big_iff.1 e)))⟩, F.big_or.2 (o.imp (fun o => ?_) fun o => ?_)⟩ <;>
    exact big_all.2 fun x hx => F.big_imp.2 fun l => F.big_imp.2 fun l' => F.big_imp.2
      (o x ⟨hx, F.big_not.1 l⟩ (F.big_not.1 l'))
  refine F.mono ?_ (F.and a1 (F.and a2 (F.and a3 (F.and a4 (F.and a5 a6)))))
  rintro k ⟨a1, a2, a3, a4, a5, a6⟩
  refine ⟨fun i => (z i).at_ k, fun i => (y i).at_ k, a1, a2, a3, fun i x hx => a4 i x hx.1 hx.2,
    fun t ht => a5 t ht.1 ht.2, h0.at_ k, fun t t' ht ht' n n' ne => ?_⟩
  obtain ⟨⟨x, hx, l, r⟩, o⟩ := a6 t ht.1 t' ht'.1 ht.2 ht'.2 n n' ne
  exact ⟨⟨x, ⟨hx, l⟩, r⟩, o.imp (fun o x hx => o x hx.1 hx.2) (fun o x hx => o x hx.1 hx.2)⟩

variable (L F) in
/-- The ultraproduct with its standard stages. -/
noncomputable def base (hb : ∀ k, (L.C k).Basic) : Chain (L.Point F) where
  at_ := L.rule F hb
  depth _ := rfl
  lt := L.lt F
  E := L.E F
  D := L.D F
  Vis := L.Vis F
  lt_eq _ := rfl
  E_eq _ := rfl
  D_eq _ := rfl
  Vis_eq _ := rfl
  cover x := x.2

theorem limit : ∃ w z, L.lt F z w ∧ ∀ x, L.lt F x w → ∃ y, L.lt F x y ∧ L.lt F y w := by
    obtain ⟨w, hw⟩ := exists_upper (L := L) (F := F)
    obtain ⟨z, hz⟩ := exists_first (L := L) (F := F)
    refine ⟨w, z, F.mono (fun k h => by rw [h.1, h.2]; exact (L.C k).tables.p_lt_q) (F.and hz hw),
      fun x hx => ?_⟩
    obtain ⟨i, hi⟩ := x.2
    have hi : L.D F i x := hi
    have key : F.big fun k => (L.C k).D (i+1) (x.at_ k + 1) ∧ x.at_ k + 1 < w.at_ k := by
      refine F.mono ?_ (F.and hw (F.and hx (F.and hi (deep (L := L) (i+1)))))
      rintro k ⟨e, l, m, d⟩
      rw [e] at l ⊢
      have g := (L.C k).grow (i := i) d
      have g' := (L.C k).n_mono d (Nat.le_refl _)
      have e1 : min i (L.d k) = i := by omega
      have e2 : min (i+1) (L.d k) = i+1 := by omega
      unfold Choice.D at m ⊢
      rw [e1] at m; rw [e2]
      rcases m with m | m
      · exact ⟨.inl (by omega), by omega⟩
      · have := ((L.C k).up m).1; omega
    obtain ⟨k1, k2⟩ := F.big_and.1 key
    obtain ⟨y, hy⟩ := point _ k1
    exact ⟨y, F.mono (fun k h => by omega) hy, F.mono (fun k h => by omega) (F.and hy k2)⟩

theorem tops (i : Nat) : ∃ c, L.D F i c ∧ ∀ x, L.D F i x → ¬L.lt F c x := by
  obtain ⟨c, hc, h⟩ := request (L := L) (F := F) (F.all fun k => (L.C k).exists_top i)
  exact ⟨c, hc, fun x hx => F.big_not.1 (F.mono (fun k h => by
    have := h.1 _ h.2; omega) (F.and h hx))⟩

theorem empties {W : Nat → Nat → (Nat → Nat → Int) → Prop} {s} (hp : ∀ k, (L.C k).Tests (W k) s) (i : Nat) : ∃ t, L.D F (i+1) t ∧
    (∀ c, L.D F i c → L.lt F c t) ∧ ∀ x, L.D F (i+2) x → ¬L.E F t x := by
  obtain ⟨t, ht, r⟩ := request (F.mono (fun k h => (hp k).empty h)
    (deep (L := L) (F := F) (i+2)))
  obtain ⟨r1, r2⟩ := F.big_and.1 r
  exact ⟨t, ht, big_all.1 r1, fun x hx => F.big_not.1 (big_all.1 r2 x hx)⟩

/-- Transfer of clause (b). -/
theorem six {W : Nat → Nat → (Nat → Nat → Int) → Prop} {s} (hp : ∀ k, (L.C k).Tests (W k) s) {i A B c} (hc : L.D F i c)
    (tc : ∀ x, L.D F i x → ¬L.lt F c x) (h : L.Repr F W (i+2) A B)
    (ab : ∀ x, (L.D F (i+2) x ∧ ∀ z, L.D F (i+2) z → A z c ≤ A x c) → L.lt F c x)
    (cert : Certificate (L.lt F) (L.E F) (fun k => L.D F (i+2+s) k ∧ ¬L.lt F c k)
      (fun t => L.D F (i+1) t ∧ L.D F (i+2) t ∧ ∀ z, L.D F (i+2) z → A z c ≤ A t c)) (x : L.Point F)
    (hx : L.D F (i+2) x ∧ ∀ z, L.D F (i+2) z → A z c ≤ A x c) :
    ∃ g, L.D F (i+1) g ∧ ¬L.lt F g x := by
  have fc := face h (mono2 hc)
  have tc' : F.big fun k => ∀ x, (L.C k).D i x → ¬c.at_ k < x :=
    big_all.2 fun x hx => F.big_not.2 (tc x hx)
  have ab' : F.big fun k => ∀ x, (L.C k).D (i+2) x →
      (L.C k).tables.Face (i+2) (B k) (c.at_ k) x → c.at_ k < x :=
    big_all.2 fun x _ => F.big_imp.2 fun f => ab x ((fc x).2 f)
  obtain ⟨g, hg, l⟩ := request (F.mp (F.and (deep (L := L) (i+2)) (F.and hc (F.and tc'
    (F.and h.1 (F.and ab' (F.and (certificate h (mono2 hc) cert) ((fc x).1 hx)))))))
    fun k ⟨d, hc, tc, v, ab, cert, f⟩ =>
      (hp k).certified d hc tc v (fun x hx => ab x hx.1 hx) cert _ f)
  exact ⟨g, hg, F.big_not.1 l⟩

variable (L F) in
/-- **Compactness.** Lists passing the clauses give a chain satisfying them. -/
noncomputable def chain {s} (hp : ∀ k, (L.C k).Passes s) : ClauseChain (L.Point F) s where
  toChain := L.base F fun k => (hp k).basic
  limit := limit
  top := tops
  late := fun ha ⟨⟨_, h⟩, _⟩ b => rows (W := fun k => (L.C k).Vis) hp h ha b
  empty := empties (W := fun k => (L.C k).Vis) hp
  six := fun hc tc ⟨⟨_, h⟩, _⟩ ab cert => six (W := fun k => (L.C k).Vis) hp hc tc h ab cert

variable (L F) in
/-- Compactness for the diameter-edge condition. -/
noncomputable def edgeChain (hb : ∀ k, (L.C k).Basic) {r s} (hp : ∀ k, (L.C k).EdgeCert r s) : EdgeChain (L.Point F) r s where
  toChain := L.base F hb
  limit := limit
  edge := by
    rintro i A b hb ⟨⟨B, h⟩, _⟩ ⟨x, hx⟩ ⟨hYb, h0, lb, nest⟩
    have fc := face h (mono2 hb)
    have a1 : F.big fun k => ∀ t, (L.C k).D (i+r) t →
        (L.C k).tables.Face (i+2) (B k) (b.at_ k) t → (L.C k).E t (b.at_ k) :=
      big_all.2 fun t ht => F.big_imp.2 fun f => hYb t ⟨ht, (fc t).2 f⟩
    have a2 : F.big fun k => ∀ t, (L.C k).D (i+r) t → ∀ t', (L.C k).D (i+r) t' →
        (L.C k).tables.Face (i+2) (B k) (b.at_ k) t →
        (L.C k).tables.Face (i+2) (B k) (b.at_ k) t' → t ≠ t' →
        (∃ x, (L.C k).D (i+r+1+s) x ∧ ¬h0.at_ k < x ∧ ¬((L.C k).E t x ↔ (L.C k).E t' x)) ∧
          ((∀ x, (L.C k).D (i+r+1+s) x → ¬h0.at_ k < x → (L.C k).E t x → (L.C k).E t' x) ∨
            ∀ x, (L.C k).D (i+r+1+s) x → ¬h0.at_ k < x → (L.C k).E t' x → (L.C k).E t x) := by
      refine big_all.2 fun t ht => big_all.2 fun t' ht' => F.big_imp.2 fun f => F.big_imp.2 fun f' =>
        F.big_imp.2 fun ne => F.big_and.2 ?_
      obtain ⟨⟨x, hx, l, d⟩, o⟩ := nest t t' ⟨ht, (fc t).2 f⟩ ⟨ht', (fc t').2 f'⟩
        fun e => F.big_not.1 ne (big_eq.2 e)
      refine ⟨big_ex.2 ⟨x, hx, F.and (F.big_not.2 l) (F.big_not.2 fun e => d (F.big_iff.1 e))⟩,
        F.big_or.2 (o.imp (fun o => ?_) fun o => ?_)⟩ <;>
      exact big_all.2 fun x hx => F.big_imp.2 fun l => F.big_imp.2 (o x hx (F.big_not.1 l))
    obtain ⟨g, hg, l⟩ := request (F.mp (F.and (deep (L := L) (i+2)) (F.and hb (F.and h.1
        (F.and ((fc x).1 hx) (F.and a1 (F.and lb a2))))))
      fun k ⟨d, hb, v, f, a1, lb, a2⟩ => hp k d hb v ⟨_, f⟩ ⟨fun t ht => a1 t ht.1 ht.2, h0.at_ k, lb,
        fun t t' ht ht' ne => a2 t ht.1 t' ht'.1 ht.2 ht'.2 ne⟩)
    exact ⟨g, hg, fun x hx => F.mono (fun k h => h.1 _ h.2) (F.and l ((fc x).1 hx))⟩

end Lists
end Samples
