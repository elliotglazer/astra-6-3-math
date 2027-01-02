import Lists
import Clauses

/-! Samples of labels of any type, and their ultraproducts. The tables are given
separately, so that the rules with mixed products and with squares can both use
this. The argument is that of `Lists`. -/

open Classical

namespace Samples

/-- Ordered labels with rows and nested samples `D 0, ..., D d`. -/
structure Level (U : Type u) where
  lt : U → U → Prop
  irrefl : ∀ x, ¬lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  tri : ∀ x y, lt x y ∨ x = y ∨ lt y x
  d : Nat
  D : Nat → U → Prop
  mono : ∀ {i x}, D i x → D (i+1) x
  p : U
  q : U
  p_mem : D 0 p
  q_mem : D 0 q
  p_lt_q : lt p q
  p_le : ∀ {i x}, D i x → ¬lt x p
  E : U → U → Prop
  E_lt : ∀ {t x}, E t x → lt x t
  top : ∀ i, ∃ c, D i c ∧ ∀ x, D i x → ¬lt c x
  next : ∀ {i x}, i < d → D i x → lt x q → ∃ y, D (i+1) y ∧ lt x y ∧ lt y q

namespace Level
variable {U : Type u} (S : Level U)
/-- The labels of sample `j` where column `a` is greatest. -/
def Face (j : Nat) (A : U → U → Int) (a x : U) : Prop := S.D j x ∧ ∀ z, S.D j z → A z a ≤ A x a
theorem mono_le {i j x} (h : i ≤ j) (hx : S.D i x) : S.D j x := by
  induction h with
  | refl => exact hx
  | step _ ih => exact S.mono ih
end Level

/-- Integer tables with standard bounds, first occurrence, and rows for faces
within the anchor. -/
structure LevelTables {U : Type u} (S : Level U) where
  Vis : Nat → (U → U → Int) → Prop
  bounded : ∀ {i A}, Vis i A → ∃ L : Nat, ∀ x y, S.D i x → S.D i y → -(L:Int) ≤ A x y ∧ A x y ≤ L
  first : ∀ {i A a}, i + 2 ≤ S.d → S.D i a → Vis (i+2) A →
    ∃ m, S.D (i+1) m ∧ S.Face (i+2) A a m ∧ ∀ x, S.Face (i+2) A a x → ¬S.lt x m
  row : ∀ {i A a}, i + 2 ≤ S.d → S.D i a → Vis (i+2) A →
    (∀ x, S.Face (i+2) A a x → ¬S.lt a x) →
    ∃ t, S.D (i+1) t ∧ ∀ x, S.D (i+2) x → (S.E t x ↔ S.Face (i+2) A a x)

/-- The six-vertex clauses on integer tables. Clause (b) is needed only for
certified faces. -/
structure LevelTables.Six {U : Type u} {S : Level U} (T : LevelTables S) (s : Nat) : Prop where
  late : ∀ {i A a}, i + 2 ≤ S.d → S.D i a → T.Vis (i+2) A →
    (∀ x, S.Face (i+2) A a x → ∃ c, S.D i c ∧ ¬S.lt c x) →
    ∃ t, S.D (i+1) t ∧ (∀ c, S.D i c → S.lt c t) ∧
      ∀ x, S.D (i+2) x → (S.E t x ↔ S.Face (i+2) A a x)
  empty : ∀ {i}, i + 2 ≤ S.d → ∃ t, S.D (i+1) t ∧ (∀ c, S.D i c → S.lt c t) ∧ ∀ x, S.D (i+2) x → ¬S.E t x
  six : ∀ {i A c}, i + 2 ≤ S.d → S.D i c → (∀ x, S.D i x → ¬S.lt c x) → T.Vis (i+2) A →
    (∀ x, S.Face (i+2) A c x → S.lt c x) →
    Certificate S.lt S.E (fun k => S.D (i+2+s) k ∧ ¬S.lt c k) (fun t => S.D (i+1) t ∧ S.Face (i+2) A c t) →
    ∀ x, S.Face (i+2) A c x → ∃ g, S.D (i+1) g ∧ ¬S.lt g x

theorem LevelTables.exists_face {U : Type u} {S : Level U} (T : LevelTables S) {i A a} (ha : S.D i a) (hA : T.Vis i A) :
    ∃ m, S.Face i A a m := by
  obtain ⟨L, hL⟩ := T.bounded hA
  obtain ⟨x, hx, l⟩ := exists_min (S.D i) (fun x => (L:Int) - A x a)
    ⟨S.p, S.mono_le (Nat.zero_le _) S.p_mem⟩ fun x hx => by have := hL x a hx ha; omega
  exact ⟨x, hx, fun z hz => by have := l z hz; omega⟩

/-- Levels of unbounded length on one type of labels. -/
structure Levels (U : Type u) where
  S : Nat → Level U
  long : ∀ k, k ≤ (S k).d

namespace Levels
variable {U : Type u} (L : Levels U) (F : Ultra)

def eqv (U : Type u) (F : Ultra) : Setoid (Nat → U) where
  r f g := F.big fun k => f k = g k
  iseqv := ⟨fun _ => F.all fun _ => rfl, F.mono fun _ => Eq.symm,
    fun h k => F.mono (fun _ h => h.1.trans h.2) (F.and h k)⟩

/-- A representative of a class. -/
noncomputable def rep (q : Quotient (eqv U F)) : Nat → U := (Quotient.exists_rep q).choose
theorem rep_eq (q : Quotient (eqv U F)) : Quotient.mk _ (rep F q) = q := (Quotient.exists_rep q).choose_spec

/-- Classes of choice functions with values in one standard sample. -/
abbrev Point := {q : Quotient (eqv U F) // ∃ i, F.big fun k => (L.S k).D i (rep F q k)}

variable {L F}
noncomputable def Point.at_ (x : L.Point F) : Nat → U := rep F x.1

variable (L F)
def D (i : Nat) (x : L.Point F) : Prop := F.big fun k => (L.S k).D i (x.at_ k)
def lt (x y : L.Point F) : Prop := F.big fun k => (L.S k).lt (x.at_ k) (y.at_ k)
def E (t x : L.Point F) : Prop := F.big fun k => (L.S k).E (t.at_ k) (x.at_ k)
variable {L F}

theorem point (f : Nat → U) {i} (h : F.big fun k => (L.S k).D i (f k)) :
    ∃ x : L.Point F, F.big fun k => x.at_ k = f k := by
  have e : F.big fun k => rep F (Quotient.mk (eqv U F) f) k = f k :=
    Quotient.exact (rep_eq F (Quotient.mk (eqv U F) f))
  exact ⟨⟨_, i, F.mono (fun k h => by
    have := h.1; rw [← h.2] at this; exact this) (F.and h e)⟩, e⟩

theorem big_eq {x y : L.Point F} : (F.big fun k => x.at_ k = y.at_ k) ↔ x = y := by
  refine ⟨fun h => Subtype.ext ?_, fun h => h ▸ F.all fun _ => rfl⟩
  rw [← rep_eq F x.1, ← rep_eq F y.1]
  exact Quotient.sound (s := eqv U F) h

theorem big_ex {i} {P : Nat → U → Prop} :
    (F.big fun k => ∃ x, (L.S k).D i x ∧ P k x) ↔ ∃ x, L.D F i x ∧ F.big fun k => P k (x.at_ k) := by
  constructor
  · intro h
    let f k := if h : ∃ x, (L.S k).D i x ∧ P k x then h.choose else (L.S k).p
    have hf : F.big fun k => (L.S k).D i (f k) ∧ P k (f k) := F.mono (fun k h => by
      have e : f k = h.choose := dite_eq_left h
      rw [e]; exact h.choose_spec) h
    obtain ⟨x, hx⟩ := point f (F.big_and.1 hf).1
    have := F.mono (fun k h => (by rw [h.2]; exact h.1 : (L.S k).D i (x.at_ k) ∧ P k (x.at_ k)))
      (F.and hf hx)
    exact ⟨x, F.big_and.1 this⟩
  · rintro ⟨x, a, b⟩
    exact F.mono (fun k h => ⟨x.at_ k, h⟩) (F.and a b)

theorem big_all {i} {P : Nat → U → Prop} :
    (F.big fun k => ∀ x, (L.S k).D i x → P k x) ↔ ∀ x, L.D F i x → F.big fun k => P k (x.at_ k) := by
  constructor
  · exact fun h x hx => F.mono (fun k h => h.1 _ h.2) (F.and h hx)
  · intro h
    refine Classical.byContradiction fun n => ?_
    obtain ⟨x, hx, k⟩ := (big_ex (P := fun k x => ¬P k x)).1 (F.mono (fun k h => by
      obtain ⟨x, h⟩ := Classical.not_forall.mp h
      exact ⟨x, Classical.not_imp.mp h⟩) (F.big_not.2 n))
    exact F.big_not.1 k (h x hx)

theorem deep (i : Nat) : F.big fun k => i ≤ (L.S k).d :=
  F.mono (fun k h => Nat.le_trans h (L.long k)) (F.tail i)

/-- A table with standard values, given by visible tables on the stages. -/
def Repr {L : Levels U} (T : ∀ k, LevelTables (L.S k)) (F : Ultra) (i : Nat) (A : L.Point F → L.Point F → Int) (B : Nat → U → U → Int) : Prop :=
  (F.big fun k => (T k).Vis i (B k)) ∧
    ∀ x y, L.D F i x → L.D F i y → F.big fun k => B k (x.at_ k) (y.at_ k) = A x y
def Vis {L : Levels U} (T : ∀ k, LevelTables (L.S k)) (F : Ultra) (i : Nat) (A : L.Point F → L.Point F → Int) : Prop := ∃ B, Repr T F i A B

variable {T : ∀ k, LevelTables (L.S k)}

theorem mono {i} {x : L.Point F} (h : L.D F i x) : L.D F (i+1) x :=
  F.mono (fun k => (L.S k).mono) h
theorem mono2 {i} {x : L.Point F} (h : L.D F i x) : L.D F (i+2) x := mono (mono h)

/-- Relations defined pointwise from visible bits are visible. -/
theorem repr_bit {i} {R : Nat → U → U → Prop} (h : F.big fun k => (T k).Vis i fun x y => bit (R k x y)) :
    Repr T F i (fun x y => bit (F.big fun k => R k (x.at_ k) (y.at_ k))) fun k x y => bit (R k x y) := by
  refine ⟨h, fun x y _ _ => ?_⟩
  rcases bit_cases (F.big fun k => R k (x.at_ k) (y.at_ k)) with ⟨r, e⟩ | ⟨r, e⟩
  · dsimp only; rw [e]; exact F.mono (fun _ => bit_true) r
  · dsimp only; rw [e]; exact F.mono (fun _ => bit_false) (F.big_not.2 r)

theorem vis_bit {i} {R : Nat → U → U → Prop}
    (h : F.big fun k => (T k).Vis i fun x y => bit (R k x y)) :
    Vis T F i fun x y => bit (F.big fun k => R k (x.at_ k) (y.at_ k)) := ⟨_, repr_bit h⟩

/-- Faces are computed on the lists. -/
theorem face {j A B} (h : Repr T F j A B) {a : L.Point F} (ha : L.D F j a) (x : L.Point F) :
    (L.D F j x ∧ ∀ z, L.D F j z → A z a ≤ A x a) ↔
      F.big fun k => (L.S k).Face j (B k) (a.at_ k) (x.at_ k) := by
  constructor
  · rintro ⟨hx, l⟩
    obtain ⟨m, hm, fm⟩ := (big_ex (L := L) (F := F) (i := j)
      (P := fun k m => ∀ z, (L.S k).D j z → B k z (a.at_ k) ≤ B k m (a.at_ k))).1
      (F.mono (fun k h => ((T k).exists_face h.1 h.2).imp fun m f => f) (F.and ha h.1))
    refine F.mono ?_ (F.and hx (F.and fm (F.and (h.2 x a hx ha) (h.2 m a hm ha))))
    rintro k ⟨hx, fm, e, e'⟩
    exact ⟨hx, fun z hz => by have := fm z hz; have := l m hm; omega⟩
  · intro f
    refine ⟨F.mono (fun _ h => h.1) f, fun z hz => F.const ?_⟩
    have hx : L.D F j x := F.mono (fun _ h => h.1) f
    refine F.mono ?_ (F.and hz (F.and f (F.and (h.2 x a hx ha) (h.2 z a hz ha))))
    rintro k ⟨hz, f, e, e'⟩
    have := f.2 _ hz; omega

theorem exists_first : ∃ p : L.Point F, F.big fun k => p.at_ k = (L.S k).p :=
  point _ (i := 0) (F.all fun k => (L.S k).p_mem)
theorem exists_upper : ∃ w : L.Point F, F.big fun k => w.at_ k = (L.S k).q :=
  point _ (i := 0) (F.all fun k => (L.S k).q_mem)

/-- Transfer of a request answered in the next sample. -/
theorem request {i} {P : Nat → U → Prop}
    (h : F.big fun k => ∃ x, (L.S k).D i x ∧ P k x) :
    ∃ x, L.D F i x ∧ F.big fun k => P k (x.at_ k) := big_ex.1 h

/-- Rows for faces within the anchor. -/
theorem row {i A B a} (h : Repr T F (i+2) A B) (ha : L.D F i a)
    (b : ∀ x, (L.D F (i+2) x ∧ ∀ z, L.D F (i+2) z → A z a ≤ A x a) → ¬L.lt F a x) :
    ∃ t, L.D F (i+1) t ∧
      ∀ x, L.D F (i+2) x → (L.E F t x ↔ (L.D F (i+2) x ∧ ∀ z, L.D F (i+2) z → A z a ≤ A x a)) := by
  have low : F.big fun k => ∀ x, (L.S k).D (i+2) x →
      (L.S k).Face (i+2) (B k) (a.at_ k) x → ¬(L.S k).lt (a.at_ k) x :=
    big_all.2 fun x _ => F.big_imp.2 fun f => F.big_not.2 (b x ((face h (mono2 ha) x).2 f))
  obtain ⟨t, ht, r⟩ := request (F.mp (F.and (deep (L := L) (i+2)) (F.and ha (F.and h.1 low)))
    fun k ⟨d, ha, v, low⟩ => (T k).row d ha v fun x hx => low x hx.1 hx)
  exact ⟨t, ht, fun x hx => (F.big_iff.1 (big_all.1 r x hx)).trans (face h (mono2 ha) x).symm⟩

theorem rows {s : Nat} (six : ∀ k, (T k).Six s) {i A B a} (h : Repr T F (i+2) A B) (ha : L.D F i a)
    (b : ∀ x, (L.D F (i+2) x ∧ ∀ z, L.D F (i+2) z → A z a ≤ A x a) → ∃ c, L.D F i c ∧ ¬L.lt F c x) :
    ∃ t, L.D F (i+1) t ∧ (∀ c, L.D F i c → L.lt F c t) ∧
      ∀ x, L.D F (i+2) x → (L.E F t x ↔ (L.D F (i+2) x ∧ ∀ z, L.D F (i+2) z → A z a ≤ A x a)) := by
  have low : F.big fun k => ∀ x, (L.S k).D (i+2) x →
      (L.S k).Face (i+2) (B k) (a.at_ k) x → ∃ c, (L.S k).D i c ∧ ¬(L.S k).lt c x :=
    big_all.2 fun x _ => F.big_imp.2 fun f => by
      obtain ⟨c, hc, l⟩ := b x ((face h (mono2 ha) x).2 f)
      exact big_ex.2 ⟨c, hc, F.big_not.2 l⟩
  obtain ⟨t, ht, r⟩ := request (F.mp (F.and (deep (L := L) (i+2)) (F.and ha (F.and h.1 low)))
    fun k ⟨d, ha, v, low⟩ => (six k).late d ha v fun x hx => low x hx.1 hx)
  obtain ⟨r1, r2⟩ := F.big_and.1 r
  exact ⟨t, ht, big_all.1 r1, fun x hx => (F.big_iff.1 (big_all.1 r2 x hx)).trans
    (face h (mono2 ha) x).symm⟩

theorem lt_irrefl (x : L.Point F) : ¬L.lt F x x := fun h => F.proper (F.mono (fun k => (L.S k).irrefl _) h)
theorem lt_trans {x y z : L.Point F} (h : L.lt F x y) (k : L.lt F y z) : L.lt F x z :=
  F.mono (fun k h => (L.S k).trans h.1 h.2) (F.and h k)
theorem lt_tri (x y : L.Point F) : L.lt F x y ∨ x = y ∨ L.lt F y x := by
  have := F.big_or.1 (F.all fun k => (L.S k).tri (x.at_ k) (y.at_ k))
  exact this.imp id fun h => (F.big_or.1 h).imp big_eq.1 id
theorem E_lt {t x : L.Point F} (h : L.E F t x) : L.lt F x t := F.mono (fun k h => (L.S k).E_lt h) h

variable (L F) in
noncomputable def p : L.Point F := exists_first.choose
variable (L F) in
noncomputable def q : L.Point F := exists_upper.choose
theorem p_spec : F.big fun k => (L.p F).at_ k = (L.S k).p := exists_first.choose_spec
theorem q_spec : F.big fun k => (L.q F).at_ k = (L.S k).q := exists_upper.choose_spec
theorem p_mem : L.D F 0 (L.p F) := F.mono (fun k h => by rw [h]; exact (L.S k).p_mem) p_spec
theorem q_mem : L.D F 0 (L.q F) := F.mono (fun k h => by rw [h]; exact (L.S k).q_mem) q_spec
theorem p_lt_q : L.lt F (L.p F) (L.q F) :=
  F.mono (fun k h => by rw [h.1, h.2]; exact (L.S k).p_lt_q) (F.and p_spec q_spec)
theorem p_le {i} {x : L.Point F} (hx : L.D F i x) : ¬L.lt F x (L.p F) :=
  F.big_not.1 (F.mono (fun k h => by rw [h.2]; exact (L.S k).p_le h.1) (F.and hx p_spec))

/-- Certificates pass to the lists. -/
theorem certificate {i j A B c} (h : Repr T F (i+1) A B) (hc : L.D F (i+1) c)
    (cert : Certificate (L.lt F) (L.E F) (fun k => L.D F j k ∧ ¬L.lt F c k)
      (fun t => L.D F i t ∧ L.D F (i+1) t ∧ ∀ z, L.D F (i+1) z → A z c ≤ A t c)) :
    F.big fun k => Certificate (L.S k).lt (L.S k).E
      (fun x => (L.S k).D j x ∧ ¬(L.S k).lt (c.at_ k) x)
      (fun t => (L.S k).D i t ∧ (L.S k).Face (i+1) (B k) (c.at_ k) t) := by
  obtain ⟨z, y, zi, hz, hy, edge, split, h0, nest⟩ := cert
  have fc := face h hc
  have a1 : F.big fun k => ∀ i j, (z i).at_ k = (z j).at_ k → i = j :=
    F.big_fin.2 fun i => F.big_fin.2 fun j => F.big_imp.2 fun e =>
      F.all fun _ => zi i j (big_eq.1 e)
  have a2 : F.big fun k => ∀ i, (L.S k).D j ((z i).at_ k) ∧ ¬(L.S k).lt (c.at_ k) ((z i).at_ k) :=
    F.big_fin.2 fun i => F.and (hz i).1 (F.big_not.2 (hz i).2)
  have a3 := F.big_fin.2 fun i => F.and (hy i).1 ((fc _).1 (hy i).2)
  have a4 : F.big fun k => ∀ i, ∀ x, (L.S k).D j x → ¬(L.S k).lt (c.at_ k) x →
      ((L.S k).E ((y i).at_ k) x ↔ x = (z i).at_ k ∨ x = (z (i+1)).at_ k) :=
    F.big_fin.2 fun i => big_all.2 fun x hx => F.big_imp.2 fun l => F.big_iff.2 <|
      (edge i x ⟨hx, F.big_not.1 l⟩).trans
        ((or_congr big_eq.symm big_eq.symm).trans F.big_or.symm)
  have a5 : F.big fun k => ∀ t, (L.S k).D i t → (L.S k).Face (i+1) (B k) (c.at_ k) t →
      (∃ i, t = (y i).at_ k) ∨ ∀ i, ¬(L.S k).E t ((z i).at_ k) :=
    big_all.2 fun t ht => F.big_imp.2 fun f => F.big_or.2 <|
      (split t ⟨ht, (fc t).2 f⟩).imp (fun ⟨i, e⟩ => F.big_fin_ex.2 ⟨i, big_eq.2 e⟩)
        fun n => F.big_fin.2 fun i => F.big_not.2 (n i)
  have a6 : F.big fun k => ∀ t, (L.S k).D i t → ∀ t', (L.S k).D i t' →
      (L.S k).Face (i+1) (B k) (c.at_ k) t → (L.S k).Face (i+1) (B k) (c.at_ k) t' →
      (∀ i, ¬(L.S k).E t ((z i).at_ k)) → (∀ i, ¬(L.S k).E t' ((z i).at_ k)) → t ≠ t' →
      (∃ x, (L.S k).D j x ∧ ¬(L.S k).lt (c.at_ k) x ∧ ¬(L.S k).lt (h0.at_ k) x ∧ ¬((L.S k).E t x ↔ (L.S k).E t' x)) ∧
        ((∀ x, (L.S k).D j x → ¬(L.S k).lt (c.at_ k) x → ¬(L.S k).lt (h0.at_ k) x → (L.S k).E t x → (L.S k).E t' x) ∨
          ∀ x, (L.S k).D j x → ¬(L.S k).lt (c.at_ k) x → ¬(L.S k).lt (h0.at_ k) x → (L.S k).E t' x → (L.S k).E t x) := by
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

theorem q_lim (x : L.Point F) (hx : L.lt F x (L.q F)) : ∃ y, L.lt F x y ∧ L.lt F y (L.q F) := by
  obtain ⟨i, hi⟩ := x.2
  have hi : L.D F i x := hi
  obtain ⟨y, _, h⟩ := request (L := L) (F := F) (i := i+1)
    (P := fun k y => (L.S k).lt (x.at_ k) y ∧ (L.S k).lt y (L.S k).q) (F.mono (fun k h => by
      obtain ⟨d, hi, hx, e⟩ := h
      rw [e] at hx; exact (L.S k).next (by omega) hi hx)
      (F.and (deep (L := L) (i+1)) (F.and hi (F.and hx q_spec))))
  exact ⟨y, F.mono (fun _ h => h.1) h, F.mono (fun k h => by rw [h.2]; exact h.1.2) (F.and h q_spec)⟩

theorem limit : ∃ w z, L.lt F z w ∧ ∀ x, L.lt F x w → ∃ y, L.lt F x y ∧ L.lt F y w :=
  ⟨L.q F, L.p F, p_lt_q, q_lim⟩

theorem tops (i : Nat) : ∃ c, L.D F i c ∧ ∀ x, L.D F i x → ¬L.lt F c x := by
  obtain ⟨c, hc, h⟩ := request (L := L) (F := F) (F.all fun k => (L.S k).top i)
  exact ⟨c, hc, fun x hx => F.big_not.1 (F.mono (fun k h => h.1 _ h.2) (F.and h hx))⟩

theorem empties {s : Nat} (six : ∀ k, (T k).Six s) (i : Nat) : ∃ t, L.D F (i+1) t ∧
    (∀ c, L.D F i c → L.lt F c t) ∧ ∀ x, L.D F (i+2) x → ¬L.E F t x := by
  obtain ⟨t, ht, r⟩ := request (F.mono (fun k h => (six k).empty h) (deep (L := L) (F := F) (i+2)))
  obtain ⟨r1, r2⟩ := F.big_and.1 r
  exact ⟨t, ht, big_all.1 r1, fun x hx => F.big_not.1 (big_all.1 r2 x hx)⟩

/-- Transfer of clause (b). -/
theorem six {s : Nat} (six : ∀ k, (T k).Six s) {i A B c} (hc : L.D F i c) (tc : ∀ x, L.D F i x → ¬L.lt F c x) (h : Repr T F (i+2) A B)
    (ab : ∀ x, (L.D F (i+2) x ∧ ∀ z, L.D F (i+2) z → A z c ≤ A x c) → L.lt F c x)
    (cert : Certificate (L.lt F) (L.E F) (fun k => L.D F (i+2+s) k ∧ ¬L.lt F c k)
      (fun t => L.D F (i+1) t ∧ L.D F (i+2) t ∧ ∀ z, L.D F (i+2) z → A z c ≤ A t c)) (x : L.Point F)
    (hx : L.D F (i+2) x ∧ ∀ z, L.D F (i+2) z → A z c ≤ A x c) :
    ∃ g, L.D F (i+1) g ∧ ¬L.lt F g x := by
  have fc := face h (mono2 hc)
  have tc' : F.big fun k => ∀ x, (L.S k).D i x → ¬(L.S k).lt (c.at_ k) x :=
    big_all.2 fun x hx => F.big_not.2 (tc x hx)
  have ab' : F.big fun k => ∀ x, (L.S k).D (i+2) x →
      (L.S k).Face (i+2) (B k) (c.at_ k) x → (L.S k).lt (c.at_ k) x :=
    big_all.2 fun x _ => F.big_imp.2 fun f => ab x ((fc x).2 f)
  obtain ⟨g, hg, l⟩ := request (F.mp (F.and (deep (L := L) (i+2)) (F.and hc (F.and tc'
    (F.and h.1 (F.and ab' (F.and (certificate h (mono2 hc) cert) ((fc x).1 hx)))))))
    fun k ⟨d, hc, tc, v, ab, cert, f⟩ =>
      (six k).six d hc tc v (fun x hx => ab x hx.1 hx) cert _ f)
  exact ⟨g, hg, F.big_not.1 l⟩

end Levels
end Samples
