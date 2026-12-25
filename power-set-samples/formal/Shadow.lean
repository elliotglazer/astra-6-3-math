import Mathlib.Data.Fin.VecNotation
import Internal
import Rows

/-! Lists inside a model of arithmetic that number finite samples of a linear
order with rows pass the rule, if each sample answers the requests made by the
sample before it. The order need not come from the model of arithmetic. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples
open Existence (T)

section
variable {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
  [CanonicallyOrderedAdd N] [Peano N]

/-- Two labels with the same row exclude the relation space of clause (b). -/
theorem ISix.no_twins {b : N} {E : N → N → Prop} {K Y : N → Prop} (h : ISix b E K Y) (hb : ∀ t, Y t → t < b)
    {u v : N} (hu : Y u) (hv : Y v) (ne : u ≠ v) (e : ∀ k, K k → (E u k ↔ E v k)) : False := by
  obtain ⟨p, q, _, pos, _, gen⟩ := h
  have one : ∀ a : N, DF fun t : N => if t = a then 1 else 0 := fun a =>
    .ite (P := fun t => t = a) (by show Dfn _; ar) (.const 1) (.const 0)
  have tot : ∀ {a}, Y a → IsSum b (fun t => if Y t then (if t = a then 1 else 0) else 0) 1 := fun {a} ha =>
    (IsSum.point (hb a ha) 1).congr fun t => by by_cases h : t = a <;> simp [h, ha]
  have col : ∀ {a} k, Y a → IsSum b (fun t => if Y t ∧ E t k then (if t = a then 1 else 0) else 0) (if E a k then 1 else 0) := fun {a} k ha => by
    by_cases h : E a k
    · rw [ite_eq_left h]
      exact (IsSum.point (hb a ha) 1).congr fun t => by by_cases h' : t = a <;> simp [h', ha, h]
    · rw [ite_eq_right h]
      exact IsSum.zero.congr fun t => by by_cases h' : t = a <;> simp [h', h]
  obtain ⟨a, c, c', a0, k⟩ := gen _ _ ⟨one u, one v, ⟨1, tot hu, tot hv⟩, fun k hk =>
    ⟨_, col k hu, by have := col k hv; simpa only [e k hk] using this⟩⟩
  have cc : c ≠ c' := by
    rintro rfl
    have := k u hu
    simp only [ite_true, ne, ite_false, mul_one, mul_zero, zero_add, add_assoc] at this
    rw [add_comm (c * p u)] at this
    exact a0 (add_eq_right.1 this)
  have eq : ∀ t, Y t → t ≠ u → t ≠ v → p t = q t := fun t ht n n' => by
    have := k t ht
    simp only [n, n', ite_false, mul_zero, zero_add] at this
    -- a linear relation with distinct coefficients
    have low : ∀ {c c' x y : N}, c < c' → x < y → c * y + c' * x ≠ c * x + c' * y := fun {c c' x y} h l => by
      obtain ⟨r, rfl⟩ := le_iff_exists_add.1 h.le
      have r0 : 0 < r := pos_of_ne_zero fun z => absurd h (by rw [z, add_zero]; exact lt_irrefl _)
      have : c * y + (c + r) * x < c * x + (c + r) * y := by
        have := add_lt_add_right (mul_lt_mul_of_pos_left l r0) (c * x + c * y)
        calc _ = c * x + c * y + r * x := by ring
          _ < c * x + c * y + r * y := this
          _ = _ := by ring
      exact this.ne
    rcases lt_or_gt_of_ne cc with h | h <;> rcases lt_trichotomy (p t) (q t) with l | l | l
    · exact absurd this (low h l)
    · exact l
    · exact absurd this.symm (low h l)
    · exact absurd ((add_comm _ _).trans (this.symm.trans (add_comm _ _))) (low h l)
    · exact l
    · exact absurd ((add_comm _ _).trans (this.trans (add_comm _ _))) (low h l)
  have s := IsSum.diff (y := ![u, v]) (by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [ne.symm]) (by intro i; fin_cases i; exacts [hb u hu, hb v hv]) pos (IsSum.zero (b := b)) (fun t _ n => by
    by_cases ht : Y t
    · have := eq t ht (n 0) (n 1)
      simp [this]
    · simp [ht])
  have one_le : ∀ P : Prop, [Decidable P] → (if P then (1:N) else 0) ≤ 1 := fun P _ => by split <;> simp
  simp only [Finset.sum_const_zero, add_zero, zero_add, Fin.sum_univ_two] at s
  have : (3 : N) ≤ 1 + 1 := s.trans_le (add_le_add (one_le _) (one_le _))
  have l : (1 + 1 : N) < 3 := by norm_num
  exact absurd this (not_le.2 l)
end

/-- Types in an order with rows. -/
abbrev typ {O : Type v} [LinearOrder O] (E : O → O → Prop) (r : ℕ) (x y : O) : T r := ty (· < ·) E (fun _ => True) r x y

/-- The sample `D'` answers the requests from `D`, for types of rank `R`. Pairs
matter only if one member is in the sample `P` before `D`. -/
structure Base {O : Type v} [LinearOrder O] (E : O → O → Prop) (R : ℕ) (P D D' : O → Prop) : Prop where
  wit : ∀ x y, D x → D y → P x ∨ P y → ∀ z, ∃ z', D' z' ∧ typ E R x z' = typ E R x z ∧ typ E R z' y = typ E R z y
  first : ∀ a, D a → ∀ Θ : Set (T R), (∃ x, typ E R x a ∈ Θ) → ∃ m, D' m ∧ typ E R m a ∈ Θ ∧ ∀ x, typ E R x a ∈ Θ → m ≤ x
  row : ∀ a c, D a → D c → ∀ Θ : Set (T R), (∃ b, ∀ x, typ E R x a ∈ Θ → x ≤ b) →
    ∃ t, D' t ∧ c < t ∧ ∀ x, E t x ↔ typ E R x a ∈ Θ

/-- Each unbounded class of `D` has two late members in `D'` whose rows agree on
the members of `K` up to each member of `D`. -/
def Twin {O : Type v} [LinearOrder O] (E : O → O → Prop) (R : ℕ) (D D' K : O → Prop) : Prop :=
  ∀ a c, D a → D c → ∀ Θ : Set (T R), (∀ b, ∃ x, b < x ∧ typ E R x a ∈ Θ) →
    ∃ u v, (D' u ∧ D' v) ∧ (typ E R u a ∈ Θ ∧ typ E R v a ∈ Θ) ∧ u ≠ v ∧ (c < u ∧ c < v) ∧ ∀ k, K k → k ≤ c → (E u k ↔ E v k)

/-- A list numbering samples of an order with rows, for delay `m`. -/
structure Shadow {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N] [CanonicallyOrderedAdd N]
    {d : ℕ} (C : IList N d) (m : ℕ) (O : Type v) [LinearOrder O] where
  E : O → O → Prop
  S : ℕ → O → Prop
  φ : N → O
  mem : ∀ {i x}, i ≤ d → C.D i x → S i (φ x)
  label : ∀ {i y}, i ≤ d → S i y → ∃ x, C.D i x ∧ φ x = y
  lt_iff : ∀ {x y}, C.D d x → C.D d y → (φ x < φ y ↔ x < y)
  E_iff : ∀ {t x}, C.D d t → C.D d x → (C.E t x ↔ E (φ t) (φ x))
  irr : ∀ x, ¬E x x
  all : ∀ {x}, 1 ≤ x → x ≤ 2 * C.n d → C.D d x
  base : ∀ {i}, i < d → Base E d (S (i-1)) (S i) (S (i+1))
  twin : ∀ {i}, i + 2 ≤ d → Twin E d (S i) (S (i+1)) (S (min (i+2+m) d))

namespace Shadow
variable {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
  [CanonicallyOrderedAdd N] [Peano N] {d : ℕ} {C : IList N d} {m : ℕ} {O : Type v} [LinearOrder O] (s : Shadow C m O)

theorem up {i j x} (h : i ≤ j) (k : C.D i x) : C.D j x := by
  induction h with
  | refl => exact k
  | step _ ih => exact C.D_mono ih
include s

theorem le_iff {x y} (hx : C.D d x) (hy : C.D d y) : s.φ x ≤ s.φ y ↔ x ≤ y := by
  rw [← not_lt, s.lt_iff hy hx, not_lt]

/-- Tables that depend only on the type of a pair, for pairs with a member in the
sample before. -/
def Inv (W : ℕ → (N → N → N) → Prop) : Prop :=
  ∀ {i A}, W i A → i ≤ d → ∀ x y x' y', C.D i x → C.D i y → C.D i x' → C.D i y' →
    C.D (i-1) x ∨ C.D (i-1) y → C.D (i-1) x' ∨ C.D (i-1) y' →
    typ s.E (d-i) (s.φ x) (s.φ y) = typ s.E (d-i) (s.φ x') (s.φ y') → A x y = A x' y'

/-- The tables of the six-vertex rule are of this kind. -/
theorem tab_typ {i A} (h : C.Tab i A) : i ≤ d → ∀ x y x' y', C.D i x → C.D i y → C.D i x' → C.D i y' →
    C.D (i-1) x ∨ C.D (i-1) y → C.D (i-1) x' ∨ C.D (i-1) y' →
    typ s.E (d-i) (s.φ x) (s.φ y) = typ s.E (d-i) (s.φ x') (s.φ y') → A x y = A x' y' := by
  have base : ∀ {i}, i ≤ d → ∀ {x y x' y'}, C.D i x → C.D i y → C.D i x' → C.D i y' →
      typ s.E (d-i) (s.φ x) (s.φ y) = typ s.E (d-i) (s.φ x') (s.φ y') →
      ((x < y ↔ x' < y') ∧ (y < x ↔ y' < x')) ∧ (C.E y x ↔ C.E y' x') ∧ (C.E x y ↔ C.E x' y') := by
    intro i hi x y x' y' hx hy hx' hy' t
    have t := ty_down (Nat.zero_le _) t
    have b1 := iff_of_eq (Prod.ext_iff.1 t).1
    have b2 := iff_of_eq (Prod.ext_iff.1 (Prod.ext_iff.1 t).2).1
    have b3 := iff_of_eq (Prod.ext_iff.1 (Prod.ext_iff.1 (Prod.ext_iff.1 t).2).2).1
    have b4 := iff_of_eq (Prod.ext_iff.1 (Prod.ext_iff.1 (Prod.ext_iff.1 t).2).2).2
    change s.φ x < s.φ y ↔ s.φ x' < s.φ y' at b1
    change s.φ y < s.φ x ↔ s.φ y' < s.φ x' at b2
    change s.E (s.φ y) (s.φ x) ↔ s.E (s.φ y') (s.φ x') at b3
    change s.E (s.φ x) (s.φ y) ↔ s.E (s.φ x') (s.φ y') at b4
    have hx := up hi hx; have hy := up hi hy; have hx' := up hi hx'; have hy' := up hi hy'
    rw [s.lt_iff hx hy, s.lt_iff hx' hy'] at b1
    rw [s.lt_iff hy hx, s.lt_iff hy' hx'] at b2
    rw [← s.E_iff hy hx, ← s.E_iff hy' hx'] at b3
    rw [← s.E_iff hx hy, ← s.E_iff hx' hy'] at b4
    exact ⟨⟨b1, b2⟩, b3, b4⟩
  induction h with
  | ext e _ ih =>
      intro hi x y x' y' hx hy hx' hy' o o' t
      rw [← e x y hx hy, ← e x' y' hx' hy']; exact ih hi x y x' y' hx hy hx' hy' o o' t
  | const c _ => exact fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | lt h => exact fun hi x y x' y' a b c d _ _ t => congrArg (ibit N) (propext (base hi a b c d t).1.1)
  | gt h => exact fun hi x y x' y' a b c d _ _ t => congrArg (ibit N) (propext (base hi a b c d t).1.2)
  | gram h =>
      intro hi x y x' y' hx hy hx' hy' o o' t
      obtain ⟨⟨l, g⟩, b3, b4⟩ := base hi hx hy hx' hy' t
      have e : x = y ↔ x' = y' := by simp only [le_antisymm_iff, ← not_lt, l, g]
      unfold IList.gram
      simp only [e, b3, b4]
  | add _ _ h k =>
      intro hi x y x' y' hx hy hx' hy' o o' t
      dsimp only
      rw [h hi x y x' y' hx hy hx' hy' o o' t, k hi x y x' y' hx hy hx' hy' o o' t]
  | sub _ _ e h k =>
      intro hi x y x' y' hx hy hx' hy' o o' t
      have a := h hi x y x' y' hx hy hx' hy' o o' t
      rw [e x y hx hy, e x' y' hx' hy', k hi x y x' y' hx hy hx' hy' o o' t] at a
      exact add_left_cancel a
  | mul c _ h =>
      intro hi x y x' y' hx hy hx' hy' o o' t
      dsimp only
      rw [h hi x y x' y' hx hy hx' hy' o o' t]
  | div c0 _ h =>
      exact fun hi x y x' y' hx hy hx' hy' o o' t => mul_left_cancel₀ c0 (h hi x y x' y' hx hy hx' hy' o o' t)
  | sum b _ _ _ e h =>
      exact fun hi x y x' y' hx hy hx' hy' o o' t =>
        (e x y hx hy).unique (e x' y' hx' hy') fun k hk => h k hk hi x y x' y' hx hy hx' hy' o o' t
  | @prod i A B S hi _ _ sp h k =>
    intro _
    have e : d - i = (d-(i+1)) + 1 := by omega
    have half : ∀ x y x' y', C.D i x → C.D i y → C.D i x' → C.D i y' → C.D (i-1) x ∨ C.D (i-1) y →
        typ s.E (d-i) (s.φ x) (s.φ y) = typ s.E (d-i) (s.φ x') (s.φ y') → S x y ≤ S x' y' := by
      intro x y x' y' hx hy hx' hy' o t
      rw [e] at t
      obtain ⟨⟨z', hz', ez⟩, _⟩ := sp x' y' hx' hy'
      have : (typ s.E (d-(i+1)) (s.φ x') (s.φ z'), typ s.E (d-(i+1)) (s.φ z') (s.φ y')) ∈
          (typ s.E (d-(i+1)+1) (s.φ x) (s.φ y)).2 := by rw [t]; exact ⟨_, trivial, rfl⟩
      obtain ⟨w, _, ew⟩ := this
      obtain ⟨z, hz, z1, z2⟩ := (s.base hi).wit _ _ (s.mem hi.le hx) (s.mem hi.le hy)
        (o.imp (s.mem (by omega)) (s.mem (by omega))) w
      obtain ⟨z, dz, rfl⟩ := s.label hi hz
      have z1 := ty_down (by omega : d-(i+1) ≤ d) z1
      have z2 := ty_down (by omega : d-(i+1) ≤ d) z2
      have m : ∀ {x}, C.D i x → C.D (i+1) x := C.D_mono
      rw [ez, ← h hi x z x' z' (m hx) dz (m hx') hz' (.inl hx) (.inl hx') (z1.trans (Prod.ext_iff.1 ew).1.symm),
        ← k hi z y z' y' dz (m hy) hz' (m hy') (.inr hy) (.inr hy') (z2.trans (Prod.ext_iff.1 ew).2.symm)]
      exact (sp x y hx hy).2 z dz
    exact fun x y x' y' hx hy hx' hy' o o' t =>
      le_antisymm (half x y x' y' hx hy hx' hy' o t) (half x' y' x y hx' hy' hx hy o' t.symm)

/-- Faces are traces of classes given by types. -/
theorem face {W} (hW : s.Inv W) {j A a} (hj : j ≤ d) (hA : W j A) (hb : C.D (j-1) a) (ha : C.D j a) :
    ∃ Θ : Set (T d), ∀ x, C.Face j A a x ↔ C.D j x ∧ typ s.E d (s.φ x) (s.φ a) ∈ Θ := by
  refine ⟨{t | ∃ x, C.Face j A a x ∧ t = typ s.E d (s.φ x) (s.φ a)}, fun x =>
    ⟨fun h => ⟨h.1, x, h, rfl⟩, fun ⟨hx, y, hy, e⟩ => ⟨hx, fun z hz => ?_⟩⟩⟩
  rw [hW hA hj x a y a hx ha hy.1 ha (.inr hb) (.inr hb) (ty_down (by omega) e)]
  exact hy.2 z hz

/-- A class is bounded, or has two late members. -/
theorem dich : ∀ {i a c} (Θ : Set (T d)), i + 2 ≤ d → C.D i a → C.D i c → (∃ b, ∀ x, typ s.E d x (s.φ a) ∈ Θ → x ≤ b) ∨
    ∃ u v, (C.D (i+1) u ∧ C.D (i+1) v) ∧ (typ s.E d (s.φ u) (s.φ a) ∈ Θ ∧ typ s.E d (s.φ v) (s.φ a) ∈ Θ) ∧ u ≠ v ∧
      (c < u ∧ c < v) ∧ ∀ k, C.D (i+2+m) k → k ≤ c → (C.E u k ↔ C.E v k) := by
  intro i a c Θ hi ha hc
  refine or_iff_not_imp_left.2 fun h => ?_
  push Not at h
  obtain ⟨u, v, ⟨hu, hv⟩, ⟨mu, mv⟩, ne, l, e⟩ := s.twin hi _ _ (s.mem (by omega) ha) (s.mem (by omega) hc) Θ
    fun b => (h b).imp fun _ k => ⟨k.2, k.1⟩
  obtain ⟨u, du, rfl⟩ := s.label (by omega) hu
  obtain ⟨v, dv, rfl⟩ := s.label (by omega) hv
  refine ⟨u, v, ⟨du, dv⟩, ⟨mu, mv⟩, fun h => ne (congrArg _ h),
    ⟨(s.lt_iff (up (by omega) hc) (up (by omega) du)).1 l.1, (s.lt_iff (up (by omega) hc) (up (by omega) dv)).1 l.2⟩, fun k hk lk => ?_⟩
  have dk' : C.D (min (i+2+m) d) k := by
    unfold IList.D at hk ⊢
    rwa [min_assoc, min_self]
  have dk : C.D d k := up (min_le_right _ _) dk'
  rw [s.E_iff (up (by omega) du) dk, s.E_iff (up (by omega) dv) dk]
  exact e _ (s.mem (min_le_right _ _) dk') ((s.le_iff dk (up (by omega) hc)).2 lk)

/-- A bounded class is a late row. -/
theorem row : ∀ {i a} {Θ : Set (T d)}, i + 2 ≤ d → C.D i a → (∃ b, ∀ x, typ s.E d x (s.φ a) ∈ Θ → x ≤ b) →
    ∃ t, C.D (i+1) t ∧ (∀ c, C.D i c → c < t) ∧ ∀ x, C.D (i+2) x → (C.E t x ↔ typ s.E d (s.φ x) (s.φ a) ∈ Θ) := by
  intro i a Θ hi ha h
  obtain ⟨c, hc, tc⟩ := C.exists_top i
  obtain ⟨t, ht, lt, r⟩ := (s.base (by omega)).row _ _ (s.mem (by omega) ha) (s.mem (by omega) hc) Θ h
  obtain ⟨t, dt, rfl⟩ := s.label (by omega) ht
  refine ⟨t, dt, fun b hb => ?_, fun x hx => (s.E_iff (up (by omega) dt) (up hi hx)).trans (r _)⟩
  exact (tc b hb).trans_lt ((s.lt_iff (up (by omega) hc) (up (by omega) dt)).1 lt)

/-- **Such lists pass the tests** for tables of this kind. -/
theorem tests {W} (hW : s.Inv W) : C.Tests W m := by
  refine ⟨fun {i A a} hi ha hA ⟨x, hx⟩ => ?_, fun {i A a} hi ha hA h => ?_, fun {i} hi => ?_,
    fun {i A a} hi ha hA ab six x hx => ?_⟩
  · obtain ⟨Θ, f⟩ := s.face hW hi hA (up (by omega) ha) (up (by omega) ha)
    obtain ⟨m, hm, mm, l⟩ := (s.base (by omega)).first _ (s.mem (by omega) ha) Θ ⟨_, ((f x).1 hx).2⟩
    obtain ⟨m, dm, rfl⟩ := s.label (by omega) hm
    exact ⟨m, dm, (f m).2 ⟨up (by omega) dm, mm⟩, fun x hx =>
      (s.le_iff (up (by omega) dm) (up hi hx.1)).1 (l _ ((f x).1 hx).2)⟩
  · obtain ⟨Θ, f⟩ := s.face hW hi hA (up (by omega) ha) (up (by omega) ha)
    obtain ⟨c, hc, tc⟩ := C.exists_top i
    rcases s.dich Θ hi ha hc with b | ⟨u, _, ⟨du, _⟩, ⟨mu, _⟩, _, ⟨l, _⟩, _⟩
    · obtain ⟨t, ht, l, r⟩ := s.row hi ha b
      exact ⟨t, ht, l, fun x hx => (r x hx).trans ⟨fun m => (f x).2 ⟨hx, m⟩, fun m => ((f x).1 m).2⟩⟩
    · obtain ⟨b, hb, k⟩ := h u ((f u).2 ⟨up (by omega) du, mu⟩)
      exact absurd (k.trans (tc b hb)) (not_le.2 l)
  · obtain ⟨t, ht, l, r⟩ := s.row (Θ := ∅) hi (C.one_mem i) ⟨s.φ 1, fun x m => m.elim⟩
    exact ⟨t, ht, l, fun x hx m => (r x hx).1 m⟩
  · obtain ⟨Θ, f⟩ := s.face hW hi hA (up (by omega) ha) (up (by omega) ha)
    obtain ⟨c, hc, tc⟩ := C.exists_top i
    rcases s.dich Θ hi ha hc with b | ⟨u, v, ⟨du, dv⟩, ⟨mu, mv⟩, ne, _, e⟩
    · obtain ⟨t, ht, l, r⟩ := s.row hi ha b
      exact ⟨t, ht, (C.E_lt ((r x hx.1).2 ((f x).1 hx).2)).2.le⟩
    · exact (six.no_twins (fun t ht => Peano.lt_succ.2 (C.D_le ht.1)) ⟨du, (f u).2 ⟨up (by omega) du, mu⟩⟩
        ⟨dv, (f v).2 ⟨up (by omega) dv, mv⟩⟩ ne fun k ⟨hk, b, hb, l⟩ => e k hk (l.trans (tc b hb))).elim

/-- Such lists pass the six-vertex rule. -/
theorem passes : C.Passes m := s.tests s.tab_typ
end Shadow
end Samples
