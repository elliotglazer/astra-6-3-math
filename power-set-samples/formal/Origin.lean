import Levels
import Motion

/-! Removing the origin from squares, for labels of any type. Tables on labels and
the origin, closed under squares, give tables on the labels alone, for which any
function of a square is visible after a few stages. This is the argument of
`OneMotion`. An ultraproduct then gives a `MotionChain`. -/

open Classical

namespace Samples

/-- Tables with standard bounds on the samples with an origin `o` below all
labels. The Gram matrix enters through its level sets. -/
structure Origin {U : Type u} (S : Level U) where
  o : U
  o_lt : ∀ {i x}, S.D i x → S.lt o x
  V : Nat → (U → U → Int) → Prop
  ext : ∀ {i A B}, (∀ x y, (x = o ∨ S.D i x) → (y = o ∨ S.D i y) → A x y = B x y) → V i A → V i B
  bdd : ∀ {i A}, V i A → ∃ L : Int, 0 ≤ L ∧ ∀ x y, (x = o ∨ S.D i x) → (y = o ∨ S.D i y) → -L ≤ A x y ∧ A x y ≤ L
  flip : ∀ {i A}, V i A → V i (fun x y => A y x)
  const : ∀ {i} (c : Int), i ≤ S.d → V i (fun _ _ => c)
  add : ∀ {i A B}, V i A → V i B → V i (fun x y => A x y + B x y)
  smul : ∀ {i A} (c : Int), V i A → V i (fun x y => c * A x y)
  half : ∀ {i A}, V i (fun x y => 2 * A x y) → V i A
  lt : ∀ {i}, i ≤ S.d → V i (fun x y => bit (S.lt x y))
  pos : ∀ {i}, i < S.d → V i (fun x y => bit (¬x = o ∧ ¬y = o))
  orig : ∀ {i}, i < S.d → V i (fun x y => bit (x = o ∧ y = o))
  inc : ∀ {i}, i < S.d → V i (fun x y => bit ((¬x = o ∧ ¬y = o) ∧ ¬x = y ∧ ¬(S.E x y ∨ S.E y x)))
  sq : ∀ {i A T}, i < S.d → V (i+1) A → (∀ x y, (x = o ∨ S.D i x) → (y = o ∨ S.D i y) →
    (∃ z, (z = o ∨ S.D (i+1) z) ∧ T x y = A x z + A z y) ∧
      ∀ z, (z = o ∨ S.D (i+1) z) → T x y ≤ A x z + A z y) → V i T

namespace Origin
variable {U : Type u} {S : Level U} (T : Origin S)

/-- Sample `i` with the origin. -/
def D0 (i : Nat) (x : U) : Prop := x = T.o ∨ S.D i x
variable {T}

theorem zero_mem (i : Nat) : T.D0 i T.o := .inl rfl
theorem D0_mono {i x} (h : T.D0 i x) : T.D0 (i+1) x := h.imp id S.mono
theorem ne {i x} (h : S.D i x) : ¬x = T.o := fun e => S.irrefl _ (e ▸ T.o_lt h)
theorem not_lt {i x} (h : T.D0 i x) : ¬S.lt x T.o := fun l => by
  rcases h with h | h
  · exact S.irrefl _ (h ▸ l)
  · exact S.irrefl _ (S.trans l (T.o_lt h))
theorem p_in (i : Nat) : S.D i S.p := S.mono_le (Nat.zero_le i) S.p_mem

theorem sub {i A B} (h : T.V i A) (k : T.V i B) : T.V i (fun x y => A x y - B x y) :=
  T.ext (fun _ _ _ _ => by omega) (T.add h (T.smul (-1) k))

/-- Read a square off its least entries. -/
theorem read {i A Q} (hi : i < S.d) (hA : T.V (i+1) A)
    (h : ∀ x y m, T.D0 i x → T.D0 i y → (∃ z, T.D0 (i+1) z ∧ m = A x z + A z y) →
      (∀ z, T.D0 (i+1) z → m ≤ A x z + A z y) → Q x y = m) : T.V i Q :=
  T.sq hi hA fun x y hx hy => by
    obtain ⟨L, L0, b⟩ := T.bdd hA
    obtain ⟨z, hz, l⟩ := exists_min (T.D0 (i+1)) (fun z => A x z + A z y + 2 * L) ⟨T.o, zero_mem _⟩ fun z hz => by
      have := b x z (D0_mono hx) hz; have := b z y hz (D0_mono hy); omega
    have l : ∀ w, T.D0 (i+1) w → A x z + A z y ≤ A x w + A w y := fun w hw => by have := l w hw; omega
    have e := h x y _ hx hy ⟨z, hz, rfl⟩ l
    exact ⟨⟨z, hz, e⟩, fun w hw => by have := l w hw; omega⟩

/-- The number of labels that are the origin. -/
theorem side {i} (h : i < S.d) : T.V i (fun x y => bit (x = T.o) + bit (y = T.o)) :=
  T.ext (fun x y _ _ => by
    by_cases hx : x = T.o <;> by_cases hy : y = T.o <;> simp [bit, hx, hy])
    (T.add (sub (T.const 1 (Nat.le_of_lt h)) (T.pos h)) (T.orig h))

/-- Forcing the turn at the origin. -/
theorem cross {i A} (hi : i + 1 < S.d) (h : T.V (i+1) A) : T.V i (fun x y => A x T.o + A T.o y) := by
  obtain ⟨L, L0, b⟩ := T.bdd h
  have : T.V i (fun x y => A x T.o + A T.o y - 4 * L * (bit (x = T.o) + bit (y = T.o) + 2)) := by
    refine read (by omega) (sub h (T.smul (4*L) (side hi))) fun x y m hx hy ⟨z, hz, e⟩ l => ?_
    have b1 := b _ _ (D0_mono hx) (zero_mem _); have b2 := b _ _ (zero_mem _) (D0_mono hy)
    have b4 := b _ _ (D0_mono hx) hz; have b5 := b _ _ hz (D0_mono hy)
    have l0 := l T.o (zero_mem _)
    rw [bit_true (rfl : T.o = T.o)] at l0
    by_cases z0 : z = T.o
    · subst z0
      rw [bit_true (rfl : T.o = T.o)] at e
      rcases bit_cases (x = T.o) with ⟨_, f⟩ | ⟨_, f⟩ <;> rcases bit_cases (y = T.o) with ⟨_, g⟩ | ⟨_, g⟩ <;>
        rw [f, g] at e ⊢ <;> omega
    · rw [bit_false z0] at e
      rcases bit_cases (x = T.o) with ⟨_, f⟩ | ⟨_, f⟩ <;> rcases bit_cases (y = T.o) with ⟨_, g⟩ | ⟨_, g⟩ <;>
        rw [f, g] at e l0 ⊢ <;> omega
  refine T.ext (fun x y _ _ => ?_) (T.add this (T.smul (4*L) (T.add (side (by omega : i < S.d)) (T.const 2 (by omega)))))
  omega

variable (T) in
/-- A table on labels, extended by zero. -/
noncomputable def ext0 (A : U → U → Int) (x y : U) : Int := if x = T.o ∨ y = T.o then 0 else A x y
theorem ext0_pos {A : U → U → Int} {x y : U} (hx : ¬x = T.o) (hy : ¬y = T.o) : T.ext0 A x y = A x y :=
  ite_eq_right fun h => h.elim hx hy
theorem ext0_left {A : U → U → Int} {y : U} : T.ext0 A T.o y = 0 := ite_eq_left (.inl rfl)
theorem ext0_right {A : U → U → Int} {x : U} : T.ext0 A x T.o = 0 := ite_eq_left (.inr rfl)

variable (T) in
/-- Tables on labels, visible when extended by zero. -/
def Pos (i : Nat) (A : U → U → Int) : Prop := T.V i (T.ext0 A)

namespace Pos

theorem of {i A B} (h : T.V i B) (e : ∀ x y, S.D i x → S.D i y → B x y = A x y)
    (l : ∀ y, T.D0 i y → B T.o y = 0) (r : ∀ x, T.D0 i x → B x T.o = 0) : T.Pos i A :=
  T.ext (fun x y hx hy => by
    by_cases x0 : x = T.o
    · subst x0; rw [l y hy, ext0_left]
    · by_cases y0 : y = T.o
      · subst y0; rw [r x hx, ext0_right]
      · rw [ext0_pos x0 y0, e x y (hx.resolve_left x0) (hy.resolve_left y0)]) h

theorem ext {i A B} (e : ∀ x y, S.D i x → S.D i y → A x y = B x y) (h : T.Pos i A) : T.Pos i B :=
  of h (fun x y hx hy => by rw [ext0_pos (ne hx) (ne hy), e x y hx hy]) (fun _ _ => ext0_left) fun _ _ => ext0_right
theorem add {i A B} (h : T.Pos i A) (k : T.Pos i B) : T.Pos i (fun x y => A x y + B x y) :=
  of (T.add h k) (fun x y hx hy => by rw [ext0_pos (ne hx) (ne hy), ext0_pos (ne hx) (ne hy)])
    (fun y _ => by rw [ext0_left, ext0_left]; rfl) fun x _ => by rw [ext0_right, ext0_right]; rfl
theorem smul {i A} (c : Int) (h : T.Pos i A) : T.Pos i (fun x y => c * A x y) :=
  of (T.smul c h) (fun x y hx hy => by rw [ext0_pos (ne hx) (ne hy)])
    (fun y _ => by rw [ext0_left, Int.mul_zero]) fun x _ => by rw [ext0_right, Int.mul_zero]
theorem sub {i A B} (h : T.Pos i A) (k : T.Pos i B) : T.Pos i (fun x y => A x y - B x y) :=
  ext (fun _ _ _ _ => by omega) (h.add (k.smul (-1)))
theorem flip {i A} (h : T.Pos i A) : T.Pos i (fun x y => A y x) :=
  of (T.flip h) (fun _ _ hx hy => ext0_pos (ne hy) (ne hx)) (fun _ _ => ext0_right) fun _ _ => ext0_left
theorem const {i} (c : Int) (h : i < S.d) : T.Pos i (fun _ _ => c) :=
  of (T.smul c (T.pos h)) (fun x y hx hy => by rw [bit_true ⟨ne hx, ne hy⟩, Int.mul_one])
    (fun y _ => by rw [bit_false fun h => h.1 rfl, Int.mul_zero])
    fun x _ => by rw [bit_false fun h => h.2 rfl, Int.mul_zero]
theorem bdd {i A} (h : T.Pos i A) : ∃ L : Int, 0 ≤ L ∧ ∀ x y, S.D i x → S.D i y → -L ≤ A x y ∧ A x y ≤ L := by
  obtain ⟨L, L0, b⟩ := T.bdd h
  exact ⟨L, L0, fun x y hx hy => by have := b x y (.inr hx) (.inr hy); rwa [ext0_pos (ne hx) (ne hy)] at this⟩

theorem lt {i} (h : i + 1 < S.d) : T.Pos i (fun x y => bit (S.lt x y)) := by
  -- remove the order between the origin and the other labels
  have k := Origin.sub (cross h (T.lt (by omega))) (T.pos (by omega : i < S.d))
  refine of (Origin.sub (T.lt (by omega : i ≤ S.d)) k) (fun x y hx hy => ?_) (fun y hy => ?_) fun x hx => ?_
  · rw [bit_false (not_lt (.inr hx)), bit_true (T.o_lt hy), bit_true (p := ¬x = T.o ∧ ¬y = T.o) ⟨ne hx, ne hy⟩]; omega
  · rw [bit_false (S.irrefl T.o), bit_false (p := ¬T.o = T.o ∧ ¬y = T.o) fun h => h.1 rfl]; omega
  · rw [bit_false (not_lt hx), bit_false (S.irrefl T.o), bit_false (p := ¬x = T.o ∧ ¬T.o = T.o) fun h => h.2 rfl]; rfl

theorem inc {i} (h : i < S.d) : T.Pos i (fun x y => bit (¬x = y ∧ ¬(S.E x y ∨ S.E y x))) :=
  of (T.inc h) (fun _ _ hx hy => congrArg bit (propext (and_iff_right ⟨ne hx, ne hy⟩)))
    (fun _ _ => bit_false fun h => h.1.1 rfl) fun _ _ => bit_false fun h => h.1.2 rfl

theorem ext0_nonneg {A : U → U → Int} (h : ∀ x y, 0 ≤ A x y) (x y : U) : 0 ≤ T.ext0 A x y := by
  by_cases k : x = T.o ∨ y = T.o
  · exact Int.le_of_eq (ite_eq_left k).symm
  · unfold ext0; rw [ite_eq_right k]; exact h x y

/-- The first label against the origin. This uses that samples grow. -/
theorem corner {i} (h : i + 2 < S.d) (grow : ∀ x, S.D i x → ∃ z, S.D (i+1) z ∧ S.lt x z) :
    T.V i (fun x y => bit (x = S.p ∧ y = T.o)) := by
  have hA : T.Pos (i+1) (fun x y => 1 - bit (S.lt y x)) := (const 1 (by omega)).sub (lt (by omega)).flip
  have pi := p_in (S := S) (i+1)
  have p0 : ¬S.p = T.o := ne pi
  refine read (by omega) (T.add hA (T.smul 3 (T.orig (by omega)))) fun x y m hx hy ⟨z, hz, e⟩ l => ?_
  have A0 := ext0_nonneg (T := T) (A := fun x y => 1 - bit (S.lt y x)) fun x y => by
    have := bit_range (S.lt y x); omega
  have o := fun x y => bit_range (x = T.o ∧ y = T.o)
  have p1 := A0 x z; have p2 := A0 z y; have p3 := o x z; have p4 := o z y
  by_cases x0 : x = T.o
  · subst x0
    rw [bit_false fun h => p0 h.1.symm]
    by_cases y0 : y = T.o
    · subst y0
      have := l S.p (.inr pi)
      rw [ext0_left, ext0_right, bit_false fun h => p0 h.2, bit_false fun h => p0 h.1] at this
      omega
    · obtain ⟨w, hw, lw⟩ := grow y (hy.resolve_left y0)
      have := l w (.inr hw)
      rw [ext0_left, ext0_pos (ne hw) y0, bit_true lw, bit_false fun h => ne hw h.2,
        bit_false fun h => ne hw h.1] at this
      omega
  · by_cases y0 : y = T.o
    · subst y0
      by_cases x1 : x = S.p
      · subst x1
        rw [bit_true ⟨rfl, rfl⟩]
        have := l S.p (.inr pi)
        rw [ext0_right, ext0_pos x0 x0, bit_false (S.irrefl _), bit_false fun h => x0 h.1, bit_false fun h => x0 h.1] at this
        by_cases z0 : z = T.o
        · subst z0; rw [bit_true (p := T.o = T.o ∧ T.o = T.o) ⟨rfl, rfl⟩] at e; omega
        · rw [ext0_pos x0 z0, bit_false (S.p_le (hz.resolve_left z0))] at e; omega
      · rw [bit_false fun h => x1 h.1]
        have := l S.p (.inr pi)
        have lx : S.lt S.p x := (S.tri S.p x).resolve_right fun h => h.elim (fun e => x1 e.symm) (S.p_le (hx.resolve_left x0))
        rw [ext0_right, ext0_pos x0 p0, bit_true lx, bit_false fun h => x0 h.1, bit_false fun h => p0 h.1] at this
        omega
    · rw [bit_false fun h => y0 h.2]
      have := l T.o (zero_mem _)
      rw [ext0_right, ext0_left, bit_false fun h => x0 h.1, bit_false fun h => y0 h.2] at this
      omega

/-- The first label is visible as a row. -/
theorem first {i} (h : i + 3 < S.d) (grow : ∀ j ≤ i + 1, ∀ x, S.D j x → ∃ z, S.D (j+1) z ∧ S.lt x z) :
    T.Pos i (fun x _ => bit (x = S.p)) := by
  have p0 : ¬T.o = S.p := fun e => ne (p_in 0) e.symm
  refine of (Origin.sub (cross (by omega) (corner (by omega) (grow (i+1) (by omega))))
    (corner (by omega) (grow i (by omega)))) (fun x y hx hy => ?_) (fun y _ => ?_) fun x _ => ?_
  · rw [bit_false (p := T.o = S.p ∧ y = T.o) fun h => p0 h.1, bit_false (p := x = S.p ∧ y = T.o) fun h => ne hy h.2,
      propext (and_iff_left rfl : x = S.p ∧ T.o = T.o ↔ x = S.p)]; omega
  · rw [bit_false (p := T.o = S.p ∧ T.o = T.o) fun h => p0 h.1, bit_false (p := T.o = S.p ∧ y = T.o) fun h => p0 h.1]; rfl
  · rw [bit_false (p := T.o = S.p ∧ T.o = T.o) fun h => p0 h.1]; omega

/-- The least entry of the square over turns at labels. -/
theorem least_turn {i A} (hA : T.Pos (i+1) A) (x y : U) : ∃ m, S.D i x → S.D i y →
    (∃ z, S.D (i+1) z ∧ m = A x z + A z y) ∧ ∀ z, S.D (i+1) z → m ≤ A x z + A z y := by
  by_cases k : S.D i x ∧ S.D i y
  · obtain ⟨L, L0, b⟩ := hA.bdd
    obtain ⟨z, hz, l⟩ := exists_min (S.D (i+1)) (fun z => A x z + A z y + 2 * L) ⟨S.p, p_in _⟩ fun z hz => by
      have := b x z (S.mono k.1) hz; have := b z y hz (S.mono k.2); omega
    exact ⟨_, fun _ _ => ⟨⟨z, hz, rfl⟩, fun w hw => by have := l w hw; omega⟩⟩
  · exact ⟨0, fun a b => absurd ⟨a, b⟩ k⟩

/-- Turns at the origin truncate a square at any height. -/
theorem clip {i A} {m : U → U → Int} (h : i + 1 < S.d) (hA : T.Pos (i+1) A)
    (hm : ∀ x y, S.D i x → S.D i y → (∃ z, S.D (i+1) z ∧ m x y = A x z + A z y) ∧
      ∀ z, S.D (i+1) z → m x y ≤ A x z + A z y) (s : Int) :
    T.Pos i (fun x y => min s (m x y)) := by
  obtain ⟨L, L0, b⟩ := T.bdd hA
  let N : Int := 2 * (s.natAbs : Int) + 2 * L + 1
  have oo : bit (T.o = T.o) = 1 := bit_true rfl
  have oo' : bit (T.o = T.o ∧ T.o = T.o) = 1 := bit_true ⟨rfl, rfl⟩
  have k : T.V i (fun x y => 2 * T.ext0 (fun x y => min s (m x y)) x y +
      (3*s - N) * (bit (x = T.o) + bit (y = T.o)) - 2 * s * bit (x = T.o ∧ y = T.o)) := by
    refine read (by omega) (Origin.sub (T.add (T.smul 2 hA) (T.smul s (side h))) (T.smul N (T.orig h)))
      fun x y t hx hy ⟨z, hz, e⟩ l => ?_
    have b1 := b _ _ (D0_mono hx) hz; have b2 := b _ _ hz (D0_mono hy)
    have l0 := l T.o (zero_mem _)
    have two : ∀ {u v : U}, ¬u = T.o → bit (u = T.o ∧ v = T.o) = 0 := fun h => bit_false fun k => h k.1
    have two' : ∀ {u v : U}, ¬v = T.o → bit (u = T.o ∧ v = T.o) = 0 := fun h => bit_false fun k => h k.2
    by_cases x0 : x = T.o <;> by_cases y0 : y = T.o
    · subst x0; subst y0
      rw [ext0_left, oo, oo'] at l0 ⊢
      by_cases z0 : z = T.o
      · subst z0
        rw [ext0_left, oo, oo'] at e
        dsimp only [N] at *; omega
      · rw [ext0_left, ext0_right, oo, bit_false z0, two' z0, two z0] at e
        dsimp only [N] at *; omega
    · subst x0
      rw [ext0_left, ext0_left, oo, bit_false y0, oo', two' y0] at l0
      rw [ext0_left, oo, bit_false y0, two' y0]
      by_cases z0 : z = T.o
      · subst z0
        rw [ext0_left, ext0_left, oo, bit_false y0, oo', two' y0] at e
        dsimp only [N] at *; omega
      · rw [ext0_left, oo, bit_false z0, bit_false y0, two' z0, two z0] at e
        dsimp only [N] at *; omega
    · subst y0
      rw [ext0_right, ext0_right, oo, bit_false x0, oo', two x0] at l0
      rw [ext0_right, oo, bit_false x0, two x0]
      by_cases z0 : z = T.o
      · subst z0
        rw [ext0_right, ext0_right, oo, bit_false x0, oo', two x0] at e
        dsimp only [N] at *; omega
      · rw [ext0_right, oo, bit_false z0, bit_false x0, two' z0, two z0] at e
        dsimp only [N] at *; omega
    · obtain ⟨⟨w, hw, f⟩, lm⟩ := hm x y (hx.resolve_left x0) (hy.resolve_left y0)
      have w0 := ne (T := T) hw
      have lw := l w (.inr hw)
      rw [ext0_right, ext0_left, oo, bit_false y0, bit_false x0, two x0, two' y0] at l0
      rw [ext0_pos x0 w0, ext0_pos w0 y0, bit_false w0, bit_false y0, bit_false x0, two x0, two w0] at lw
      rw [ext0_pos x0 y0, bit_false x0, bit_false y0, two x0]
      by_cases z0 : z = T.o
      · subst z0
        rw [ext0_right, ext0_left, oo, bit_false y0, bit_false x0, two x0, two' y0] at e
        omega
      · have := lm z (hz.resolve_left z0)
        rw [ext0_pos x0 z0, ext0_pos z0 y0, bit_false z0, bit_false y0, bit_false x0, two x0, two z0] at e
        omega
  refine T.half (T.ext (fun x y _ _ => ?_) (T.add (Origin.sub k (T.smul (3*s-N) (side (by omega))))
    (T.smul (2*s) (T.orig (by omega)))))
  omega

/-- Any function of a square is visible one stage earlier. -/
theorem sq {i A} {m : U → U → Int} (h : i + 1 < S.d) (hA : T.Pos (i+1) A)
    (hm : ∀ x y, S.D i x → S.D i y → (∃ z, S.D (i+1) z ∧ m x y = A x z + A z y) ∧
      ∀ z, S.D (i+1) z → m x y ≤ A x z + A z y) (G : Int → Int) :
    T.Pos i (fun x y => G (m x y)) := by
  obtain ⟨L, L0, b⟩ := hA.bdd
  have up : ∀ n : Nat, T.Pos i (fun x y => G (min (-(2*L) + n) (m x y))) := by
    intro n
    have lo : ∀ x y, S.D i x → S.D i y → -(2*L) ≤ m x y := fun x y hx hy => by
      obtain ⟨⟨z, hz, e⟩, _⟩ := hm x y hx hy
      have := b x z (S.mono hx) hz; have := b z y hz (S.mono hy); omega
    induction n with
    | zero =>
      refine ext (fun x y hx hy => ?_) (const (G (-(2*L))) (by omega))
      have := lo x y hx hy
      show _ = G _
      congr 1; omega
    | succ n ih =>
      refine ext (fun x y _ _ => ?_) (ih.add (((clip h hA hm (-(2*L)+(n+1 : Nat))).sub
        (clip h hA hm (-(2*L)+n))).smul (G (-(2*L)+(n+1 : Nat)) - G (-(2*L)+n))))
      by_cases k : m x y ≤ -(2*L)+n
      · have e1 : min (-(2*L)+(n+1 : Nat)) (m x y) = m x y := by omega
        have e2 : min (-(2*L)+(n : Int)) (m x y) = m x y := by omega
        rw [e1, e2, Int.sub_self, Int.mul_zero, Int.add_zero]
      · have e1 : min (-(2*L)+(n+1 : Nat)) (m x y) = -(2*L)+(n+1 : Nat) := by omega
        have e2 : min (-(2*L)+(n : Int)) (m x y) = -(2*L)+n := by omega
        rw [e1, e2, show (-(2*L)+((n+1 : Nat) : Int)) - (-(2*L)+(n : Int)) = 1 by omega, Int.mul_one]
        omega
  refine ext (fun x y hx hy => ?_) (up (4*L).toNat)
  obtain ⟨⟨z, hz, e⟩, _⟩ := hm x y hx hy
  have := b x z (S.mono hx) hz; have := b z y hz (S.mono hy)
  congr 1; omega

end Pos

/-- The tables without the origin, if the tests hold for them. -/
def tables (T : Origin S) (first : ∀ {i A a}, i + 2 ≤ S.d → S.D i a → T.Pos (i+2) A →
      ∃ m, S.D (i+1) m ∧ S.Face (i+2) A a m ∧ ∀ x, S.Face (i+2) A a x → ¬S.lt x m)
    (row : ∀ {i A a}, i + 2 ≤ S.d → S.D i a → T.Pos (i+2) A → (∀ x, S.Face (i+2) A a x → ¬S.lt a x) →
      ∃ t, S.D (i+1) t ∧ ∀ x, S.D (i+2) x → (S.E t x ↔ S.Face (i+2) A a x)) : LevelTables S where
  Vis := T.Pos
  bounded h := by
    obtain ⟨L, L0, b⟩ := Pos.bdd h
    exact ⟨L.toNat, fun x y hx hy => by have := b x y hx hy; omega⟩
  first := first
  row := row
end Origin

namespace Levels
variable {U : Type u} {L : Levels U} {F : Ultra}

/-- Visible with a standard bound. -/
def BVis {L : Levels U} (T : ∀ k, LevelTables (L.S k)) (F : Ultra) (i : Nat) (A : L.Point F → L.Point F → Int) : Prop :=
  ∃ B, Repr T F i A B ∧ ∃ K : Int, 0 ≤ K ∧
    F.big fun k => ∀ x, (L.S k).D i x → ∀ y, (L.S k).D i y → -K ≤ B k x y ∧ B k x y ≤ K

theorem bvis_bit {T : ∀ k, LevelTables (L.S k)} {i} {R : Nat → U → U → Prop}
    (h : F.big fun k => (T k).Vis i fun x y => bit (R k x y)) :
    BVis T F i fun x y => bit (F.big fun k => R k (x.at_ k) (y.at_ k)) :=
  ⟨_, repr_bit h, 1, by omega, F.all fun k x _ y _ => by have := bit_range (R k x y); omega⟩

variable (L F) in
/-- **Compactness for the rule with one motion**, for labels of any type. -/
noncomputable def motionChain {s} (O : ∀ k, Origin (L.S k)) (T : ∀ k, LevelTables (L.S k))
    (e : ∀ k, (T k).Vis = (O k).Pos) (six : ∀ k, (T k).Six s) : MotionChain (L.Point F) s where
  lt := L.lt F
  irrefl := lt_irrefl
  trans := lt_trans
  tri := lt_tri
  D := L.D F
  mono1 := mono
  cover x := x.2
  p := L.p F
  q := L.q F
  p_mem := p_mem
  q_mem := q_mem
  p_lt_q := p_lt_q
  p_le x := x.2.elim fun _ h => p_le h
  E := L.E F
  E_lt := E_lt
  Vis := BVis T F
  ext := fun e ⟨B, h, k⟩ => ⟨B, ⟨h.1, fun x y hx hy => e x y hx hy ▸ h.2 x y hx hy⟩, k⟩
  bdd := fun ⟨B, h, K, K0, k⟩ => ⟨K, K0, fun x y hx hy => F.const (F.mono (fun _ h => by
    have := h.1 _ h.2.1 _ h.2.2.1; have := h.2.2.2; omega) (F.and k (F.and hx (F.and hy (h.2 x y hx hy)))))⟩
  flip := fun ⟨B, h, K, K0, k⟩ => ⟨fun k x y => B k y x, ⟨F.mono (fun k h => by
      rw [e k] at h ⊢; exact .flip h) h.1,
    fun x y hx hy => h.2 y x hy hx⟩, K, K0, F.mono (fun _ h x hx y hy => h y hy x hx) k⟩
  const {i} c := ⟨fun _ _ _ => c, ⟨F.mono (fun k (h : i + 1 ≤ (L.S k).d) => by rw [e k]; exact .const c (by omega)) (deep (i+1)),
    fun _ _ _ _ => F.all fun _ => rfl⟩, (c.natAbs : Int), by omega, F.all fun _ _ _ _ _ => by dsimp only; omega⟩
  add := fun ⟨B, h, K, K0, k⟩ ⟨B', h', K', K0', k'⟩ => ⟨fun k x y => B k x y + B' k x y,
    ⟨F.mono (fun k h => by rw [e k] at h ⊢; exact .add h.1 h.2) (F.and h.1 h'.1), fun x y hx hy =>
      F.mono (fun _ h => by dsimp only; rw [h.1, h.2]) (F.and (h.2 x y hx hy) (h'.2 x y hx hy))⟩,
    K + K', by omega, F.mono (fun _ h x hx y hy => by
      have := h.1 x hx y hy; have := h.2 x hx y hy; dsimp only; omega) (F.and k k')⟩
  smul := fun c ⟨B, h, K, K0, k⟩ => by
    obtain ⟨M, M0, m⟩ := Squares.range_bound (fun a => c * a) K (2*K+1).toNat
    refine ⟨fun k x y => c * B k x y, ⟨F.mono (fun k h => by rw [e k] at h ⊢; exact .smul c h) h.1, fun x y hx hy =>
      F.mono (fun _ h => by dsimp only; rw [h]) (h.2 x y hx hy)⟩, M, M0, F.mono (fun _ h x hx y hy => ?_) k⟩
    obtain ⟨n, hn, e⟩ := Squares.index (h x hx y hy)
    dsimp only; rw [e]; exact m n hn
  vis_lt {i} := bvis_bit (T := T) (R := fun k => (L.S k).lt)
    (F.mono (fun k (h : i + 2 ≤ (L.S k).d) => by rw [e k]; exact .lt (by omega)) (deep (i+2)))
  vis_inc {i} := by
    have h := bvis_bit (F := F) (T := T) (i := i) (F.mono (fun k (h : i + 1 ≤ (L.S k).d) => by
      rw [e k]; exact Origin.Pos.inc (T := O k) (i := i) (by omega)) (deep (i+1)))
    have e : ∀ x y : L.Point F, (F.big fun k => ¬x.at_ k = y.at_ k ∧
        ¬((L.S k).E (x.at_ k) (y.at_ k) ∨ (L.S k).E (y.at_ k) (x.at_ k))) ↔
        (¬x = y ∧ ¬(L.E F x y ∨ L.E F y x)) := fun x y =>
      F.big_and.trans (and_congr (F.big_not.trans (not_congr big_eq))
        (F.big_not.trans (not_congr F.big_or)))
    have e' := funext fun x => funext fun y => congrArg bit (propext (e x y))
    exact e' ▸ h
  vis_first {i} := by
    refine ⟨fun k x _ => bit (x = (L.S k).p), ⟨F.mono (fun k (h : i + 4 ≤ (L.S k).d) => by
      rw [e k]; exact .first (by omega) fun j hj x hx =>
        let ⟨t, ht, l, _⟩ := (six k).empty (i := j) (by omega); ⟨t, ht, l x hx⟩) (deep (i+4)), fun x y _ _ => ?_⟩, 1, by omega,
      F.all fun k x _ y _ => by have := bit_range (x = (L.S k).p); dsimp only; omega⟩
    rcases bit_cases (x = L.p F) with ⟨h, e⟩ | ⟨h, e⟩
    · dsimp only; rw [e]; subst h; exact F.mono (fun _ => bit_true) p_spec
    · dsimp only; rw [e]
      exact F.mono (fun k h => bit_false fun e => h.1 (e.trans h.2.symm))
        (F.and (F.big_not.2 fun k => h (big_eq.1 k)) p_spec)
  sq := by
    rintro i A Q G ⟨B, h, K, K0, k⟩ sp
    have hv : F.big fun k => (O k).Pos (i+1) (B k) := F.mono (fun k h => by rw [e k] at h; exact h) h.1
    have ex : ∀ k, ∃ m : U → U → Int, (O k).Pos (i+1) (B k) → ∀ x y, (L.S k).D i x → (L.S k).D i y →
        (∃ z, (L.S k).D (i+1) z ∧ m x y = B k x z + B k z y) ∧ ∀ z, (L.S k).D (i+1) z → m x y ≤ B k x z + B k z y := fun k => by
      by_cases q : (O k).Pos (i+1) (B k)
      · exact ⟨fun x y => (Origin.Pos.least_turn q x y).choose, fun _ x y => (Origin.Pos.least_turn q x y).choose_spec⟩
      · exact ⟨fun _ _ => 0, fun h => absurd h q⟩
    let m k := (ex k).choose
    have hm : F.big fun k => ∀ x y, (L.S k).D i x → (L.S k).D i y → (∃ z, (L.S k).D (i+1) z ∧ m k x y = B k x z + B k z y) ∧
        ∀ z, (L.S k).D (i+1) z → m k x y ≤ B k x z + B k z y := F.mono (fun k h => (ex k).choose_spec h) hv
    obtain ⟨M, M0, hM⟩ := Squares.range_bound G (2*K) (2*(2*K)+1).toNat
    refine ⟨fun k x y => G (m k x y), ⟨F.mono (fun k (h : i + 2 ≤ (L.S k).d ∧ _ ∧ _) => by
      rw [e k]; exact Origin.Pos.sq (by omega) h.2.1 h.2.2 G)
      (F.and (deep (i+2)) (F.and hv hm)), fun x y hx hy => ?_⟩, M, M0, F.mono (fun j h x hx y hy => ?_) (F.and k hm)⟩
    · obtain ⟨t, ⟨z, hz, e⟩, l, f⟩ := sp x y hx hy
      obtain ⟨w, hw, ew⟩ := big_ex.1 (F.mono (fun k h => (h.1 (x.at_ k) (y.at_ k) h.2.1 h.2.2).1) (F.and hm (F.and hx hy)))
      have lw := l w hw
      refine F.mono ?_ (F.and (F.and hm (F.and hx hy)) (F.and ew (F.and hz (F.and (F.and (h.2 x z (mono hx) hz) (h.2 z y hz (mono hy)))
        (F.and (h.2 x w (mono hx) hw) (h.2 w y hw (mono hy)))))))
      rintro k ⟨⟨hm, dx, dy⟩, ew, hz, ⟨a, b⟩, c, d⟩
      have := (hm (x.at_ k) (y.at_ k) dx dy).2 _ hz
      dsimp only
      rw [f]; congr 1; omega
    · obtain ⟨h, hm⟩ := h
      obtain ⟨⟨z, hz, e⟩, _⟩ := hm x y hx hy
      have b1 := h x ((L.S j).mono hx) z hz
      have b2 := h z hz y ((L.S j).mono hy)
      obtain ⟨n, hn, e⟩ := Squares.index (L := 2*K) (a := m j x y) (by omega)
      dsimp only
      rw [e]; exact hM n hn
  first := by
    rintro i A a ha ⟨B, h, _⟩
    obtain ⟨m, hm, r⟩ := request (F.mp (F.and (deep (L := L) (i+2)) (F.and ha h.1))
      fun k ⟨d, ha, v⟩ => (T k).first d ha v)
    obtain ⟨r1, r2⟩ := F.big_and.1 r
    exact ⟨m, hm, ((face h (mono2 ha) m).2 r1).2, fun x hx fx => F.big_not.1 (F.mono (fun k h =>
      h.1 _ h.2) (F.and r2 ((face h (mono2 ha) x).1 ⟨hx, fx⟩)))⟩
  row := by
    rintro i A a ha ⟨B, h, _⟩ b
    obtain ⟨t, ht, l, r⟩ := rows six h ha fun x hx => ⟨a, ha, b x hx.1 hx.2⟩
    exact ⟨t, ht, l, fun x hx => (r x hx).trans (and_iff_right hx)⟩
  empty := empties six
  limit := limit
  top := tops
  six := fun hc tc ⟨_, h, _⟩ ab cert => Levels.six six hc tc h ab cert

end Levels
end Samples
