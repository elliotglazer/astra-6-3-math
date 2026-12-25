import ArithmeticStandard
import MotionArithmetic
import MotionExistence
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! In the standard model the rules stated inside models of arithmetic are the
rules for finite lists. The latter use integer tables, and the former nonnegative
ones up to constants and positive factors. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples
open Existence (sixVertex_of_isix isix_of_sixVertex)

/-- Some positive multiple of a table is in the class `V`. -/
def UpTo (V : (ℕ → ℕ → ℤ) → Prop) (A : ℕ → ℕ → ℕ) : Prop := ∃ c : ℕ, 0 < c ∧ V fun x y => (c:ℤ) * A x y

namespace UpTo
variable {V : (ℕ → ℕ → ℤ) → Prop} (sm : ∀ {A} (c : ℤ), V A → V fun x y => c * A x y)
include sm

theorem scale {A : ℕ → ℕ → ℕ} {c : ℕ} (h : V fun x y => (c:ℤ) * A x y) (k : ℕ) : V fun x y => ((k * c : ℕ) : ℤ) * A x y := by
  have := sm k h
  convert this using 3; push_cast; ring

/-- Two tables have a common factor. -/
theorem common {V'} (sm' : ∀ {A} (c : ℤ), V' A → V' fun x y => c * A x y) {A B : ℕ → ℕ → ℕ} (h : UpTo V A) (k : UpTo V' B) :
    ∃ c : ℕ, 0 < c ∧ V (fun x y => (c:ℤ) * A x y) ∧ V' fun x y => (c:ℤ) * B x y := by
  obtain ⟨c, c0, h⟩ := h
  obtain ⟨c', c0', k⟩ := k
  exact ⟨c' * c, Nat.mul_pos c0' c0, scale sm h c', by rw [mul_comm c' c]; exact scale sm' k c⟩

variable {S : ℕ → Prop} (ex : ∀ {A B}, (∀ x y, S x → S y → A x y = B x y) → V A → V B)
  (ad : ∀ {A B}, V A → V B → V fun x y => A x y + B x y)
include ex

theorem ext {A B : ℕ → ℕ → ℕ} (e : ∀ x y, S x → S y → A x y = B x y) : UpTo V A → UpTo V B := fun ⟨c, c0, h⟩ =>
  ⟨c, c0, ex (fun x y hx hy => by rw [e x y hx hy]) h⟩
theorem mul {A : ℕ → ℕ → ℕ} (c : ℕ) : UpTo V A → UpTo V fun x y => c * A x y := fun ⟨k, k0, h⟩ =>
  ⟨k, k0, ex (fun x y _ _ => by push_cast; ring) (sm c h)⟩
theorem div {A : ℕ → ℕ → ℕ} {c : ℕ} (c0 : c ≠ 0) : UpTo V (fun x y => c * A x y) → UpTo V A := fun ⟨k, k0, h⟩ =>
  ⟨k * c, Nat.mul_pos k0 (Nat.pos_of_ne_zero c0), ex (fun x y _ _ => by push_cast; ring) h⟩
include ad
theorem add {A B : ℕ → ℕ → ℕ} (h : UpTo V A) (k : UpTo V B) : UpTo V fun x y => A x y + B x y := by
  obtain ⟨c, c0, h, k⟩ := common sm sm h k
  exact ⟨c, c0, ex (fun x y _ _ => by push_cast; ring) (ad h k)⟩
theorem sub {A B T : ℕ → ℕ → ℕ} (h : UpTo V A) (k : UpTo V B) (e : ∀ x y, S x → S y → A x y = B x y + T x y) : UpTo V T := by
  obtain ⟨c, c0, h, k⟩ := common sm sm h k
  exact ⟨c, c0, ex (fun x y hx hy => by rw [e x y hx hy]; push_cast; ring) (ad h (sm (-1) k))⟩
theorem sum {A : ℕ → ℕ → ℕ → ℕ} {T : ℕ → ℕ → ℕ} {b : ℕ} (z : V fun _ _ => 0) (h : ∀ k < b, UpTo V (A k))
    (e : ∀ x y, S x → S y → IsSum b (fun k => A k x y) (T x y)) : UpTo V T := by
  have key : ∀ n ≤ b, UpTo V fun x y => ∑ k ∈ Finset.range n, A k x y := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨1, one_pos, by simpa using z⟩
    | succ n ih =>
      intro hn
      refine ext sm ex (fun x y _ _ => ?_) (add sm ex ad (ih (by omega)) (h n (by omega)))
      rw [Finset.sum_range_succ]
  refine ext sm ex (fun x y hx hy => ?_) (key b le_rfl)
  obtain ⟨P, _, P0, Ps, Pb⟩ := e x y hx hy
  have : ∀ n, P n = ∑ k ∈ Finset.range n, A k x y := fun n => by
    induction n with
    | zero => exact P0
    | succ n ih => rw [Ps, ih, Finset.sum_range_succ]
  rw [← Pb, this]
end UpTo

/-- An integer table equal to one in the class `W` up to a constant. -/
def Shift (S : ℕ → Prop) (W : (ℕ → ℕ → ℕ) → Prop) (A : ℕ → ℕ → ℤ) : Prop :=
  ∃ (k : ℤ) (B : ℕ → ℕ → ℕ), W B ∧ ∀ x y, S x → S y → (B x y : ℤ) = A x y + k

namespace Shift
variable {S : ℕ → Prop} {W : (ℕ → ℕ → ℕ) → Prop} {A B : ℕ → ℕ → ℤ}

theorem ext (e : ∀ x y, S x → S y → A x y = B x y) : Shift S W A → Shift S W B := fun ⟨k, P, h, f⟩ =>
  ⟨k, P, h, fun x y hx hy => by rw [f x y hx hy, e x y hx hy]⟩
theorem bit {R : ℕ → ℕ → Prop} (h : W fun x y => ibit ℕ (R x y)) : Shift S W fun x y => bit (R x y) :=
  ⟨0, _, h, fun x y _ _ => by by_cases r : R x y <;> simp [ibit, Samples.bit, r]⟩
variable (l : Linear S W)
include l
theorem const (c : ℤ) : Shift S W fun _ _ => c := ⟨(c.natAbs : ℤ), _, l.const (c + c.natAbs).toNat, fun _ _ _ _ => by
  show (((c + c.natAbs).toNat : ℕ) : ℤ) = c + c.natAbs; omega⟩
theorem add : Shift S W A → Shift S W B → Shift S W fun x y => A x y + B x y := fun ⟨k, P, h, f⟩ ⟨k', P', h', f'⟩ =>
  ⟨k + k', _, l.add h h', fun x y hx hy => by push_cast; rw [f x y hx hy, f' x y hx hy]; ring⟩

variable {M : ℕ} (hS : ∀ x, S x → x < M)
include hS
theorem bound (A : ℕ → ℕ → ℤ) : ∃ L : ℕ, ∀ x y, S x → S y → -(L:ℤ) ≤ A x y ∧ A x y ≤ L := by
  refine ⟨∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M, (A x y).natAbs, fun x y hx hy => ?_⟩
  have h1 := Finset.single_le_sum (f := fun y => (A x y).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (hS y hy))
  have h2 := Finset.single_le_sum (f := fun x => ∑ y ∈ Finset.range M, (A x y).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (hS x hx))
  omega
/-- The constant can be any large number. -/
theorem large (h : Shift S W A) : ∃ L : ℕ, ∀ m : ℕ, L ≤ m → W fun x y => (A x y + m).toNat := by
  obtain ⟨k, P, h, f⟩ := h
  obtain ⟨L, b⟩ := bound l hS A
  refine ⟨L + k.natAbs, fun m hm => l.sub (l.add h (l.const (m - k).toNat)) (l.const 0) fun x y hx hy => ?_⟩
  have := f x y hx hy; have := b x y hx hy
  omega
theorem neg (h : Shift S W A) : Shift S W fun x y => -A x y := by
  obtain ⟨k, P, h, f⟩ := h
  obtain ⟨L, b⟩ := bound l hS fun x y => (P x y : ℤ)
  refine ⟨L - k, _, l.sub (T := fun x y => L - P x y) (l.const L) h fun x y hx hy => ?_, fun x y hx hy => ?_⟩
  · have := b x y hx hy; omega
  · show ((L - P x y : ℕ) : ℤ) = -A x y + (L - k)
    have := b x y hx hy; have := f x y hx hy; omega

theorem smul (mu : ∀ {A : ℕ → ℕ → ℕ} (c : ℕ), W A → W fun x y => c * A x y) (c : ℤ) (h : Shift S W A) : Shift S W fun x y => c * A x y := by
  have pos : ∀ n : ℕ, Shift S W fun x y => (n:ℤ) * A x y := fun n => by
    obtain ⟨k, P, h, f⟩ := h
    exact ⟨n * k, _, mu n h, fun x y hx hy => by push_cast; rw [f x y hx hy]; ring⟩
  rcases Int.eq_nat_or_neg c with ⟨n, rfl | rfl⟩
  · exact pos n
  · exact ext (fun _ _ _ _ => by ring) (neg l hS (pos n))
theorem div (di : ∀ {A : ℕ → ℕ → ℕ} {c : ℕ}, c ≠ 0 → W (fun x y => c * A x y) → W A)
    (ex : ∀ {A B}, (∀ x y, S x → S y → A x y = B x y) → W A → W B) {c : ℤ} (c0 : c ≠ 0)
    (h : Shift S W fun x y => c * A x y) : Shift S W A := by
  have pos : ∀ {n : ℕ}, n ≠ 0 → Shift S W (fun x y => (n:ℤ) * A x y) → Shift S W A := fun {n} n0 h => by
    obtain ⟨L, h⟩ := large l hS h
    obtain ⟨L', b⟩ := bound l hS A
    refine ⟨(L + L' : ℕ), fun x y => (A x y + (L + L' : ℕ)).toNat, di n0 (ex (fun x y hx hy => ?_)
      (h (n * (L + L')) (by have := Nat.le_mul_of_pos_left (L + L') (Nat.pos_of_ne_zero n0); omega))), fun x y hx hy => ?_⟩
    · have := b x y hx hy
      have p : 0 ≤ A x y + (L + L' : ℕ) := by push_cast; omega
      have q : (n:ℤ) * A x y + (n * (L + L') : ℕ) = n * (A x y + (L + L' : ℕ)) := by push_cast; ring
      have q' := mul_nonneg (Int.natCast_nonneg n) p
      refine Int.natCast_inj.1 ?_
      show (((n:ℤ) * A x y + (n * (L + L') : ℕ)).toNat : ℤ) = ((n * (A x y + (L + L' : ℕ)).toNat : ℕ) : ℤ)
      rw [q, Int.toNat_of_nonneg q', Int.natCast_mul, Int.toNat_of_nonneg p]
    · have := b x y hx hy; push_cast; omega
  rcases Int.eq_nat_or_neg c with ⟨n, rfl | rfl⟩
  · exact pos (by simpa using c0) h
  · exact pos (by simpa using c0) (ext (fun _ _ _ _ => by ring) (neg l hS h))
end Shift

namespace IList
variable {d : ℕ} (L : IList ℕ d)

/-- An internal list of the standard model as a finite list. -/
def choice : Choice d where
  n := L.n
  pos := L.pos
  grow := L.grow
  Up := L.Up
  up := L.up
  up_mono := L.up_mono
  up_first := L.up_first
  E := L.E
  E_lt := L.E_lt

/-- The tests agree, if the tables do up to constants and positive factors. -/
theorem tests_iff {W : ℕ → (ℕ → ℕ → ℕ) → Prop} {V : ℕ → (ℕ → ℕ → ℤ) → Prop} {s : ℕ}
    (h1 : ∀ {i A}, W i A → UpTo (V i) A) (h2 : ∀ {i A}, V i A → Shift (L.D i) (W i) A) :
    L.Tests W s ↔ L.choice.Tests V s := by
  let mk (P : ℕ → Prop) : List ℕ := (List.range (2 * L.n d + 1)).filter fun x => decide (P x)
  have hmk : ∀ {P : ℕ → Prop}, (∀ x, P x → x ≤ 2 * L.n d) → ∀ x, x ∈ mk P ↔ P x := by
    intro P h x
    simp only [mk, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun k => ⟨Nat.lt_succ_of_le (h x k), k⟩⟩
  have nd : ∀ P, (mk P).Nodup := fun P => List.nodup_range.filter _
  have up : ∀ {i a}, L.D i a → L.D (i+2) a := fun h => D_mono (D_mono h)
  constructor
  · intro t
    have f : ∀ {i A a}, V (i+2) A → L.D i a → ∃ B, W (i+2) B ∧ L.Face (i+2) B a = L.choice.tables.Face (i+2) A a := fun {i A a} hA ha => by
      obtain ⟨k, B, hB, e⟩ := h2 hA
      refine ⟨B, hB, funext fun x => propext (and_congr_right fun hx => forall₂_congr fun z hz => ?_)⟩
      have := e z a hz (up ha); have := e x a hx (up ha)
      omega
    refine ⟨fun {i A a} hi ha hA ne => ?_, fun {i A a} hi ha hA b => ?_, t.empty, fun {i A a} hi ha hA b K Y nY hK hY six x hx => ?_⟩ <;>
      obtain ⟨B, hB, e⟩ := f hA ha
    · rw [← e] at ne ⊢; exact t.first hi ha hB ne
    · rw [← e] at b ⊢; exact t.row hi ha hB b
    · rw [← e] at b hx hY
      exact t.six hi ha hB b (isix_of_sixVertex nY hK hY (fun t h => Nat.lt_succ_of_le (D_le h.1)) six) x hx
  · intro t
    have f : ∀ {i A a}, W (i+2) A → ∃ B, V (i+2) B ∧ L.choice.tables.Face (i+2) B a = L.Face (i+2) A a := fun {i A a} hA => by
      obtain ⟨c, c0, h⟩ := h1 hA
      refine ⟨_, h, funext fun x => propext (and_congr_right fun hx => forall₂_congr fun z hz => ?_)⟩
      rw [mul_le_mul_iff_right₀ (by exact_mod_cast c0)]; exact Int.ofNat_le
    refine ⟨fun {i A a} hi ha hA ne => ?_, fun {i A a} hi ha hA b => ?_, t.empty, fun {i A a} hi ha hA b six x hx => ?_⟩ <;>
      obtain ⟨B, hB, e⟩ := f (a := a) hA
    · rw [← e] at ne ⊢; exact t.first hi ha hB ne
    · rw [← e] at b ⊢; exact t.row hi ha hB b
    · rw [← e] at b hx six
      have hK := hmk (P := fun k => L.D (i+2+s) k ∧ ∃ c, L.D i c ∧ k ≤ c) fun _ h => D_le h.1
      have hY := hmk (P := fun t => L.D (i+1) t ∧ L.choice.tables.Face (i+2) B a t) fun _ h => D_le h.1
      exact t.six hi ha hB b _ _ (nd _) hK hY (sixVertex_of_isix (b := 2 * L.n d + 1) (nd _) hK hY
        (fun t h => Nat.lt_succ_of_le (D_le h.1)) six) x hx

theorem ibit_cast (p : Prop) : ((ibit ℕ p : ℕ) : ℤ) = bit p := by by_cases h : p <;> simp [ibit, bit, h]

theorem gram_cast (x y : ℕ) : (L.gram x y : ℤ) = if x = y then ((4 * L.n d : ℕ) : ℤ) else bit (¬(L.E y x ∨ L.E x y)) := by
  unfold gram; split
  · rfl
  · exact ibit_cast _
theorem gram0_cast (x y : ℕ) : (L.gram0 x y : ℤ) = L.choice.gram x y := by
  unfold gram0 Choice.gram; split
  · rfl
  · exact L.gram_cast x y

theorem vis_ext {i A B} (e : ∀ x y, L.D i x → L.D i y → A x y = B x y) (h : L.choice.Vis i A) : L.choice.Vis i B :=
  Choice.Vis.ext (C := L.choice) e h
theorem sq_ext {i A B} (e : ∀ x y, L.D0 i x → L.D0 i y → A x y = B x y) (h : L.choice.Sq i A) : L.choice.Sq i B :=
  Choice.Sq.ext (C := L.choice) e h

theorem vis_of_tab {i A} (h : L.Tab i A) : UpTo (L.choice.Vis i) A := by
  have one : ∀ {i} {A : ℕ → ℕ → ℕ}, L.choice.Vis i (fun x y => (A x y : ℤ)) → UpTo (L.choice.Vis i) A := fun h =>
    ⟨1, one_pos, by simpa using h⟩
  induction h with
  | ext e _ ih => exact .ext .smul L.vis_ext e ih
  | const c hi => exact one (.const c hi)
  | lt hi => exact one (by simpa only [ibit_cast] using .lt hi)
  | gt hi => exact one (by simpa only [ibit_cast] using .gt hi)
  | gram hi => exact one (by simpa only [gram_cast] using .matrix hi)
  | add _ _ a b => exact .add .smul L.vis_ext .add a b
  | sub _ _ e a b => exact .sub .smul L.vis_ext .add a b e
  | mul c _ a => exact .mul .smul L.vis_ext c a
  | div c0 _ a => exact .div .smul L.vis_ext c0 a
  | sum b hi _ _ e a => exact .sum .smul L.vis_ext .add (.const 0 hi) a e
  | prod hi _ _ sp a b =>
    obtain ⟨c, c0, a, b⟩ := UpTo.common .smul .smul a b
    refine ⟨c, c0, .prod hi a b fun x y hx hy => ?_⟩
    obtain ⟨⟨z, hz, e⟩, l⟩ := sp x y hx hy
    refine ⟨⟨z, hz, by rw [e]; push_cast; ring⟩, fun z hz => ?_⟩
    have := Nat.mul_le_mul_left c (l z hz)
    zify at this; linarith

theorem sq_of_sq {i A} (h : L.Sq i A) : UpTo (L.choice.Sq i) A := by
  have one : ∀ {i} {A : ℕ → ℕ → ℕ}, L.choice.Sq i (fun x y => (A x y : ℤ)) → UpTo (L.choice.Sq i) A := fun h =>
    ⟨1, one_pos, by simpa using h⟩
  induction h with
  | ext e _ ih => exact .ext .smul L.sq_ext e ih
  | const c hi => exact one (.const c hi)
  | lt hi => exact one (by simpa only [ibit_cast] using .lt hi)
  | gt hi => exact one (by simpa only [ibit_cast] using .gt hi)
  | gram hi => exact one (by simpa only [gram0_cast] using .gram hi)
  | add _ _ a b => exact .add .smul L.sq_ext .add a b
  | sub _ _ e a b => exact .sub .smul L.sq_ext .add a b e
  | mul c _ a => exact .mul .smul L.sq_ext c a
  | div c0 _ a => exact .div .smul L.sq_ext c0 a
  | sum b hi _ _ e a => exact .sum .smul L.sq_ext .add (.const 0 hi) a e
  | sq hi _ sp a =>
    obtain ⟨c, c0, a⟩ := a
    refine ⟨c, c0, .sq hi a fun x y hx hy => ?_⟩
    obtain ⟨⟨z, hz, e⟩, l⟩ := sp x y hx hy
    refine ⟨⟨z, hz, by rw [e]; push_cast; ring⟩, fun z hz => ?_⟩
    have := Nat.mul_le_mul_left c (l z hz)
    zify at this; linarith

theorem tab_of_vis {i A} (h : L.choice.Vis i A) : Shift (L.D i) (L.Tab i) A := by
  have lt : ∀ {i} x, L.D i x → x < 2 * L.n d + 1 := fun x h => Nat.lt_succ_of_le (D_le h)
  have ok : ∀ {i A}, L.choice.Vis i A → i ≤ d := fun h => by
    induction h with
    | prod h => omega
    | _ => assumption
  induction h with
  | ext e _ ih => exact .ext e ih
  | const c hi => exact .const (linear hi) c
  | lt hi => exact .bit (.lt hi)
  | gt hi => exact .bit (.gt hi)
  | matrix hi => exact ⟨0, _, .gram hi, fun x y _ _ => by rw [gram_cast, add_zero]; rfl⟩
  | add a _ ih ih' => exact .add (linear (ok a)) ih ih'
  | smul c a ih => exact .smul (linear (ok a)) lt .mul c ih
  | @prod i A B T hi _ _ sp a b =>
    obtain ⟨k, P, hP, e⟩ := a
    obtain ⟨k', P', hP', e'⟩ := b
    have eq : ∀ x y z, L.D _ x → L.D _ y → L.D _ z → _ := fun x y z hx hy hz => congrArg₂ (· + ·) (e x z (D_mono hx) hz) (e' z y hz (D_mono hy))
    refine ⟨k + k', _, .prod (T := fun x y => (T x y + (k + k')).toNat) hi hP hP' fun x y hx hy => ?_, fun x y hx hy => ?_⟩
    all_goals obtain ⟨⟨z, hz, f⟩, l⟩ := sp x y hx hy
    · refine ⟨⟨z, hz, ?_⟩, fun w hw => ?_⟩
      · have := eq x y z hx hy hz; omega
      · have := eq x y w hx hy hw; have := l w hw; omega
    · have := eq x y z hx hy hz; omega

theorem sq_of_choice {i A} (h : L.choice.Sq i A) : Shift (L.D0 i) (L.Sq i) A := by
  have lt : ∀ {i} x, L.D0 i x → x < 2 * L.n d + 1 := fun x h => by
    rcases h with h | h
    · omega
    · exact Nat.lt_succ_of_le (D_le h)
  induction h with
  | ext e _ ih => exact .ext e ih
  | const c hi => exact .const (linear0 hi) c
  | lt hi => exact .bit (.lt hi)
  | gt hi => exact .bit (.gt hi)
  | gram hi => exact ⟨0, _, .gram hi, fun x y _ _ => by rw [gram0_cast, add_zero]⟩
  | add a _ ih ih' => exact .add (linear0 a.depth) ih ih'
  | smul c a ih => exact .smul (linear0 a.depth) lt .mul c ih
  | div c0 a ih => exact .div (linear0 a.depth) lt .div .ext c0 ih
  | @sq i A T hi _ sp a =>
    obtain ⟨k, P, hP, e⟩ := a
    have eq : ∀ x y z, L.D0 _ x → L.D0 _ y → L.D0 _ z → _ := fun x y z hx hy hz => congrArg₂ (· + ·) (e x z (D0_mono hx) hz) (e z y hz (D0_mono hy))
    refine ⟨k + k, _, .sq (T := fun x y => (T x y + (k + k)).toNat) hi hP fun x y hx hy => ?_, fun x y hx hy => ?_⟩
    all_goals obtain ⟨⟨z, hz, f⟩, l⟩ := sp x y hx hy
    · refine ⟨⟨z, hz, ?_⟩, fun w hw => ?_⟩
      · have := eq x y z hx hy hz; omega
      · have := eq x y w hx hy hw; have := l w hw; omega
    · have := eq x y z hx hy hz; omega

/-- **In the standard model the six-vertex rule is the one for finite lists.** -/
theorem passes_iff_choice {s : ℕ} : L.Passes s ↔ L.choice.Passes s := L.tests_iff L.vis_of_tab L.tab_of_vis

/-- **In the standard model the rule with one motion is the one for finite lists**,
which `Motions` relates to Euclidean space. -/
theorem oneMotion_iff_choice {s : ℕ} : L.OneMotion s ↔ L.choice.OneMotion s :=
  L.tests_iff L.sq_of_sq fun h =>
    let ⟨k, B, hB, e⟩ := L.sq_of_choice h; ⟨k, B, hB, fun x y hx hy => e x y (.inr hx) (.inr hy)⟩
end IList

/-- **The selection scheme for one motion holds in the standard model**, for every
delay. -/
theorem motion_selection (k : ℕ) : SelectionOf ℕ fun C => C.OneMotion k := fun d X _ _ unb =>
  let ⟨s, h⟩ := Existence.exists_seq (A := X) (fun m => let ⟨x, hx, l⟩ := unb m; ⟨x, l.le, hx⟩) d
  ⟨s.ilist, s.ilist.oneMotion_iff_choice.2 (s.oneMotion k), fun i _ => h i⟩

end Samples
