import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.LinearCombination
import Existence
import ArithmeticStrength

/-! The schemes hold in the standard model. The lists of `Existence` pass the
rule stated inside a model of arithmetic. -/

open Classical

namespace Samples.Existence
open Ordinal

/-- Relations on finitely many numbers are definable. -/
theorem def_finite {R : ℕ → ℕ → Prop} (b : ℕ) (h : ∀ x y, R x y → x < b ∧ y < b) : D2 R := by
  have : Dfn fun e : Fin 2 → ℕ => ∃ i : Fin b, ∃ j : Fin b, (e 0 = i.1 ∧ e 1 = j.1) ∧ R i.1 j.1 :=
    .fin fun i => .fin fun j => .and (.and (.eq (.var 0) (.con _)) (.eq (.var 1) (.con _))) (.const _)
  exact this.iff fun e => ⟨fun ⟨i, j, ⟨a, b⟩, r⟩ => by rw [a, b]; exact r,
    fun r => ⟨⟨_, (h _ _ r).1⟩, ⟨_, (h _ _ r).2⟩, ⟨rfl, rfl⟩, r⟩⟩

theorem df_finite (b : ℕ) {f : ℕ → ℕ} (h : ∀ x, b ≤ x → f x = 0) : DF f := by
  have : Dfn fun e : Fin 2 → ℕ => (∃ i : Fin b, e 0 = i.1 ∧ e 1 = f i.1) ∨ (b ≤ e 0 ∧ e 1 = 0) :=
    .or (.fin fun i => .and (.eq (.var 0) (.con _)) (.eq (.var 1) (.con _)))
      (.and (.le (.con b) (.var 0)) (.eq (.var 1) (.con 0)))
  refine this.iff fun e => ⟨?_, fun r => ?_⟩
  · rintro (⟨i, a, c⟩ | ⟨a, c⟩)
    · rw [a, c]
    · rw [h _ a, c]
  · by_cases l : e 0 < b
    · exact .inl ⟨⟨_, l⟩, rfl, r.symm⟩
    · exact .inr ⟨not_lt.1 l, by rw [← r]; exact h _ (not_lt.1 l)⟩

/-- Internal sums of standard functions are sums. -/
theorem isSum_range {b : ℕ} {g : ℕ → ℕ} (z : ∀ x, b ≤ x → g x = 0) : IsSum b g (∑ t ∈ Finset.range b, g t) := by
  refine ⟨fun x => if x ≤ b then ∑ t ∈ Finset.range x, g t else ∑ t ∈ Finset.range b, g t, ?_, by simp, fun x => ?_, by simp⟩
  · have d := df_finite (b+1) (f := fun x => if x ≤ b then ∑ t ∈ Finset.range x, g t else 0)
      fun x hx => ite_eq_right (by omega)
    refine DF.congr (DF.ite (P := fun x => x ≤ b) (by show Dfn fun e : Fin 1 → ℕ => e 0 ≤ b; ar) d (.const (∑ t ∈ Finset.range b, g t))) fun x => ?_
    by_cases h : x ≤ b <;> simp [h]
  · dsimp only
    by_cases h : x + 1 ≤ b
    · rw [ite_eq_left h, ite_eq_left (by omega), Finset.sum_range_succ]
    · have z := z x (by omega)
      by_cases k : x = b
      · subst k; simp [z]
      · rw [ite_eq_right h, ite_eq_right (by omega), z, add_zero]

/-- Internal sums of standard functions are sums over lists. -/
theorem isSum_iff {b : ℕ} {Y : List ℕ} (nd : Y.Nodup) {P : ℕ → Prop} (hY : ∀ t, t ∈ Y ↔ P t)
    (hb : ∀ t, P t → t < b) {f : ℕ → ℕ} {v : ℕ} :
    IsSum b (fun t => if P t then f t else 0) v ↔ (v : ℤ) = Cycle.sum Y fun t => (f t : ℤ) := by
  let g t := if P t then f t else 0
  have total : (∑ t ∈ Finset.range b, g t : ℕ) = Cycle.sum Y fun t => (f t : ℤ) := by
    have e1 : Cycle.sum Y (fun t => (f t : ℤ)) = ∑ t ∈ Y.toFinset, (f t : ℤ) := (List.sum_toFinset _ nd).symm
    have e2 : Y.toFinset = (Finset.range b).filter P := by
      ext t; simp only [List.mem_toFinset, hY, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => ⟨hb t h, h⟩, fun h => h.2⟩
    rw [e1, e2, Finset.sum_filter]; push_cast; exact Finset.sum_congr rfl fun t _ => by simp only [g]; split <;> simp
  have sum : IsSum b g (∑ t ∈ Finset.range b, g t) :=
    isSum_range fun x hx => ite_eq_right fun p => absurd (hb x p) (not_lt.2 hx)
  constructor
  · intro h
    rw [← total, h.unique sum fun _ _ => rfl]
  · intro h
    have : v = ∑ t ∈ Finset.range b, g t := by rw [← total] at h; exact_mod_cast h
    exact this ▸ sum

/-- A relation given by its two parts is a relation with integer entries. -/
theorem irel_iff {b : ℕ} {E : ℕ → ℕ → Prop} {K Y : ℕ → Prop} {KL YL : List ℕ} (nd : YL.Nodup)
    (hK : ∀ k, k ∈ KL ↔ K k) (hY : ∀ t, t ∈ YL ↔ Y t) (hb : ∀ t, Y t → t < b) {p q : ℕ → ℕ} (d : DF p ∧ DF q) :
    IRel b E K Y p q ↔ Cycle.Relation E KL YL fun t => (p t : ℤ) - q t := by
  have total : ∀ {f g : ℕ → ℕ}, (∃ v, IsSum b (fun t => if Y t then f t else 0) v ∧
      IsSum b (fun t => if Y t then g t else 0) v) ↔ Cycle.sum YL (fun t => (f t : ℤ) - g t) = 0 := by
    intro f g
    have e : Cycle.sum YL (fun t => (f t : ℤ) - g t) = Cycle.sum YL (fun t => (f t : ℤ)) - Cycle.sum YL fun t => (g t : ℤ) := by
      have := Cycle.sum_add YL (fun t => (f t : ℤ)) fun t => -1 * (g t : ℤ)
      rw [Cycle.sum_mul] at this
      rw [show (fun t => (f t : ℤ) - g t) = fun t => (f t : ℤ) + -1 * (g t : ℤ) from funext fun t => by ring, this]; ring
    simp only [isSum_iff nd hY hb]
    constructor
    · rintro ⟨v, a, c⟩; rw [e, ← a, ← c]; ring
    · intro z
      have n : 0 ≤ Cycle.sum YL fun t => (f t : ℤ) := List.sum_nonneg fun x hx => by
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx; exact Int.natCast_nonneg _
      exact ⟨(Cycle.sum YL fun t => (f t : ℤ)).toNat, by omega, by omega⟩
  have col : ∀ k, (∃ v, IsSum b (fun t => if Y t ∧ E t k then p t else 0) v ∧
      IsSum b (fun t => if Y t ∧ E t k then q t else 0) v) ↔
        Cycle.sum YL (fun t => ((p t : ℤ) - q t) * bit (E t k)) = 0 := fun k => by
    have e : ∀ f : ℕ → ℕ, (fun t => if Y t ∧ E t k then f t else 0) =
        fun t => if Y t then (if E t k then f t else 0) else 0 := fun f => funext fun t => by
      by_cases a : Y t <;> by_cases c : E t k <;> simp [a, c]
    rw [e, e, total]
    refine iff_of_eq (congrArg (· = 0) (congrArg _ (funext fun t => ?_)))
    by_cases c : E t k <;> simp [c, bit]
  exact ⟨fun r => ⟨total.1 r.total, fun k hk => (col k).1 (r.column k ((hK k).1 hk))⟩,
    fun r => ⟨d.1, d.2, total.2 r.1, fun k hk => (col k).2 (r.2 k ((hK k).2 hk))⟩⟩

/-- Internal counting is counting. -/
theorem count_iff {b : ℕ} {Y : ℕ → Prop} {YL : List ℕ} (nd : YL.Nodup) (hY : ∀ t, t ∈ YL ↔ Y t) (hb : ∀ t, Y t → t < b)
    {R : ℕ → Prop} [DecidablePred R] {c : ℕ} :
    IsSum b (fun t => if Y t ∧ R t then 1 else 0) c ↔ Cycle.sum YL (fun t => bit (R t)) = c := by
  have e : (fun t => if Y t ∧ R t then 1 else 0) = fun t => if Y t then (if R t then 1 else 0) else 0 := funext fun t => by
    by_cases a : Y t <;> by_cases c : R t <;> simp [a, c]
  rw [e, isSum_iff nd hY hb (f := fun t => if R t then 1 else 0), eq_comm]
  refine iff_of_eq (congrArg (· = (c : ℤ)) (congrArg _ (funext fun t => ?_)))
  by_cases c : R t <;> simp [c, bit]

/-- The relation spaces of clause (b) agree. -/
theorem sixVertex_of_isix {b : ℕ} {E : ℕ → ℕ → Prop} {K Y : ℕ → Prop} {KL YL : List ℕ} (nd : YL.Nodup)
    (hK : ∀ k, k ∈ KL ↔ K k) (hY : ∀ t, t ∈ YL ↔ Y t) (hb : ∀ t, Y t → t < b) (h : ISix b E K Y) :
    Cycle.SixVertex E KL YL := by
  have rel := fun p q d => irel_iff (p := p) (q := q) nd hK hY hb (E := E) d
  obtain ⟨p, q, r, pos, neg, gen⟩ := h
  have pos := (count_iff nd hY hb).1 pos
  have neg := (count_iff nd hY hb).1 neg
  have rv := (rel p q ⟨r.left, r.right⟩).1 r
  -- divide the generator by the greatest common divisor of its entries
  have ne : YL.toFinset.Nonempty := by
    rw [List.toFinset_nonempty_iff]
    rintro rfl
    exact absurd pos (by simp [Cycle.sum])
  obtain ⟨v, hv, g1⟩ := Finset.extract_gcd (s := YL.toFinset) (fun t => (p t : ℤ) - q t) ne
  set g := YL.toFinset.gcd fun t => (p t : ℤ) - q t
  have hv : ∀ t ∈ YL, (p t : ℤ) - q t = g * v t := fun t ht => hv t (List.mem_toFinset.2 ht)
  have g0 : 0 < g := by
    have n : 0 ≤ g := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
    refine lt_of_le_of_ne n fun e => ?_
    rw [Cycle.sum_zero fun t ht => bit_false (by have := hv t ht; rw [← e, zero_mul] at this; omega)] at pos
    exact absurd pos (by norm_num)
  have scale : ∀ {f : ℕ → ℤ}, Cycle.sum YL (fun t => g * f t) = 0 → Cycle.sum YL f = 0 := fun h => by
    rw [Cycle.sum_mul] at h; exact (mul_eq_zero.1 h).resolve_left g0.ne'
  refine ⟨v, ⟨scale ?_, fun k hk => scale ?_⟩, ?_, ?_, fun μ hμ => ?_⟩
  · rw [← rv.1]; exact Cycle.sum_congr fun t ht => (hv t ht).symm
  · rw [← rv.2 k hk]; exact Cycle.sum_congr fun t ht => by dsimp only; rw [hv t ht, mul_assoc]
  · rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, ← pos]
    refine Cycle.sum_congr fun t ht => congrArg bit (propext ?_)
    have := hv t ht
    rw [← mul_pos_iff_of_pos_left g0, ← this]; omega
  · rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, ← neg]
    refine Cycle.sum_congr fun t ht => congrArg bit (propext ?_)
    have := hv t ht
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := mul_neg_of_pos_of_neg g0 h; omega
    · by_contra n
      have := mul_nonneg g0.le (not_lt.1 n); omega
  -- another relation is an integer multiple
  let p' t := if t ∈ YL then (μ t).toNat else 0
  let q' t := if t ∈ YL then (-μ t).toNat else 0
  have e : ∀ t ∈ YL, (p' t : ℤ) - q' t = μ t := fun t ht => by simp only [p', q', ht, ite_true]; omega
  have out : ∀ t, b ≤ t → t ∉ YL := fun t h k => absurd (hb t ((hY t).1 k)) (not_lt.2 h)
  have r' : IRel b E K Y p' q' := (rel p' q' ⟨df_finite b fun t h => ite_eq_right (out t h),
    df_finite b fun t h => ite_eq_right (out t h)⟩).2
      ⟨(Cycle.sum_congr e).trans hμ.1, fun k hk =>
        (Cycle.sum_congr fun t ht => by dsimp only; rw [e t ht]).trans (hμ.2 k hk)⟩
  obtain ⟨a, c, c', a0, k⟩ := gen p' q' r'
  have k : ∀ t ∈ YL, (a : ℤ) * μ t = ((c' : ℤ) - c) * g * v t * (-1) := fun t ht => by
    have k := k t ((hY t).1 ht)
    have k : (a * p' t + c * q t + c' * p t : ℤ) = a * q' t + c * p t + c' * q t := by exact_mod_cast k
    rw [← e t ht]
    linear_combination k + (c - c' : ℤ) * hv t ht
  have d : (a : ℤ) ∣ ((c' : ℤ) - c) * g * (-1) := by
    have h : (a : ℤ) ∣ YL.toFinset.gcd fun t => (((c' : ℤ) - c) * g * (-1)) * v t :=
      Finset.dvd_gcd fun t ht => ⟨μ t, by rw [k t (List.mem_toFinset.1 ht)]; ring⟩
    rw [Finset.gcd_mul_left, g1, mul_one] at h
    exact (dvd_normalize_iff).1 h
  obtain ⟨m, hm⟩ := d
  refine ⟨m, fun t ht => ?_⟩
  have a1 : (a : ℤ) ≠ 0 := by exact_mod_cast a0
  refine mul_left_cancel₀ a1 ?_
  rw [k t ht]; linear_combination v t * hm

theorem isix_of_sixVertex {b : ℕ} {E : ℕ → ℕ → Prop} {K Y : ℕ → Prop} {KL YL : List ℕ} (nd : YL.Nodup)
    (hK : ∀ k, k ∈ KL ↔ K k) (hY : ∀ t, t ∈ YL ↔ Y t) (hb : ∀ t, Y t → t < b)
    (h : Cycle.SixVertex E KL YL) : ISix b E K Y := by
  obtain ⟨v, r, pos, neg, gen⟩ := h
  let p t := if t ∈ YL then (v t).toNat else 0
  let q t := if t ∈ YL then (-v t).toNat else 0
  have ep : ∀ t ∈ YL, p t = (v t).toNat := fun t ht => ite_eq_left ht
  have eq : ∀ t ∈ YL, q t = (-v t).toNat := fun t ht => ite_eq_left ht
  have out : ∀ t, b ≤ t → t ∉ YL := fun t h k => absurd (hb t ((hY t).1 k)) (not_lt.2 h)
  refine ⟨p, q, (irel_iff nd hK hY hb ⟨df_finite b fun t h => ite_eq_right (out t h),
    df_finite b fun t h => ite_eq_right (out t h)⟩).2 ?_, (count_iff nd hY hb).2 ?_, (count_iff nd hY hb).2 ?_, fun p' q' r' => ?_⟩
  · have e : ∀ t ∈ YL, (p t : ℤ) - q t = v t := fun t ht => by rw [ep t ht, eq t ht]; omega
    exact ⟨(Cycle.sum_congr e).trans r.1, fun k hk => (Cycle.sum_congr fun t ht => by dsimp only; rw [e t ht]).trans (r.2 k hk)⟩
  · refine .trans (Cycle.sum_congr fun t ht => congrArg bit (propext ?_)) pos
    rw [ep t ht, eq t ht]; omega
  · refine .trans (Cycle.sum_congr fun t ht => congrArg bit (propext ?_)) neg
    rw [ep t ht, eq t ht]; omega
  · obtain ⟨m, hm⟩ := gen _ ((irel_iff nd hK hY hb ⟨r'.left, r'.right⟩).1 r')
    refine ⟨1, m.toNat, (-m).toNat, one_ne_zero, fun t ht => ?_⟩
    have ht := (hY t).2 ht
    have h := hm t ht
    have e : (p t : ℤ) - q t = v t := by rw [ep t ht, eq t ht]; omega
    have m' : (m.toNat : ℤ) - (-m).toNat = m := by omega
    have : (1 * p' t + m.toNat * q t + (-m).toNat * p t : ℤ) = 1 * q' t + m.toNat * p t + (-m).toNat * q t := by
      rw [← e, ← m'] at h
      linear_combination h
    exact_mod_cast this

namespace Seq
variable {d : ℕ} (s : Seq d)

/-- The same list as an internal list of the standard model. -/
noncomputable def ilist : IList ℕ d where
  n := s.choice.n
  pos := s.choice.pos
  grow := s.choice.grow
  Up := s.choice.Up
  up := s.choice.up
  up_mono := s.choice.up_mono
  up_first := s.choice.up_first
  def_up i := (def_finite (R := fun x y => s.choice.Up i x ∧ y = 0) (2 * s.N + 1)
    (fun x y h => ⟨by have := h.1.2.1; omega, by omega⟩)).sub (a := fun i => Fin.cases (fun e => e 0) (fun _ _ => 0) i)
      (fun i => Fin.cases (.var 0) (fun _ => .con 0) i) |>.iff fun _ => and_iff_left rfl
  size i hi := by
    have fin : {x | s.choice.Up i x}.Finite := (Set.finite_Iic (2 * s.N)).subset fun x h => h.2.1
    have card : fin.toFinset.card = s.choice.n i := by rw [← Set.ncard_eq_toFinset_card _ fin]; exact s.card hi
    let f := fin.toFinset.equivFinOfCardEq card
    refine ⟨fun k x => ∃ h : x ∈ fin.toFinset, k = (f ⟨x, h⟩).1 + 1, def_finite (2 * s.N + s.choice.n i + 1) ?_, ?_, ?_, ?_, ?_⟩
    · rintro k x ⟨h, rfl⟩
      have := (f ⟨x, h⟩).2; have : x ≤ 2 * s.N := ((Set.Finite.mem_toFinset fin).1 h).2.1
      constructor <;> omega
    · rintro k x ⟨h, rfl⟩
      have := (f ⟨x, h⟩).2
      exact ⟨by constructor <;> omega, (Set.Finite.mem_toFinset fin).1 h⟩
    · intro k h1 h2
      refine ⟨(f.symm ⟨k-1, by omega⟩).1, (f.symm ⟨k-1, by omega⟩).2, ?_⟩
      rw [f.apply_symm_apply]; dsimp only; omega
    · exact fun x hx => ⟨_, (Set.Finite.mem_toFinset fin).2 hx, rfl⟩
    · rintro k x k' x' ⟨h, rfl⟩ ⟨h', rfl⟩
      rw [Nat.add_right_cancel_iff, Fin.val_inj, f.apply_eq_iff_eq, Subtype.mk.injEq]
  E := s.choice.E
  E_lt := s.choice.E_lt
  def_E := def_finite (2 * s.N + 1) fun t x h => ⟨by have := h.1.2.2; omega, by have := h.1; omega⟩

/-- Tables with natural entries depend only on the type of a pair. -/
theorem tab_typ {i A} (h : s.ilist.Tab i A) : i ≤ d → ∀ x y x' y', s.choice.D i x →
    s.choice.D i y → s.choice.D i x' → s.choice.D i y' →
    typ (d-i) (s.φ x) (s.φ y) = typ (d-i) (s.φ x') (s.φ y') → A x y = A x' y' := by
  have bits : ∀ {p q : Prop}, bit p = bit q → ibit ℕ p = ibit ℕ q := fun {p q} h => by
    by_cases a : p <;> by_cases c : q <;> simp_all [bit, ibit]
  induction h with
  | ext e _ ih =>
      intro hi x y x' y' hx hy hx' hy' t
      rw [← e x y hx hy, ← e x' y' hx' hy']; exact ih hi x y x' y' hx hy hx' hy' t
  | const c _ => exact fun _ _ _ _ _ _ _ _ _ _ => rfl
  | lt h => exact fun hi x y x' y' a b c d t => bits (s.vis_typ (.lt h) hi x y x' y' a b c d t)
  | gt h => exact fun hi x y x' y' a b c d t => bits (s.vis_typ (.gt h) hi x y x' y' a b c d t)
  | gram h =>
      intro hi x y x' y' hx hy hx' hy' t
      have m := s.vis_typ (.matrix h) hi x y x' y' hx hy hx' hy' t
      have l := s.vis_typ (.lt h) hi x y x' y' hx hy hx' hy' t
      have g := s.vis_typ (.gt h) hi x y x' y' hx hy hx' hy' t
      have e : x = y ↔ x' = y' := by
        rcases bit_cases (x < y) with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases bit_cases (x' < y') with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
        rcases bit_cases (y < x) with ⟨c, c'⟩ | ⟨c, c'⟩ <;> rcases bit_cases (y' < x') with ⟨f, f'⟩ | ⟨f, f'⟩ <;>
        simp only [a', b', c', f'] at l g <;> omega
      unfold IList.gram
      by_cases q : x = y
      · rw [ite_eq_left q, ite_eq_left (e.1 q)]
      · rw [ite_eq_right q, ite_eq_right (mt e.2 q)] at m ⊢
        exact bits m
  | add _ _ h k =>
      intro hi x y x' y' hx hy hx' hy' t
      dsimp only
      rw [h hi x y x' y' hx hy hx' hy' t, k hi x y x' y' hx hy hx' hy' t]
  | sub _ _ e h k =>
      intro hi x y x' y' hx hy hx' hy' t
      have a := h hi x y x' y' hx hy hx' hy' t
      rw [e x y hx hy, e x' y' hx' hy', k hi x y x' y' hx hy hx' hy' t] at a
      exact add_left_cancel a
  | mul c _ h =>
      intro hi x y x' y' hx hy hx' hy' t
      dsimp only
      rw [h hi x y x' y' hx hy hx' hy' t]
  | div c0 _ h =>
      exact fun hi x y x' y' hx hy hx' hy' t => mul_left_cancel₀ c0 (h hi x y x' y' hx hy hx' hy' t)
  | sum b _ _ _ e h =>
      exact fun hi x y x' y' hx hy hx' hy' t =>
        (e x y hx hy).unique (e x' y' hx' hy') fun k hk => h k hk hi x y x' y' hx hy hx' hy' t
  | @prod i A B S hi _ _ sp h k =>
    intro _
    have e : d - i = (d-(i+1)) + 1 := by omega
    have half : ∀ x y x' y', s.choice.D i x → s.choice.D i y → s.choice.D i x' →
        s.choice.D i y' → typ (d-i) (s.φ x) (s.φ y) = typ (d-i) (s.φ x') (s.φ y') →
        S x y ≤ S x' y' := by
      intro x y x' y' hx hy hx' hy' t
      rw [e] at t
      obtain ⟨⟨z', hz', ez⟩, _⟩ := sp x' y' hx' hy'
      have : (typ (d-(i+1)) (s.φ x') (s.φ z'), typ (d-(i+1)) (s.φ z') (s.φ y')) ∈
          (typ (d-(i+1)+1) (s.φ x) (s.φ y)).2 := by rw [t]; exact ⟨_, rfl⟩
      obtain ⟨w, ew⟩ := this
      obtain ⟨z, hz, z1, z2⟩ := (s.good i).wit _ ((s.D_iff hi.le x).1 hx).2 _
        ((s.D_iff hi.le y).1 hy).2 w
      obtain ⟨z, dz, rfl⟩ := s.label hi hz
      have m : ∀ {x}, s.choice.D i x → s.choice.D (i+1) x := s.choice.D_mono
      rw [ez, ← h hi x z x' z' (m hx) dz (m hx') hz' (z1.trans (Prod.ext_iff.1 ew).1.symm),
        ← k hi z y z' y' dz (m hy) hz' (m hy') (z2.trans (Prod.ext_iff.1 ew).2.symm)]
      exact (sp x y hx hy).2 z dz
    exact fun x y x' y' hx hy hx' hy' t =>
      le_antisymm (half x y x' y' hx hy hx' hy' t) (half x' y' x y hx' hy' hx hy t.symm)

/-- The list passes the rule stated inside the standard model. -/
theorem ilist_passes (k : ℕ) : s.ilist.Passes k := by
  let W (i : ℕ) (A : ℕ → ℕ → ℤ) := ∃ B, s.ilist.Tab i B ∧ A = fun x y => (B x y : ℤ)
  have hW : s.Inv W := by
    rintro i _ ⟨B, hB, rfl⟩ hi x y x' y' hx hy hx' hy' t
    exact congrArg Nat.cast (s.tab_typ hB hi x y x' y' hx hy hx' hy' t)
  have t := s.tests hW k
  have face : ∀ {j} {A : ℕ → ℕ → ℕ} {a x}, s.ilist.Face j A a x ↔ s.choice.tables.Face j (fun x y => (A x y : ℤ)) a x :=
    fun {j A a x} => and_congr_right fun _ => forall₂_congr fun z _ => Int.ofNat_le.symm
  refine ⟨fun {i A a} hi ha hA ne => ?_, fun {i A a} hi ha hA b => ?_, t.empty, fun {i A a} hi ha hA b six x hx => ?_⟩
  · obtain ⟨m, hm, f, l⟩ := t.first hi ha ⟨A, hA, rfl⟩ (ne.imp fun _ => face.1)
    exact ⟨m, hm, face.2 f, fun x hx => l x (face.1 hx)⟩
  · obtain ⟨v, hv, l, r⟩ := t.row hi ha ⟨A, hA, rfl⟩ fun x hx => b x (face.2 hx)
    exact ⟨v, hv, l, fun x hx => (r x hx).trans face.symm⟩
  · let mk (P : ℕ → Prop) : List ℕ := (List.range (2 * s.choice.n d + 1)).filter fun x => decide (P x)
    have hmk : ∀ {P : ℕ → Prop}, (∀ x, P x → x ≤ 2 * s.choice.n d) → ∀ x, x ∈ mk P ↔ P x := by
      intro P h x
      simp only [mk, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun k => ⟨Nat.lt_succ_of_le (h x k), k⟩⟩
    have hK := hmk (P := fun k' => s.choice.D (i+2+k) k' ∧ ∃ c, s.choice.D i c ∧ k' ≤ c)
      fun _ h => s.choice.D_le h.1
    have hY := hmk (P := fun t => s.choice.D (i+1) t ∧ s.choice.tables.Face (i+2) (fun x y => (A x y : ℤ)) a t)
      fun _ h => s.choice.D_le h.1
    have nd : ∀ P, (mk P).Nodup := fun P => List.nodup_range.filter _
    refine t.six hi ha ⟨A, hA, rfl⟩ (fun x hx => b x (face.2 hx)) _ _ (nd _) hK hY ?_ x (face.1 hx)
    exact sixVertex_of_isix (b := 2 * s.choice.n d + 1) (nd _) hK (fun t => (hY t).trans (and_congr_right fun _ => face.symm))
      (fun t h => Nat.lt_succ_of_le (s.choice.D_le h.1)) six
end Seq

/-- **The selection scheme holds in the standard model**, for every delay. -/
theorem selection (k : ℕ) : Selection ℕ k := fun d X _ _ unb =>
  let ⟨s, h⟩ := exists_seq (A := X) (fun m => let ⟨x, hx, l⟩ := unb m; ⟨x, l.le, hx⟩) d
  ⟨s.ilist, s.ilist_passes k, fun i _ => h i⟩

end Samples.Existence
