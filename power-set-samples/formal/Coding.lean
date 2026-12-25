import Mathlib.Tactic.Ring
import Arithmetic

/-! Finite sets in a model of arithmetic, coded by divisibility, and the
iterates of a definable function. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples.Peano
variable {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
  [CanonicallyOrderedAdd N] [Peano N]

/-- `y` is a member of the set with code `(c, m)`. -/
def Cod (c m y : N) : Prop := ∃ w, c = (1 + (y+1) * m) * w

theorem dvd_sub {a b c : N} (h : a ∣ b + c) (k : a ∣ b) : a ∣ c := by
  obtain ⟨v, rfl⟩ := k
  obtain ⟨u, h⟩ := h
  rcases le_total v u with l | l
  · obtain ⟨w, rfl⟩ := le_iff_exists_add.1 l
    exact ⟨w, by rw [mul_add] at h; exact add_left_cancel h⟩
  · have : a * v + c ≤ a * v := h.trans_le (mul_le_mul_right l a)
    have : c = 0 := nonpos_iff_eq_zero.1 (le_of_add_le_add_left (this.trans_eq (add_zero _).symm))
    exact this ▸ dvd_zero a

/-- A nonzero number divisible by all numbers from `1` to `b`. -/
theorem exists_multiple (b : N) : ∃ m : N, m ≠ 0 ∧ ∀ k ≤ b, k ≠ 0 → k ∣ m := by
  suffices ∃ m : N, m ≠ 0 ∧ ∀ k ≤ b, k ≠ 0 → ∃ w, m = k * w from this
  revert b
  refine ind (by show Dfn _; ar) ⟨1, one_ne_zero, fun k h n => absurd (nonpos_iff_eq_zero.1 h) n⟩ ?_
  rintro b ⟨m, hm, h⟩
  refine ⟨m * (b+1), mul_ne_zero hm (add_pos_of_nonneg_of_pos zero_le one_pos).ne', fun k hk n => ?_⟩
  rcases le_succ.1 hk with l | rfl
  · obtain ⟨w, e⟩ := h k l n; exact ⟨w * (b+1), by rw [e, mul_assoc]⟩
  · exact ⟨m, mul_comm _ _⟩

/-- The moduli are pairwise coprime. -/
theorem coprime {b m x y c : N} (h : ∀ k ≤ b, k ≠ 0 → k ∣ m) (hx : x ≤ b) (hy : y ≤ b) (ne : x ≠ y)
    (d : 1 + (y+1) * m ∣ c * (1 + (x+1) * m)) : 1 + (y+1) * m ∣ c := by
  -- a modulus is prime to `m`
  have pm : ∀ e, 1 + (y+1) * m ∣ e * m → 1 + (y+1) * m ∣ e := fun e d => by
    refine dvd_sub (b := (y+1) * (e * m)) ?_ (d.mul_left _)
    exact ⟨e, by ring⟩
  -- it divides `c` times the difference of the two moduli
  have : ∃ k ≤ b, k ≠ 0 ∧ 1 + (y+1) * m ∣ c * k * m := by
    rcases le_total x y with l | l
    · obtain ⟨k, rfl⟩ := le_iff_exists_add.1 l
      refine ⟨k, le_add_self.trans hy, fun e => ne (by rw [e, add_zero]), dvd_sub (b := c * (1 + (x+1) * m)) ?_ d⟩
      exact ⟨c, by ring⟩
    · obtain ⟨k, rfl⟩ := le_iff_exists_add.1 l
      refine ⟨k, le_add_self.trans hx, fun e => ne (by rw [e, add_zero]), dvd_sub (b := c * (1 + (y+1) * m)) ?_ ⟨c, by ring⟩⟩
      have e : c * (1 + (y+k+1) * m) = c * (1 + (y+1) * m) + c * k * m := by ring
      exact e ▸ d
  obtain ⟨k, hk, n, d⟩ := this
  obtain ⟨m', e⟩ := h k hk n
  refine pm c ?_
  have := (pm _ d).mul_right m'
  rwa [mul_assoc, ← e] at this

/-- **Finite definable sets have codes.** -/
theorem exists_code {P : N → Prop} (hP : D1 P) (b : N) : ∃ c m, ∀ y ≤ b, (Cod c m y ↔ P y) := by
  obtain ⟨m, hm, h⟩ := exists_multiple b
  have key : ∀ n, ∃ c, ∀ y ≤ b, ((∃ w, c = (1 + (y+1) * m) * w) ↔ y < n ∧ P y) := by
    refine ind (by show Dfn _; ar) ⟨1, fun y _ => ⟨fun ⟨w, e⟩ => ?_, fun h => absurd h.1 (not_lt.2 zero_le)⟩⟩ ?_
    · exfalso
      have w0 : w ≠ 0 := fun k => by rw [k, mul_zero] at e; exact one_ne_zero e
      have : 1 + (y+1) * m ≤ 1 := (le_mul_of_one_le_right zero_le (one_le.2 w0)).trans_eq e.symm
      have : (y+1) * m = 0 := nonpos_iff_eq_zero.1 (le_of_add_le_add_left (this.trans_eq (add_zero _).symm))
      exact mul_ne_zero (add_pos_of_nonneg_of_pos zero_le one_pos).ne' hm this
    · rintro n ⟨c, hc⟩
      by_cases q : P n ∧ n ≤ b
      · refine ⟨c * (1 + (n+1) * m), fun y hy => ?_⟩
        by_cases e : y = n
        · subst e
          exact ⟨fun _ => ⟨lt_add_one _, q.1⟩, fun _ => ⟨c, mul_comm _ _⟩⟩
        · refine Iff.trans ⟨fun d => coprime h q.2 hy (Ne.symm e) d, fun ⟨w, d⟩ => ⟨w * (1 + (n+1) * m), by rw [d, mul_assoc]⟩⟩
            ((hc y hy).trans (and_congr_left fun _ => ?_))
          rw [lt_succ]; exact ⟨le_of_lt, fun l => l.lt_of_ne e⟩
      · refine ⟨c, fun y hy => (hc y hy).trans ⟨fun h => ⟨h.1.trans (lt_add_one _), h.2⟩, fun h => ⟨?_, h.2⟩⟩⟩
        exact (lt_succ.1 h.1).lt_of_ne fun e => q ⟨e ▸ h.2, e ▸ hy⟩
  obtain ⟨c, hc⟩ := key (b+1)
  exact ⟨c, m, fun y hy => (hc y hy).trans (and_iff_right (lt_succ.2 hy))⟩

/-- **Iterates.** For a definable relation bounding a function there is a
definable unbounded class of positive numbers, any two of them related. -/
theorem exists_sparse {R : N → N → Prop} (hR : D2 R) (tot : ∀ a, ∃ b, R a b)
    (up : ∀ {a b c}, b ≤ c → R a b → R a c) :
    ∃ X : N → Prop, D1 X ∧ (∀ x, X x → 0 < x) ∧ (∀ a, ∃ x, X x ∧ a < x) ∧ ∀ x y, X x → X y → x < y → R x y := by
  let G a b := (a < b ∧ R a b) ∧ ∀ c, a < c ∧ R a c → b ≤ c
  have hG : D2 G := by show Dfn _; ar
  have Gt : ∀ a, ∃ b, G a b := fun a => by
    obtain ⟨b, hb⟩ := tot a
    exact least (P := fun b => a < b ∧ R a b) (by show Dfn _; ar)
      ⟨max b (a+1), (lt_add_one a).trans_le (le_max_right _ _), up (le_max_left _ _) hb⟩
  -- members of a set in which every member is `1` or comes from a smaller one
  let X x := ∃ c m, (∀ y ≤ x, (∃ w, c = (1 + (y+1) * m) * w) →
    y = 1 ∨ ∃ z < y, (∃ w, c = (1 + (z+1) * m) * w) ∧ G z y) ∧ ∃ w, c = (1 + (x+1) * m) * w
  have hX : D1 X := by show Dfn _; ar
  have X1 : X 1 := by
    obtain ⟨c, m, h⟩ := exists_code (P := fun y : N => y = 1) (by show Dfn _; ar) 1
    exact ⟨c, m, fun y hy k => .inl ((h y hy).1 k), (h 1 le_rfl).2 rfl⟩
  have Xs : ∀ {x x'}, X x → G x x' → X x' := by
    rintro x x' ⟨c, m, h, hx⟩ g
    obtain ⟨c', m', h'⟩ := exists_code (P := fun y => (y ≤ x ∧ ∃ w, c = (1 + (y+1) * m) * w) ∨ y = x')
      (by show Dfn _; ar) x'
    refine ⟨c', m', fun y hy k => ?_, (h' x' le_rfl).2 (.inr rfl)⟩
    rcases (h' y hy).1 k with ⟨l, k⟩ | rfl
    · refine (h y l k).imp id fun ⟨z, lz, kz, g⟩ => ⟨z, lz, (h' z (lz.le.trans hy)).2 (.inl ⟨lz.le.trans l, kz⟩), g⟩
    · exact .inr ⟨x, g.1.1, (h' x g.1.1.le).2 (.inl ⟨le_rfl, hx⟩), g⟩
  have Xd : ∀ {x}, X x → x = 1 ∨ ∃ z < x, X z ∧ G z x := by
    rintro x ⟨c, m, h, hx⟩
    exact (h x le_rfl hx).imp id fun ⟨z, l, k, g⟩ => ⟨z, l, ⟨c, m, fun y hy => h y (hy.trans l.le), k⟩, g⟩
  have pos : ∀ {x}, X x → 1 ≤ x := fun hx => (Xd hx).elim (fun e => e ▸ le_rfl)
    fun ⟨z, l, _⟩ => (le_add_self (a := (1:N)) (b := z)).trans (succ_le l)
  have gap : ∀ n, ∀ x, ∀ y ≤ n, X x → X y → x < y → R x y := by
    refine ind (by show Dfn _; ar) (fun x y hy _ _ l => absurd (l.trans_le hy) (not_lt.2 zero_le)) ?_
    intro n ih x y hy hx Xy l
    rcases Xd Xy with rfl | ⟨z, lz, Xz, g⟩
    · exact absurd l (not_lt.2 (pos hx))
    have zn : z ≤ n := lt_succ.1 (lz.trans_le hy)
    rcases lt_trichotomy x z with k | k | k
    · exact up lz.le (ih x z zn hx Xz k)
    · exact k ▸ g.1.2
    · have := ih z x (lt_succ.1 (l.trans_le hy)) Xz hx k
      exact absurd (g.2 x ⟨k, this⟩) (not_le.2 l)
  refine ⟨X, hX, fun x hx => pos_of_ne_zero (one_le.1 (pos hx)), ?_, fun x y => gap y x y le_rfl⟩
  refine ind (by show Dfn _; ar) ⟨1, X1, one_pos⟩ ?_
  rintro a ⟨x, hx, l⟩
  obtain ⟨x', g⟩ := Gt x
  exact ⟨x', Xs hx g, (succ_le l).trans_lt g.1.1⟩

end Samples.Peano

namespace Samples
/-- A code for a pair. -/
def jj {N : Type u} [CommSemiring N] (a b : N) : N := (a + b) * (a + b) + a

section
variable {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N] [CanonicallyOrderedAdd N] [Peano N]

theorem jj_inj {a b a' b' : N} (h : jj a b = jj a' b') : a = a' ∧ b = b' := by
  have key : ∀ {a b a' b' : N}, a + b < a' + b' → jj a b < jj a' b' := fun {a b a' b'} l => by
    unfold jj
    have l := Peano.succ_le l
    calc (a + b) * (a + b) + a ≤ (a + b) * (a + b) + (a + b) := add_le_add_right le_self_add _
      _ < (a + b) * (a + b) + (a + b) + (a + b + 1) := lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos zero_le one_pos)
      _ = (a + b + 1) * (a + b + 1) := by ring
      _ ≤ (a' + b') * (a' + b') := mul_le_mul' l l
      _ ≤ _ := le_self_add
  have e : a + b = a' + b' := by
    rcases lt_trichotomy (a+b) (a'+b') with l | l | l
    · exact absurd h (key l).ne
    · exact l
    · exact absurd h (key l).ne'
  unfold jj at h
  rw [e] at h
  have := add_left_cancel h
  exact ⟨this, by rw [this] at e; exact add_left_cancel e⟩
theorem jj_mono {a b a' b' : N} (h : a ≤ a') (k : b ≤ b') : jj a b ≤ jj a' b' :=
  add_le_add (mul_le_mul' (add_le_add h k) (add_le_add h k)) h
end
end Samples
