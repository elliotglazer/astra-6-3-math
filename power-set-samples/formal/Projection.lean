import Edges
import Sums

/-! Orthogonal projections of simplices inside a model of arithmetic. A simplex
is given by the Gram matrix `M` of its vertices. Projection to the span of some
vertices keeps the dimension of a face if no nonzero affine relation on the
vertices of the face gives a vector orthogonal to that span. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples
variable {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
  [CanonicallyOrderedAdd N]

namespace IsSum
variable [Peano N] {b v w : N} {f g : N → N}

theorem mono (h : IsSum b f v) (k : IsSum b g w) (e : ∀ x < b, f x ≤ g x) : v ≤ w := by
  obtain ⟨S, hS, S0, Ss, rfl⟩ := h
  obtain ⟨S', hS', S0', Ss', rfl⟩ := k
  have hS : D2 fun x y => S x = y := hS
  have hS' : D2 fun x y => S' x = y := hS'
  have d : Dfn fun e : Fin 1 → N => ∃ a, S (e 0) = a ∧ ∃ c, S' (e 0) = c ∧ (e 0 ≤ b → a ≤ c) := by
    refine .ex (.and (.of2 hS (.var 1) (.var 0)) (.ex (.and (.of2 hS' (.var 2) (.var 0)) ?_)))
    ar
  refine Peano.ind (P := fun x => ∃ a, S x = a ∧ ∃ c, S' x = c ∧ (x ≤ b → a ≤ c)) d
    ⟨_, rfl, _, rfl, fun _ => by rw [S0, S0']⟩ (fun x ih => ⟨_, rfl, _, rfl, fun h => ?_⟩) b |>.elim
      fun _ ⟨e1, _, e2, h⟩ => by rw [e1, e2]; exact h le_rfl
  obtain ⟨_, rfl, _, rfl, ih⟩ := ih
  have l := Peano.succ_le_iff.1 h
  rw [Ss, Ss']; exact add_le_add (ih l.le) (e x l)

theorem lt (h : IsSum b f v) (k : IsSum b g w) (e : ∀ x < b, f x ≤ g x) {a : N} (ha : a < b)
    (l : f a < g a) : v < w := by
  refine Peano.succ_le_iff.1 ((h.add (point ha 1)).mono k fun x hx => ?_)
  by_cases q : x = a
  · subst q; simpa using Peano.succ_le l
  · simpa [q] using e x hx

theorem all (c : N) : IsSum b (fun _ => c) (b * c) :=
  ⟨fun x => x * c, by show Dfn _; ar, zero_mul _, fun x => by ring, rfl⟩

/-- Equal sums of functions agreeing off one point. -/
theorem single (h : IsSum b f v) (k : IsSum b g v) {a : N} (ha : a < b) (e : ∀ x, x ≠ a → f x = g x) : f a = g a := by
  have := diff (y := fun _ : Fin 1 => a) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => ha) h k fun x _ n => e x (n 0)
  simpa using this.symm
end IsSum

/-- `p - q` is an affine relation on `Y`, and the combination of the vertices
with these coefficients is orthogonal to all differences of vertices in `K`. -/
structure Flat (b : N) (M : N → N → N) (K Y : N → Prop) (p q : N → N) : Prop where
  left : DF p
  right : DF q
  total : ∃ v, IsSum b (fun t => if Y t then p t else 0) v ∧ IsSum b (fun t => if Y t then q t else 0) v
  column : ∀ k k', K k → K k' → ∃ v, IsSum b (fun t => if Y t then p t * M k t + q t * M k' t else 0) v ∧
    IsSum b (fun t => if Y t then q t * M k t + p t * M k' t else 0) v

/-- Projection to the affine span of the vertices in `K` preserves the dimension
of the hull of those in `Y`. Labels are below `b`. -/
def Preserved (b : N) (M : N → N → N) (K Y : N → Prop) : Prop :=
  ∀ p q, Flat b M K Y p q → ∀ t, Y t → p t = q t

namespace Preserved
variable {b : N} {M : N → N → N} {K K' Y : N → Prop}

theorem mono (h : Preserved b M K Y) (l : ∀ k, K k → K' k) : Preserved b M K' Y := fun p q f =>
  h p q ⟨f.left, f.right, f.total, fun k k' hk hk' => f.column k k' (l k hk) (l k' hk')⟩

variable [Peano N]

/-- At most one point. -/
theorem point {m : N} (hm : m < b) (e : ∀ t, Y t → t = m) : Preserved b M K Y := by
  intro p q f t ht
  obtain ⟨v, h1, h2⟩ := f.total
  obtain rfl := e t ht
  simpa [ht] using h1.single h2 hm fun x n => by
    have : ¬Y x := fun h => n (e x h)
    simp [this]

/-- Two vertices with the same products with those in `K` have the same
projection, up to a constant vector. -/
theorem no_twins (h : Preserved b M K Y) {u v : N} (hu : Y u) (hv : Y v) (lu : u < b) (lv : v < b) (ne : u ≠ v)
    (e : ∀ k, K k → M k u = M k v) : False := by
  have one : ∀ a : N, DF fun t : N => if t = a then 1 else 0 := fun a =>
    .ite (P := fun t => t = a) (by show Dfn _; ar) (.const 1) (.const 0)
  have tot : ∀ {a}, Y a → a < b → IsSum b (fun t => if Y t then (if t = a then 1 else 0) else 0) 1 := fun {a} ha l =>
    (IsSum.point l 1).congr fun t => by by_cases h : t = a <;> simp [h, ha]
  have col : ∀ {a c} (k k' : N), Y a → Y c → a < b → c < b → IsSum b (fun t => if Y t then
      (if t = a then 1 else 0) * M k t + (if t = c then 1 else 0) * M k' t else 0) (M k a + M k' c) := fun {a c} k k' ha hc la lc =>
    ((IsSum.point la (M k a)).add (IsSum.point lc (M k' c))).congr fun t => by
      by_cases h : t = a <;> by_cases h' : t = c <;> by_cases y : Y t <;> simp_all
  have := h _ _ ⟨one u, one v, ⟨1, tot hu lu, tot hv lv⟩, fun k k' hk hk' =>
    ⟨_, col k k' hu hv lu lv, by have := col k k' hv hu lv lu; rwa [← e k hk, e k' hk'] at this⟩⟩ u hu
  simp [ne] at this

/-- The vertices of a face in the span of `K`. The Gram matrix has entries zero
and one off its large diagonal. -/
theorem within {n : N} (n2 : 2 ≤ n) (hb : b = 2 * n + 1) (dg : ∀ x, M x x = 4 * n) (sy : ∀ x y, M x y = M y x)
    (off : ∀ x y, x ≠ y → M x y = 0 ∨ M x y = 1) (hY : D1 Y) (Yb : ∀ t, Y t → t < b) (YK : ∀ t, Y t → K t) :
    Preserved b M K Y := by
  intro p q f
  by_contra bad
  push Not at bad
  obtain ⟨t0, ht0, n0⟩ := bad
  have hp : D2 fun x y => p x = y := f.left
  have hq : D2 fun x y => q x = y := f.right
  -- compare the entries of the relation
  let R (a c : N) : Prop := p a + q c ≤ p c + q a
  have dR : D2 R := by
    have : Dfn fun e : Fin 2 → N => ∃ a, p (e 0) = a ∧ ∃ c, q (e 1) = c ∧ ∃ a', p (e 1) = a' ∧ ∃ c', q (e 0) = c' ∧ a + c ≤ a' + c' := by
      refine .ex (.and (.of2 hp (.var 1) (.var 0)) (.ex (.and (.of2 hq (.var 3) (.var 0)) (.ex (.and (.of2 hp (.var 4) (.var 0))
        (.ex (.and (.of2 hq (.var 4) (.var 0)) ?_)))))))
      ar
    exact this.iff fun e => ⟨fun ⟨_, h1, _, h2, _, h3, _, h4, l⟩ => by subst h1 h2 h3 h4; exact l,
      fun l => ⟨_, rfl, _, rfl, _, rfl, _, rfl, l⟩⟩
  have tr : ∀ a c d, R a c → R c d → R a d := fun a c d h k => by
    refine le_of_add_le_add_right (a := p c + q c) ?_
    calc p a + q d + (p c + q c) = (p a + q c) + (p c + q d) := by ring
      _ ≤ (p c + q a) + (p d + q c) := add_le_add h k
      _ = _ := by ring
  have tot : ∀ a c, R a c ∨ R c a := fun a c => by
    rcases le_total (p a + q c) (p c + q a) with h | h
    · exact .inl h
    · exact .inr h
  obtain ⟨m, hm, mm⟩ := exists_top_of hY dR tr (fun a c _ _ => tot a c) Yb ⟨t0, ht0⟩
  obtain ⟨m', hm', mm'⟩ := exists_top_of (R := fun a c => R c a) hY (Dfn.of2 dR (.var 1) (.var 0))
    (fun a c d h k => tr d c a k h) (fun a c _ _ => tot c a) Yb ⟨t0, ht0⟩
  obtain ⟨v, t1, t2⟩ := f.total
  have s1 : q m ≤ p m := by
    by_contra h
    have l : ∀ t, Y t → p t < q t := fun t ht => by
      refine lt_of_add_lt_add_right (a := p m) ?_
      calc p t + p m < p t + q m := add_lt_add_right (not_le.1 h) _
        _ ≤ p m + q t := mm t ht
        _ = _ := add_comm _ _
    exact lt_irrefl _ (t1.lt t2 (fun t _ => by by_cases y : Y t <;> simp [y, (l t · |>.le)]) (Yb m hm) (by simpa [hm] using l m hm))
  have s2 : p m' ≤ q m' := by
    by_contra h
    have l : ∀ t, Y t → q t < p t := fun t ht => by
      refine lt_of_add_lt_add_right (a := q m') ?_
      calc q t + q m' < q t + p m' := add_lt_add_right (not_le.1 h) _
        _ = p m' + q t := add_comm _ _
        _ ≤ p t + q m' := mm' t ht
    exact lt_irrefl _ (t2.lt t1 (fun t _ => by by_cases y : Y t <;> simp [y, (l t · |>.le)]) (Yb m' hm') (by simpa [hm'] using l m' hm'))
  obtain ⟨D, hD⟩ := le_iff_exists_add.1 (add_le_add s1 s2)
  have D0 : 0 < D := by
    refine pos_of_ne_zero fun z => n0 ?_
    rw [z, add_zero] at hD
    have e1 : p m = q m := le_antisymm (le_of_add_le_add_right ((hD.le).trans (add_le_add_right s2 _))) s1
    have e2 : p m' = q m' := by rw [e1] at hD; exact (add_left_cancel hD).symm
    have a := mm t0 ht0
    have c := mm' t0 ht0
    simp only [R] at a c
    rw [e1, add_comm] at a
    rw [e2, add_comm] at c
    exact le_antisymm (le_of_add_le_add_left a) (le_of_add_le_add_right (c.trans (add_comm _ _).le |>.trans (by rw [add_comm])))
  have ne : m ≠ m' := by
    rintro rfl
    rw [add_comm (p m)] at hD
    exact D0.ne' (add_eq_left.1 hD.symm)
  -- each entry lies between the extreme ones
  have up : ∀ t, Y t → p t ≤ q t + D := fun t ht => by
    refine le_of_add_le_add_right (a := q m + p m') ?_
    calc p t + (q m + p m') = (p t + q m) + p m' := by ring
      _ ≤ (p m + q t) + q m' := add_le_add (mm t ht) s2
      _ = q t + (p m + q m') := by ring
      _ = _ := by rw [hD]; ring
  have dn : ∀ t, Y t → q t ≤ p t + D := fun t ht => by
    refine le_of_add_le_add_right (a := q m + p m') ?_
    calc q t + (q m + p m') = q m + (p m' + q t) := by ring
      _ ≤ p m + (p t + q m') := add_le_add s1 (mm' t ht)
      _ = p t + (p m + q m') := by ring
      _ = _ := by rw [hD]; ring
  obtain ⟨w, c1, c2⟩ := f.column m m' (YK m hm) (YK m' hm')
  let F t := p t * M m t + q t * M m' t
  let G t := q t * M m t + p t * M m' t
  have sw : ∀ x y : N, y + x ≤ x + D + y := fun x y => by rw [add_right_comm, add_comm y]; exact le_self_add
  have key := ((c2.add (IsSum.point (Yb m hm) (F m))).add (IsSum.point (Yb m' hm') (F m'))).mono
    (((c1.add (IsSum.all D)).add (IsSum.point (Yb m hm) (G m))).add (IsSum.point (Yb m' hm') (G m'))) fun t _ => by
      by_cases e : t = m
      · subst e
        simp only [hm, ne, ite_true, ite_false, add_zero]
        exact sw _ _
      by_cases e' : t = m'
      · subst e'
        simp only [hm', e, ite_true, ite_false, add_zero]
        exact sw _ _
      simp only [e, e', ite_false, add_zero]
      by_cases y : Y t
      · simp only [y, ite_true]
        have a := up t y
        have c := dn t y
        rcases off m t (Ne.symm e) with h | h <;> rcases off m' t (Ne.symm e') with h' | h' <;>
          simp only [h, h', mul_zero, mul_one, zero_add, add_zero]
        · exact zero_le
        · exact a
        · exact c
        · rw [add_comm (q t)]; exact le_self_add
      · simp [y]
  have key : F m + F m' ≤ b * D + (G m + G m') := by
    refine le_of_add_le_add_left (a := w) ?_
    simpa only [add_assoc] using key
  obtain ⟨c, hc, c1⟩ : ∃ c, M m m' = c ∧ c ≤ 1 := ⟨_, rfl, by rcases off m m' ne with h | h <;> simp [h]⟩
  simp only [F, G, dg, sy m' m, hc] at key
  have key : (4 * n) * D ≤ (b + c) * D := by
    refine le_of_add_le_add_right (a := (4 * n + c) * (q m + p m')) ?_
    calc _ = (4 * n) * (q m + p m' + D) + c * (q m + p m') := by ring
      _ = p m * (4 * n) + q m * c + (p m' * c + q m' * (4 * n)) := by rw [← hD]; ring
      _ ≤ _ := key
      _ = b * D + (4 * n) * (q m + p m') + c * (p m + q m') := by ring
      _ = _ := by rw [hD]; ring
  have key := (mul_le_mul_iff_left₀ D0).1 key
  have key : 2 * n + 2 * n ≤ 2 * n + 2 := by
    calc 2 * n + 2 * n = 4 * n := by ring
      _ ≤ b + c := key
      _ ≤ 2 * n + 1 + 1 := by rw [hb]; exact add_le_add_right c1 _
      _ = _ := by rw [add_assoc, one_add_one_eq_two]
  have key := (le_of_add_le_add_left key).trans' (mul_le_mul_right n2 2)
  exact absurd key (not_le.2 (by norm_num))

/-- Distinct nested rows. The vertices in `Y` lie past the anchor `a`, which
belongs to all their rows. -/
theorem nested {E : N → N → Prop} (hE : D2 E) (hK : D1 K) (hY : D1 Y) (Yb : ∀ t, Y t → t < b) {a : N} (Ka : K a)
    (hM : ∀ k t, Y t → k ≤ a → M k t = if E t k then 0 else 1) (h : Nested (· < ·) E K Y a) : Preserved b M K Y := by
  intro p q f
  obtain ⟨hYa, h, lh, nest⟩ := h
  by_contra bad
  push Not at bad
  obtain ⟨t0, ht0, n0⟩ := bad
  let Z t := Y t ∧ p t ≠ q t
  have dZ : D1 Z := by
    have := DF.on f.left f.right
    show Dfn (fun e : Fin 1 → N => Y (e 0) ∧ ¬p (e 0) = q (e 0)); ar
  -- smaller rows come later
  let R (x y : N) : Prop := ∀ k, K k → ¬h < k → E y k → E x k
  have dR : D2 R := by show Dfn _; ar
  have tr : ∀ x y z, R x y → R y z → R x z := fun x y z r s k hk l e => r k hk l (s k hk l e)
  have total : ∀ x y, Z x → Z y → R x y ∨ R y x := fun x y hx hy => by
    by_cases e : x = y
    · subst e; exact .inl fun _ _ _ h => h
    · exact (nest x y hx.1 hy.1 e).2.symm
  obtain ⟨m, hm, mm⟩ := exists_top_of dZ dR tr total (fun t ht => Yb t ht.1) ⟨t0, ht0, n0⟩
  by_cases w : ∃ t, Z t ∧ t ≠ m
  · obtain ⟨m', hm', mm'⟩ := exists_top_of (Z := fun t => Z t ∧ ¬t = m) (by show Dfn _; ar) dR tr
      (fun x y hx hy => total x y hx.1 hy.1) (fun t ht => Yb t ht.1.1) w
    obtain ⟨⟨k, hk, lk, d⟩, _⟩ := nest m m' hm.1 hm'.1.1 (Ne.symm hm'.2)
    have em : ¬E m k := fun e => d ⟨fun _ => mm m' hm'.1 k hk lk e, fun _ => e⟩
    have em' : E m' k := by by_contra e; exact d ⟨fun h => absurd h em, fun h => absurd h e⟩
    have ka : k ≤ a := (not_lt.1 lk).trans lh.le
    obtain ⟨v, h1, h2⟩ := f.column k a hk Ka
    have val : ∀ t, Y t → M k t = (if E t k then 0 else 1) ∧ M a t = 0 := fun t ht =>
      ⟨hM k t ht ka, by rw [hM a t ht le_rfl, ite_eq_left (hYa t ht)]⟩
    have := h1.single h2 (Yb m hm.1) fun t n => by
      by_cases y : Y t
      · simp only [y, ite_true, (val t y).1, (val t y).2, mul_zero, add_zero]
        by_cases e : p t = q t
        · rw [e]
        · rw [ite_eq_left (mm' t ⟨⟨y, e⟩, n⟩ k hk lk em')]; simp
      · simp [y]
    simp only [hm.1, ite_true, (val m hm.1).1, (val m hm.1).2, mul_zero, add_zero, em, ite_false, mul_one] at this
    exact hm.2 this
  · push Not at w
    obtain ⟨v, h1, h2⟩ := f.total
    have := h1.single h2 (Yb m hm.1) fun t n => by
      by_cases y : Y t
      · simp only [y, ite_true]; by_contra e; exact n (w t ⟨y, e⟩)
      · simp [y]
    exact hm.2 (by simpa [hm.1] using this)

end Preserved
end Samples
