import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Arithmetic
import Cycle

/-! Internal sums in a model of arithmetic, and the relation space of clause
(b). A sum is the last value of a definable sequence of partial sums. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples
variable {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
  [CanonicallyOrderedAdd N]

/-- Definable functions. -/
def DF (f : N → N) : Prop := D2 fun x y => f x = y

/-- Indicator with values in `N`. -/
noncomputable def ibit (N : Type u) [Zero N] [One N] (p : Prop) : N := if p then 1 else 0

namespace DF
omit [IsStrictOrderedRing N] [CanonicallyOrderedAdd N]
variable {f g : N → N} {P : N → Prop}
theorem iff {R : N → N → Prop} (h : D2 R) (e : ∀ x y, R x y ↔ f x = y) : DF f :=
  Dfn.iff h fun _ => e _ _
theorem const (c : N) : DF fun _ : N => c := by show Dfn _; ar
theorem add (hf : DF f) (hg : DF g) : DF fun x => f x + g x := by
  have hf : D2 fun x y => f x = y := hf
  have hg : D2 fun x y => g x = y := hg
  refine iff (R := fun x y => ∃ a, ∃ b, f x = a ∧ g x = b ∧ a + b = y) ?_ fun x y =>
    ⟨fun ⟨_, _, h, k, e⟩ => by rw [h, k, e], fun h => ⟨_, _, rfl, rfl, h⟩⟩
  show Dfn _
  refine .ex (.ex (.and (.of2 hf ?_ ?_) (.and (.of2 hg ?_ ?_) (.eq ?_ ?_)))) <;> tm
theorem mul (c : N) (hf : DF f) : DF fun x => c * f x := by
  have hf : D2 fun x y => f x = y := hf
  refine iff (R := fun x y => ∃ a, f x = a ∧ c * a = y) ?_ fun x y =>
    ⟨fun ⟨_, h, e⟩ => by rw [h, e], fun h => ⟨_, rfl, h⟩⟩
  show Dfn _
  refine .ex (.and (.of2 hf ?_ ?_) (.eq ?_ ?_)) <;> tm
theorem ite [DecidablePred P] (hP : D1 P) (hf : DF f) (hg : DF g) : DF fun x => if P x then f x else g x := by
  have hf : D2 fun x y => f x = y := hf
  have hg : D2 fun x y => g x = y := hg
  refine iff (R := fun x y => (P x ∧ f x = y) ∨ (¬P x ∧ g x = y)) ?_ fun x y => by
    by_cases h : P x <;> simp [h]
  show Dfn _
  refine .or (.and (.of1 hP ?_) (.of2 hf ?_ ?_)) (.and (.not (.of1 hP ?_)) (.of2 hg ?_ ?_)) <;> tm
theorem congr (hf : DF f) (e : ∀ x, f x = g x) : DF g := funext e ▸ hf
theorem on (hf : DF f) (hg : DF g) : D1 fun x => f x = g x := by
  have hf : D2 fun x y => f x = y := hf
  have hg : D2 fun x y => g x = y := hg
  have : Dfn (fun e : Fin 1 → N => ∃ a, f (e 0) = a ∧ g (e 0) = a) := by
    refine .ex (.and (.of2 hf ?_ ?_) (.of2 hg ?_ ?_)) <;> tm
  exact this.iff fun e => ⟨fun ⟨_, h, k⟩ => h.trans k.symm, fun h => ⟨_, rfl, h.symm⟩⟩
end DF

/-- The sum of `f x` over `x < b` is `v`. -/
def IsSum (b : N) (f : N → N) (v : N) : Prop :=
  ∃ S : N → N, DF S ∧ S 0 = 0 ∧ (∀ x, S (x+1) = S x + f x) ∧ S b = v

namespace IsSum
variable [Peano N] {b v w : N} {f g : N → N}

theorem unique (h : IsSum b f v) (k : IsSum b g w) (e : ∀ x < b, f x = g x) : v = w := by
  obtain ⟨S, hS, S0, Ss, rfl⟩ := h
  obtain ⟨S', hS', S0', Ss', rfl⟩ := k
  have hd : D1 fun x => S x = S' x := DF.on hS hS'
  refine Peano.ind (P := fun x => x ≤ b → S x = S' x) (by show Dfn _; ar) (fun _ => by rw [S0, S0'])
    (fun x ih h => ?_) b le_rfl
  have l := Peano.succ_le_iff.1 h
  rw [Ss, Ss', ih l.le, e x l]

theorem congr (h : IsSum b f v) (e : ∀ x, f x = g x) : IsSum b g v := funext e ▸ h
theorem add (h : IsSum b f v) (k : IsSum b g w) : IsSum b (fun x => f x + g x) (v + w) := by
  obtain ⟨S, hS, S0, Ss, rfl⟩ := h
  obtain ⟨S', hS', S0', Ss', rfl⟩ := k
  exact ⟨_, hS.add hS', by simp [S0, S0'], fun x => by rw [Ss, Ss']; ring, rfl⟩
theorem mul (c : N) (h : IsSum b f v) : IsSum b (fun x => c * f x) (c * v) := by
  obtain ⟨S, hS, S0, Ss, rfl⟩ := h
  exact ⟨_, hS.mul c, by simp [S0], fun x => by rw [Ss]; ring, rfl⟩
theorem zero : IsSum b (fun _ : N => 0) 0 := ⟨_, .const 0, rfl, by simp, rfl⟩
theorem point {a : N} (h : a < b) (c : N) : IsSum b (fun x => if x = a then c else 0) c := by
  refine ⟨fun x => if a < x then c else 0, .ite (P := fun x => a < x) (by show Dfn _; ar) (.const _)
    (.const _), by simp, fun x => ?_, by simp [h]⟩
  dsimp only
  rcases lt_trichotomy x a with l | l | l
  · simp [l.ne, not_lt.2 l.le, Peano.lt_succ, not_le.2 l]
  · subst l; simp
  · simp [l.ne', l, Peano.lt_succ, l.le]
theorem points {m} {y : Fin m → N} (h : ∀ i, y i < b) (c : Fin m → N) :
    IsSum b (fun x => ∑ i, if x = y i then c i else 0) (∑ i, c i) := by
  induction m with
  | zero => simpa using zero
  | succ m ih =>
    simp only [Fin.sum_univ_succ]
    exact (point (h 0) _).add (ih (fun i => h i.succ) _)

/-- Sums of functions agreeing off finitely many points. -/
theorem diff {m} {y : Fin m → N} (inj : Function.Injective y) (hy : ∀ i, y i < b)
    (h : IsSum b f v) (k : IsSum b g w) (e : ∀ x < b, (∀ i, x ≠ y i) → f x = g x) :
    v + ∑ i, g (y i) = w + ∑ i, f (y i) := by
  refine unique (h.add (points hy fun i => g (y i))) (k.add (points hy fun i => f (y i))) fun x hx => ?_
  by_cases c : ∃ i, x = y i
  · obtain ⟨i, rfl⟩ := c
    simp only [inj.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact add_comm _ _
  · push Not at c
    simp only [c, ite_false, Finset.sum_const_zero, e x hx c]
end IsSum

/-- A signed function `p - q`, given by its two parts, is a relation among the
vectors `(1, 1_{P(t) ∩ K})` for `t ∈ Y`. -/
structure IRel (b : N) (E : N → N → Prop) (K Y : N → Prop) (p q : N → N) : Prop where
  left : DF p
  right : DF q
  total : ∃ v, IsSum b (fun t => if Y t then p t else 0) v ∧ IsSum b (fun t => if Y t then q t else 0) v
  column : ∀ k, K k → ∃ v, IsSum b (fun t => if Y t ∧ E t k then p t else 0) v ∧
    IsSum b (fun t => if Y t ∧ E t k then q t else 0) v

/-- The hypothesis of clause (b) inside `N`. The relations are the rational
multiples of one with three positive and three negative entries. -/
def ISix (b : N) (E : N → N → Prop) (K Y : N → Prop) : Prop :=
  ∃ p q, IRel b E K Y p q ∧
    IsSum b (fun t => if Y t ∧ q t < p t then 1 else 0) 3 ∧
    IsSum b (fun t => if Y t ∧ p t < q t then 1 else 0) 3 ∧
    ∀ p' q', IRel b E K Y p' q' → ∃ a c c', a ≠ 0 ∧ ∀ t, Y t →
      a * p' t + c * q t + c' * p t = a * q' t + c * p t + c' * q t

/-- A definable total preorder has a greatest member on a nonempty bounded
definable set. -/
theorem exists_top_of [Peano N] {Z : N → Prop} {R : N → N → Prop} (hZ : D1 Z) (hR : D2 R)
    (tr : ∀ a b c, R a b → R b c → R a c) (tot : ∀ a b, Z a → Z b → R a b ∨ R b a) {b : N}
    (hb : ∀ x, Z x → x < b) (ne : ∃ x, Z x) : ∃ m, Z m ∧ ∀ x, Z x → R x m := by
  have key : ∀ c, (∃ x, Z x ∧ x < c) → ∃ m, Z m ∧ ∀ x, Z x → x < c → R x m := by
    refine Peano.ind ?_ ?_ ?_
    · show Dfn _; ar
    · rintro ⟨x, _, h⟩; exact absurd h (not_lt.2 zero_le)
    · rintro c ih ⟨x, hx, l⟩
      by_cases h : ∃ x, Z x ∧ x < c
      · obtain ⟨m, hm, t⟩ := ih h
        by_cases hc : Z c
        · rcases tot m c hm hc with r | r
          · refine ⟨c, hc, fun y hy ly => ?_⟩
            rcases (Peano.lt_succ.1 ly).lt_or_eq with g | g
            · exact tr _ _ _ (t y hy g) r
            · subst g; exact (tot y y hc hc).elim id id
          · refine ⟨m, hm, fun y hy ly => ?_⟩
            rcases (Peano.lt_succ.1 ly).lt_or_eq with g | g
            · exact t y hy g
            · exact g ▸ r
        · refine ⟨m, hm, fun y hy ly => ?_⟩
          rcases (Peano.lt_succ.1 ly).lt_or_eq with g | g
          · exact t y hy g
          · exact absurd (g ▸ hy) hc
      · push Not at h
        refine ⟨x, hx, fun y hy ly => ?_⟩
        have e1 := le_antisymm (Peano.lt_succ.1 l) (h x hx)
        have e2 := le_antisymm (Peano.lt_succ.1 ly) (h y hy)
        rw [e2, ← e1]; exact (tot x x hx hx).elim id id
  obtain ⟨x, hx⟩ := ne
  obtain ⟨m, hm, t⟩ := key b ⟨x, hx, hb x hx⟩
  exact ⟨m, hm, fun y hy => t y hy (hb y hy)⟩

/-- **The hypothesis of clause (b) inside a model of arithmetic.** -/
theorem isix_of_certificate [Peano N] {b : N} {E : N → N → Prop} {K Y : N → Prop} (hE : D2 E)
    (hK : D1 K) (hY : D1 Y) (Yb : ∀ t, Y t → t < b)
    (h : Certificate (· < ·) E K Y) : ISix b E K Y := by
  obtain ⟨z, y, zi, hz, hy, edge, split, h, nest⟩ := h
  have ez : ∀ i j, E (y i) (z j) ↔ j = i ∨ j = i+1 := fun i j =>
    (edge i (z j) (hz j)).trans (or_congr ⟨zi _ _, congrArg z⟩ ⟨zi _ _, congrArg z⟩)
  have yi : Function.Injective y := fun i j e => by
    have a := (ez j i).1 (e ▸ (ez i i).2 (.inl rfl))
    have b := (ez i j).1 (e ▸ (ez j j).2 (.inl rfl))
    exact Samples.fin_aux i j a b
  have yb := fun i => Yb _ (hy i)
  let cp : Fin 6 → N := ![1, 0, 1, 0, 1, 0]
  let cq : Fin 6 → N := ![0, 1, 0, 1, 0, 1]
  let F (c : Fin 6 → N) (t : N) : N := ∑ i, if t = y i then c i else 0
  have Fy : ∀ c i, F c (y i) = c i := fun c i => by simp [F, yi.eq_iff]
  have F0 : ∀ c t, (∀ i, t ≠ y i) → F c t = 0 := fun c t n => by simp [F, n]
  have dF : ∀ c, DF (F c) := fun c => by
    have pt : ∀ i, DF fun t => if t = y i then c i else 0 := fun i =>
      .ite (P := fun t => t = y i) (by show Dfn _; ar) (.const _) (.const _)
    refine DF.congr ((pt 0).add ((pt 1).add ((pt 2).add ((pt 3).add ((pt 4).add (pt 5)))))) fun t => ?_
    simp only [F, Fin.sum_univ_six, add_assoc]
  -- sums of functions supported on the cycle
  have six : ∀ (c : Fin 6 → N) (P : N → Prop) (e : ∀ i, P (y i) ∨ c i = 0),
      IsSum b (fun t => if P t then F c t else 0) (∑ i, c i) := fun c P e =>
    (IsSum.points yb c).congr fun t => by
      by_cases k : ∃ i, t = y i
      · obtain ⟨i, rfl⟩ := k
        rw [show (∑ j, if y i = y j then c j else 0) = F c (y i) from rfl, Fy]
        rcases e i with h | h
        · simp [h]
        · simp [h]
      · push Not at k
        rw [show (∑ j, if t = y j then c j else 0) = F c t from rfl, F0 _ _ k]; simp
  have col : ∀ (c : Fin 6 → N) k, IsSum b (fun t => if Y t ∧ E t k then F c t else 0)
      (∑ i, if E (y i) k then c i else 0) := fun c k => by
    refine (six (fun i => if E (y i) k then c i else 0) (fun t => Y t ∧ E t k) fun i => ?_).congr fun t => ?_
    · by_cases e : E (y i) k
      · exact .inl ⟨hy i, e⟩
      · exact .inr (by simp [e])
    · by_cases e : Y t ∧ E t k
      · simp only [e, and_self, ite_true]
        by_cases q : ∃ i, t = y i
        · obtain ⟨i, rfl⟩ := q; rw [Fy, Fy]; simp [e.2]
        · push Not at q; rw [F0 _ _ q, F0 _ _ q]
      · simp [e]
  have rel : IRel b E K Y (F cp) (F cq) := by
    refine ⟨dF _, dF _, ⟨3, ?_, ?_⟩, fun k hk => ?_⟩
    · have := six cp Y fun i => .inl (hy i)
      convert this using 1; simp [cp, Fin.sum_univ_six]; norm_num
    · have := six cq Y fun i => .inl (hy i)
      convert this using 1; simp [cq, Fin.sum_univ_six]; norm_num
    · refine ⟨_, col cp k, ?_⟩
      convert col cq k using 1
      by_cases c : ∃ j, k = z j
      · obtain ⟨j, rfl⟩ := c
        simp only [ez, Fin.sum_univ_six]
        fin_cases j <;> simp [cp, cq]
      · push Not at c
        simp [edge _ k hk, c]
  have sign : ∀ c c' : Fin 6 → N, (∀ i, c i = 0 ∨ c i = 1) → (∀ i, c' i = 0 ↔ c i = 1) →
      IsSum b (fun t => if Y t ∧ F c' t < F c t then 1 else 0) (∑ i, c i) := fun c c' h k => by
    refine (six c Y fun i => .inl (hy i)).congr fun t => ?_
    by_cases q : ∃ i, t = y i
    · obtain ⟨i, rfl⟩ := q
      simp only [hy i, Fy, true_and, ite_true]
      rcases h i with e | e
      · simp [e]
      · simp [e, (k i).2 e]
    · push Not at q; simp [F0 _ _ q]
  refine ⟨F cp, F cq, rel, ?_, ?_, fun p q hr => ⟨1, p (y 0), q (y 0), one_ne_zero, ?_⟩⟩
  · convert sign cp cq (fun i => by fin_cases i <;> simp [cp]) (fun i => by fin_cases i <;> simp [cp, cq]) using 1
    simp [cp, Fin.sum_univ_six]; norm_num
  · convert sign cq cp (fun i => by fin_cases i <;> simp [cq]) (fun i => by fin_cases i <;> simp [cp, cq]) using 1
    simp [cq, Fin.sum_univ_six]; norm_num
  -- the six columns force alternating coefficients
  have alt : ∀ j, (∑ i, if E (y i) (z j) then q (y i) else 0) = ∑ i, if E (y i) (z j) then p (y i) else 0 := by
    intro j
    obtain ⟨v, h1, h2⟩ := hr.column (z j) (hz j)
    have := IsSum.diff yi yb h1 h2 fun t _ n => by
      by_cases k : Y t ∧ E t (z j)
      · rcases split t k.1 with ⟨i, e⟩ | a
        · exact absurd e (n i)
        · exact absurd k.2 (a j)
      · simp [k]
    simpa [hy] using this
  simp only [ez, Fin.sum_univ_six] at alt
  have a1 := alt 1; have a2 := alt 2; have a3 := alt 3; have a4 := alt 4; have a5 := alt 5
  simp at a1 a2 a3 a4 a5
  -- subtract the multiple, and use independence of the other rows
  let P t := p t + p (y 0) * F cq t + q (y 0) * F cp t
  let Q t := q t + p (y 0) * F cp t + q (y 0) * F cq t
  suffices ∀ t, Y t → P t = Q t by
    intro t ht; have := this t ht; simp only [P, Q] at this; simpa only [one_mul] using this
  have cyc : ∀ i, P (y i) = Q (y i) := by
    intro i
    simp only [P, Q, Fy]
    fin_cases i <;> simp [cp, cq] <;> grind
  have dP : DF P := (hr.left.add ((dF cq).mul _)).add ((dF cp).mul _)
  have dQ : DF Q := (hr.right.add ((dF cp).mul _)).add ((dF cq).mul _)
  have lin : ∀ (S : N → Prop) [DecidablePred S] (f g h : N → N) (c c' : N) t, (if S t then f t else 0) +
      c * (if S t then g t else 0) + c' * (if S t then h t else 0) =
      if S t then f t + c * g t + c' * h t else 0 := fun S _ f g h c c' t => by
    by_cases s : S t <;> simp [s]
  have tot : ∃ v, IsSum b (fun t => if Y t then P t else 0) v ∧ IsSum b (fun t => if Y t then Q t else 0) v := by
    obtain ⟨v, h1, h2⟩ := hr.total
    obtain ⟨w, k1, k2⟩ := rel.total
    refine ⟨_, ((h1.add (k2.mul (p (y 0)))).add (k1.mul (q (y 0)))).congr (lin Y _ _ _ _ _),
      ((h2.add (k1.mul (p (y 0)))).add (k2.mul (q (y 0)))).congr (lin Y _ _ _ _ _)⟩
  have cols : ∀ k, K k → ∃ v, IsSum b (fun t => if Y t ∧ E t k then P t else 0) v ∧
      IsSum b (fun t => if Y t ∧ E t k then Q t else 0) v := fun k hk => by
    obtain ⟨v, h1, h2⟩ := hr.column k hk
    obtain ⟨w, k1, k2⟩ := rel.column k hk
    refine ⟨_, ((h1.add (k2.mul (p (y 0)))).add (k1.mul (q (y 0)))).congr (lin (fun t => Y t ∧ E t k) _ _ _ _ _),
      ((h2.add (k1.mul (p (y 0)))).add (k2.mul (q (y 0)))).congr (lin (fun t => Y t ∧ E t k) _ _ _ _ _)⟩
  -- a function vanishing off one point vanishes there
  have single : ∀ {S : N → Prop} [DecidablePred S] {m : N}, S m → m < b → (∀ t, S t → t ≠ m → P t = Q t) →
      (∃ v, IsSum b (fun t => if S t then P t else 0) v ∧ IsSum b (fun t => if S t then Q t else 0) v) →
      P m = Q m := by
    rintro S _ m sm hm e ⟨v, h1, h2⟩
    have := IsSum.diff (y := fun _ : Fin 1 => m) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hm) h1 h2
      fun t _ n => by
        by_cases s : S t
        · simp [s, e t s (n 0)]
        · simp [s]
    simpa [sm] using this.symm
  by_contra nn
  push Not at nn
  obtain ⟨t0, ht0, nt0⟩ := nn
  let Z t := Y t ∧ P t ≠ Q t
  have off : ∀ t, Z t → ∀ i, ¬E t (z i) := fun t ht => by
    rcases split t ht.1 with ⟨i, e⟩ | a
    · exact absurd (e ▸ cyc i) ht.2
    · exact a
  let R (a c : N) : Prop := ∀ k, K k → ¬h < k → E a k → E c k
  have dR : D2 R := by show Dfn _; ar
  have dne : D1 fun t => P t = Q t := DF.on dP dQ
  have dZ : D1 Z := by show Dfn (fun e : Fin 1 → N => Y (e 0) ∧ ¬P (e 0) = Q (e 0)); ar
  have tr : ∀ a b c, R a b → R b c → R a c := fun a b c h k x hx l e => k x hx l (h x hx l e)
  have total : ∀ a c, Z a → Z c → R a c ∨ R c a := fun a c ha hc => by
    by_cases e : a = c
    · subst e; exact .inl fun _ _ _ h => h
    · exact (nest a c ha.1 hc.1 (off a ha) (off c hc) e).2
  obtain ⟨m, hm, mm⟩ := exists_top_of dZ dR tr total (fun t ht => Yb t ht.1) ⟨t0, ht0, nt0⟩
  by_cases w : ∃ t, Z t ∧ t ≠ m
  · obtain ⟨m', hm', mm'⟩ := exists_top_of (Z := fun t => Z t ∧ ¬t = m) (by show Dfn _; ar) dR tr
      (fun a c ha hc => total a c ha.1 hc.1) (fun t ht => Yb t ht.1.1) w
    obtain ⟨⟨k, hk, lk, d⟩, _⟩ := nest m m' hm.1 hm'.1.1 (off m hm) (off m' hm'.1) (Ne.symm hm'.2)
    have em' : ¬E m' k := fun e => d ⟨fun _ => e, fun _ => mm m' hm'.1 k hk lk e⟩
    have em : E m k := by by_contra e; exact d ⟨fun h => absurd h e, fun h => absurd h em'⟩
    refine hm.2 (single (S := fun t => Y t ∧ E t k) ⟨hm.1, em⟩ (Yb m hm.1) (fun t ht n => ?_) (cols k hk))
    by_contra e
    exact em' (mm' t ⟨⟨ht.1, e⟩, n⟩ k hk lk ht.2)
  · push Not at w
    exact hm.2 (single (S := Y) hm.1 (Yb m hm.1) (fun t ht n => by
      by_contra e; exact n (w t ⟨ht, e⟩)) tot)

end Samples
