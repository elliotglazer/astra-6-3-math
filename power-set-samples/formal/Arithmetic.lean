import Mathlib.Algebra.Order.Ring.Canonical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import SetTheory

/-! Models of Peano arithmetic and their definable relations. -/

open Classical

namespace Samples

/-- Terms of arithmetic with constants from `K` and `n` variables. -/
inductive ArTerm (K : Type u) (n : ℕ) : Type u
  | var (i : Fin n) : ArTerm K n
  | con (c : K) : ArTerm K n
  | zero : ArTerm K n
  | one : ArTerm K n
  | add (s t : ArTerm K n) : ArTerm K n
  | mul (s t : ArTerm K n) : ArTerm K n

/-- Formulas of arithmetic with constants from `K` and `n` free variables.
Quantification binds variable zero. Sentences have no variables or constants. -/
inductive ArFml (K : Type u) : ℕ → Type u
  | eq {n} (s t : ArTerm K n) : ArFml K n
  | lt {n} (s t : ArTerm K n) : ArFml K n
  | and {n} (φ ψ : ArFml K n) : ArFml K n
  | not {n} (φ : ArFml K n) : ArFml K n
  | ex {n} (φ : ArFml K (n+1)) : ArFml K n

section
variable {K : Type u} {N : Type v} [Zero N] [One N] [Add N] [Mul N] [LT N]

def ArTerm.val (ι : K → N) {n} : ArTerm K n → (Fin n → N) → N
  | .var i, e => e i
  | .con c, _ => ι c
  | .zero, _ => 0
  | .one, _ => 1
  | .add s t, e => s.val ι e + t.val ι e
  | .mul s t, e => s.val ι e * t.val ι e

def ArFml.Sat (ι : K → N) : {n : ℕ} → ArFml K n → (Fin n → N) → Prop
  | _, .eq s t, e => s.val ι e = t.val ι e
  | _, .lt s t, e => s.val ι e < t.val ι e
  | _, .and φ ψ, e => φ.Sat ι e ∧ ψ.Sat ι e
  | _, .not φ, e => ¬φ.Sat ι e
  | _, .ex φ, e => ∃ x, φ.Sat ι (push x e)

/-- Truth of a sentence of arithmetic. -/
def ArFml.True (N : Type v) [Zero N] [One N] [Add N] [Mul N] [LT N] (σ : ArFml Empty 0) : Prop :=
  σ.Sat (N := N) (fun c => c.elim) Fin.elim0
end

/-- **Models of Peano arithmetic**, as discretely ordered semirings with
induction for all formulas with parameters. -/
class Peano (N : Type u) [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
    [CanonicallyOrderedAdd N] : Prop where
  succ_le : ∀ {x y : N}, x < y → x + 1 ≤ y
  induct : ∀ φ : ArFml N 1, φ.Sat id (push 0 Fin.elim0) →
    (∀ x, φ.Sat id (push x Fin.elim0) → φ.Sat id (push (x+1) Fin.elim0)) →
    ∀ x, φ.Sat id (push x Fin.elim0)

/-! ### Definability with parameters -/

section
variable {N : Type u} [Zero N] [One N] [Add N] [Mul N] [LT N]

def Tm {n} (f : (Fin n → N) → N) : Prop := ∃ t : ArTerm N n, ∀ e, t.val id e = f e
/-- Definable with parameters. -/
def Dfn {n} (P : (Fin n → N) → Prop) : Prop := ∃ φ : ArFml N n, ∀ e, φ.Sat id e ↔ P e

omit [Zero N] [One N] [Add N] [Mul N] [LT N] in
theorem push_eq {n} (e : Fin (n+1) → N) : push (e 0) (fun i => e i.succ) = e :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

namespace Tm
omit [LT N]
variable {n : ℕ} {f g : (Fin n → N) → N}
theorem var (i : Fin n) : Tm (fun e : Fin n → N => e i) := ⟨.var i, fun _ => rfl⟩
theorem con (c : N) : Tm (fun _ : Fin n → N => c) := ⟨.con c, fun _ => rfl⟩
theorem add : Tm f → Tm g → Tm (fun e => f e + g e) := fun ⟨s, h⟩ ⟨t, k⟩ =>
  ⟨.add s t, fun e => by dsimp only; rw [← h, ← k]; rfl⟩
theorem mul : Tm f → Tm g → Tm (fun e => f e * g e) := fun ⟨s, h⟩ ⟨t, k⟩ =>
  ⟨.mul s t, fun e => by dsimp only; rw [← h, ← k]; rfl⟩
/-- Substitution in a term. -/
theorem sub {m} (h : Tm f) {a : Fin n → (Fin m → N) → N} (ha : ∀ i, Tm (a i)) :
    Tm (fun e => f fun i => a i e) := by
  obtain ⟨t, h⟩ := h
  suffices ∀ t : ArTerm N n, Tm (fun e => t.val id fun i => a i e) by
    obtain ⟨s, k⟩ := this t; exact ⟨s, fun e => (k e).trans (h _)⟩
  intro t
  induction t with
  | var i => exact ha i
  | con c => exact con c
  | zero => exact ⟨.zero, fun _ => rfl⟩
  | one => exact ⟨.one, fun _ => rfl⟩
  | add s t a b => exact a.add b
  | mul s t a b => exact a.mul b
end Tm

namespace Dfn
variable {n : ℕ} {P Q : (Fin n → N) → Prop} {f g : (Fin n → N) → N}
theorem iff (h : Dfn P) (e : ∀ x, P x ↔ Q x) : Dfn Q :=
  let ⟨φ, k⟩ := h; ⟨φ, fun x => (k x).trans (e x)⟩
theorem eq (hf : Tm f) (hg : Tm g) : Dfn (fun e => f e = g e) :=
  let ⟨s, h⟩ := hf; let ⟨t, k⟩ := hg; ⟨.eq s t, fun e => by dsimp only; rw [← h, ← k]; exact Iff.rfl⟩
theorem lt (hf : Tm f) (hg : Tm g) : Dfn (fun e => f e < g e) :=
  let ⟨s, h⟩ := hf; let ⟨t, k⟩ := hg; ⟨.lt s t, fun e => by dsimp only; rw [← h, ← k]; exact Iff.rfl⟩
theorem and : Dfn P → Dfn Q → Dfn (fun e => P e ∧ Q e) := fun ⟨φ, h⟩ ⟨ψ, k⟩ =>
  ⟨.and φ ψ, fun e => and_congr (h e) (k e)⟩
theorem not : Dfn P → Dfn (fun e => ¬P e) := fun ⟨φ, h⟩ => ⟨.not φ, fun e => not_congr (h e)⟩
theorem or (h : Dfn P) (k : Dfn Q) : Dfn (fun e => P e ∨ Q e) :=
  (h.not.and k.not).not.iff fun e => by tauto
theorem imp (h : Dfn P) (k : Dfn Q) : Dfn (fun e => P e → Q e) :=
  (h.and k.not).not.iff fun e => by tauto
theorem bi (h : Dfn P) (k : Dfn Q) : Dfn (fun e => P e ↔ Q e) :=
  ((h.imp k).and (k.imp h)).iff fun e => by tauto
theorem ex {P : (Fin n → N) → N → Prop}
    (h : Dfn (fun e : Fin (n+1) → N => P (fun i => e i.succ) (e 0))) : Dfn (fun e => ∃ x, P e x) :=
  let ⟨φ, h⟩ := h; ⟨.ex φ, fun _ => exists_congr fun _ => h _⟩
theorem all {P : (Fin n → N) → N → Prop}
    (h : Dfn (fun e : Fin (n+1) → N => P (fun i => e i.succ) (e 0))) : Dfn (fun e => ∀ x, P e x) :=
  (ex (P := fun e x => ¬P e x) h.not).not.iff fun _ => by push Not; rfl
theorem const (p : Prop) : Dfn (fun _ : Fin n → N => p) := by
  by_cases h : p
  · exact (eq (.con 0) (.con 0)).iff fun _ => ⟨fun _ => h, fun _ => rfl⟩
  · exact (eq (.con 0) (.con 0)).not.iff fun _ => ⟨fun k => absurd rfl k, fun k => absurd k h⟩
theorem fin {m} {P : Fin m → (Fin n → N) → Prop} (h : ∀ j, Dfn (P j)) : Dfn (fun e => ∃ j, P j e) := by
  induction m with
  | zero => exact (const False).iff fun _ => ⟨False.elim, fun ⟨j, _⟩ => j.elim0⟩
  | succ m ih => exact ((h 0).or (ih fun j => h j.succ)).iff fun e =>
      (Fin.exists_fin_succ (P := fun j => P j e)).symm

/-- Substitution of terms for variables. -/
theorem sub (h : Dfn P) {m} {a : Fin n → (Fin m → N) → N} (ha : ∀ i, Tm (a i)) :
    Dfn (fun e => P fun i => a i e) := by
  obtain ⟨φ, h⟩ := h
  suffices ∀ {n} (φ : ArFml N n) {m} {a : Fin n → (Fin m → N) → N}, (∀ i, Tm (a i)) →
      Dfn (fun e => φ.Sat id fun i => a i e) from (this φ ha).iff fun e => h _
  clear h φ ha a m
  intro n φ
  induction φ with
  | eq s t => intro m a ha; exact eq (Tm.sub ⟨s, fun _ => rfl⟩ ha) (Tm.sub ⟨t, fun _ => rfl⟩ ha)
  | lt s t => intro m a ha; exact lt (Tm.sub ⟨s, fun _ => rfl⟩ ha) (Tm.sub ⟨t, fun _ => rfl⟩ ha)
  | and _ _ p q => intro m a ha; exact (p ha).and (q ha)
  | not _ p => intro m a ha; exact (p ha).not
  | @ex n φ p =>
    intro m a ha
    refine ex (P := fun e x => φ.Sat id (push x fun i => a i e)) ?_
    refine (p (a := fun i => Fin.cases (fun e => e 0) (fun i e => a i fun j => e j.succ) i)
      fun i => Fin.cases (.var 0) (fun i => (ha i).sub fun j => .var j.succ) i).iff fun e => ?_
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    exact Fin.cases rfl (fun _ => rfl) i
end Dfn

/-- Definable sets and relations, as predicates. -/
def D1 (P : N → Prop) : Prop := Dfn (fun e : Fin 1 → N => P (e 0))
def D2 (P : N → N → Prop) : Prop := Dfn (fun e : Fin 2 → N => P (e 0) (e 1))

theorem Dfn.of1 {P : N → Prop} (h : D1 P) {n} {f : (Fin n → N) → N} (hf : Tm f) :
    Dfn (fun e => P (f e)) := Dfn.sub h (a := fun _ => f) fun _ => hf
theorem Dfn.of2 {P : N → N → Prop} (h : D2 P) {n} {f g : (Fin n → N) → N} (hf : Tm f) (hg : Tm g) :
    Dfn (fun e => P (f e) (g e)) :=
  Dfn.sub h (a := fun i => Fin.cases f (fun _ => g) i) fun i => Fin.cases hf (fun _ => hg) i
end

theorem Dfn.le {N : Type u} [Zero N] [One N] [Add N] [Mul N] [LinearOrder N] {n}
    {f g : (Fin n → N) → N} (hf : Tm f) (hg : Tm g) : Dfn (fun e => f e ≤ g e) :=
  (Dfn.lt hg hf).not.iff fun _ => not_lt

/-- Proves definability by the syntax of the predicate. -/
syntax "tm" : tactic
macro_rules | `(tactic| tm) => `(tactic| repeat' (first
  | exact Tm.var _ | exact Tm.con _ | with_reducible apply Tm.add | with_reducible apply Tm.mul))
syntax "ar_atom" : tactic
macro_rules | `(tactic| ar_atom) => `(tactic| exact Dfn.const _)
macro_rules | `(tactic| ar_atom) => `(tactic| (with_reducible refine Dfn.of1 (by assumption) ?_) <;> tm <;> done)
macro_rules | `(tactic| ar_atom) => `(tactic| (with_reducible refine Dfn.of2 (by assumption) ?_ ?_) <;> tm <;> done)
macro_rules | `(tactic| ar_atom) => `(tactic| (with_reducible apply Dfn.le) <;> tm <;> done)
macro_rules | `(tactic| ar_atom) => `(tactic| (with_reducible apply Dfn.lt) <;> tm <;> done)
macro_rules | `(tactic| ar_atom) => `(tactic| (with_reducible apply Dfn.eq) <;> tm <;> done)
syntax "ar" : tactic
macro_rules | `(tactic| ar) => `(tactic| repeat' (first
  | ar_atom
  | with_reducible apply Dfn.and
  | with_reducible apply Dfn.or
  | with_reducible apply Dfn.bi
  | with_reducible apply Dfn.not
  | with_reducible apply Dfn.ex
  | with_reducible apply Dfn.all
  | with_reducible apply Dfn.imp))

namespace Peano
variable {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
  [CanonicallyOrderedAdd N] [Peano N]

theorem lt_succ {x y : N} : x < y + 1 ↔ x ≤ y :=
  ⟨fun h => le_of_not_gt fun k => absurd (succ_le k) (not_le.2 h), fun h => h.trans_lt (lt_add_one y)⟩
theorem succ_le_iff {x y : N} : x + 1 ≤ y ↔ x < y := ⟨fun h => (lt_add_one x).trans_le h, succ_le⟩
theorem le_succ {x y : N} : x ≤ y + 1 ↔ x ≤ y ∨ x = y + 1 := by
  rw [le_iff_lt_or_eq, lt_succ]
theorem zero_or_succ (x : N) : x = 0 ∨ ∃ y, x = y + 1 := by
  rcases eq_or_ne x 0 with h | h
  · exact .inl h
  · obtain ⟨y, e⟩ := le_iff_exists_add.1 (succ_le (pos_of_ne_zero h))
    exact .inr ⟨y, by rw [e, zero_add, add_comm]⟩
theorem one_le {x : N} : 1 ≤ x ↔ x ≠ 0 := by
  rw [← zero_add (1:N), succ_le_iff, pos_iff_ne_zero]

theorem ind {P : N → Prop} (hP : D1 P) (h0 : P 0) (hs : ∀ x, P x → P (x+1)) : ∀ x, P x := by
  obtain ⟨φ, h⟩ := hP
  have k : ∀ x, φ.Sat id (push x Fin.elim0) ↔ P x := fun x => h _
  exact fun x => (k x).1 (induct φ ((k 0).2 h0) (fun x hx => (k _).2 (hs x ((k x).1 hx))) x)

/-- Nonempty definable sets have least members. -/
theorem least {P : N → Prop} (hP : D1 P) (h : ∃ x, P x) : ∃ m, P m ∧ ∀ x, P x → m ≤ x := by
  by_contra n
  push Not at n
  have : ∀ x, ∀ y ≤ x, ¬P y := by
    refine ind ?_ ?_ ?_
    · show Dfn _; ar
    · intro y hy p
      obtain ⟨z, _, l⟩ := n y p
      exact absurd (l.trans_le hy) (not_lt.2 zero_le)
    · intro x ih y hy p
      obtain ⟨z, pz, l⟩ := n y p
      exact ih z (lt_succ.1 (l.trans_le hy)) pz
  obtain ⟨x, hx⟩ := h
  exact this x x le_rfl hx

/-- Nonempty bounded definable sets have greatest members. -/
theorem greatest {P : N → Prop} (hP : D1 P) (h : ∃ x, P x) {b} (hb : ∀ x, P x → x ≤ b) :
    ∃ m, P m ∧ ∀ x, P x → x ≤ m := by
  obtain ⟨m, hm, l⟩ := least (P := fun m => ∀ x, P x → x ≤ m) (by show Dfn _; ar) ⟨b, hb⟩
  by_cases k : P m
  · exact ⟨m, k, hm⟩
  exfalso
  have lt : ∀ x, P x → x < m := fun x hx => (hm x hx).lt_of_ne fun e => k (e ▸ hx)
  rcases zero_or_succ m with rfl | ⟨y, rfl⟩
  · obtain ⟨x, hx⟩ := h; exact absurd (lt x hx) (not_lt.2 zero_le)
  · exact absurd (l y fun x hx => lt_succ.1 (lt x hx)) (not_le.2 (lt_add_one y))

/-- Collection. Witnesses for all `x ≤ b` have a common bound. -/
theorem bound {P : N → N → Prop} (hP : D2 P) (b : N) : ∃ c, ∀ x ≤ b, (∃ y, P x y) → ∃ y ≤ c, P x y := by
  revert b
  refine ind ?_ ?_ ?_
  · show Dfn _; ar
  · by_cases h : ∃ y, P 0 y
    · obtain ⟨y, h⟩ := h
      exact ⟨y, fun x hx _ => ⟨y, le_rfl, (nonpos_iff_eq_zero.1 hx) ▸ h⟩⟩
    · exact ⟨0, fun x hx k => absurd ((nonpos_iff_eq_zero.1 hx) ▸ k) h⟩
  · rintro b ⟨c, hc⟩
    by_cases h : ∃ y, P (b+1) y
    · obtain ⟨y, h⟩ := h
      refine ⟨max c y, fun x hx k => ?_⟩
      rcases le_succ.1 hx with l | rfl
      · obtain ⟨z, lz, hz⟩ := hc x l k; exact ⟨z, lz.trans (le_max_left _ _), hz⟩
      · exact ⟨y, le_max_right _ _, h⟩
    · refine ⟨c, fun x hx k => ?_⟩
      rcases le_succ.1 hx with l | rfl
      · exact hc x l k
      · exact absurd k h
end Peano

/-- The standard model. -/
instance : Peano ℕ where
  succ_le h := h
  induct φ h0 hs x := by
    induction x with
    | zero => exact h0
    | succ x ih => exact hs x ih

end Samples
