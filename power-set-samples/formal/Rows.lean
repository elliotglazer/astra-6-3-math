import Mathlib.Data.Fin.VecNotation
import Existence
import Ords

/-! Rows on the ordinals of a model of ZF without Power Set. The rows list, for each ordinal `δ`
in turn, the classes of labels below `δ` given by types of a fixed standard rank
in the structure on `δ`. The definition is a recursion and uses no choice of
well-orderings. By reflection each bounded class given by types is a row
arbitrarily late. Each unbounded one has two labels with the same row on a set,
if one set has all the traces of rows there. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples
open Existence (T)

/-- Types of pairs of rank `r`, with middle labels from `Z`. -/
def ty {U : Type u} (lt E : U → U → Prop) (Z : U → Prop) : (r : ℕ) → U → U → T r
  | 0, x, y => (lt x y, lt y x, E y x, E x y)
  | r+1, x, y => (ty lt E Z r x y, {p | ∃ z, Z z ∧ p = (ty lt E Z r x z, ty lt E Z r z y)})

theorem ty_down {U : Type u} {lt E : U → U → Prop} {Z : U → Prop} {q r : ℕ} (h : q ≤ r) {x y x' y'} :
    ty lt E Z r x y = ty lt E Z r x' y' → ty lt E Z q x y = ty lt E Z q x' y' := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun e => ih (Prod.ext_iff.1 e).1

theorem ty_congr {U : Type u} {lt E E' : U → U → Prop} {Z : U → Prop} (e : ∀ x y, Z x → Z y → (E x y ↔ E' x y)) :
    ∀ r x y, Z x → Z y → ty lt E Z r x y = ty lt E' Z r x y
  | 0, x, y, hx, hy => by simp only [ty, e x y hx hy, e y x hy hx]; rfl
  | r+1, x, y, hx, hy => by
    simp only [ty]
    rw [ty_congr e r x y hx hy]
    refine congrArg _ (Set.ext fun p => exists_congr fun z => and_congr_right fun hz => ?_)
    rw [ty_congr e r x z hx hz, ty_congr e r z y hz hy]

namespace Uni
variable {M : Type u} [Uni M]

def C4 (P : M → M → M → M → Prop) : Prop := Cl fun e : Fin 4 → M => P (e 0) (e 1) (e 2) (e 3)
theorem Cl.of4 {P : M → M → M → M → Prop} (h : C4 P) {n} {f g k l : (Fin n → M) → M} (a : Vt f) (b : Vt g)
    (c : Vt k) (d : Vt l) : Cl fun e => P (f e) (g e) (k e) (l e) :=
  Cl.sub h (f := ![f, g, k, l]) fun | 0 => a | 1 => b | 2 => c | 3 => d
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of4 (by assumption) ?_ ?_ ?_ ?_) <;> vt)

/-- Types are definable, uniformly in the rows and the range of middle labels. -/
theorem cl_ty {E : M → M → M → Prop} {Z : M → M → Prop} (hE : C3 E) (hZ : C2 Z) :
    ∀ r (τ : T r), C4 fun e δ x y => ty Uni.mem (E e) (Z δ) r x y = τ
  | 0, (p, q, s, t) => by
    refine Cl.iff (P := fun e : Fin 4 → M => ((e 2 ε e 3 ↔ p) ∧ (e 3 ε e 2 ↔ q)) ∧ (E (e 0) (e 3) (e 2) ↔ s) ∧
      (E (e 0) (e 2) (e 3) ↔ t)) (by cl) fun e => ?_
    refine Iff.trans ?_ (Prod.ext_iff (α := Prop) (β := Prop × Prop × Prop)).symm
    rw [Prod.ext_iff, Prod.ext_iff]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨propext a, propext b, propext c, propext d⟩,
      fun ⟨a, b, c, d⟩ => ⟨⟨iff_of_eq a, iff_of_eq b⟩, iff_of_eq c, iff_of_eq d⟩⟩
  | r+1, (a, S) => by
    have ih := fun τ => cl_ty hE hZ r τ
    refine Cl.iff (P := fun e : Fin 4 → M => ty Uni.mem (E (e 0)) (Z (e 1)) r (e 2) (e 3) = a ∧ ∀ p : T r × T r,
      (∃ z, Z (e 1) z ∧ ty Uni.mem (E (e 0)) (Z (e 1)) r (e 2) z = p.1 ∧ ty Uni.mem (E (e 0)) (Z (e 1)) r z (e 3) = p.2) ↔ p ∈ S)
      (.and (.of4 (ih a) (.var 0) (.var 1) (.var 2) (.var 3)) (.fin_all fun p => .bi (.ex (.and (.of2 hZ (.var 2) (.var 0))
        (.and (.of4 (ih p.1) (.var 1) (.var 2) (.var 3) (.var 0)) (.of4 (ih p.2) (.var 1) (.var 2) (.var 0) (.var 4))))) (.const _)))
      fun e => ?_
    refine Iff.trans ?_ (Prod.ext_iff (α := T r) (β := Set (T r × T r))).symm
    refine Iff.trans ?_ (and_congr_right fun _ => Set.ext_iff.symm)
    refine and_congr_right fun _ => forall_congr' fun p => iff_congr (exists_congr fun z => and_congr_right fun _ => ?_) Iff.rfl
    exact ⟨fun h => Prod.ext h.1.symm h.2.symm, fun h => ⟨(Prod.ext_iff.1 h).1.symm, (Prod.ext_iff.1 h).2.symm⟩⟩

theorem cl_tyin {E : M → M → M → Prop} {Z : M → M → Prop} (hE : C3 E) (hZ : C2 Z) (r) (Θ : Set (T r)) :
    C4 fun e δ x y => ty Uni.mem (E e) (Z δ) r x y ∈ Θ := by
  have h := fun τ => cl_ty hE hZ r τ
  refine Cl.iff (P := fun e : Fin 4 → M => ∃ τ : T r, ty Uni.mem (E (e 0)) (Z (e 1)) r (e 2) (e 3) = τ ∧ τ ∈ Θ)
    (.fin_ex fun τ => .and (.of4 (h τ) (.var 0) (.var 1) (.var 2) (.var 3)) (.const _)) fun e => ?_
  exact ⟨fun ⟨_, a, b⟩ => by dsimp only; rw [a]; exact b, fun h => ⟨_, rfl, h⟩⟩

section
variable (R : ℕ) {m : ℕ} (g : Fin m → Set (T R))

/-- The `j`-th class of labels below `δ` over `a`. -/
def Cls (E : M → M → Prop) (δ a : M) (j : Fin m) (x : M) : Prop := x ε δ ∧ ty Uni.mem E (· ε δ) R x a ∈ g j
/-- The class is a row between `δ` and `t`. -/
def Listed (E : M → M → Prop) (t δ a : M) (j : Fin m) : Prop :=
  ∃ s, s ε t ∧ (δ ε s ∨ δ = s) ∧ ∀ x, E s x ↔ Cls R g E δ a j x
def Before (δ' a' : M) (j' : Fin m) (δ a : M) (j : Fin m) : Prop :=
  δ' ε δ ∨ (δ' = δ ∧ (a' ε a ∨ (a' = a ∧ j' < j)))
/-- The first class not listed before `t`. -/
def Pick (E : M → M → Prop) (t δ a : M) (j : Fin m) : Prop :=
  (((δ ε t ∨ δ = t) ∧ a ε δ) ∧ ¬Listed R g E t δ a j) ∧
    ∀ δ' a', ∀ j', (δ' ε t ∨ δ' = t) ∧ a' ε δ' → Before δ' a' j' δ a j → Listed R g E t δ' a' j'
/-- The rule for the row at `t`. -/
def Rule (E : M → M → Prop) (t x : M) : Prop := ∃ δ a, ∃ j, Pick R g E t δ a j ∧ Cls R g E δ a j x

theorem cl_pick {E : M → M → M → Prop} (hE : C3 E) (j) : C4 fun e t δ a => Pick R g (E e) t δ a j := by
  have hZ : C2 fun δ x : M => x ε δ := by show Cl _; cl
  have ht := fun j => cl_tyin hE hZ R (g j)
  have hc : ∀ j, C4 fun e δ a x => Cls R g (E e) δ a j x := fun j => by
    have := ht j; show Cl _; unfold Cls; cl
  have hl : ∀ j, C4 fun e t δ a => Listed R g (E e) t δ a j := fun j => by
    have := hc j; show Cl _; unfold Listed; cl
  have hj := hl j
  refine .and (by cl) (.all (.all (.fin_all fun j' => ?_)))
  have := hl j'
  unfold Before; cl

theorem cl_rule : C3 fun e t x : M => Rule R g (OnPair Uni.mem e) t x := by
  have hE : C3 fun e t x : M => OnPair Uni.mem e t x := cl_pair
  have hZ : C2 fun δ x : M => x ε δ := by show Cl _; cl
  refine .ex (.ex (.fin_ex fun j => ?_))
  have ht := cl_tyin hE hZ R (g j)
  have hp := cl_pick R g hE j
  unfold Cls
  exact .and (.of4 hp (.var 2) (.var 3) (.var 1) (.var 0)) (.and (.mem (.var 4) (.var 1)) (.of4 ht (.var 2) (.var 1) (.var 4) (.var 0)))

variable {R g} {E E' : M → M → Prop}
theorem Rule.low {t : Od M} {x} (h : Rule R g E t.1 x) : x ε t.1 := by
  obtain ⟨δ, a, j, ⟨⟨⟨l, _⟩, _⟩, _⟩, k, _⟩ := h
  rcases l with l | rfl
  · exact t.2.tr k l
  · exact k

theorem Rule.loc (t : Od M) (h : ∀ s < t, ∀ x, E s.1 x ↔ E' s.1 x) (x : M) : Rule R g E t.1 x ↔ Rule R g E' t.1 x := by
  have lt : ∀ {s δ}, s ε δ → (δ ε t.1 ∨ δ = t.1) → s ε t.1 := by
    rintro s δ k (l | rfl)
    · exact t.2.tr k l
    · exact k
  have hc : ∀ {δ a}, (δ ε t.1 ∨ δ = t.1) ∧ a ε δ → ∀ j x, Cls R g E δ a j x ↔ Cls R g E' δ a j x := fun {δ a} l j x => by
    refine and_congr_right fun hx => ?_
    rw [ty_congr (Z := (· ε δ)) (fun x y hx _ => h ⟨x, t.2.mem (lt hx l.1)⟩ (lt hx l.1) y) R x a hx l.2]
  have hl : ∀ {δ a}, (δ ε t.1 ∨ δ = t.1) ∧ a ε δ → ∀ j, Listed R g E t.1 δ a j ↔ Listed R g E' t.1 δ a j := fun l j =>
    exists_congr fun s => and_congr_right fun hs => and_congr_right fun _ =>
      forall_congr' fun x => iff_congr (h ⟨s, t.2.mem hs⟩ hs x) (hc l j x)
  refine exists_congr fun δ => exists_congr fun a => exists_congr fun j => ?_
  by_cases l : (δ ε t.1 ∨ δ = t.1) ∧ a ε δ
  · refine and_congr (and_congr (and_congr_right fun _ => not_congr (hl l j)) ?_) (hc l j x)
    exact forall_congr' fun δ' => forall_congr' fun a' => forall_congr' fun j' => imp_congr_right fun l' =>
      imp_congr_right fun _ => hl l' j'
  · exact ⟨fun h => absurd h.1.1.1 l, fun h => absurd h.1.1.1 l⟩

theorem Pick.unique {t : Od M} {δ a δ' a' : M} {j j' : Fin m} (h : Pick R g E t.1 δ a j) (k : Pick R g E t.1 δ' a' j') :
    δ = δ' ∧ a = a' ∧ j = j' := by
  have o : ∀ {δ}, (δ ε t.1 ∨ δ = t.1) → IsOrd δ := fun l => l.elim t.2.mem fun e => e ▸ t.2
  have n1 : ¬Before δ a j δ' a' j' := fun b => h.1.2 (k.2 _ _ _ h.1.1 b)
  have n2 : ¬Before δ' a' j' δ a j := fun b => k.1.2 (h.2 _ _ _ k.1.1 b)
  have e : δ = δ' := by
    rcases tri (o h.1.1.1) (o k.1.1.1) with l | l | l
    · exact absurd (.inl l) n1
    · exact l
    · exact absurd (.inl l) n2
  subst e
  have e : a = a' := by
    rcases tri ((o h.1.1.1).mem h.1.1.2) ((o h.1.1.1).mem k.1.1.2) with l | l | l
    · exact absurd (.inr ⟨rfl, .inl l⟩) n1
    · exact l
    · exact absurd (.inr ⟨rfl, .inl l⟩) n2
  subst e
  refine ⟨rfl, rfl, ?_⟩
  rcases lt_trichotomy j j' with l | l | l
  · exact absurd (.inr ⟨rfl, .inr ⟨rfl, l⟩⟩) n1
  · exact l
  · exact absurd (.inr ⟨rfl, .inr ⟨rfl, l⟩⟩) n2

theorem Pick.exists (hE : C2 E) {t : Od M} {δ a : M} {j : Fin m} (l : (δ ε t.1 ∨ δ = t.1) ∧ a ε δ)
    (n : ¬Listed R g E t.1 δ a j) : ∃ δ', (δ' ε δ ∨ δ' = δ) ∧ ∃ a' j', Pick R g E t.1 δ' a' j' := by
  have hZ : C2 fun δ x : M => x ε δ := by show Cl _; cl
  have hE' : C3 fun _ t x : M => E t x := by show Cl _; cl
  have hl : ∀ j, C3 fun t δ a : M => Listed R g E t δ a j := fun j => by
    have := cl_tyin hE' hZ R (g j)
    have : C3 fun δ a x => Cls R g E δ a j x :=
      .and (by cl) (.of4 this (.con δ) (.var 0) (.var 2) (.var 1))
    show Cl _; unfold Listed; cl
  have o : ∀ {δ}, (δ ε t.1 ∨ δ = t.1) → IsOrd δ := fun l => l.elim t.2.mem fun e => e ▸ t.2
  obtain ⟨d, ⟨ld, ⟨b, bd, jb⟩⟩, md⟩ := least (P := fun δ => (δ ε t.1 ∨ δ = t.1) ∧ ∃ a, a ε δ ∧ ∃ j, ¬Listed R g E t.1 δ a j)
    (.and (by cl) (.ex (.and (by cl) (.fin_ex fun j => .not (.of3 (hl j) (.con _) (.var 1) (.var 0))))))
    ⟨⟨δ, o l.1⟩, l.1, a, l.2, j, n⟩
  obtain ⟨c, ⟨cd, jc⟩, mc⟩ := least (P := fun a => a ε d.1 ∧ ∃ j, ¬Listed R g E t.1 d.1 a j)
    (.and (by cl) (.fin_ex fun j => .not (.of3 (hl j) (.con _) (.con _) (.var 0)))) ⟨⟨b, d.2.mem bd⟩, bd, jb⟩
  obtain ⟨i, hi, mi⟩ := (wellFounded_lt (α := Fin m)).has_min {j | ¬Listed R g E t.1 d.1 c.1 j} jc
  refine ⟨d.1, le_def.1 (md ⟨δ, o l.1⟩ ⟨l.1, a, l.2, j, n⟩), c.1, i, ⟨⟨ld, cd⟩, hi⟩, fun δ' a' j' l' b' => ?_⟩
  by_contra q
  rcases b' with b' | ⟨rfl, b' | ⟨rfl, b'⟩⟩
  · exact absurd (md ⟨δ', o l'.1⟩ ⟨l'.1, a', l'.2, j', q⟩) (not_le.2 b')
  · exact absurd (mc ⟨a', d.2.mem l'.2⟩ ⟨l'.2, j', q⟩) (not_le.2 b')
  · exact mi j' q b'

/-- Every class is listed. -/
theorem listed (hE : C2 E) (e : ∀ (t : Od M) x, E t.1 x ↔ Rule R g E t.1 x) (δ a : Od M) (l : a < δ) (j : Fin m) :
    ∃ t : Od M, δ ≤ t ∧ ∀ x, E t.1 x ↔ Cls R g E δ.1 a.1 j x := by
  by_contra n
  push Not at n
  have hE' : C3 fun _ t x : M => E t x := by show Cl _; cl
  have hp : ∀ j, C3 fun t δ a : M => Pick R g E t δ a j := fun j =>
    Cl.of4 (cl_pick R g hE' j) (.con δ.1) (.var 0) (.var 1) (.var 2)
  have pick : ∀ t : Od M, δ ≤ t → ∃ j', ∃ δ', (δ' ε δ.1 ∨ δ' = δ.1) ∧ ∃ a', Pick R g E t.1 δ' a' j' := fun t h => by
    obtain ⟨δ', h1, a', j', h2⟩ := Pick.exists (g := g) (j := j) hE (t := t) (δ := δ.1) (a := a.1) ⟨le_def.1 h, l⟩ fun ⟨s, hs, k, r⟩ => by
      obtain ⟨x, hx⟩ := n ⟨s, t.2.mem hs⟩ (le_def.2 k)
      have := r x
      tauto
    exact ⟨j', δ', h1, a', h2⟩
  -- one index is picked unboundedly often
  have : ∃ j', ∀ β : Od M, ∃ t, β < t ∧ δ ≤ t ∧ ∃ δ', (δ' ε δ.1 ∨ δ' = δ.1) ∧ ∃ a', Pick R g E t.1 δ' a' j' := by
    by_contra q
    push Not at q
    obtain ⟨β, hβ⟩ := ord_fin (P := fun j' β => ∀ t : Od M, β < t → δ ≤ t → ∀ δ', (δ' ε δ.1 ∨ δ' = δ.1) → ∀ a', ¬Pick R g E t.1 δ' a' j')
      (fun _ _ _ l h t k => h t (l.trans_lt k)) q
    obtain ⟨t, k, _⟩ := exists_gt (max β δ)
    obtain ⟨j', δ', h1, a', h2⟩ := pick t ((le_max_right _ _).trans k.le)
    exact hβ j' t ((le_max_left _ _).trans_lt k) ((le_max_right _ _).trans k.le) δ' h1 a' h2
  obtain ⟨j', unb⟩ := this
  have hp := hp j'
  obtain ⟨d, hd⟩ := axm.exists_succ δ.1
  have od := ord_succ δ.2 hd
  obtain ⟨q, hq⟩ := ex_prod d
  obtain ⟨t, t', y, ne, ⟨h1, _⟩, ⟨h1', _⟩, ⟨δ1, a1, p1, k1⟩, ⟨δ2, a2, p2, k2⟩⟩ := pigeon
    (X := fun t => (δ.1 ε t ∨ δ.1 = t) ∧ ∃ δ', (δ' ε δ.1 ∨ δ' = δ.1) ∧ ∃ a', Pick R g E t δ' a' j')
    (R := fun t y => ∃ δ' a', (∀ z, z ε y ↔ (∀ v, v ε z ↔ v = δ') ∨ ∀ v, v ε z ↔ v = δ' ∨ v = a') ∧ Pick R g E t δ' a' j')
    (by show Cl _; cl) (by show Cl _; cl) q (fun β => let ⟨t, h, k, r⟩ := unb β; ⟨t, h, le_def.1 k, r⟩) (by
      rintro t ⟨_, δ', h, a', k⟩
      obtain ⟨y, hy⟩ := axm.exists_pair δ' a'
      have m1 : δ' ε d := (hd δ').2 h
      exact ⟨y, hq δ' a' y m1 (od.tr k.1.1.2 m1) hy, δ', a', hy, k⟩)
  obtain ⟨rfl, rfl⟩ := axm.pair_inj p1 p2
  -- the class would be listed at the smaller of the two
  have key : ∀ {t t' : Od M}, t < t' → Pick R g E t.1 δ1 a1 j' → Pick R g E t'.1 δ1 a1 j' → False := fun {t t'} l k k' =>
    k'.1.2 ⟨t.1, l, k.1.1.1, fun x => (e t x).trans ⟨fun ⟨_, _, _, i, c⟩ => by
      obtain ⟨rfl, rfl, rfl⟩ := k.unique i; exact c, fun c => ⟨_, _, _, k, c⟩⟩⟩
  rcases lt_or_gt_of_ne ne with l | l
  · exact key l k1 k2
  · exact key l k2 k1
end

/-- The class of ordinals given by types over `a`. -/
abbrev tyO (E : M → M → Prop) (R : ℕ) (x y : Od M) : T R := ty Uni.mem E IsOrd R x.1 y.1

theorem cl_tyO {E : M → M → Prop} (hE : C2 E) (R : ℕ) (Θ : Set (T R)) : C2 fun x y => ty Uni.mem E IsOrd R x y ∈ Θ := by
  have hE' : C3 fun _ t x : M => E t x := by show Cl _; cl
  have hZ : C2 fun _ x : M => IsOrd x := by show Cl _; cl
  obtain ⟨z, _⟩ := ex_emp (M := M)
  exact .of4 (cl_tyin hE' hZ R Θ) (.con z) (.con z) (.var 0) (.var 1)

/-- Types reflect to closure points. -/
theorem reflect {E : M → M → Prop} (hE : C2 E) (R : ℕ) (c : Od M) : ∃ δ, c < δ ∧ ∀ r ≤ R, ∀ x < δ, ∀ y < δ,
    ty Uni.mem E (· ε δ.1) r x.1 y.1 = tyO E r x y := by
  have h1 := fun τ : T R => (show C2 fun x y => ty Uni.mem E IsOrd R x y = τ from cl_tyO hE R {τ})
  have hB : C3 fun x y γ : M => ∀ p : T R × T R, (∃ z, IsOrd z ∧ ty Uni.mem E IsOrd R x z = p.1 ∧ ty Uni.mem E IsOrd R z y = p.2) →
      ∃ z, z ε γ ∧ ty Uni.mem E IsOrd R x z = p.1 ∧ ty Uni.mem E IsOrd R z y = p.2 := by
    refine .fin_all fun p => ?_
    have a := h1 p.1; have b := h1 p.2
    refine .imp (.ex (.and (.of1 cl_ord (.var 0)) (.and (.of2 a (.var 1) (.var 0)) (.of2 b (.var 0) (.var 2)))))
      (.ex (.and (.mem (.var 0) (.var 3)) (.and (.of2 a (.var 1) (.var 0)) (.of2 b (.var 0) (.var 2)))))
  let B1 (x y γ : M) := ∀ p : T R × T R, (∃ z, IsOrd z ∧ ty Uni.mem E IsOrd R x z = p.1 ∧ ty Uni.mem E IsOrd R z y = p.2) →
      ∃ z, z ε γ ∧ ty Uni.mem E IsOrd R x z = p.1 ∧ ty Uni.mem E IsOrd R z y = p.2
  have hB : C3 B1 := hB
  have m1 : ∀ x y {β γ : Od M}, β ≤ γ → B1 x y β.1 → B1 x y γ.1 := fun x y β γ l h p k => by
    obtain ⟨z, hz, r⟩ := h p k
    exact ⟨z, (lt_of_lt_of_le (a := (⟨z, β.2.mem hz⟩ : Od M)) hz l : _), r⟩
  obtain ⟨δ, l, hδ⟩ := closure (B := fun β γ => ∀ x, x ε β → ∀ y, y ε β → B1 x y γ) (by show Cl _; cl) (fun β => by
    obtain ⟨γ, h⟩ := ord_common (R := fun x γ => ∀ y, y ε β.1 → B1 x y γ) (by show Cl _; cl) (fun x _ _ l h y hy => m1 x y l (h y hy)) β.1
      fun x _ => ord_common (R := fun y γ => B1 x y γ) (by show Cl _; cl) (fun y _ _ l h => m1 x y l h) β.1 fun y _ =>
        ord_fin (P := fun (p : T R × T R) γ => (∃ z, IsOrd z ∧ ty Uni.mem E IsOrd R x z = p.1 ∧ ty Uni.mem E IsOrd R z y = p.2) →
          ∃ z, z ε γ.1 ∧ ty Uni.mem E IsOrd R x z = p.1 ∧ ty Uni.mem E IsOrd R z y = p.2)
          (fun p β γ l h k => by
            obtain ⟨z, hz, r⟩ := h k
            exact ⟨z, (lt_of_lt_of_le (a := (⟨z, β.2.mem hz⟩ : Od M)) hz l : _), r⟩) fun p => by
          by_cases q : ∃ z, IsOrd z ∧ ty Uni.mem E IsOrd R x z = p.1 ∧ ty Uni.mem E IsOrd R z y = p.2
          · obtain ⟨z, o, r⟩ := q
            obtain ⟨γ, l, _⟩ := exists_gt ⟨z, o⟩
            exact ⟨γ, fun _ => ⟨z, l, r⟩⟩
          · exact ⟨β, fun k => absurd k q⟩
    obtain ⟨γ', l, _⟩ := exists_gt (max β γ)
    exact ⟨γ', (le_max_left _ _).trans_lt l, fun x hx y hy => m1 x y ((le_max_right _ _).trans l.le) (h x hx y hy)⟩) c
  have wit : ∀ x < δ, ∀ y < δ, ∀ z : Od M, ∃ z' < δ, tyO E R x z' = tyO E R x z ∧ tyO E R z' y = tyO E R z y := fun x hx y hy z => by
    obtain ⟨β, hβ, γ, hγ, l, b⟩ := hδ (max x y) (max_lt hx hy)
    obtain ⟨z', h, r⟩ := b x.1 ((le_max_left _ _).trans_lt l) y.1 ((le_max_right _ _).trans_lt l) (_, _) ⟨z.1, z.2, rfl, rfl⟩
    exact ⟨⟨z', γ.2.mem h⟩, lt_trans (b := γ) h hγ, r⟩
  refine ⟨δ, l, fun r => ?_⟩
  induction r with
  | zero => exact fun _ _ _ _ _ => rfl
  | succ r ih =>
    intro hr x hx y hy
    have ih := ih (by omega)
    simp only [tyO, ty]
    refine congr (congrArg _ (ih x hx y hy)) (Set.ext fun p => ⟨?_, ?_⟩)
    · rintro ⟨z, hz, rfl⟩
      let z' : Od M := ⟨z, δ.2.mem hz⟩
      exact ⟨z, z'.2, Prod.ext (ih x hx z' hz) (ih z' hz y hy)⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨z', l, e1, e2⟩ := wit x hx y hy ⟨z, hz⟩
      exact ⟨z'.1, l, Prod.ext ((ty_down (by omega : r ≤ R) e1).symm.trans (ih x hx z' l).symm)
        ((ty_down (by omega : r ≤ R) e2).symm.trans (ih z' l y hy).symm)⟩

/-- Two late members of an unbounded class have the same row on `K`, if some set
has all the traces of rows on `K`. -/
theorem twins {E : M → M → Prop} (hE : C2 E) {X : M → Prop} (hX : C1 X) {K p : M}
    (cov : ∀ t : Od M, ∃ y, y ε p ∧ ∀ k, k ε y ↔ k ε K ∧ E t.1 k) (c : Od M) (unb : ∀ β : Od M, ∃ x, β < x ∧ X x.1) :
    ∃ u v : Od M, (X u.1 ∧ X v.1) ∧ u ≠ v ∧ (∀ k, k ε K → (E u.1 k ↔ E v.1 k)) ∧ c < u ∧ c < v := by
  obtain ⟨u, v, y, ne, ⟨hu, lu⟩, ⟨hv, lv⟩, ru, rv⟩ := pigeon
    (X := fun x => X x ∧ c.1 ε x) (R := fun x y => ∀ k, k ε y ↔ k ε K ∧ E x k)
    (by show Cl _; cl) (by show Cl _; cl) p (fun β => by
      obtain ⟨x, l, h⟩ := unb (max β c)
      exact ⟨x, (le_max_left _ _).trans_lt l, h, (le_max_right _ _).trans_lt l⟩) fun x _ => cov x
  refine ⟨u, v, ⟨hu, hv⟩, ne, fun k hk => ?_, lu, lv⟩
  have := (ru k).symm.trans (rv k)
  tauto

/-- **Definable rows in every model of ZF without Power Set**, for each standard
rank. -/
theorem exists_rows (M : Type u) [Uni M] (R : ℕ) : ∃ E : M → M → Prop, C2 E ∧ (∀ (t : Od M) (x : M), E t.1 x → x ε t.1) ∧
    ∀ (Θ : Set (T R)) (a c : Od M), (∀ x : Od M, tyO E R x a ∈ Θ → x ≤ c) →
      ∃ t : Od M, c < t ∧ ∀ x : Od M, E t.1 x.1 ↔ tyO E R x a ∈ Θ := by
  have := Existence.T.finite R
  obtain ⟨m, ⟨g⟩⟩ := Finite.exists_equiv_fin (Set (T R))
  let g' : Fin m → Set (T R) := g.symm
  have hr := cl_rule (M := M) R g'
  obtain ⟨E, hE, e⟩ := recursion (M := M) (Φ := fun E t x => IsOrd t ∧ Rule R g' E t x)
    (fun t x h => and_congr_right fun _ => Rule.loc t h x) (by show Cl _; cl)
    (fun {E t x} h => Rule.low (t := ⟨t, h.1⟩) h.2)
  have e : ∀ (t : Od M) x, E t.1 x ↔ Rule R g' E t.1 x := fun t x => (e t x).trans (and_iff_right t.2)
  refine ⟨E, hE, fun t x h => ((e t x).1 h).low, fun Θ a c hc => ?_⟩
  · obtain ⟨δ, l, r⟩ := reflect hE R (max a c)
    have ha := (le_max_left _ _).trans_lt l
    have hc' := (le_max_right _ _).trans_lt l
    obtain ⟨t, lt, h⟩ := listed (g := g') hE e δ a ha (g Θ)
    refine ⟨t, hc'.trans_le lt, fun x => (h x.1).trans ?_⟩
    have eg : g' (g Θ) = Θ := g.symm_apply_apply Θ
    unfold Cls
    rw [eg]
    constructor
    · rintro ⟨hx, k⟩; rwa [r R le_rfl x hx a ha] at k
    · intro k
      have hx : x < δ := (hc x k).trans_lt hc'
      exact ⟨hx, by rwa [r R le_rfl x hx a ha]⟩
end Uni
end Samples
