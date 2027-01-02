import EdgeStandard
import Standard
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod

/-! **Sizes outgrow the provably total functions.** If ZFC proves that for every
`x` there is `y` with `θ x y`, where `θ` is bounded, then for some `r` every
passing list with at least `r+1` samples has such a `y ≤ n r` for each `x ≤ n 0`.
In particular no such function bounds the last size of a list in terms of its
length. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples

/-- Formulas whose quantifiers are bounded by variables. -/
inductive ArFml.Bounded : {n : ℕ} → ArFml Empty n → Prop
  | eq {n} (s t : ArTerm Empty n) : Bounded (.eq s t)
  | lt {n} (s t : ArTerm Empty n) : Bounded (.lt s t)
  | and {n} {φ ψ : ArFml Empty n} : Bounded φ → Bounded ψ → Bounded (.and φ ψ)
  | not {n} {φ : ArFml Empty n} : Bounded φ → Bounded (.not φ)
  | ex {n} {φ : ArFml Empty (n+1)} (i : Fin n) : Bounded φ → Bounded (.ex (.and (.lt (.var 0) (.var i.succ)) φ))

/-- The sentence that every `x` has some `y` with `θ`. Variable zero is `y`. -/
def ArFml.total (θ : ArFml Empty 2) : ArFml Empty 0 := .not (.ex (.not (.ex θ)))

/-- Truth of `θ` at numbers. -/
def ArFml.At (θ : ArFml Empty 2) (x y : ℕ) : Prop :=
  θ.Sat (fun c : Empty => (c.elim : ℕ)) (push y (push x Fin.elim0))

namespace ILists
variable {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
  [CanonicallyOrderedAdd N] [Peano N] {s : ℕ} {L : ILists N s} {F : Ultra}

/-- Bounded formulas have the same truth value in the model and in the universe,
at numbers below the standard sizes. -/
theorem bounded_iff {n} {φ : ArFml Empty n} (h : φ.Bounded)
    {e : Fin n → L.V F} {g : Fin n → ℕ → N} (r : ∀ i, Rep (e i).1 (g i)) (b : ∀ i, Bdd L F (g i)) :
    (F.big fun k => φ.Sat (fun c : Empty => (c.elim : N)) fun i => g i k) ↔ φ.In (L.K F).Mem e := by
  induction h with
  | eq s t => exact sat_iff (.eq s t) (fun _ _ _ => trivial) r b
  | lt s t => exact sat_iff (.lt s t) (fun _ _ _ => trivial) r b
  | and _ _ ih jh => exact F.big_and.trans (and_congr (ih r b) (jh r b))
  | not _ ih => exact F.big_not.trans (not_congr (ih r b))
  | @ex n φ i _ ih =>
    have cons : ∀ {x : L.V F} {u : ℕ → N}, Rep x.1 u → Bdd L F u →
        ((F.big fun k => φ.Sat (fun c : Empty => (c.elim : N)) (push (u k) fun i => g i k)) ↔
          φ.In (L.K F).Mem (push x e)) := fun {x u} rx bx => by
      rw [← ih (e := push x e) (g := push u g) (fun i => Fin.cases rx r i) (fun i => Fin.cases bx b i)]
      refine iff_of_eq (congrArg F.big (funext fun k => congrArg _ (funext fun i => ?_)))
      exact Fin.cases rfl (fun _ => rfl) i
    constructor
    · intro h
      have c : ∀ k, ∃ u, (∃ x, x < g i k ∧ φ.Sat (fun c : Empty => (c.elim : N)) (push x fun i => g i k)) →
          u < g i k ∧ φ.Sat (fun c : Empty => (c.elim : N)) (push u fun i => g i k) := fun k => by
        by_cases q : ∃ x, x < g i k ∧ φ.Sat (fun c : Empty => (c.elim : N)) (push x fun i => g i k)
        · obtain ⟨u, h⟩ := q; exact ⟨u, fun _ => h⟩
        · exact ⟨0, fun h => absurd h q⟩
      choose u hu using c
      have hu := F.big_and.1 (F.mono (fun k h => hu k h) h)
      have bu : Bdd L F u := (b i).mono (F.mono (fun _ h => h.le) hu.1)
      obtain ⟨x, hx⟩ := exists_set_rep bu
      exact ⟨x, num_iff.2 ⟨u, hx, bu⟩, ⟨x, e i, rfl, rfl, (hx.mem_iff (r i) (b i)).2 hu.1⟩, (cons hx bu).1 hu.2⟩
    · rintro ⟨x, hx, ⟨x', y', ex, ey, l⟩, h⟩
      have ex : x' = x := ex
      have ey : y' = e i := ey
      subst ex ey
      obtain ⟨u, ru, bu⟩ := num_iff.1 hx
      exact F.mono (fun k h => ⟨u k, h.1, h.2⟩) (F.and ((ru.mem_iff (r i) (b i)).1 l) ((cons ru bu).2 h))
end ILists

/-! ### Pair codes and sizes -/

/-- A sample has at most twice as many labels as lower ones. -/
theorem IList.exists_finset {d : ℕ} (C : IList ℕ d) {i : ℕ} (hi : i ≤ d) :
    ∃ Z : Finset ℕ, (∀ x, C.D i x → x ∈ Z) ∧ Z.card ≤ 2 * C.n i := by
  obtain ⟨G, _, ran, _, sur, fn⟩ := C.size i hi
  have c : ∀ k, ∃ x, ∀ y, G k y → x = y := fun k => by
    by_cases h : ∃ x, G k x
    · obtain ⟨x, h⟩ := h; exact ⟨x, fun y hy => (fn _ _ _ _ h hy).1 rfl⟩
    · exact ⟨0, fun y hy => (h ⟨y, hy⟩).elim⟩
  choose f hf using c
  refine ⟨Finset.Icc 1 (C.n i) ∪ (Finset.Icc 1 (C.n i)).image f, fun x hx => ?_, ?_⟩
  · unfold IList.D at hx
    rw [min_eq_left hi] at hx
    rcases hx with hx | hx
    · exact Finset.mem_union_left _ (Finset.mem_Icc.2 hx)
    · obtain ⟨k, hk⟩ := sur x hx
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 (ran k x hk).1, hf k x hk⟩)
  · refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_image_le (s := Finset.Icc 1 (C.n i)) (f := f)
    rw [Nat.card_Icc] at this ⊢
    omega

namespace ILists0
variable (L : ILists0 ℕ) {s : ℕ} (K : L.Chains s) (F : Ultra)

/-- **Pairs from one sample have different codes two samples later**, so sizes
grow at least like squares, up to a factor. -/
theorem pairs {j : ℕ} (hj : 3 ≤ j) :
    F.big fun k => (L.C k).n j * (L.C k).n j ≤ 2 * (L.C k).n (K.e (j+2)) := by
  let J := K.e (j+2)
  have hJ : j + 2 ≤ J := K.le_e _
  have up : ∀ {i i'} {x : L.levels.Point F}, i ≤ i' → L.levels.D F i x → L.levels.D F i' x := fun h hx =>
    F.mono (fun k hx => (L.levels.S k).mono_le h hx) hx
  obtain ⟨T0, _, h0⟩ := K.def_vis F (Chain.avail_Left (C := (K.K F).toChain)) (j+2)
  obtain ⟨T1, _, h1⟩ := K.def_vis F (Chain.avail_Right (C := (K.K F).toChain)) (j+2)
  have codes : F.big fun k => ∀ x, (L.levels.S k).D j x → ∀ y, (L.levels.S k).D j y →
      ∃ c, (L.levels.S k).D J c ∧ T0 k x c ∧ T1 k y c :=
    Levels.big_all.2 fun x hx => Levels.big_all.2 fun y hy => Levels.big_ex.2 <| by
      have hx' : (K.K F).D j x := by rw [K.D_eq]; exact up (K.le_e _) hx
      have hy' : (K.K F).D j y := by rw [K.D_eq]; exact up (K.le_e _) hy
      obtain ⟨c, hc, a, b⟩ := (Chain.avail_Left (C := (K.K F).toChain)).flip.two_steps
        (Chain.avail_Right (C := (K.K F).toChain)).flip hj hx' hy' ((K.K F).exists_pair x y)
      rw [K.D_eq] at hc
      exact ⟨c, hc, F.and ((h0 x c (up (by omega) hx) hc).1 a) ((h1 y c (up (by omega) hy) hc).1 b)⟩
  have uniq : ∀ {T : ℕ → ℕ → ℕ → Prop} {R : L.levels.Point F → L.levels.Point F → Prop},
      (∀ x y c, R x c → R y c → x = y) → (∀ x y, L.levels.D F J x → L.levels.D F J y →
        (R x y ↔ F.big fun k => T k (x.at_ k) (y.at_ k))) →
      F.big fun k => ∀ c, (L.levels.S k).D J c → ∀ x, (L.levels.S k).D J x → ∀ y, (L.levels.S k).D J y →
        T k x c → T k y c → x = y := fun u h =>
    Levels.big_all.2 fun c hc => Levels.big_all.2 fun x hx => Levels.big_all.2 fun y hy =>
      F.big_imp.2 fun a => F.big_imp.2 fun b => Levels.big_eq.2 (u x y c ((h x c hx hc).2 a) ((h y c hy hc).2 b))
  refine F.mono (fun k h => ?_) (F.and codes (F.and (uniq (T := T0) (R := (K.K F).Left) (fun _ _ _ => Chain.Left.unique) h0)
    (F.and (uniq (T := T1) (R := (K.K F).Right) (fun _ _ _ => Chain.Right.unique) h1) (Levels.deep (L := L.levels) J))))
  obtain ⟨codes, u0, u1, dJ⟩ := h
  have dJ : J ≤ L.d k := dJ
  have low : ∀ {x}, x ∈ Finset.Icc 1 ((L.C k).n j) → (L.C k).D j x := fun h =>
    IList.low (by omega) (Finset.mem_Icc.1 h).1 (Finset.mem_Icc.1 h).2
  have low' : ∀ {x}, x ∈ Finset.Icc 1 ((L.C k).n j) → (L.levels.S k).D J x := fun h =>
    (L.levels.S k).mono_le (by omega) (low h)
  obtain ⟨Z, hZ, cZ⟩ := (L.C k).exists_finset dJ
  have c : ∀ p : ℕ × ℕ, ∃ c, p ∈ Finset.Icc 1 ((L.C k).n j) ×ˢ Finset.Icc 1 ((L.C k).n j) →
      (L.C k).D J c ∧ T0 k p.1 c ∧ T1 k p.2 c := fun p => by
    by_cases h : p ∈ Finset.Icc 1 ((L.C k).n j) ×ˢ Finset.Icc 1 ((L.C k).n j)
    · obtain ⟨c, hc⟩ := codes _ (low (Finset.mem_product.1 h).1) _ (low (Finset.mem_product.1 h).2)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun k => (h k).elim⟩
  choose f hf using c
  have := Finset.card_le_card_of_injOn f (fun p hp => hZ _ (hf p hp).1) fun p hp q hq e => by
    have hp := Finset.mem_coe.1 hp
    have hq := Finset.mem_coe.1 hq
    have a := hf p hp
    have b := hf q hq
    rw [← e] at b
    have mp := Finset.mem_product.1 hp
    have mq := Finset.mem_product.1 hq
    exact Prod.ext (u0 _ a.1 _ (low' mp.1) _ (low' mq.1) a.2.1 b.2.1)
      (u1 _ a.1 _ (low' mp.2) _ (low' mq.2) a.2.2 b.2.2)
  rw [Finset.card_product, Nat.card_Icc] at this
  exact this.trans cZ

/-- Lists with their chains, without a condition on their sizes. -/
noncomputable def lists : ILists ℕ s where
  toILists0 := L
  toChains := K
  sq F i := by
    let J := K.e (i+3+2)
    have hJ : i + 5 ≤ J := K.le_e _
    refine ⟨K.e (J+2), by have := K.le_e (J+2); omega, F.mono (fun k h => ?_) (F.and (L.pairs K F (j := i+3) (by omega))
      (F.and (L.pairs K F (j := J) (by omega)) (Levels.deep (L := L.levels) J)))⟩
    obtain ⟨h1, h2, dJ⟩ := h
    have dJ : J ≤ L.d k := dJ
    have p := (L.C k).pos
    have m : (L.C k).n 0 ≤ (L.C k).n i := IList.n_mono (Nat.zero_le _) (by omega)
    have g1 := (L.C k).grow (i := i) (by omega)
    have g2 := (L.C k).grow (i := i+1) (by omega)
    have g3 := (L.C k).grow (i := i+2) (by omega)
    have h1 : (L.C k).n (i+3) * (L.C k).n (i+3) ≤ 2 * (L.C k).n J := h1
    generalize (L.C k).n (K.e (J+2)) = c at h2
    generalize (L.C k).n J = b at h1 h2
    have a4 : 4 ≤ (L.C k).n (i+3) := by
      have : (L.C k).n (i+1) < (L.C k).n (i+2) := g2
      have : (L.C k).n (i+2) < (L.C k).n (i+3) := g3
      omega
    have ai : (L.C k).n i ≤ (L.C k).n (i+3) := IList.n_mono (by omega) (by omega)
    generalize (L.C k).n (i+3) = a at h1 a4 ai
    have h3 : (a + 1) * (a + 1) ≤ c := by
      have q := Nat.mul_le_mul h1 h1
      have r : 4 * 4 * (a * a) ≤ a * a * (a * a) := Nat.mul_le_mul_right _ (Nat.mul_le_mul a4 a4)
      nlinarith
    exact (Nat.mul_le_mul (by omega) (by omega)).trans h3
end ILists0

/-! ### The theorem -/

/-- If lists with `P` give chains with delay `s`, and the sentence that every `x`
has some `y` with `θ` holds at the natural numbers of the universes of such
chains, then some standard size bounds the values. -/
theorem exists_length {s : ℕ} {P : ∀ {d}, IList ℕ d → Prop} (chains : ∀ L : ILists0 ℕ, (∀ k, P (L.C k)) → L.Chains s)
    {θ : ArFml Empty 2} (b : θ.Bounded) (h : ∀ (U : Type) (K : SetChain U s), θ.total.Omega K.Mem) :
    ∃ r, ∀ {d}, r ≤ d → ∀ C : IList ℕ d, P C → ∀ x ≤ C.n 0, ∃ y ≤ C.n r, θ.At x y := by
  by_contra n
  have n : ∀ r, ∃ (d : ℕ) (_ : r ≤ d) (C : IList ℕ d) (_ : P C) (x : ℕ), x ≤ C.n 0 ∧ ∀ y ≤ C.n r, ¬θ.At x y := fun r => by
    by_contra k
    refine n ⟨r, fun {d} hd C pC x hx => ?_⟩
    by_contra l
    exact k ⟨d, hd, C, pC, x, hx, fun y hy t => l ⟨y, hy, t⟩⟩
  choose d hd C pC x hx no using n
  let L0 : ILists0 ℕ := ⟨d, hd, C⟩
  let L := L0.lists (chains L0 pC)
  have bx : ILists.Bdd L ultra x := ⟨1, ultra.mono (fun k (h : 1 ≤ d k) => by
    have := hx k
    have : (C k).n 0 < (C k).n 1 := (C k).grow h
    show x k + 1 ≤ (C k).n 1
    omega) (Levels.deep (L := L0.levels) 1)⟩
  obtain ⟨u, hu⟩ := ILists.exists_set_rep bx
  have t : ∃ y, Num (L.K ultra).Mem y ∧ θ.In (L.K ultra).Mem (push y (push u Fin.elim0)) := by
    by_contra k
    exact h _ (L.K ultra) ⟨u, ILists.num_iff.2 ⟨x, hu, bx⟩, k⟩
  obtain ⟨v, hv, t⟩ := t
  obtain ⟨y, ry, ⟨i, by_⟩⟩ := ILists.num_iff.1 hv
  have sat := (ILists.bounded_iff (L := L) (F := ultra) b (e := push v (push u Fin.elim0)) (g := push y (push x Fin.elim0))
    (fun i => Fin.cases ry (fun i => Fin.cases hu (fun i => i.elim0) i) i)
    (fun j => Fin.cases ⟨i, by_⟩ (fun j => Fin.cases bx (fun j => j.elim0) j) j)).2 t
  refine ultra.proper (ultra.mono (fun k h => ?_) (ultra.and sat (ultra.and by_ (ultra.and
    (ultra.tail i) (Levels.deep (L := L0.levels) i)))))
  obtain ⟨sat, l, ik, id⟩ := h
  refine no k (y k) ?_ ?_
  · have l : y k + 1 ≤ (C k).n i := l
    have := IList.n_mono (C := C k) ik (hd k)
    omega
  · refine (iff_of_eq (congrArg (θ.Sat _) (funext fun i => ?_))).1 sat
    exact Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i

/-- **No provably total function bounds the sizes.** Otherwise the least value
at a large `d` would be a size after sample `r` of a list, and also at most the
size of sample `r`. -/
theorem no_bound {s : ℕ} {P : ∀ {d}, IList ℕ d → Prop} (chains : ∀ L : ILists0 ℕ, (∀ k, P (L.C k)) → L.Chains s)
    (ex : ∀ d, ∃ C : IList ℕ d, P C ∧ d ≤ C.n 0)
    {θ : ArFml Empty 2} (b : θ.Bounded) (h : ∀ (U : Type) (K : SetChain U s), θ.total.Omega K.Mem) :
    ¬∀ d y, θ.At d y → ∃ C : IList ℕ d, P C ∧ d ≤ C.n 0 ∧ C.n d ≤ y := by
  intro k
  obtain ⟨r, hr⟩ := exists_length chains b h
  obtain ⟨C, pC, l⟩ := ex (r+1)
  obtain ⟨y, _, t⟩ := hr (by omega) C pC _ l
  have w : ∃ y, θ.At (r+1) y := ⟨y, t⟩
  obtain ⟨C', p, l, m⟩ := k (r+1) _ (Nat.find_spec w)
  obtain ⟨y', l', t'⟩ := hr (by omega) C' p _ l
  have := Nat.find_min' w t'
  have := C'.grow (Nat.lt_succ_self r)
  omega

/-! ### The rules -/

/-- Each sample has as many upper labels as lower ones. -/
def Choice.Even {d : ℕ} (C : Choice d) : Prop := ∀ i ≤ d, {x | C.Up i x}.ncard = C.n i

theorem Cycle.SixVertex.congr {E E' : ℕ → ℕ → Prop} {K Y : List ℕ} (e : ∀ t ∈ Y, ∀ k, E t k ↔ E' t k)
    (h : SixVertex E K Y) : SixVertex E' K Y := by
  have r : ∀ μ, Relation E K Y μ ↔ Relation E' K Y μ := fun μ => and_congr_right fun _ => forall₂_congr fun k _ => by
    rw [sum_congr fun t ht => by rw [propext (e t ht k)]]
  obtain ⟨v, a, b, c, g⟩ := h
  exact ⟨v, (r v).1 a, b, c, fun μ h => g μ ((r μ).2 h)⟩

namespace Choice
variable {d : ℕ} (C : Choice d)

/-- The list without rows beyond the last label. -/
def trim : Choice d where
  n := C.n
  pos := C.pos
  grow := C.grow
  Up := C.Up
  up := C.up
  up_mono := C.up_mono
  up_first := C.up_first
  E t x := C.E t x ∧ t ≤ 2 * C.n d
  E_lt h := C.E_lt h.1

variable {C}
theorem trim_E {i t x} (h : C.D i t) : C.trim.E t x ↔ C.E t x := and_iff_left (C.D_le h)

theorem trim_vis {i A} (h : C.trim.Vis i A) : C.Vis i A := by
  induction h with
  | ext e _ ih => exact .ext e ih
  | const c hi => exact .const c hi
  | lt hi => exact .lt hi
  | gt hi => exact .gt hi
  | matrix hi =>
    refine .ext (fun x y hx hy => ?_) (.matrix hi)
    rw [propext (trim_E (C := C) hx), propext (trim_E (C := C) hy)]; rfl
  | add _ _ a b => exact .add a b
  | smul c _ a => exact .smul c a
  | prod hi _ _ sp a b => exact .prod hi a b sp

theorem trim_sq {i A} (h : C.trim.Sq i A) : C.Sq i A := by
  induction h with
  | ext e _ ih => exact .ext e ih
  | const c hi => exact .const c hi
  | lt hi => exact .lt hi
  | gt hi => exact .gt hi
  | gram hi =>
    refine .ext (fun x y hx hy => ?_) (.gram hi)
    unfold Choice.gram
    by_cases z : x = 0 ∨ y = 0
    · rw [ite_eq_left z, ite_eq_left z]
    · rw [ite_eq_right z, ite_eq_right z, propext (trim_E (C := C) (hx.resolve_left fun h => z (.inl h))),
        propext (trim_E (C := C) (hy.resolve_left fun h => z (.inr h)))]; rfl
  | add _ _ a b => exact .add a b
  | smul c _ a => exact .smul c a
  | div c0 _ a => exact .div c0 a
  | sq hi _ sp a => exact .sq hi a sp

theorem trim_tests {W W' : ℕ → (ℕ → ℕ → ℤ) → Prop} {s : ℕ} (w : ∀ {i A}, W' i A → W i A) (h : C.Tests W s) :
    C.trim.Tests W' s where
  first hi ha hA := h.first hi ha (w hA)
  row hi ha hA b :=
    let ⟨t, ht, l, r⟩ := h.row hi ha (w hA) b
    ⟨t, ht, l, fun x hx => (trim_E (C := C) ht).trans (r x hx)⟩
  empty hi :=
    let ⟨t, ht, l, r⟩ := h.empty hi
    ⟨t, ht, l, fun x hx k => r x hx k.1⟩
  six hi ha hA b K Y nd hK hY six := h.six hi ha (w hA) b K Y nd hK hY
    (six.congr fun t ht _ => trim_E (C := C) ((hY t).1 ht).1)

variable (C) in
/-- A finite list as a list of the standard model. -/
noncomputable def internal (card : C.Even) : IList ℕ d where
  n := C.n
  pos := C.pos
  grow := C.grow
  Up := C.Up
  up := C.up
  up_mono := C.up_mono
  up_first := C.up_first
  def_up i := (Existence.def_finite (R := fun x y => C.Up i x ∧ y = 0) (2 * C.n d + 1)
    (fun x y h => ⟨by have := (C.up h.1).2; omega, by omega⟩)).sub (a := fun i => Fin.cases (fun e => e 0) (fun _ _ => 0) i)
      (fun i => Fin.cases (.var 0) (fun _ => .con 0) i) |>.iff fun _ => and_iff_left rfl
  size i hi := by
    have fin : {x | C.Up i x}.Finite := (Finset.finite_toSet (Finset.range (2 * C.n d + 1))).subset fun x h =>
      Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (C.up h).2))
    have card : fin.toFinset.card = C.n i := by rw [← Set.ncard_eq_toFinset_card _ fin]; exact card i hi
    let f := fin.toFinset.equivFinOfCardEq card
    refine ⟨fun k x => ∃ h : x ∈ fin.toFinset, k = (f ⟨x, h⟩).1 + 1, Existence.def_finite (2 * C.n d + C.n i + 1) ?_, ?_, ?_, ?_, ?_⟩
    · rintro k x ⟨h, rfl⟩
      have := (f ⟨x, h⟩).2; have : x ≤ 2 * C.n d := (C.up ((Set.Finite.mem_toFinset fin).1 h)).2
      constructor <;> omega
    · rintro k x ⟨h, rfl⟩
      have := (f ⟨x, h⟩).2
      exact ⟨by constructor <;> omega, (Set.Finite.mem_toFinset fin).1 h⟩
    · intro k h1 h2
      refine ⟨(f.symm ⟨k-1, by omega⟩).1, (f.symm ⟨k-1, by omega⟩).2, ?_⟩
      rw [Subtype.coe_eta, Equiv.apply_symm_apply]; dsimp only; omega
    · intro x hx
      exact ⟨_, (Set.Finite.mem_toFinset fin).2 hx, rfl⟩
    · rintro k x k' x' ⟨h, rfl⟩ ⟨h', rfl⟩
      constructor
      · intro e
        have := f.injective (Fin.ext (Nat.succ_injective e))
        exact congrArg Subtype.val this
      · rintro rfl; rfl
  E := C.trim.E
  E_lt := C.trim.E_lt
  def_E := Existence.def_finite (2 * C.n d + 1) fun t x h => ⟨by have := h.2; omega, by have := C.E_lt h.1; have := h.2; omega⟩

theorem Passes.internal {s : ℕ} {card : C.Even} (h : C.Passes s) : (C.internal card).Passes s :=
  (IList.passes_iff_choice _).2 (trim_tests trim_vis h)
theorem OneMotion.internal {s : ℕ} {card : C.Even} (h : C.OneMotion s) : (C.internal card).OneMotion s :=
  (IList.oneMotion_iff_choice _).2 (trim_tests trim_sq h)
end Choice

/-- Chains for the lists of the rule with three tests. -/
noncomputable def ILists0.passChains {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
    [CanonicallyOrderedAdd N] [Peano N] {s : ℕ} (L : ILists0 N) (p : ∀ k, (L.C k).Passes s) : L.Chains s :=
  L.stageChains (fun k => (p k).good) fun F => (Stages.chain _ F fun k => (p k).stage_six).toSetChain.toSetRows

theorem SelectionOf.long {P : ∀ {d}, IList ℕ d → Prop} (h : SelectionOf ℕ P) (d : ℕ) : ∃ C : IList ℕ d, P C ∧ d ≤ C.n 0 :=
  let ⟨C, p, l⟩ := h d (fun x => d + 1 ≤ x) (by show Dfn fun e : Fin 1 → ℕ => d + 1 ≤ e 0; ar) (fun x h => by omega)
    fun a => ⟨a + d + 1, by omega, by omega⟩
  ⟨C, p, by have := l 0 (Nat.zero_le d); omega⟩

section
variable {θ : ArFml Empty 2} (b : θ.Bounded)
include b

/-- **Provably total functions of ZFC are bounded by the sizes.** If ZFC proves
that every `x` has some `y` with `θ`, then for some `r` every passing list with
more than `r` samples has such a `y ≤ n r` for each `x ≤ n 0`. -/
theorem zfc_sizes {s : ℕ} (hs : 1 ≤ s) (h : ZFCProves.{0} θ.total) : ∃ r, ∀ {d}, r ≤ d → ∀ C : Choice d,
    C.Even → C.Passes s → ∀ x ≤ C.n 0, ∃ y ≤ C.n r, θ.At x y :=
  let ⟨r, k⟩ := exists_length (P := fun C => C.Passes s) (fun L p => L.passChains p) b fun _ K => h _ _ (K.zfc hs)
  ⟨r, fun hd C e p => k hd (C.internal e) p.internal⟩

/-- Without delay this holds for ZFC without Power Set. -/
theorem zfcMinus_sizes {s : ℕ} (h : ZFCminusProves.{0} θ.total) : ∃ r, ∀ {d}, r ≤ d → ∀ C : Choice d,
    C.Even → C.Passes s → ∀ x ≤ C.n 0, ∃ y ≤ C.n r, θ.At x y :=
  let ⟨r, k⟩ := exists_length (P := fun C => C.Passes s) (fun L p => L.passChains p) b fun _ K => h _ _ K.zfcMinus
  ⟨r, fun hd C e p => k hd (C.internal e) p.internal⟩

/-- **Least sizes are not bounded by a provably total function of ZFC.** No
bounded `θ` for which ZFC proves that every `d` has some `y` with `θ` is such
that each of these `y` bounds the sizes of some passing list with `d+1` samples
and `n 0 ≥ d`. Such lists exist for every `d`, by `exists_list`. -/
theorem zfc_no_bound {s : ℕ} (hs : 1 ≤ s) (h : ZFCProves.{0} θ.total) :
    ¬∀ d y, θ.At d y → ∃ C : Choice d, C.Even ∧ C.Passes s ∧ d ≤ C.n 0 ∧ C.n d ≤ y := fun k =>
  no_bound (P := fun C => C.Passes s) (fun L p => L.passChains p) (Existence.selection s).long b
    (fun _ K => h _ _ (K.zfc hs)) fun d y t => let ⟨C, e, p, l⟩ := k d y t; ⟨C.internal e, p.internal, l⟩

theorem zfcMinus_no_bound {s : ℕ} (h : ZFCminusProves.{0} θ.total) :
    ¬∀ d y, θ.At d y → ∃ C : Choice d, C.Even ∧ C.Passes s ∧ d ≤ C.n 0 ∧ C.n d ≤ y := fun k =>
  no_bound (P := fun C => C.Passes s) (fun L p => L.passChains p) (Existence.selection s).long b
    (fun _ K => h _ _ K.zfcMinus) fun d y t => let ⟨C, e, p, l⟩ := k d y t; ⟨C.internal e, p.internal, l⟩

/-- The same for the rule with one motion. -/
theorem motion_zfc_sizes {s : ℕ} (hs : 1 ≤ s) (h : ZFCProves.{0} θ.total) : ∃ r, ∀ {d}, r ≤ d → ∀ C : Choice d,
    C.Even → C.OneMotion s → ∀ x ≤ C.n 0, ∃ y ≤ C.n r, θ.At x y :=
  let ⟨r, k⟩ := exists_length (P := fun C => C.OneMotion s) (fun L p => L.motionChains p) b fun _ K => h _ _ (K.zfc hs)
  ⟨r, fun hd C e p => k hd (C.internal e) (Choice.OneMotion.internal p)⟩

theorem motion_zfcMinus_sizes {s : ℕ} (h : ZFCminusProves.{0} θ.total) : ∃ r, ∀ {d}, r ≤ d → ∀ C : Choice d,
    C.Even → C.OneMotion s → ∀ x ≤ C.n 0, ∃ y ≤ C.n r, θ.At x y :=
  let ⟨r, k⟩ := exists_length (P := fun C => C.OneMotion s) (fun L p => L.motionChains p) b fun _ K => h _ _ K.zfcMinus
  ⟨r, fun hd C e p => k hd (C.internal e) (Choice.OneMotion.internal p)⟩

theorem motion_zfc_no_bound {s : ℕ} (hs : 1 ≤ s) (h : ZFCProves.{0} θ.total) :
    ¬∀ d y, θ.At d y → ∃ C : Choice d, C.Even ∧ C.OneMotion s ∧ d ≤ C.n 0 ∧ C.n d ≤ y := fun k =>
  no_bound (P := fun C => C.OneMotion s) (fun L p => L.motionChains p) (motion_selection s).long b
    (fun _ K => h _ _ (K.zfc hs)) fun d y t => let ⟨C, e, p, l⟩ := k d y t; ⟨C.internal e, Choice.OneMotion.internal p, l⟩

theorem motion_zfcMinus_no_bound {s : ℕ} (h : ZFCminusProves.{0} θ.total) :
    ¬∀ d y, θ.At d y → ∃ C : Choice d, C.Even ∧ C.OneMotion s ∧ d ≤ C.n 0 ∧ C.n d ≤ y := fun k =>
  no_bound (P := fun C => C.OneMotion s) (fun L p => L.motionChains p) (motion_selection s).long b
    (fun _ K => h _ _ K.zfcMinus) fun d y t => let ⟨C, e, p, l⟩ := k d y t; ⟨C.internal e, Choice.OneMotion.internal p, l⟩

/-- The same for one diameter-edge test on three samples. -/
theorem edge_zfc_sizes (h : ZFCProves.{0} θ.total) : ∃ r, ∀ {d}, r ≤ d → ∀ C : IList ℕ d,
    C.EdgePasses → ∀ x ≤ C.n 0, ∃ y ≤ C.n r, θ.At x y :=
  exists_length (P := fun C => C.EdgePasses) (s := 1) (fun L p => L.edgeChains (r := 2) (by omega)
    (K := fun _ _ b k => 1 ≤ k ∧ k ≤ b) (fun _ _ _ _ h => ⟨IList.D_pos h.1, h.2⟩) p) b fun _ K => h _ _ (K.zfc le_rfl)

theorem edge_zfc_no_bound (h : ZFCProves.{0} θ.total) :
    ¬∀ d y, θ.At d y → ∃ C : IList ℕ d, C.EdgePasses ∧ d ≤ C.n 0 ∧ C.n d ≤ y :=
  no_bound (P := fun C => C.EdgePasses) (s := 1) (fun L p => L.edgeChains (r := 2) (by omega)
    (K := fun _ _ b k => 1 ≤ k ∧ k ≤ b) (fun _ _ _ _ h => ⟨IList.D_pos h.1, h.2⟩) p) Edge.edgePasses_selection.long b
      fun _ K => h _ _ (K.zfc le_rfl)
end

/-- **What strictness reduces to.** If ZFC proves that every `d` has some `y` with
a bounded formula `θ`, and each such `y` bounds the sizes of a list with `d+1`
samples passing without delay, then this theorem of ZFC is not a theorem of ZFC
without Power Set. -/
theorem strict_of_lists {θ : ArFml Empty 2} (b : θ.Bounded)
    (k : ∀ d y, θ.At d y → ∃ C : Choice d, C.Even ∧ C.Passes 0 ∧ d ≤ C.n 0 ∧ C.n d ≤ y) :
    ¬ZFCminusProves.{0} θ.total := fun h => zfcMinus_no_bound b h k

end Samples
