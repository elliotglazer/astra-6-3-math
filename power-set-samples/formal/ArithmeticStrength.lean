import Compactness
import Coding
import Match

/-! **The selection scheme proves the arithmetic theorems of ZFC.** Every model
of Peano arithmetic in which each unbounded definable class contains passing
lists of all standard lengths satisfies every arithmetic sentence true at the
natural numbers of all models of ZFC. Without delay this holds for ZFC without
Power Set. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples

section
variable {N : Type u} [Zero N] [One N] [Add N] [Mul N] [LinearOrder N]

/-- Constants of a sentence, none. -/
def noCon (N : Type u) : Empty → N := fun c => c.elim

theorem tm_val {n} (t : ArTerm Empty n) {m} (f : Fin n → Fin m) :
    Tm (fun e : Fin m → N => t.val (noCon N) fun i => e (f i)) := by
  induction t with
  | var i => exact .var _
  | con c => exact c.elim
  | zero => exact .con 0
  | one => exact .con 1
  | add s t a b => exact a.add b
  | mul s t a b => exact a.mul b

theorem dfn_sat {n} (φ : ArFml Empty n) : ∀ {m} (f : Fin n → Fin m),
    Dfn (fun e : Fin m → N => φ.Sat (noCon N) fun i => e (f i)) := by
  induction φ with
  | eq s t => exact fun f => .eq (tm_val s f) (tm_val t f)
  | lt s t => exact fun f => .lt (tm_val s f) (tm_val t f)
  | and _ _ a b => exact fun f => (a f).and (b f)
  | not _ a => exact fun f => (a f).not
  | ex φ a =>
    intro m f
    refine .ex (P := fun e x => φ.Sat (noCon N) (push x fun i => e (f i))) ?_
    refine (a fun i => Fin.cases 0 (fun i => (f i).succ) i).iff fun e => iff_of_eq (congrArg _ ?_)
    exact funext fun i => Fin.cases rfl (fun _ => rfl) i

theorem Dfn.forall_fin {n m} {P : Fin m → (Fin n → N) → Prop} (h : ∀ j, Dfn (P j)) :
    Dfn (fun e => ∀ j, P j e) :=
  (Dfn.fin fun j => (h j).not).not.iff fun e => by push Not; rfl

/-- Quantification over tuples. -/
theorem Dfn.forall_tuple : ∀ {n m} {P : (Fin n → N) → (Fin m → N) → Prop},
    (∀ {l} (f : Fin n → Fin l) (g : Fin m → Fin l), Dfn fun e : Fin l → N => P (fun i => e (f i)) fun i => e (g i)) →
      Dfn fun e => ∀ t, P t e
  | 0, m, P, h => (h (l := m) Fin.elim0 id).iff fun e =>
      ⟨fun k t => (congrArg (P · e) (funext fun i => i.elim0)).mp k, fun k => k _⟩
  | n+1, m, P, h => by
    have := Dfn.forall_tuple (n := n) (m := m+1) (P := fun t e => P (push (e 0) t) fun i => e i.succ) fun f g =>
      (h (fun i => Fin.cases (g 0) f i) fun i => g i.succ).iff fun e => by
        refine iff_of_eq (congrArg (P · _) (funext fun i => ?_))
        exact Fin.cases rfl (fun _ => rfl) i
    refine (Dfn.all (P := fun e x => ∀ t, P (push x t) e) this).iff fun e => ⟨fun h t => ?_, fun h x t => h _⟩
    have := h (t 0) fun i => t i.succ
    rwa [push_eq] at this
end

variable {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
  [CanonicallyOrderedAdd N]

theorem def_grow {n} (φ : ArFml Empty n) : D2 (Grow N φ) := by
  induction φ with
  | eq => exact .const True
  | lt => exact .const True
  | and _ _ a b => exact Dfn.and a b
  | not _ a => exact a
  | ex φ a =>
    refine Dfn.and ?_ a
    refine Dfn.forall_tuple (P := fun t e => (∀ i, t i ≤ e 0) → (∃ x, φ.Sat (noCon N) (push x t)) →
      ∃ x ≤ e 1, φ.Sat (noCon N) (push x t)) fun {l} f g => ?_
    have s : Dfn fun e : Fin (l+1) → N => φ.Sat (noCon N) (push (e 0) fun i => e (f i).succ) :=
      (dfn_sat φ fun i => Fin.cases 0 (fun i => (f i).succ) i).iff fun e =>
        iff_of_eq (congrArg _ (funext fun i => Fin.cases rfl (fun _ => rfl) i))
    exact .imp (.forall_fin fun j => .le (.var _) (.var _)) (.imp (.ex s) (.ex (.and (.le (.var 0) (.var _)) s)))

theorem Grow.mono {n} (φ : ArFml Empty n) {a b c : N} (l : b ≤ c) (h : Grow N φ a b) : Grow N φ a c := by
  induction φ with
  | eq => trivial
  | lt => trivial
  | and _ _ x y => exact ⟨x h.1, y h.2⟩
  | not _ x => exact x h
  | ex _ x => exact ⟨fun e k w => (h.1 e k w).imp fun _ r => ⟨r.1.trans l, r.2⟩, x h.2⟩

variable [Peano N]

/-- Collection for tuples. -/
theorem Peano.bound_tuple (a : N) : ∀ {n} {P : (Fin n → N) → N → Prop},
    Dfn (fun e : Fin (n+1) → N => P (fun i => e i.succ) (e 0)) →
      ∃ b, ∀ e, (∀ i, e i ≤ a) → (∃ x, P e x) → ∃ x ≤ b, P e x
  | 0, P, _ => by
    by_cases h : ∃ x, P Fin.elim0 x
    · obtain ⟨x, h⟩ := h
      exact ⟨x, fun e _ _ => ⟨x, le_rfl, by rwa [show e = Fin.elim0 from funext fun i => i.elim0]⟩⟩
    · exact ⟨0, fun e _ k => absurd (by rwa [show e = Fin.elim0 from funext fun i => i.elim0] at k) h⟩
  | n+1, P, h => by
    have s : ∀ {m} (x z : Fin m) (f : Fin n → Fin m),
        Dfn fun e : Fin m → N => P (push (e z) fun i => e (f i)) (e x) := fun x z f =>
      (Dfn.sub h (a := fun i => Fin.cases (fun e => e x) (fun i => Fin.cases (fun e => e z) (fun i e => e (f i)) i) i)
        fun i => Fin.cases (.var x) (fun i => Fin.cases (.var z) (fun i => .var (f i)) i) i).iff fun e => by
        refine iff_of_eq (congrArg (fun t => P t (e x)) (funext fun i => ?_))
        exact Fin.cases rfl (fun _ => rfl) i
    obtain ⟨b, hb⟩ := Peano.bound_tuple a (n := n)
      (P := fun e y => ∀ z, z ≤ a → (∃ x, P (push z e) x) → ∃ x, x ≤ y ∧ P (push z e) x)
      (.all (.imp (.le (.var 0) (.con a)) (.imp (.ex (s 0 1 fun i => i.succ.succ.succ))
        (.ex (.and (.le (.var 0) (.var 2)) (s 0 1 fun i => i.succ.succ.succ))))))
    refine ⟨b, fun e he hx => ?_⟩
    have d : D2 fun z x => P (push z fun i => e i.succ) x :=
      (Dfn.sub h (a := fun i => Fin.cases (fun e => e 1) (fun i => Fin.cases (fun e => e 0) (fun i _ => e i.succ) i) i)
        fun i => Fin.cases (.var 1) (fun i => Fin.cases (.var 0) (fun i => .con _) i) i).iff fun v => by
        refine iff_of_eq (congrArg (fun t => P t (v 1)) (funext fun i => ?_))
        exact Fin.cases rfl (fun _ => rfl) i
    obtain ⟨y, hy⟩ := Peano.bound d a
    obtain ⟨y, ly, hy⟩ := hb (fun i => e i.succ) (fun i => he _) ⟨y, fun z hz k => hy z hz k⟩
    have := hy (e 0) (he 0)
    rw [push_eq] at this
    obtain ⟨x, l, r⟩ := this hx
    exact ⟨x, l.trans ly, r⟩

theorem Grow.exists {n} (φ : ArFml Empty n) (a : N) : ∃ b, Grow N φ a b := by
  induction φ with
  | eq => exact ⟨0, trivial⟩
  | lt => exact ⟨0, trivial⟩
  | and φ ψ x y =>
    obtain ⟨b, x⟩ := x
    obtain ⟨c, y⟩ := y
    exact ⟨max b c, Grow.mono φ (le_max_left _ _) x, Grow.mono ψ (le_max_right _ _) y⟩
  | not _ x => exact x
  | ex φ x =>
    obtain ⟨b, x⟩ := x
    obtain ⟨c, h⟩ := Peano.bound_tuple a (P := fun e x => φ.Sat (noCon N) (push x e))
      ((dfn_sat φ id).iff fun e => by rw [push_eq]; rfl)
    exact ⟨max b c, fun e k w => (h e k w).imp fun _ r => ⟨r.1.trans (le_max_right _ _), r.2⟩,
      Grow.mono φ (le_max_left _ _) x⟩

/-! ### The schemes -/

/-- The selection scheme for lists with the property `P`: for every standard `d`,
each unbounded class of positive numbers definable with parameters contains the
sizes `n 0 < ... < n d` of such a list. -/
def SelectionOf (N : Type u) [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
    [CanonicallyOrderedAdd N] (P : ∀ {d}, IList N d → Prop) : Prop :=
  ∀ (d : ℕ) (X : N → Prop), D1 X → (∀ x, X x → 0 < x) → (∀ a, ∃ x, X x ∧ a < x) →
    ∃ C : IList N d, P C ∧ ∀ i ≤ d, X (C.n i)

/-- The last `k` of the sizes `n 0, ..., n d` can be any large enough numbers. -/
def Eventually (N : Type u) [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
    [CanonicallyOrderedAdd N] (P : ∀ {d}, IList N d → Prop) (d : ℕ) : ℕ → (ℕ → N) → Prop
  | 0, n => ∃ C : IList N d, P C ∧ ∀ i ≤ d, C.n i = n i
  | k+1, n => ∃ b, ∀ x, b < x → Eventually N P d k (Function.update n (d-k) x)

/-- The eventual scheme for `P`: for every standard `d` and `n 0 > 0`, for all
large `n 1`, ..., for all large `n d`, some list with these sizes has `P`. -/
def EventualOf (N : Type u) [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
    [CanonicallyOrderedAdd N] (P : ∀ {d}, IList N d → Prop) : Prop :=
  ∀ (d : ℕ) (x : N), 0 < x → Eventually N P d d fun _ => x

/-- **The selection scheme** in `N` for the six-vertex rule. The delay in clause
(b) is `s`. -/
abbrev Selection (N : Type u) [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
    [CanonicallyOrderedAdd N] (s : ℕ) : Prop := SelectionOf N fun C => C.Passes s

/-- **The eventual scheme** in `N` for the six-vertex rule. -/
abbrev Eventual (N : Type u) [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
    [CanonicallyOrderedAdd N] (s : ℕ) : Prop := EventualOf N fun C => C.Passes s

theorem Eventually.mono {P Q : ∀ {d}, IList N d → Prop} {d : ℕ} (h : ∀ C : IList N d, P C → Q C) :
    ∀ {k n}, Eventually N P d k n → Eventually N Q d k n
  | 0, _, ⟨C, p, e⟩ => ⟨C, h C p, e⟩
  | _+1, _, ⟨b, k⟩ => ⟨b, fun x l => (k x l).mono h⟩
theorem EventualOf.mono {P Q : ∀ {d}, IList N d → Prop} (h : ∀ {d} (C : IList N d), P C → Q C)
    (k : EventualOf N P) : EventualOf N Q := fun d x hx => (k d x hx).mono h

theorem EventualOf.selection {P : ∀ {d}, IList N d → Prop} (h : EventualOf N P) : SelectionOf N P := by
  intro d X _ pos unb
  have key : ∀ k ≤ d, ∀ n : ℕ → N, (∀ i ≤ d - k, X (n i)) → Eventually N P d k n →
      ∃ C : IList N d, P C ∧ ∀ i ≤ d, X (C.n i) := by
    intro k
    induction k with
    | zero => exact fun _ n hn ⟨C, p, e⟩ => ⟨C, p, fun i hi => e i hi ▸ hn i (by omega)⟩
    | succ k ih =>
      rintro hk n hn ⟨b, hb⟩
      obtain ⟨x, hx, l⟩ := unb b
      refine ih (by omega) _ (fun i hi => ?_) (hb x l)
      by_cases e : i = d - k
      · subst e; rwa [Function.update_self]
      · rw [Function.update_of_ne e]; exact hn i (by omega)
  obtain ⟨x, hx, _⟩ := unb 0
  exact key d le_rfl _ (fun _ _ => hx) (h d x (pos x hx))

/-- Stages for the lists give chains, if their ultraproducts have rows satisfying
the two principles. -/
noncomputable def ILists0.stageChains {s : ℕ} (L : ILists0 N) (good : ∀ k, (L.C k).Good)
    (rows : ∀ F, SetRows ((⟨fun k => IList.stage (good k), L.long⟩ : Stages N).base F) s) : L.Chains s where
  K F := ⟨_, rows F⟩
  e := id
  le_e _ := le_rfl
  lt_eq _ := rfl
  D_eq _ _ := rfl
  def_vis F R h j := L.internal_vis (fun k => (IList.stage (good k)).tables)
    (fun k B h => by obtain ⟨_, _, _, df, _⟩ := h; exact df 1) (h j j).1

/-- For each sentence there is a universe with the same truth value, if the
lists with `P` give chains. -/
theorem SelectionOf.universe {P : ∀ {d}, IList N d → Prop} {s} (h : SelectionOf N P)
    (chains : ∀ L : ILists0 N, (∀ k, P (L.C k)) → L.Chains s) (σ : ArFml Empty 0) :
    ∃ (U : Type u) (K : SetChain U s), σ.Omega K.Mem ↔ σ.True N := by
  let R (a b : N) := (a + 1) * (a + 1) ≤ b ∧ Grow N σ a b
  have dR : D2 R := by
    have := def_grow (N := N) σ
    show Dfn _; ar
  obtain ⟨X, dX, pos, unb, rel⟩ := Peano.exists_sparse dR
    (fun a => by
      obtain ⟨b, hb⟩ := Grow.exists σ a
      exact ⟨max ((a+1)*(a+1)) b, le_max_left _ _, Grow.mono σ (le_max_right _ _) hb⟩)
    (fun l r => ⟨r.1.trans l, Grow.mono σ l r.2⟩)
  choose C pass hX using fun d => h d X dX pos unb
  have step : ∀ k i, i < k → R ((C k).n i) ((C k).n (i+1)) := fun k i hi =>
    rel _ _ (hX k i (by omega)) (hX k (i+1) (by omega)) ((C k).grow hi)
  let L0 : ILists0 N := ⟨id, fun _ => le_rfl, C⟩
  let L : ILists N s := ⟨L0, chains L0 pass, fun F i => ⟨i+1, Nat.le_succ i,
    F.mono (fun k (h : i + 1 ≤ k) => (step k i h).1) (Levels.deep (L := L0.levels) (i+1))⟩⟩
  exact ⟨_, L.K ultra, ILists.omega_iff (L := L) σ fun k i hi => (step k i hi).2⟩

theorem Selection.universe {s} (h : Selection N s) (σ : ArFml Empty 0) :
    ∃ (U : Type u) (K : SetChain U s), σ.Omega K.Mem ↔ σ.True N :=
  SelectionOf.universe h (fun L p => L.stageChains (fun k => (p k).good) fun F =>
    (Stages.chain _ F fun k => (p k).stage_six).toSetChain.toSetRows) σ

/-- **Every model of the selection scheme with positive delay satisfies the
arithmetic theorems of ZFC.** -/
theorem zfc_arithmetic {s} (hs : 1 ≤ s) (h : Selection N s) {σ : ArFml Empty 0} (hσ : ZFCProves.{u} σ) :
    σ.True N :=
  let ⟨_, K, e⟩ := Selection.universe h σ
  e.1 (hσ _ _ (K.zfc hs))

/-- **Without delay, every model of the selection scheme satisfies the arithmetic
theorems of ZFC without Power Set.** -/
theorem zfcMinus_arithmetic {s} (h : Selection N s) {σ : ArFml Empty 0} (hσ : ZFCminusProves.{u} σ) :
    σ.True N :=
  let ⟨_, K, e⟩ := Selection.universe h σ
  e.1 (hσ _ _ K.zfcMinus)

theorem zfc_arithmetic_eventual {s} (hs : 1 ≤ s) (h : Eventual N s) {σ : ArFml Empty 0}
    (hσ : ZFCProves.{u} σ) : σ.True N := zfc_arithmetic hs (EventualOf.selection h) hσ

theorem zfcMinus_arithmetic_eventual {s} (h : Eventual N s) {σ : ArFml Empty 0}
    (hσ : ZFCminusProves.{u} σ) : σ.True N := zfcMinus_arithmetic (EventualOf.selection h) hσ

end Samples
