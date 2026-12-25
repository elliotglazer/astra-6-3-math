import Mathlib.Tactic.Tauto
import Arithmetic
import SetTheory

/-! Arithmetic inside a model of set theory. Truth of an arithmetic sentence at
the natural numbers of the model is expressed by a sentence of set theory. -/

open Classical

namespace Samples
universe u

section
variable {M : Type u} (mem : M → M → Prop)

def IsZero (x : M) : Prop := ∀ y, ¬mem y x
/-- `y` is `x ∪ {x}`. -/
def IsSucc (x y : M) : Prop := ∀ z, mem z y ↔ mem z x ∨ z = x
/-- Members of every set containing zero and closed under successor. -/
def Num (x : M) : Prop := ∀ a, (∀ z, IsZero mem z → mem z a) →
  (∀ y z, mem y a → IsSucc mem y z → mem z a) → mem x a
/-- `f` has the ordered pair of `x` and `y`. -/
def OnPair (f x y : M) : Prop := ∃ p, IsPair mem p x y ∧ mem p f

/-- `c` results from `a` by `b` steps of `G`. The witness is a set of pairs, each
an initial value or justified by the pair for the predecessor. -/
def Rec (G : M → M → Prop) (a b c : M) : Prop := ∃ f,
  (∀ x y, OnPair mem f x y → IsZero mem x → y = a) ∧
  (∀ x x' y', IsSucc mem x x' → OnPair mem f x' y' → ∃ y, OnPair mem f x y ∧ G y y') ∧
  OnPair mem f b c

def IsAdd (a b c : M) : Prop := Rec mem (IsSucc mem) a b c
def IsMul (a b c : M) : Prop := ∃ z, IsZero mem z ∧ Rec mem (fun y y' => IsAdd mem y a y') z b c

/-- The value of a term at sets. -/
def ArTerm.In {n} : ArTerm Empty n → (Fin n → M) → M → Prop
  | .var i, e, x => x = e i
  | .con c, _, _ => c.elim
  | .zero, _, x => IsZero mem x
  | .one, _, x => ∃ z, IsZero mem z ∧ IsSucc mem z x
  | .add s t, e, x => ∃ y z, s.In e y ∧ t.In e z ∧ IsAdd mem y z x
  | .mul s t, e, x => ∃ y z, s.In e y ∧ t.In e z ∧ IsMul mem y z x

/-- Truth at the natural numbers of the universe `mem`. Order is membership. -/
def ArFml.In : {n : ℕ} → ArFml Empty n → (Fin n → M) → Prop
  | _, .eq s t, e => ∃ x, s.In mem e x ∧ t.In mem e x
  | _, .lt s t, e => ∃ x y, s.In mem e x ∧ t.In mem e y ∧ mem x y
  | _, .and φ ψ, e => φ.In e ∧ ψ.In e
  | _, .not φ, e => ¬φ.In e
  | _, .ex φ, e => ∃ x, Num mem x ∧ φ.In (push x e)

/-- An arithmetic sentence is true at the natural numbers of the universe. -/
def ArFml.Omega (σ : ArFml Empty 0) : Prop := σ.In mem Fin.elim0
end

/-- `σ` holds at the natural numbers of every model of ZFC. By completeness
these are the arithmetic theorems of ZFC. -/
def ZFCProves (σ : ArFml Empty 0) : Prop :=
  ∀ (M : Type u) (mem : M → M → Prop), ZFC mem → σ.Omega mem
/-- The same for ZFC without Power Set, with Collection and well-orderings. -/
def ZFCminusProves (σ : ArFml Empty 0) : Prop :=
  ∀ (M : Type u) (mem : M → M → Prop), ZFCminus mem → σ.Omega mem

/-- The same for ZF. -/
def ZFProves (σ : ArFml Empty 0) : Prop :=
  ∀ (M : Type u) (mem : M → M → Prop), ZF mem → σ.Omega mem
/-- The same for ZF without Power Set, with Collection. -/
def ZFminusProves (σ : ArFml Empty 0) : Prop :=
  ∀ (M : Type u) (mem : M → M → Prop), ZFminus mem → σ.Omega mem

/-! ### The recursion equations -/

namespace ZFminus
variable {M : Type u} {mem : M → M → Prop} (h : ZFminus mem)
include h

theorem irrefl (x : M) : ¬mem x x := fun k => by
  obtain ⟨a, ha⟩ := h.pairing x x
  obtain ⟨y, hy, l⟩ := h.foundation a ⟨x, (ha x).2 (.inl rfl)⟩
  have : y = x := ((ha y).1 hy).elim id id
  subst this; exact l y k hy
theorem asymm {x y : M} (k : mem x y) : ¬mem y x := fun l => by
  obtain ⟨a, ha⟩ := h.pairing x y
  obtain ⟨z, hz, n⟩ := h.foundation a ⟨x, (ha x).2 (.inl rfl)⟩
  rcases (ha z).1 hz with rfl | rfl
  · exact n y l ((ha y).2 (.inr rfl))
  · exact n x k ((ha x).2 (.inl rfl))

theorem zero_unique {x y : M} (a : IsZero mem x) (b : IsZero mem y) : x = y :=
  h.extensionality _ _ fun z => ⟨fun k => absurd k (a z), fun k => absurd k (b z)⟩
theorem succ_unique {x y z : M} (a : IsSucc mem x y) (b : IsSucc mem x z) : y = z :=
  h.extensionality _ _ fun w => (a w).trans (b w).symm
theorem succ_inj {x y z : M} (a : IsSucc mem x z) (b : IsSucc mem y z) : x = y := by
  rcases (b x).1 ((a x).2 (.inr rfl)) with k | k
  · rcases (a y).1 ((b y).2 (.inr rfl)) with l | l
    · exact absurd l (h.asymm k)
    · exact l.symm
  · exact k
omit h in
theorem succ_ne_zero {x y : M} (a : IsSucc mem x y) : ¬IsZero mem y := fun k => k x ((a x).2 (.inr rfl))
theorem exists_succ (x : M) : ∃ y, IsSucc mem x y := by
  obtain ⟨a, ha⟩ := h.pairing x x
  obtain ⟨b, hb⟩ := h.pairing x a
  obtain ⟨u, hu⟩ := h.union b
  refine ⟨u, fun z => (hu z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, k⟩
    rcases (hb y).1 hy with rfl | rfl
    · exact .inl k
    · exact .inr (((ha z).1 k).elim id id)
  · rintro (k | rfl)
    · exact ⟨x, (hb x).2 (.inl rfl), k⟩
    · exact ⟨a, (hb a).2 (.inr rfl), (ha z).2 (.inl rfl)⟩

theorem exists_pair (x y : M) : ∃ p, IsPair mem p x y := by
  obtain ⟨u, hu⟩ := h.pairing x x
  obtain ⟨v, hv⟩ := h.pairing x y
  obtain ⟨p, hp⟩ := h.pairing u v
  refine ⟨p, fun z => (hp z).trans ⟨?_, ?_⟩⟩
  · rintro (rfl | rfl)
    · exact .inl fun w => (hu w).trans ⟨fun h => h.elim id id, .inl⟩
    · exact .inr hv
  · rintro (k | k)
    · exact .inl (h.extensionality _ _ fun w => (k w).trans ((hu w).trans ⟨fun h => h.elim id id, .inl⟩).symm)
    · exact .inr (h.extensionality _ _ fun w => (k w).trans (hv w).symm)

theorem pair_inj {p x y x' y' : M} (a : IsPair mem p x y) (b : IsPair mem p x' y') :
    x = x' ∧ y = y' := by
  obtain ⟨u, hu⟩ := h.pairing x x
  obtain ⟨u', hu'⟩ := h.pairing x' x'
  obtain ⟨v, hv⟩ := h.pairing x y
  obtain ⟨v', hv'⟩ := h.pairing x' y'
  have m1 := (b u).1 ((a u).2 (.inl fun w => (hu w).trans or_self_iff))
  have m2 := (b v).1 ((a v).2 (.inr hv))
  have m3 := (a v').1 ((b v').2 (.inr hv'))
  have e : x' = x := by
    rcases m1 with k | k
    · exact or_self_iff.1 ((hu x').1 ((k x').2 rfl))
    · exact or_self_iff.1 ((hu x').1 ((k x').2 (.inl rfl)))
  subst e
  have i1 : y = x' ∨ y = y' := m2.elim (fun k => .inl ((k y).1 ((hv y).2 (.inr rfl))))
    fun k => (k y).1 ((hv y).2 (.inr rfl))
  have i2 : y' = x' ∨ y' = y := m3.elim (fun k => .inl ((k y').1 ((hv' y').2 (.inr rfl))))
    fun k => (k y').1 ((hv' y').2 (.inr rfl))
  refine ⟨rfl, ?_⟩
  rcases i1 with i | i
  · rcases i2 with j | j
    · exact i.trans j.symm
    · exact j.symm
  · exact i

/-- Add a pair to a set. -/
theorem insert_pair (f x y : M) : ∃ g, ∀ x' y', OnPair mem g x' y' ↔ OnPair mem f x' y' ∨ (x' = x ∧ y' = y) := by
  obtain ⟨p, hp⟩ := h.exists_pair x y
  obtain ⟨a, ha⟩ := h.pairing p p
  obtain ⟨b, hb⟩ := h.pairing f a
  obtain ⟨g, hg⟩ := h.union b
  refine ⟨g, fun x' y' => ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, k⟩
    obtain ⟨c, hc, k⟩ := (hg q).1 k
    rcases (hb c).1 hc with rfl | rfl
    · exact .inl ⟨q, hq, k⟩
    · obtain rfl := or_self_iff.1 ((ha q).1 k)
      exact .inr (h.pair_inj hq hp)
  · rintro (⟨q, hq, k⟩ | ⟨rfl, rfl⟩)
    · exact ⟨q, hq, (hg q).2 ⟨f, (hb f).2 (.inl rfl), k⟩⟩
    · exact ⟨p, hp, (hg p).2 ⟨a, (hb a).2 (.inr rfl), (ha p).2 (.inl rfl)⟩⟩

theorem exists_zero : ∃ z, IsZero mem z := let ⟨_, ⟨x, _, k⟩, _⟩ := h.infinity; ⟨x, k⟩

variable {G : M → M → Prop} {a b b' c z : M}

theorem rec_zero (hz : IsZero mem z) : Rec mem G a z c ↔ c = a := by
  refine ⟨fun ⟨f, h0, _, k⟩ => h0 _ _ k hz, ?_⟩
  rintro rfl
  obtain ⟨g, hg⟩ := h.insert_pair z z c
  have none : ∀ x y, ¬OnPair mem z x y := fun x y ⟨p, _, k⟩ => hz p k
  refine ⟨g, fun x y k _ => ?_, fun x x' y' s k => ?_, (hg _ _).2 (.inr ⟨rfl, rfl⟩)⟩
  · exact (((hg x y).1 k).resolve_left (none x y)).2
  · obtain ⟨rfl, _⟩ := ((hg x' y').1 k).resolve_left (none x' y')
    exact absurd hz (succ_ne_zero s)

theorem rec_succ (hb : IsSucc mem b b') : Rec mem G a b' c ↔ ∃ y, Rec mem G a b y ∧ G y c := by
  constructor
  · rintro ⟨f, h0, hs, k⟩
    obtain ⟨y, l, g⟩ := hs _ _ _ hb k
    exact ⟨y, ⟨f, h0, hs, l⟩, g⟩
  · rintro ⟨y, ⟨f, h0, hs, l⟩, g⟩
    obtain ⟨f', hf⟩ := h.insert_pair f b' c
    refine ⟨f', fun x y k z => ?_, fun x x' y' s k => ?_, (hf _ _).2 (.inr ⟨rfl, rfl⟩)⟩
    · rcases (hf x y).1 k with k | ⟨rfl, _⟩
      · exact h0 x y k z
      · exact absurd z (succ_ne_zero hb)
    · rcases (hf x' y').1 k with k | ⟨rfl, rfl⟩
      · obtain ⟨y, i, j⟩ := hs x x' y' s k; exact ⟨y, (hf _ _).2 (.inl i), j⟩
      · obtain rfl := h.succ_inj s hb
        exact ⟨y, (hf _ _).2 (.inl l), g⟩

theorem add_zero (hz : IsZero mem z) : IsAdd mem a z c ↔ c = a := h.rec_zero hz
theorem add_succ (hb : IsSucc mem b b') : IsAdd mem a b' c ↔ ∃ y, IsAdd mem a b y ∧ IsSucc mem y c :=
  h.rec_succ hb
theorem mul_zero (hz : IsZero mem z) : IsMul mem a z c ↔ IsZero mem c := by
  constructor
  · rintro ⟨w, hw, k⟩; exact ((h.rec_zero hz).1 k) ▸ hw
  · exact fun k => ⟨c, k, (h.rec_zero hz).2 rfl⟩
theorem mul_succ (hb : IsSucc mem b b') : IsMul mem a b' c ↔ ∃ y, IsMul mem a b y ∧ IsAdd mem y a c := by
  constructor
  · rintro ⟨w, hw, k⟩
    obtain ⟨y, l, g⟩ := (h.rec_succ hb).1 k; exact ⟨y, ⟨w, hw, l⟩, g⟩
  · rintro ⟨y, ⟨w, hw, l⟩, g⟩; exact ⟨w, hw, (h.rec_succ hb).2 ⟨y, l, g⟩⟩
end ZFminus

/-! ### Translation to the language of set theory -/

/-- Properties of tuples expressed by one formula in every structure. -/
def FO {n : ℕ} (P : ∀ (M : Type u), (M → M → Prop) → (Fin n → M) → Prop) : Prop :=
  ∃ φ : SetFml n, ∀ M mem e, φ.Holds mem e ↔ P M mem e

namespace FO
variable {n : ℕ} {P Q : ∀ (M : Type u), (M → M → Prop) → (Fin n → M) → Prop}
theorem mem (i j : Fin n) : FO.{u} fun _ mem e => mem (e i) (e j) := ⟨.mem i j, fun _ _ _ => Iff.rfl⟩
theorem eq (i j : Fin n) : FO.{u} fun _ _ e => e i = e j := ⟨.eq i j, fun _ _ _ => Iff.rfl⟩
theorem and : FO P → FO Q → FO fun M m e => P M m e ∧ Q M m e := fun ⟨φ, h⟩ ⟨ψ, k⟩ =>
  ⟨.and φ ψ, fun M m e => and_congr (h M m e) (k M m e)⟩
theorem not : FO P → FO fun M m e => ¬P M m e := fun ⟨φ, h⟩ => ⟨.not φ, fun M m e => not_congr (h M m e)⟩
theorem iff (h : FO P) (e : ∀ M m x, P M m x ↔ Q M m x) : FO Q :=
  let ⟨φ, k⟩ := h; ⟨φ, fun M m x => (k M m x).trans (e M m x)⟩
theorem or (h : FO P) (k : FO Q) : FO fun M m e => P M m e ∨ Q M m e :=
  (h.not.and k.not).not.iff fun M m e => by tauto
theorem imp (h : FO P) (k : FO Q) : FO fun M m e => P M m e → Q M m e :=
  (h.and k.not).not.iff fun M m e => by tauto
theorem bi (h : FO P) (k : FO Q) : FO fun M m e => P M m e ↔ Q M m e :=
  ((h.imp k).and (k.imp h)).iff fun M m e => by tauto
theorem ex {P : ∀ (M : Type u), (M → M → Prop) → (Fin n → M) → M → Prop}
    (h : FO fun (M : Type u) m (e : Fin (n+1) → M) => P M m (fun i => e i.succ) (e 0)) :
    FO fun M m e => ∃ x, P M m e x :=
  let ⟨φ, h⟩ := h; ⟨.ex φ, fun _ _ _ => exists_congr fun _ => h _ _ _⟩
theorem all {P : ∀ (M : Type u), (M → M → Prop) → (Fin n → M) → M → Prop}
    (h : FO fun (M : Type u) m (e : Fin (n+1) → M) => P M m (fun i => e i.succ) (e 0)) :
    FO fun M m e => ∀ x, P M m e x :=
  (ex (P := fun M m e x => ¬P M m e x) h.not).not.iff fun _ _ _ => not_exists_not
end FO

syntax "fo" : tactic
macro_rules | `(tactic| fo) => `(tactic| repeat' (first
  | exact FO.mem _ _ | exact FO.eq _ _ | assumption
  | with_reducible apply FO.and | with_reducible apply FO.or | with_reducible apply FO.bi
  | with_reducible apply FO.not | with_reducible apply FO.ex | with_reducible apply FO.all
  | with_reducible apply FO.imp))

section
variable {n : ℕ}
theorem fo_zero (i : Fin n) : FO.{u} fun _ mem e => IsZero mem (e i) := by unfold IsZero; fo
theorem fo_succ (i j : Fin n) : FO.{u} fun _ mem e => IsSucc mem (e i) (e j) := by unfold IsSucc; fo
theorem fo_pair (f i j : Fin n) : FO.{u} fun _ mem e => OnPair mem (e f) (e i) (e j) := by
  unfold OnPair IsPair; fo
theorem fo_num (i : Fin n) : FO.{u} fun _ mem e => Num mem (e i) :=
  .all (.imp (.all (.imp (fo_zero 0) (.mem 0 1)))
    (.imp (.all (.all (.imp (.mem 1 2) (.imp (fo_succ 1 0) (.mem 0 2))))) (.mem i.succ 0)))
theorem fo_rec {G : ∀ (M : Type u), (M → M → Prop) → (Fin n → M) → M → M → Prop}
    (hG : ∀ {m} (f : Fin n → Fin m) (i j : Fin m), FO fun M mem e => G M mem (fun k => e (f k)) (e i) (e j))
    (a b c : Fin n) : FO.{u} fun M mem e => Rec mem (G M mem e) (e a) (e b) (e c) :=
  .ex (.and (.all (.all (.imp (fo_pair 2 1 0) (.imp (fo_zero 1) (.eq 0 a.succ.succ.succ)))))
    (.and (.all (.all (.all (.imp (fo_succ 2 1) (.imp (fo_pair 3 1 0) (.ex (.and (fo_pair 4 3 0)
      (hG (fun k => k.succ.succ.succ.succ.succ) 0 1))))))))
      (fo_pair 0 b.succ c.succ)))
theorem fo_add (a b c : Fin n) : FO.{u} fun _ mem e => IsAdd mem (e a) (e b) (e c) :=
  fo_rec (G := fun _ mem _ => IsSucc mem) (fun _ i j => fo_succ i j) a b c
theorem fo_mul (a b c : Fin n) : FO.{u} fun _ mem e => IsMul mem (e a) (e b) (e c) :=
  .ex (.and (fo_zero 0) (fo_rec (G := fun _ mem e y y' => IsAdd mem y (e a.succ) y')
    (fun f i j => fo_add i (f a.succ) j) 0 b.succ c.succ))

theorem fo_term (t : ArTerm Empty n) : ∀ {m} (f : Fin n → Fin m) (i : Fin m),
    FO.{u} fun _ mem e => t.In mem (fun k => e (f k)) (e i) := by
  induction t with
  | var j => exact fun f i => .eq i (f j)
  | con c => exact c.elim
  | zero => exact fun f i => fo_zero i
  | one => exact fun f i => .ex (.and (fo_zero 0) (fo_succ 0 i.succ))
  | add s t a b => exact fun f i => .ex (.ex (.and (a (fun k => (f k).succ.succ) 1)
      (.and (b (fun k => (f k).succ.succ) 0) (fo_add 1 0 i.succ.succ))))
  | mul s t a b => exact fun f i => .ex (.ex (.and (a (fun k => (f k).succ.succ) 1)
      (.and (b (fun k => (f k).succ.succ) 0) (fo_mul 1 0 i.succ.succ))))

theorem fo_in (φ : ArFml Empty n) : ∀ {m} (f : Fin n → Fin m),
    FO.{u} fun _ mem e => φ.In mem (fun k => e (f k)) := by
  induction φ with
  | eq s t => exact fun f => .ex (.and (fo_term s (fun k => (f k).succ) 0) (fo_term t (fun k => (f k).succ) 0))
  | lt s t => exact fun f => .ex (.ex (.and (fo_term s (fun k => (f k).succ.succ) 1)
      (.and (fo_term t (fun k => (f k).succ.succ) 0) (.mem 1 0))))
  | and _ _ a b => exact fun f => (a f).and (b f)
  | not _ a => exact fun f => (a f).not
  | ex φ a =>
    intro m f
    refine .ex (P := fun M mem e x => Num mem x ∧ φ.In mem (push x fun k => e (f k))) (.and (fo_num 0) ?_)
    refine (a fun i => Fin.cases 0 (fun i => (f i).succ) i).iff fun M mem e => iff_of_eq (congrArg _ ?_)
    exact funext fun i => Fin.cases rfl (fun _ => rfl) i
end

/-- **One sentence of set theory expresses truth of `σ` at the natural numbers.** -/
theorem exists_translation (σ : ArFml Empty 0) : ∃ τ : SetFml 0, ∀ (M : Type u) (mem : M → M → Prop),
    τ.Holds mem Fin.elim0 ↔ σ.Omega mem := by
  obtain ⟨τ, h⟩ := fo_in.{u} σ (m := 0) id
  exact ⟨τ, fun M mem => h M mem Fin.elim0⟩

end Samples
