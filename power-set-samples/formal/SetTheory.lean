/-! The axioms of ZFC for a structure with one binary relation. The schemas
range over formulas of the language of set theory, with parameters. -/

namespace Samples

/-- Formulas with `n` free variables. Quantification binds variable zero. -/
inductive SetFml : Nat → Type
  | mem {n} (i j : Fin n) : SetFml n
  | eq {n} (i j : Fin n) : SetFml n
  | and {n} (φ ψ : SetFml n) : SetFml n
  | not {n} (φ : SetFml n) : SetFml n
  | ex {n} (φ : SetFml (n+1)) : SetFml n

/-- Add a value for variable zero. -/
def push {M : Type u} {n} (x : M) (e : Fin n → M) : Fin (n+1) → M := Fin.cases x e

variable {M : Type u}

def SetFml.Holds (mem : M → M → Prop) : {n : Nat} → SetFml n → (Fin n → M) → Prop
  | _, .mem i j, e => mem (e i) (e j)
  | _, .eq i j, e => e i = e j
  | _, .and φ ψ, e => φ.Holds mem e ∧ ψ.Holds mem e
  | _, .not φ, e => ¬φ.Holds mem e
  | _, .ex φ, e => ∃ x, φ.Holds mem (push x e)

/-- `p` is the Kuratowski pair of `x` and `y`. -/
def IsPair (mem : M → M → Prop) (p x y : M) : Prop :=
  ∀ z, mem z p ↔ (∀ v, mem v z ↔ v = x) ∨ ∀ v, mem v z ↔ v = x ∨ v = y

/-- `r` is a set of pairs that well-orders the members of `a`. -/
def WellOrders (mem : M → M → Prop) (r a : M) : Prop :=
  let R x y := ∃ p, IsPair mem p x y ∧ mem p r
  (∀ x, mem x a → ¬R x x) ∧
  (∀ x y z, mem x a → mem y a → mem z a → R x y → R y z → R x z) ∧
  (∀ x y, mem x a → mem y a → R x y ∨ x = y ∨ R y x) ∧
  ∀ b, (∀ x, mem x b → mem x a) → (∃ x, mem x b) → ∃ x, mem x b ∧ ∀ y, mem y b → ¬R y x

/-- ZF without Power Set, with Collection. -/
structure ZFminus (mem : M → M → Prop) : Prop where
  extensionality : ∀ a b, (∀ x, mem x a ↔ mem x b) → a = b
  foundation : ∀ a, (∃ x, mem x a) → ∃ x, mem x a ∧ ∀ y, mem y x → ¬mem y a
  pairing : ∀ a b, ∃ c, ∀ x, mem x c ↔ x = a ∨ x = b
  union : ∀ a, ∃ u, ∀ x, mem x u ↔ ∃ y, mem y a ∧ mem x y
  infinity : ∃ a, (∃ x, mem x a ∧ ∀ y, ¬mem y x) ∧
    ∀ x, mem x a → ∃ y, mem y a ∧ ∀ z, mem z y ↔ mem z x ∨ z = x
  separation : ∀ {n} (φ : SetFml (n+1)) (e : Fin n → M) a,
    ∃ b, ∀ x, mem x b ↔ mem x a ∧ φ.Holds mem (push x e)
  collection : ∀ {n} (φ : SetFml (n+2)) (e : Fin n → M) a,
    (∀ x, mem x a → ∃ y, φ.Holds mem (push y (push x e))) →
    ∃ b, ∀ x, mem x a → ∃ y, mem y b ∧ φ.Holds mem (push y (push x e))

/-- ZFC without Power Set, with Collection and the well-ordering principle. -/
structure ZFCminus (mem : M → M → Prop) : Prop extends ZFminus mem where
  wellOrdering : ∀ a, ∃ r, WellOrders mem r a

structure ZF (mem : M → M → Prop) : Prop extends ZFminus mem where
  powerSet : ∀ a, ∃ b, ∀ x, mem x b ↔ ∀ y, mem y x → mem y a

structure ZFC (mem : M → M → Prop) : Prop extends ZFCminus mem where
  powerSet : ∀ a, ∃ b, ∀ x, mem x b ↔ ∀ y, mem y x → mem y a

theorem ZFC.toZF {mem : M → M → Prop} (h : ZFC mem) : ZF mem := ⟨h.toZFminus, h.powerSet⟩

/-- Replacement follows from Collection and Separation. -/
theorem ZFminus.replacement {mem : M → M → Prop} (h : ZFminus mem) {n} (φ : SetFml (n+2))
    (e : Fin n → M) (a : M)
    (fn : ∀ x, mem x a → ∃ y, φ.Holds mem (push y (push x e)) ∧
      ∀ z, φ.Holds mem (push z (push x e)) → z = y) :
    ∃ b, ∀ x, mem x a → ∃ y, mem y b ∧ φ.Holds mem (push y (push x e)) :=
  h.collection φ e a fun x hx => (fn x hx).imp fun _ h => h.1

end Samples
