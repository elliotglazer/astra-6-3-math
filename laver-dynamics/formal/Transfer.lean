import Classification

/-!
Endomorphisms and strict containment of successive images on arbitrary
faithful monogenic shelves. The generator is existential throughout.
-/
namespace Laver.Dynamics

variable {n s : Nat}

theorem endomorphisms {S : Shelf n} (hf : S.Faithful) (hm : S.Monogenic)
    (f : Fin n → Fin n) (he : S.Endo f) :
    ∃ a, f = S.mul a ∧ ∀ b, f = S.mul b → b = a := by
  obtain ⟨c⟩ := cycle_exists hf hm
  obtain ⟨m, hp, hc, _⟩ := first_return c.cancel (f (c.x 1))
  let a := orbit (fun y ↦ S.mul y (c.x 1)) (f (c.x 1)) (m - 1)
  have h : f (c.x 1) = S.mul a (c.x 1) := by
    change f (c.x 1) = orbit (fun y ↦ S.mul y (c.x 1)) (f (c.x 1)) (m-1+1)
    rw [Nat.sub_add_cancel hp, hc]
  have eq := c.gen.ext he (S.ld a) h
  exact ⟨a, eq, fun b hb ↦ hf (hb.symm.trans eq)⟩

def standard (s : Nat) : Shelf (2^s) where
  mul := row
  ld a b c := Fin.ext (Laver.ld s a.val b.val c.val)

def residue (s i : Nat) : A s := ⟨i % 2^s, Nat.mod_lt i (Nat.two_pow_pos s)⟩

theorem standard_next (s i : Nat) :
    row (residue s i) (residue s 1) = residue s (i+1) := by
  apply Fin.ext
  change table s (i % 2^s) (1 % 2^s) = (i+1) % 2^s
  rw [table_mod_left, table_mod_right, table_one]

theorem standard_faithful (s : Nat) : (standard s).Faithful := by
  intro a b h
  have e := congrArg Fin.val (congrFun h (residue s 1))
  change table s a.val (1 % 2^s) = table s b.val (1 % 2^s) at e
  rw [table_mod_right, table_mod_right] at e
  exact Fin.ext (row_faithful a.isLt b.isLt e)

theorem standard_monogenic (s : Nat) : (standard s).Monogenic := by
  refine ⟨residue s 1, ?_⟩
  intro P gen closed a
  have aux (i : Nat) : P (residue s (i+1)) := by
    induction i with
    | zero => exact gen
    | succ i ih =>
      rw [← standard_next]
      exact closed _ _ ih gen
  have hp := Nat.two_pow_pos s
  have e : a = residue s ((a.val + 2^s - 1) + 1) := by
    apply Fin.ext
    change a.val = (a.val + 2^s - 1 + 1) % 2^s
    rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  exact e.symm ▸ aux (a.val + 2^s - 1)

def standardPresentation (s : Nat) : Presentation (standard s) s where
  e := id
  inj := fun _ _ h ↦ h
  onto := fun a ↦ ⟨a, rfl⟩
  mul _ _ := rfl

/-- Strict inclusion of the (r+1)st image in the rth, via membership witnesses. -/
def Strict {α : Type} (f : α → α) (r : Nat) : Prop :=
  (∀ x, ∃ y, orbit f x (r+1) = orbit f y r) ∧
  (∃ y, ∀ x, orbit f y r ≠ orbit f x (r+1))

/-- All drops up to and including the step from r to r+1. -/
def Chain {α : Type} (f : α → α) (r : Nat) : Prop :=
  ∀ i, i ≤ r → Strict f i

def Changes {α : Type} (f : α → α) (r : Nat) : Prop :=
  (fun x ↦ orbit f x (r+1)) ≠ (fun x ↦ orbit f x r)

namespace Presentation
variable {S : Shelf n} (p : Presentation S s) (a : A s)

theorem iterate (i : Nat) (x : A s) :
    orbit (S.mul (p.e a)) (p.e x) i = p.e (power a i x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [orbit, ih, p.mul]; rfl

theorem changes (i : Nat) : Changes (S.mul (p.e a)) i ↔ R s a.val i ≠ 0 := by
  rw [Changes, Ne, Ne, ← stabilizes_iff]
  apply not_congr
  constructor
  · intro h
    funext x
    have he := congrFun h (p.e x)
    rw [p.iterate, p.iterate] at he
    exact p.inj he
  · intro h
    funext y
    obtain ⟨x, rfl⟩ := p.onto y
    rw [p.iterate, p.iterate, h]

theorem strict_drop (i : Nat) : Strict (S.mul (p.e a)) i ↔ Drop a i := by
  constructor
  · rintro ⟨incl, y, missing⟩
    obtain ⟨b, rfl⟩ := p.onto y
    constructor
    · intro x
      obtain ⟨z, hz⟩ := incl (p.e x)
      obtain ⟨c, rfl⟩ := p.onto z
      rw [p.iterate, p.iterate] at hz
      exact ⟨c, p.inj hz⟩
    · refine ⟨b, fun x e ↦ missing (p.e x) ?_⟩
      rw [p.iterate, p.iterate, e]
  · rintro ⟨incl, b, missing⟩
    constructor
    · intro y
      obtain ⟨x, rfl⟩ := p.onto y
      obtain ⟨z, hz⟩ := incl x
      exact ⟨p.e z, by rw [p.iterate, p.iterate, hz]⟩
    · refine ⟨p.e b, ?_⟩
      intro y h
      obtain ⟨x, rfl⟩ := p.onto y
      rw [p.iterate, p.iterate] at h
      exact missing x (p.inj h)

theorem chain (r : Nat) : Chain (S.mul (p.e a)) r ↔ Drop a r := by
  constructor
  · exact fun h ↦ (p.strict_drop a r).mp (h r (Nat.le_refl _))
  · intro h i le
    rw [p.strict_drop, drop_iff]
    rw [drop_iff] at h
    intro hz
    apply h
    clear h
    induction le with
    | refl => exact hz
    | step _ ih => rw [R, ih, table_col_zero]

end Presentation

theorem changes_iff_chain {S : Shelf n} (hf : S.Faithful) (hm : S.Monogenic)
    {f : Fin n → Fin n} (he : S.Endo f) (r : Nat) : Changes f r ↔ Chain f r := by
  obtain ⟨s, _, ⟨p⟩⟩ := classify S hf hm
  obtain ⟨y, rfl, _⟩ := endomorphisms hf hm f he
  obtain ⟨a, rfl⟩ := p.onto y
  rw [p.changes, p.chain, drop_iff]

end Laver.Dynamics
