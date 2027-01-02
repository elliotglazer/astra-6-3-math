import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Survivor classes and agreement on an old tail

A representative follows its partial transports until the first missing
image. Its class is the germ at infinity of that sequence, with all
terminating sequences representing a single distinguished dead class.
-/

open Filter Set

namespace PeanoPunctures.Survivors

variable {A : Type*}

abbrev Class (A : Type*) := Germ (atTop : Filter ℕ) (Option A)

/-- The values before the starting level are immaterial to the germ. -/
def track (p : ℕ → A → Option A) (n : ℕ) (x : Option A) : ℕ → Option A
  | 0 => x
  | k+1 => if k < n then x else (track p n x k).bind (p k)

def cls (p : ℕ → A → Option A) (n : ℕ) (x : Option A) : Class A := ↑(track p n x)

def dead : Class A := ↑(fun _ : ℕ ↦ (none : Option A))

variable {p q : ℕ → A → Option A}

theorem track_start (p : ℕ → A → Option A) (n : ℕ) (x : Option A) :
    track p n x n = x := by
  cases n <;> simp [track]

theorem track_step {n k : ℕ} (hk : n ≤ k) (x : Option A) :
    track p n x (k+1) = (track p n x k).bind (p k) := by
  simp [track, hk.not_gt]

@[simp] theorem cls_none (p : ℕ → A → Option A) (n : ℕ) : cls p n none = dead := by
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [track, ih]

theorem cls_step (p : ℕ → A → Option A) (n : ℕ) (x : A) :
    cls p n (some x) = cls p (n+1) (p n x) := by
  apply Germ.coe_eq.mpr
  filter_upwards [eventually_ge_atTop (n+1)] with k hk
  induction k, hk using Nat.le_induction with
  | base => rw [track_step le_rfl, track_start, track_start]; rfl
  | succ k hk ih => rw [track_step (Nat.le_of_succ_le hk), track_step hk, ih]

/-- A survivor is exactly a representative whose class differs from the dead class. -/
theorem survives_iff (p : ℕ → A → Option A) (n : ℕ) (x : A) :
    (∀ k ≥ n, track p n (some x) k ≠ none) ↔ cls p n (some x) ≠ dead := by
  constructor
  · intro alive h
    obtain ⟨k,hk,eq⟩ := ((eventually_ge_atTop n).and (Germ.coe_eq.mp h)).exists
    exact alive k hk eq
  · intro h k hk he
    apply h
    apply Germ.coe_eq.mpr
    filter_upwards [eventually_ge_atTop k] with m hm
    induction m, hm using Nat.le_induction with
    | base => exact he
    | succ m hm ih => rw [track_step (hk.trans hm), ih]; rfl

/-- The selected old representatives have to cover the next selection.
No injectivity of the partial transport outside a principal ideal is used. -/
def Covers (p : ℕ → A → Option A) (S : ℕ → Set A) (n : ℕ) : Prop :=
  ∀ y ∈ S (n+1), ∃ x ∈ S n, p n x = some y

def Commutes (p q : ℕ → A → Option A) (S : ℕ → Set A) (f : ℕ → A → A) (n : ℕ) : Prop :=
  ∀ x ∈ S n, q n (f n x) = (p n x).map (f (n+1))

def Respects (p q : ℕ → A → Option A) (S : ℕ → Set A)
    (j : Class A → Class A) (f : ℕ → A → A) (n : ℕ) : Prop :=
  ∀ x ∈ S n, j (cls p n (some x)) = cls q n (some (f n x))

/-- Equality of classes at one finite level becomes pointwise equality
on every subsequent selection beyond a common threshold. -/
theorem eventual_agreement {S : ℕ → Set A} {f g : ℕ → A → A} {m : ℕ}
    (fin : (S m).Finite)
    (cover : ∀ n ≥ m, Covers p S n)
    (cf : ∀ n ≥ m, Commutes p q S f n) (cg : ∀ n ≥ m, Commutes p q S g n)
    (eq : ∀ x ∈ S m, cls q m (some (f m x)) = cls q m (some (g m x))) :
    ∀ᶠ n in atTop, EqOn (f n) (g n) (S n) := by
  have reach (n : ℕ) (hn : m ≤ n) (y : A) (hy : y ∈ S n) :
      ∃ x ∈ S m, track q m (some (f m x)) n = some (f n y) ∧
        track q m (some (g m x)) n = some (g n y) := by
    induction n, hn using Nat.le_induction generalizing y with
    | base => exact ⟨y,hy,track_start _ _ _,track_start _ _ _⟩
    | succ n hn ih =>
      obtain ⟨z,hz,step⟩ := cover n hn y hy
      obtain ⟨x,hx,hf,hg⟩ := ih z hz
      refine ⟨x,hx,?_,?_⟩
      · rw [track_step hn, hf, Option.bind_some, cf n hn z hz, step, Option.map_some]
      · rw [track_step hn, hg, Option.bind_some, cg n hn z hz, step, Option.map_some]
  have meet : ∀ᶠ n in atTop, ∀ x ∈ S m,
      track q m (some (f m x)) n = track q m (some (g m x)) n :=
    fin.eventually_all.mpr fun x hx ↦ Germ.coe_eq.mp (eq x hx)
  filter_upwards [eventually_ge_atTop m, meet] with n hn h
  intro y hy
  obtain ⟨x,hx,hf,hg⟩ := reach n hn y hy
  exact Option.some.inj (hf.symm.trans ((h x hx).trans hg))

/-- Read the prescribed class at a later level. Even when the path passes
through a shared prefix, a missing image kills the track on both sides. -/
theorem respects_all {S : ℕ → Set A} {f : ℕ → A → A} {j : Class A → Class A}
    (jd : j dead = dead)
    (closed : ∀ n, ∀ x ∈ S n, ∀ y, p n x = some y → y ∈ S (n+1))
    (comm : ∀ n, Commutes p q S f n)
    (tail : ∀ᶠ n in atTop, Respects p q S j f n) :
    ∀ n, Respects p q S j f n := by
  intro n
  obtain ⟨m,hm,h⟩ := ((eventually_ge_atTop n).and tail).exists
  induction hm using Nat.decreasingInduction with
  | self => exact h
  | of_succ n _ ih =>
    intro x hx
    rw [cls_step p, cls_step q, comm n x hx]
    cases e : p n x with
    | none => simp [jd]
    | some y => exact ih y (closed n x hx y e)

end PeanoPunctures.Survivors
