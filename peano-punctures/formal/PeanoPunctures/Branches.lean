import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Nat.Find

/-!
# Stabilization and simultaneous choice of the cut in the branch argument

We separate the numerical consequences of the successor rules from their
verification in a decorated configuration. Levels start at zero.
-/

open Filter Function

namespace PeanoPunctures.Branches

/-- An unbounded selection cannot persist indefinitely. Once bounded (including
empty), the least size attained is attained on a whole tail. -/
theorem stabilization (bounded : ℕ → Prop) (rank size : ℕ → ℕ)
    (persist : ∀ n, bounded n → bounded (n+1))
    (decrease : ∀ n, ¬ bounded n → ¬ bounded (n+1) → rank (n+1) < rank n)
    (shrink : ∀ n, bounded n → size (n+1) ≤ size n) :
    ∃ k, ∀ᶠ n in atTop, bounded n ∧ size n = k := by
  classical
  have hex : ∃ n, bounded n := by
    by_contra! h
    have hr : ∃ k, ∃ n, rank n = k := ⟨_, 0, rfl⟩
    obtain ⟨n, hn⟩ := Nat.find_spec hr
    exact (Nat.find_min hr (hn ▸ decrease n (h n) (h (n+1)) : rank (n+1) < Nat.find hr))
      ⟨n+1, rfl⟩
  obtain ⟨m, hm⟩ := hex
  have hs : ∃ k, ∃ n, bounded n ∧ size n = k := ⟨_, m, hm, rfl⟩
  obtain ⟨n, hb, he⟩ := Nat.find_spec hs
  refine ⟨Nat.find hs, eventually_atTop.2 ⟨n, ?_⟩⟩
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => exact ⟨hb, he⟩
  | succ l _ ih =>
    have h := persist l ih.1
    exact ⟨h, le_antisymm ((shrink l ih.1).trans ih.2.le)
      (Nat.find_min' hs ⟨l+1, h, rfl⟩)⟩

variable {ι α β : Type*} [Finite ι]

/-- Distinct paths remain disjoint after one common level. -/
theorem eventually_disjoint (b : ι → ℕ → α) (hb : Injective b)
    (parent : ∀ i j n, b i (n+1) = b j (n+1) → b i n = b j n) :
    ∀ᶠ n in atTop, Injective (fun i ↦ b i n) := by
  suffices ∀ᶠ n in atTop, ∀ i j, b i n = b j n → i = j from
    this.mono fun _ h _ _ ↦ h _ _
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ _ ↦ h
  have : ∃ n, b i n ≠ b j n := by
    by_contra! he
    exact h (hb (funext he))
  obtain ⟨m, hm⟩ := this
  refine eventually_atTop.2 ⟨m, fun n hn ↦ ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact fun e ↦ (hm e).elim
  | succ n _ ih => exact fun e ↦ ih (parent i j n e)

/-- Index the old stabilized selection on path i by S i. Equality of
survivor classes gives one meeting per index. Determinism after meeting
then gives agreement everywhere beyond one cut, even with empty tails.
The source paths are distinct after deleting repeats. The prefix hypothesis
transfers this to the target without a second choice of cut. -/
theorem simultaneous_cut (b : ι → ℕ → α) (c : ι → ℕ → β) (hb : Injective b)
    (parent : ∀ i j n, b i (n+1) = b j (n+1) → b i n = b j n)
    (pattern : ∀ i j n, b i n = b j n ↔ c i n = c j n)
    {S : ι → Type*} [∀ i, Finite (S i)] {Y : ι → ℕ → Type*}
    (old new : ∀ i, S i → ∀ n, Y i n)
    (merge : ∀ i x, ∃ n, old i x n = new i x n)
    (forward : ∀ i x n, old i x n = new i x n → old i x (n+1) = new i x (n+1))
    (threshold : ℕ) :
    ∃ L ≥ threshold, ∀ n ≥ L, Injective (fun i ↦ b i n) ∧
      Injective (fun i ↦ c i n) ∧ ∀ i x, old i x n = new i x n := by
  have agree : ∀ᶠ n in atTop, ∀ i x, old i x n = new i x n := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun x ↦ ?_
    obtain ⟨m, hm⟩ := merge i x
    refine eventually_atTop.2 ⟨m, fun n hn ↦ ?_⟩
    induction n, hn using Nat.le_induction with
    | base => exact hm
    | succ n _ ih => exact forward i x n ih
  obtain ⟨L, hL⟩ := eventually_atTop.1 ((eventually_disjoint b hb parent).and agree)
  exact ⟨max L threshold, le_max_right _ _, fun n hn ↦ by
    obtain ⟨h, e⟩ := hL n ((le_max_left _ _).trans hn)
    exact ⟨h, fun {i j} h' ↦ h ((pattern i j n).mpr h'), e⟩⟩

end PeanoPunctures.Branches
