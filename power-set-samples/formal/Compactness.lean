import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Cofinite
import Lists

/-! Passing lists of unbounded length give models of set theory. Mathlib
provides the ultrafilter. -/

namespace Samples

noncomputable def ultra : Ultra where
  big P := ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), P k
  mono h k := k.mono h
  and h k := Filter.Eventually.and h k
  or_not P := (Ultrafilter.eventually_or (f := Filter.hyperfilter ℕ)).1
    (Filter.Eventually.of_forall fun k => Classical.em (P k))
  proper h := by obtain ⟨_, h⟩ := h.exists; exact h
  tail m := (Filter.hyperfilter_le_cofinite.trans (Nat.cofinite_eq_atTop).le)
    (Filter.eventually_ge_atTop m)

/-- Lists passing the tests at unboundedly many lengths. -/
def Unbounded (s : ℕ) : Prop := ∀ m, ∃ d, m ≤ d ∧ ∃ C : Choice d, C.Passes s

noncomputable def lists {s : ℕ} (h : Unbounded s) : Lists where
  d k := (h k).choose
  long k := (h k).choose_spec.1
  C k := (h k).choose_spec.2.choose

/-- The chain obtained from the lists. -/
noncomputable def limitChain {s : ℕ} (h : Unbounded s) :=
  ((lists h).chain ultra fun k => (h k).choose_spec.2.choose_spec).toSetChain

/-- For any delay such lists give a model of ZFC without Power Set. -/
theorem zfcMinus_of_lists {s : ℕ} (h : Unbounded s) :
    ∃ (M : Type) (mem : M → M → Prop), ZFCminus mem :=
  ⟨_, _, (limitChain h).zfcMinus⟩

/-- **One more sample gives a model of ZFC.** -/
theorem zfc_of_lists {s : ℕ} (hs : 1 ≤ s) (h : Unbounded s) :
    ∃ (M : Type) (mem : M → M → Prop), ZFC mem :=
  ⟨_, _, (limitChain h).zfc hs⟩

end Samples
