import Consequences.Hindman
import Consequences.Joint

/-! # Applications of eventual output bounds

Each application names the particular search to which the eventual bound
is applied. No assumption of growth for arbitrary total functions is made.
-/

namespace Consequences

def BoundedOutput (e : Nat → Nat) (search : Nat → Nat → Prop) : Prop :=
  (∀ k, ∃ m, Hits e k m) → ∃ K, ∀ k, K ≤ k → ∀ q, FirstHit e k q →
    ∃ out, search k out ∧ out < q - 1

namespace Hindman

def target (p M : Nat) := Works p p p (max 2 p) (max 2 p) M

/-- This search asks only for the ordinary finite sums and products theorem. -/
def ordinary (p M : Nat) :=
  let r := max 2 p
  BareWorks (p * (p * (r + 1)) * (3 * r + 2)) (max p 2) M

theorem larger {p M N : Nat} (ok : target p M) (le : M ≤ N) : target p N := by
  refine ⟨Nat.le_trans ok.1 le, fun c ↦ ?_⟩
  obtain ⟨l, size, sep, good, a, h⟩ := ok.2 c
  refine ⟨l, size, sep, good, a, fun s sub ne ↦ ?_⟩
  obtain ⟨u,v,w,x,z⟩ := h s sub ne
  exact ⟨u, Nat.le_trans v le, w, Nat.le_trans x le, z⟩

/-- Corollary 17 with a positive parameter function. Take p k = 2^k.
The bounded-period branch requires no eventual estimate. -/
theorem corollary17 (bare : Bare) (e p : Nat → Nat) (pos : ∀ k, 0 < p k)
    (growth : BoundedOutput e (fun k ↦ ordinary (p k))) :
    ∃ M, ∀ m, M ≤ m → target (p (e m)) m := by
  have h (k) := finiteInterval bare (pos k) (by omega : 1 ≤ max 2 (p k))
    (by omega : 2 ≤ max 2 (p k)) (p k) (p k)
  let W k := Classical.choose (h k)
  have spec (k) := Classical.choose_spec (h k)
  obtain ⟨M, large⟩ := period_transfer e W (by
    intro lt
    obtain ⟨K, hk⟩ := growth lt
    refine ⟨K, fun k le q hit ↦ ?_⟩
    obtain ⟨N, found, low⟩ := hk k le q hit
    have ok : target (p k) N := finiteReduction (pos k) (by omega) (by omega) found
    exact Nat.lt_of_le_of_lt ((spec k).2 N ok) low)
  exact ⟨M, fun m hm ↦ larger (M := W (e m)) (spec _).1 (Nat.le_of_lt (large m hm))⟩

end Hindman

namespace Joint

/-- Optional additional thresholds may be combined into extra by maximum. -/
def Search (s t : Nat → Nat) (R : (k : Nat) → Fin (s k) → Nat → Prop)
    (g : Nat → Nat → Nat) (extra : Nat → Nat) (k u : Nat) :=
  ∃ l, FirstEmpty (t k) (R k) (g k) k l ∧ u = max (endpoint (g k) k l) (extra k) + 1

theorem theorem22 (rs : GraphMinorTheorem) (e s t : Nat → Nat)
    (R : (k : Nat) → Fin (s k) → Nat → Prop) (g : Nat → Nat → Nat) (extra : Nat → Nat)
    (hg : ∀ k, Growth (g k)) (tail : ∀ k i, ∃ v, ∀ z, v < z → R k i z)
    (lt : ∀ k, ∃ m, Hits e k m) (growth : BoundedOutput e (Search s t R g extra)) :
    ∃ U : Nat → Nat, (∀ k, Search s t R g extra k (U k) ∧ extra k < U k ∧
      ∀ C : Family (t k), ∃ n, k ≤ n ∧ n < g k n ∧ g k n ≤ U k ∧
        Free (g k) C n ∧ Good (R k) (g k) n) ∧
      ∃ K, ∀ k, K ≤ k → ∀ q, FirstHit e k q → U k < q - 1 := by
  have levels (k) := joint rs (hg k) (t k) k (tail k)
  let l k := Classical.choose (levels k)
  have spec (k) := Classical.choose_spec (levels k)
  let U k := max (endpoint (g k) k (l k)) (extra k) + 1
  refine ⟨U, fun k ↦ ⟨⟨l k, (spec k).1, rfl⟩, by unfold U; omega, ?_⟩, ?_⟩
  · intro C
    obtain ⟨n, a, b, c, d⟩ := (spec k).2 C
    exact ⟨n, a, b, Nat.le_trans c (Nat.le_succ_of_le (Nat.le_max_left ..)), d⟩
  · obtain ⟨K, hk⟩ := growth lt
    refine ⟨K, fun k le q hit ↦ ?_⟩
    obtain ⟨_, ⟨i, first, rfl⟩, low⟩ := hk k le q hit
    have eq : l k = i := Nat.le_antisymm ((spec k).1.2 _ first.1) (first.2 _ (spec k).1.1)
    unfold U
    rwa [eq]

end Joint
end Consequences
