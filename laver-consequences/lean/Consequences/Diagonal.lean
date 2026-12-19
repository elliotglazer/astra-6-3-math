import Consequences.Eventual

/-! # The diagonal growth function from finite lists of total programs -/

namespace Consequences.Joint

def values (programs : List (Nat → Nat)) (n : Nat) :=
  programs.flatMap fun f ↦ (List.range (n+1)).map f

def maximum : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maximum xs)

theorem max_le (xs : List Nat) (a : Nat) : maximum xs ≤ a ↔ ∀ x ∈ xs, x ≤ a := by
  induction xs with
  | nil => simp [maximum]
  | cons x xs ih => simp [maximum, Nat.max_le, ih]

def diagonal (programs : List (Nat → Nat)) (n : Nat) :=
  n + 1 + maximum (values programs n)

theorem value_le (P : List (Nat → Nat)) {f : Nat → Nat} (mem : f ∈ P)
    {i n : Nat} (le : i ≤ n) : f i ≤ maximum (values P n) :=
  (max_le _ _).mp (Nat.le_refl _) _ (List.mem_flatMap.mpr
    ⟨_, mem, List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩⟩)

theorem dominates (P : Nat → List (Nat → Nat)) {f : Nat → Nat} {k : Nat} (h : f ∈ P k) :
    f k < diagonal (P k) k := by
  have := value_le _ h (Nat.le_refl k)
  unfold diagonal
  omega

theorem diagonal_growth (P : List (Nat → Nat)) : Growth (diagonal P) := by
  refine ⟨fun n ↦ by unfold diagonal; omega, ?_⟩
  intro i j ij
  have le : maximum (values P i) ≤ maximum (values P j) := by
    apply (max_le _ _).mpr
    intro x hx
    obtain ⟨f, mem, h⟩ := List.mem_flatMap.mp hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact value_le _ mem (Nat.le_trans (Nat.le_of_lt (List.mem_range.mp ha)) ij)
  unfold diagonal
  omega

/-- The list of reflected tests indexes proof-input pairs. -/
theorem simultaneous (rs : GraphMinorTheorem) (e s : Nat → Nat)
    (R : (k : Nat) → Fin (s k) → Nat → Prop) (P : Nat → List (Nat → Nat)) (extra : Nat → Nat)
    (tail : ∀ k i, ∃ v, ∀ z, v < z → R k i z) (lt : ∀ k, ∃ m, Hits e k m)
    (growth : BoundedOutput e (Search s (fun k ↦ diagonal (P k) k) R
      (fun k ↦ diagonal (P k)) extra)) :
    let B k := diagonal (P k)
    let t k := B k k
    ∃ U : Nat → Nat, (∀ k, Search s t R B extra k (U k) ∧ extra k < U k ∧
      ∀ C : Family (t k), ∃ n, k ≤ n ∧ n < B k n ∧ B k n ≤ U k ∧
        Free (B k) C n ∧ Good (R k) (B k) n) ∧
      ∃ K, ∀ k, K ≤ k → ∀ q, FirstHit e k q → U k < q - 1 :=
  theorem22 rs e s _ R _ extra (fun k ↦ diagonal_growth (P k)) tail lt growth

end Consequences.Joint
