import Consequences.Obstructions

/-! # The first empty level in Theorem 22

At an interval with a false test we omit the graph. The first empty level
uses only the bounded test values and the graphs, never a stabilization time.
-/

namespace Consequences.Joint

variable {s t k l : Nat} {g : Nat → Nat} {R : Fin s → Nat → Prop}

def Good (R : Fin s → Nat → Prop) (g : Nat → Nat) (n : Nat) : Prop :=
  ∀ i z, n < z → z ≤ g n → R i z

def Level (t : Nat) (R : Fin s → Nat → Prop) (g : Nat → Nat) (k l : Nat) : Prop :=
  let ok (i : Fin l) := Good R g (endpoint g k i)
  ∃ x : (i : Fin l) → ok i → Tagged t,
    (∀ (i : Fin l) h, endpoint g k i < (x i h).size ∧ (x i h).size ≤ endpoint g k (i.val + 1)) ∧
    ∀ (i j : Fin l) hi hj, i.val < j.val → ¬ (x i hi).rel (x j hj)

theorem uniform_tail (tail : ∀ i, ∃ v, ∀ z, v < z → R i z) :
    ∃ v, ∀ i z, v < z → R i z := by
  have aux (m : Nat) : ∃ v, ∀ i : Fin s, i.val < m → ∀ z, v < z → R i z := by
    induction m with
    | zero => exact ⟨0, fun i h ↦ by omega⟩
    | succ m ih =>
      obtain ⟨v, hv⟩ := ih
      by_cases e : m < s
      · obtain ⟨w, hw⟩ := tail ⟨m, e⟩
        refine ⟨max v w, fun i hi z hz ↦ ?_⟩
        by_cases b : i.val < m
        · exact hv i b z (by omega)
        have eq : i = ⟨m, e⟩ := Fin.ext (by simp; omega)
        exact eq.symm ▸ hw z (by omega)
      exact ⟨v, fun i _ ↦ hv i (by omega)⟩
  obtain ⟨v, hv⟩ := aux s
  exact ⟨v, fun i ↦ hv i i.isLt⟩

theorem grows (hg : Growth g) (k i : Nat) : k + i ≤ endpoint g k i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (hg.step _)

theorem shift (g : Nat → Nat) (k v i : Nat) :
    endpoint g k (v + i) = endpoint g (endpoint g k v) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg g ih

/-- Once the finite test list stabilizes, the suffix of a node is a bad sequence. -/
theorem empty (rs : GraphMinorTheorem) (hg : Growth g) (t k : Nat)
    (tail : ∀ i, ∃ v, ∀ z, v < z → R i z) : ∃ l, ¬ Level t R g k l := by
  obtain ⟨v, hv⟩ := uniform_tail tail
  obtain ⟨b, h⟩ := longest_exists rs t g (endpoint g k v)
  refine ⟨v + (b + 1), ?_⟩
  rintro ⟨x, size, bad⟩
  let f (i : Fin (b + 1)) : Fin (v + (b + 1)) := ⟨v + i.val, by omega⟩
  have good (i : Fin (b + 1)) : Good R g (endpoint g k (f i)) := by
    intro j z hz _
    have := grows hg k (v + i.val)
    change endpoint g k (v + i.val) < z at hz
    exact hv j z (by omega)
  apply Nat.not_succ_le_self b
  apply h.2 (b + 1) (fun i ↦ x (f i) (good i))
  refine ⟨fun i ↦ ?_, fun i j hij ↦ bad _ _ _ _ (Nat.add_lt_add_left hij v)⟩
  rw [← shift]
  exact (size (f i) (good i)).2

theorem interval (hg : Growth g) (stop : ¬ Level t R g k l) (C : Family t) :
    ∃ n, k ≤ n ∧ n < g n ∧ g n ≤ endpoint g k l ∧ Free g C n ∧ Good R g n := by
  apply Classical.byContradiction
  intro no
  have hit (i : Fin l) (ok : Good R g (endpoint g k i)) :
      ∃ x, excluded C x ∧ endpoint g k i < x.size ∧ x.size ≤ endpoint g k (i.val + 1) := by
    apply Classical.byContradiction
    intro free
    have := grows hg k i
    exact no ⟨_, by omega, hg.step _, hg.later i.isLt, free, ok⟩
  let x := fun i h ↦ Classical.choose (hit i h)
  have hx := fun i h ↦ Classical.choose_spec (hit i h)
  apply stop
  refine ⟨x, fun i h ↦ (hx i h).2, ?_⟩
  intro i j hi hj lt rel
  have eq := comparable_size C _ _ (hx i hi).1 (hx j hj).1 rel
  exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (hx i hi).2.2 (hg.later lt))
    (hx j hj).2.1) eq

def FirstEmpty (t : Nat) (R : Fin s → Nat → Prop) (g : Nat → Nat) (k l : Nat) :=
  ¬ Level t R g k l ∧ ∀ i, ¬ Level t R g k i → l ≤ i

theorem joint (rs : GraphMinorTheorem) (hg : Growth g) (t k : Nat)
    (tail : ∀ i, ∃ v, ∀ z, v < z → R i z) :
    ∃ l, FirstEmpty t R g k l ∧ ∀ C : Family t,
      ∃ n, k ≤ n ∧ n < g n ∧ g n ≤ endpoint g k l ∧ Free g C n ∧ Good R g n := by
  obtain ⟨l, h⟩ := least (empty rs hg t k tail)
  exact ⟨l, h, interval hg h.1⟩

end Consequences.Joint
