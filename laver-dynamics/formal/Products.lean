import Minimum

/-! The second operation on colors and the effect of one braid pass. -/
namespace Laver.Dynamics.Braid

variable {s : Nat}
def nilColor (s : Nat) : A s := ⟨0, Nat.two_pow_pos _⟩
def join (a b : A s) : A s := ⟨comp s a.val b.val, comp_lt ..⟩
def crit (a : A s) := v s a.val

theorem left_id (x : A s) : join (nilColor s) x = x :=
  Fin.ext ((comp_zero s x.val).2.trans (Nat.mod_eq_of_lt x.isLt))

theorem right_id (x : A s) : join x (nilColor s) = x :=
  Fin.ext ((comp_zero s x.val).1.trans (Nat.mod_eq_of_lt x.isLt))

theorem act_id (x : A s) : row (nilColor s) x = x :=
  Fin.ext ((table_zero s x.val).trans (Nat.mod_eq_of_lt x.isLt))

theorem zero_right (x : A s) : row x (nilColor s) = nilColor s :=
  Fin.ext (table_col_zero ..)

theorem nested (x y z : A s) : row (join x y) z = row x (row y z) :=
  Fin.ext (comp_table ..)

theorem assoc (x y z : A s) : join (join x y) z = join x (join y z) :=
  Fin.ext (comp_assoc ..)

theorem cross (x y : A s) : join (row x y) x = join x y := Fin.ext (comp_intertwine ..)

theorem distribute (a b c : A s) : row a (join b c) = join (row a b) (row a c) := by
  suffices ∀ n, 2^s-b.val = n → row a (join b c) = join (row a b) (row a c) from
    this _ rfl
  intro n
  induction n using Nat.strongRecOn generalizing b c with
  | ind n ih =>
    intro hn
    have eq : row a (join (row b c) b) = join (row a (row b c)) (row a b) := by
      rcases table_rise b.isLt c.val with hz | lt
      · rw [show row b c = nilColor s from Fin.ext hz, left_id, zero_right, left_id]
      · refine ih _ ?_ _ _ rfl
        change 2^s-table s b.val c.val < n
        have := b.isLt
        omega
    rw [cross, show row a (row b c) = row (row a b) (row a c) from Fin.ext (ld ..), cross] at eq
    exact eq

theorem top (x : A s) : crit x = s ↔ x = nilColor s := by
  rw [crit, v_top, Nat.mod_eq_of_lt x.isLt]
  exact ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩

theorem le_join {r : Nat} (x y : A s) :
    r ≤ crit (join x y) ↔ r ≤ crit x ∧ r ≤ crit y := by
  by_cases hr : r ≤ s
  · unfold crit join
    simp only [← fix_iff hr, Fix, act_comp]
    constructor
    · intro h
      have hy (i : Nat) (hi : i < r) : act s y.val i = i := by
        have := act_ge (Nat.le_trans (Nat.le_of_lt hi) hr) y.val
        have := act_ge (act_le s y.val i) x.val
        have := h i hi
        omega
      exact ⟨fun i hi => by simpa only [hy i hi] using h i hi, hy⟩
    · rintro ⟨hx, hy⟩ i hi
      rw [hy i hi, hx i hi]
  · have := v_le s (join x y).val
    have := v_le s x.val
    unfold crit
    omega

def prod : List (A s) → A s
  | [] => nilColor s
  | x :: xs => join x (prod xs)

theorem prod_append (xs ys : List (A s)) :
    prod (xs ++ ys) = join (prod xs) (prod ys) := by
  induction xs with
  | nil => simp [prod, left_id]
  | cons x xs ih => simp [prod, ih, assoc]

theorem prod_map (x : A s) (xs : List (A s)) :
    prod (xs.map (row x)) = row x (prod xs) := by
  induction xs with
  | nil => simp [prod, zero_right]
  | cons y ys ih => simp [prod, ih, distribute]

theorem le_prod {r : Nat} (h : r ≤ s) (xs : List (A s)) :
    r ≤ crit (prod xs) ↔ ∀ x ∈ xs, r ≤ crit x := by
  induction xs with
  | nil => simpa [prod, (top (nilColor s)).mpr rfl] using h
  | cons x xs ih => simp [prod, le_join, ih]

theorem prod_zero (xs : List (A s)) :
    prod xs = nilColor s ↔ ∀ x ∈ xs, x = nilColor s := by
  have h (x : A s) : s ≤ crit x ↔ x = nilColor s :=
    ⟨fun he => (top x).mp (Nat.le_antisymm (v_le ..) he),
      fun he => Nat.le_of_eq ((top x).mpr he).symm⟩
  simpa only [h] using le_prod (Nat.le_refl s) xs

/-- The positive word σ₁⋯σₙ₋₁. The leading strand passes each other strand once. -/
def pass : List (A s) → List (A s)
  | [] => []
  | x :: xs => xs.map (row x) ++ [x]

theorem preserved (xs : List (A s)) : prod (pass xs) = prod xs := by
  cases xs with
  | nil => rfl
  | cons x xs => rw [pass, prod_append, prod_map, prod, prod, right_id, cross, prod]

end Laver.Dynamics.Braid
