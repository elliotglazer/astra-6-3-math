import Std

/-!
# Consequences of bounds on first hits and on controlled bad sequences

All mathematical inputs are arguments. No particular growth rate or ordering of graphs
is built in. In the graph application use tagged graphs and compare only equal tags.
-/

namespace Consequences

/-- The exponent of the first-row period at order m is e m. The value at zero is unused. -/
def Hits (e : Nat → Nat) (k m : Nat) : Prop := 0 < m ∧ k ≤ e m

def FirstHit (e : Nat → Nat) (k q : Nat) : Prop :=
  Hits e k q ∧ ∀ m, Hits e k m → q ≤ m

theorem least {p : Nat → Prop} (h : ∃ n, p n) :
    ∃ n, p n ∧ ∀ m, p m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ m, m < n ∧ p m
    · obtain ⟨m, hm, hp⟩ := hlt
      exact ih m hm hp
    · exact ⟨n, hn, fun m hp ↦ Nat.le_of_not_gt fun h ↦ hlt ⟨m, h, hp⟩⟩

/-- Transfer eventual threshold bounds to table orders, including bounded periods.
The large-index estimate is required only in the unbounded case. -/
theorem period_transfer (e W : Nat → Nat)
    (estimate : (∀ k, ∃ m, Hits e k m) →
      ∃ K, ∀ k, K ≤ k → ∀ q, FirstHit e k q → W k < q - 1) :
    ∃ M, ∀ m, M ≤ m → W (e m) < m := by
  have small (K : Nat) : ∃ B, ∀ i, i < K → W i < B := by
    induction K with
    | zero => exact ⟨0, by omega⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨max b (W k + 1), fun i hi ↦ ?_⟩
      by_cases h : i = k
      · subst i
        omega
      · have := hb i (by omega)
        omega
  by_cases hu : ∀ k, ∃ m, Hits e k m
  · obtain ⟨K, hK⟩ := estimate hu
    obtain ⟨B, hB⟩ := small K
    refine ⟨B + 1, fun m hm ↦ ?_⟩
    by_cases h : e m < K
    · have := hB (e m) h
      omega
    obtain ⟨q, hq⟩ := least (hu (e m))
    have hle := hq.2 m ⟨by omega, Nat.le_refl _⟩
    have := hK (e m) (by omega) q hq
    omega
  · obtain ⟨K, hK⟩ := Classical.not_forall.mp hu
    obtain ⟨B, hB⟩ := small K
    refine ⟨B + 1, fun m hm ↦ ?_⟩
    have := hB (e m) (Nat.lt_of_not_ge fun h ↦ hK ⟨m, by omega, h⟩)
    omega

/-- Iteration with the starting order as the second argument. -/
def endpoint (g : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => k
  | i + 1 => g (endpoint g k i)

structure Growth (g : Nat → Nat) : Prop where
  step : ∀ x, x < g x
  strict : ∀ x y, x < y → g x < g y

variable {g : Nat → Nat} {k l : Nat}

theorem Growth.shift (hg : Growth g) (k i : Nat) :
    endpoint g k i < endpoint g (k + 1) i := by
  induction i with
  | zero => exact Nat.lt_succ_self k
  | succ i ih => exact hg.strict _ _ ih

theorem Growth.later (hg : Growth g) {i j : Nat} (h : i < j) :
    endpoint g k (i + 1) ≤ endpoint g k j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j
    · subst j
      exact Nat.le_refl _
    · have := ih (by omega)
      exact Nat.le_trans this (Nat.le_of_lt (hg.step _))

variable {α : Type} (size : α → Nat) (rel : α → α → Prop)

/-- Zero-based indexing. Position i has the budget after i+1 applications of g. -/
def Bad (g : Nat → Nat) (k l : Nat) (x : Fin l → α) : Prop :=
  (∀ i, size (x i) ≤ endpoint g k (i.val + 1)) ∧
  ∀ i j, i.val < j.val → ¬ rel (x i) (x j)

def Antichain (S : α → Prop) : Prop :=
  ∀ x y, S x → S y → rel x y → x = y

def Gap (g : Nat → Nat) (S : α → Prop) (n : Nat) : Prop :=
  ¬ ∃ x, S x ∧ n < size x ∧ size x ≤ g n

/-- A uniform bound on the first starting point. -/
def Uniform (g : Nat → Nat) (k b : Nat) : Prop :=
  ∀ S, Antichain rel S → ∃ n, k ≤ n ∧ n ≤ b ∧ Gap size g S n

/-- Pad to any strictly larger size while reflecting comparisons between padded objects.
For tagged graphs pad by a cone and isolates and keep the tag. -/
structure Padding where
  pad : α → Nat → α
  exactSize : ∀ x n, size x < n → size (pad x n) = n
  reflect : ∀ x y m n, size x < m → size y < n → rel (pad x m) (pad y n) → rel x y

variable {size rel}

/-- The upper estimate only needs comparable obstructions to have the same size.
This permits multiple labelled representatives of a graph. -/
theorem upperOfSize (hg : Growth g) (stop : ¬ ∃ x, Bad size rel g k (l + 1) x)
    (S : α → Prop) (hS : ∀ x y, S x → S y → rel x y → size x = size y) :
    ∃ n, k ≤ n ∧ n ≤ endpoint g k l ∧ Gap size g S n := by
  apply Classical.byContradiction
  intro none
  have hit (i : Fin (l + 1)) :
      ∃ x, S x ∧ endpoint g k i < size x ∧ size x ≤ endpoint g k (i.val + 1) := by
    apply Classical.byContradiction
    intro gap
    have mono (a b : Nat) (hab : a ≤ b) : endpoint g k a ≤ endpoint g k b := by
      by_cases he : a = b
      · exact he ▸ Nat.le_refl _
      · exact Nat.le_trans (Nat.le_of_lt (hg.step _)) (hg.later (by omega : a < b))
    exact none ⟨_, mono 0 i (Nat.zero_le _), mono i l (by omega), gap⟩
  let x := fun i ↦ Classical.choose (hit i)
  have hx := fun i ↦ Classical.choose_spec (hit i)
  apply stop
  refine ⟨x, fun i ↦ (hx i).2.2, fun i j hij hrel ↦ ?_⟩
  have he := hS _ _ (hx i).1 (hx j).1 hrel
  have hlt := Nat.lt_of_le_of_lt (Nat.le_trans (hx i).2.2 (hg.later hij)) (hx j).2.1
  exact (Nat.ne_of_lt hlt) he

theorem upper (hg : Growth g) (stop : ¬ ∃ x, Bad size rel g k (l + 1) x) :
    Uniform size rel g k (endpoint g k l) :=
  fun S hS ↦ upperOfSize hg stop S fun x y hx hy r ↦ congrArg size (hS x y hx hy r)

theorem lower (hg : Growth g) (order : ∀ x y, rel x y → size x ≤ size y)
    (p : Padding size rel) {x : Fin l → α} (bad : Bad size rel g k l x)
    {b : Nat} (bound : Uniform size rel g (k + 1) b) :
    endpoint g (k + 1) l ≤ b := by
  let a := endpoint g (k + 1)
  let y (i : Fin l) := p.pad (x i) (a (i.val + 1))
  have room (i : Fin l) : size (x i) < a (i.val + 1) :=
    Nat.lt_of_le_of_lt (bad.1 i) (hg.shift k _)
  have hy (i : Fin l) : size (y i) = a (i.val + 1) := p.exactSize _ _ (room i)
  have anti : Antichain rel (fun z ↦ ∃ i, z = y i) := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ h
    by_cases hij : i.val < j.val
    · exact False.elim (bad.2 i j hij (p.reflect _ _ _ _ (room i) (room j) h))
    by_cases hji : j.val < i.val
    · have hs := order _ _ h
      rw [hy i, hy j] at hs
      have hle : a (j.val + 1) ≤ a i.val := hg.later hji
      have hlt : a i.val < a (i.val + 1) := hg.step _
      omega
    exact congrArg y (Fin.ext (by omega))
  obtain ⟨n, hn, hnb, gap⟩ := bound _ anti
  have cover (j : Nat) (hj : j ≤ l) : a j ≤ n := by
    induction j with
    | zero => exact hn
    | succ j ih =>
      have prev := ih (by omega)
      have hle : g (a j) ≤ g n := by
        by_cases he : a j = n
        · exact Nat.le_of_eq (congrArg g he)
        · exact Nat.le_of_lt (hg.strict _ _ (by omega))
      apply Nat.le_of_not_gt
      intro hgt
      let i : Fin l := ⟨j, hj⟩
      exact gap ⟨y i, ⟨i, rfl⟩, (hy i).symm ▸ hgt, (hy i).symm ▸ hle⟩
  exact Nat.le_trans (cover l (Nat.le_refl _)) hnb

/-- The two bounds meet with a shift of one at the starting order (Theorem 20). -/
theorem sandwich (hg : Growth g) (order : ∀ x y, rel x y → size x ≤ size y)
    (p : Padding size rel) (attained : ∃ x, Bad size rel g k l x)
    (stop : ¬ ∃ x, Bad size rel g k (l + 1) x) {m m' : Nat}
    (optimal : ∀ b, Uniform size rel g k b → m ≤ b)
    (bound : Uniform size rel g (k + 1) m') :
    m ≤ endpoint g k l ∧ endpoint g k l < endpoint g (k + 1) l ∧
      endpoint g (k + 1) l ≤ m' := by
  obtain ⟨x, hx⟩ := attained
  exact ⟨optimal _ (upper hg stop), hg.shift k l, lower hg order p hx bound⟩

end Consequences

namespace Consequences.Lines

/-- A path with a specified number of steps, with no implicit transitive closure. -/
inductive Path (E : Nat → Nat → Prop) (x : Nat) : Nat → Nat → Prop
  | nil : Path E x x 0
  | snoc {y z n} : Path E x y n → E y z → Path E x z (n + 1)

variable {E F : Nat → Nat → Prop} {x y z d e : Nat}

theorem Path.append (a : Path E x y d) (b : Path E y z e) : Path E x z (d + e) := by
  induction b with
  | nil => exact a
  | snoc _ step ih => exact .snoc ih step

/-- Only points up to the old endpoint need to have unsaturated images. -/
theorem Path.transport (a : Path E x y d) (inc : ∀ i j, E i j → i < j)
    (r : Nat → Nat) (lift : ∀ i j, E i j → j ≤ y → F (r i) (r j)) :
    Path F (r x) (r y) d := by
  induction a with
  | nil => exact .nil
  | snoc a step ih =>
    exact .snoc (ih fun i j h hj ↦ lift i j h (Nat.le_trans hj (Nat.le_of_lt (inc _ _ step))))
      (lift _ _ step (Nat.le_refl _))

/-- Appending a transported copy at each step retains the original path as a prefix. -/
theorem doubling (a : Path E x y d) (b : Path F y z e)
    (copy : ∀ i j n, F i j → Path E x i n → Path E i j n) :
    ∃ s, Path E y z s ∧ d + s = d * 2 ^ e := by
  induction b with
  | nil => exact ⟨0, .nil, by simp⟩
  | snoc _ step ih =>
    obtain ⟨s, tail, hs⟩ := ih
    refine ⟨s + (d + s), tail.append (copy _ _ _ step (a.append tail)), ?_⟩
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← hs, Nat.mul_two]
    omega

/-- Local consequences of the row action in Lemma 4.
'line p i j' records one step with critical point p. 'action i j' records
a row sending 0 to 1, 1 to i and i to j. The cap is implicit in both relations. -/
structure Rules (line : Nat → Nat → Nat → Prop) (action : Nat → Nat → Prop) : Prop where
  inc : ∀ p i j, line p i j → i < j
  forward : ∀ i j, action i j → i < j
  image : ∀ i j, action i j → ∃ r : Nat → Nat, r 1 = i ∧ r i = j ∧
    ∀ u v, line 0 u v → v ≤ i → line 1 (r u) (r v)
  copyLine : ∀ i j, line 1 i j → ∃ r : Nat → Nat, r 1 = i ∧ r i = j ∧
    ∀ u v, line 0 u v → v ≤ i → line 0 (r u) (r v)
  copyAction : ∀ p i j, 1 < p → line p i j → ∃ r : Nat → Nat, r p = i ∧ r i = j ∧
    ∀ u v, action u v → v ≤ i → action (r u) (r v)

variable {line : Nat → Nat → Nat → Prop} {action : Nat → Nat → Prop}

def f (d : Nat) := d * 2 ^ d

theorem amplify (h : Rules line action) (a : Path (line 0) 1 x d) (step : action x y) :
    ∃ s, Path (line 0) x y s ∧ d + s = f d := by
  obtain ⟨r, h1, hx, lift⟩ := h.image _ _ step
  have b := a.transport (h.inc 0) r lift
  rw [h1, hx] at b
  apply doubling a b
  intro i j n ij path
  obtain ⟨t, ht, hi, move⟩ := h.copyLine i j ij
  have c := path.transport (h.inc 0) t move
  rwa [ht, hi] at c

/-- Lemma 4(2). The return value is a suffix, so a subsequent deletion recovers
exactly the length used in Proposition 6. For part (3) take e = d. -/
theorem iterated (h : Rules line action) (hx : 1 < x) (a : Path (line 0) 1 x d)
    (step : action x y) (b : Path (line x) y z e) :
    ∃ s, Path (line 0) x z s ∧ d + s = endpoint f d (2 ^ e) := by
  have first : Path action x y 1 := .snoc .nil step
  have copy : ∀ i j n, line x i j → Path action x i n → Path action i j n := by
    intro i j n ij path
    obtain ⟨t, ht, hi, move⟩ := h.copyAction x i j hx ij
    have c := path.transport h.forward t move
    rwa [ht, hi] at c
  obtain ⟨s, tail, hs⟩ := doubling first b copy
  rw [Nat.one_mul] at hs
  rw [← hs]
  have walk := first.append tail
  clear hs tail b copy first step
  generalize 1 + s = n at walk ⊢
  induction walk with
  | nil => exact ⟨0, .nil, rfl⟩
  | snoc _ next ih =>
    obtain ⟨u, left, hu⟩ := ih
    obtain ⟨v, right, hv⟩ := amplify h (a.append left) next
    exact ⟨u + v, left.append right, by rw [endpoint, ← hu, ← hv, Nat.add_assoc]⟩

end Consequences.Lines
