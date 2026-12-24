import Consequences.Compactness

/-!
# Optimal simultaneous gaps for minor-closed classes

Graphs have labelled vertices. Minimality in the minor preorder allows several
representatives of the same size. The upper bound only needs equality of orders.
-/

namespace Consequences

structure MinorClosed where
  mem : Graph → Prop
  down : ∀ {G H : Graph}, G.Minor H → mem H → mem G

/-- No strictly smaller minor lies outside the class. -/
def MinorClosed.obstruction (C : MinorClosed) (G : Graph) : Prop :=
  ¬ C.mem G ∧ ∀ H, H.Minor G → ¬ C.mem H → G.Minor H

variable {s t : Nat} {g : Nat → Nat} {k l m b : Nat}

abbrev Family (t : Nat) := Fin t → MinorClosed

def excluded (C : Family t) (x : Tagged t) := (C x.1).obstruction x.2

def Free (g : Nat → Nat) (C : Family t) (n : Nat) := Gap Tagged.size g (excluded C) n

def Bounds (t : Nat) (g : Nat → Nat) (k b : Nat) : Prop :=
  ∀ C : Family t, ∃ n, k ≤ n ∧ n ≤ b ∧ Free g C n

/-- The worst first gap is attained by a family and bounds every family. -/
def Worst (t : Nat) (g : Nat → Nat) (k m : Nat) : Prop :=
  Bounds t g k m ∧ ∃ C : Family t, k ≤ m ∧ Free g C m ∧
    ∀ n, k ≤ n → Free g C n → m ≤ n

theorem Worst.minimal (w : Worst t g k m) (h : Bounds t g k b) : m ≤ b := by
  obtain ⟨C, _, _, first⟩ := w.2
  obtain ⟨n, kn, nb, gap⟩ := h C
  exact Nat.le_trans (first n kn gap) nb

theorem comparable_size (C : Family t) (x y : Tagged t) (hx : excluded C x)
    (hy : excluded C y) (h : x.rel y) : x.size = y.size := by
  have out : ¬ (C y.1).mem x.2 := h.1 ▸ hx.1
  exact Nat.le_antisymm h.2.order_le (hy.2 x.2 h.2 out).order_le

/-- For each tag forbid every graph above any entry bearing that tag. -/
def avoid (S : Tagged t → Prop) : Family t := fun i ↦
  { mem := fun H ↦ ¬ ∃ G, S (i, G) ∧ G.Minor H
    down := by
      rintro G H e h ⟨K, hk, kg⟩
      exact h ⟨K, hk, kg.trans e⟩ }

theorem excluded_avoid (S : Tagged t → Prop) (anti : Antichain Tagged.rel S)
    (x : Tagged t) (hx : S x) : excluded (avoid S) x := by
  refine ⟨fun ok ↦ ok ⟨x.2, hx, Graph.Minor.refl _⟩, ?_⟩
  intro H e out
  obtain ⟨G, hG, gh⟩ := Classical.byContradiction out
  have he := anti (x.1, G) x hG hx ⟨rfl, gh.trans e⟩
  have eq : G = x.2 := congrArg Prod.snd he
  exact eq ▸ gh

theorem Bounds.uniform (h : Bounds t g k b) :
    Uniform (Tagged.size (t := t)) Tagged.rel g k b := by
  intro S anti
  obtain ⟨n, kn, nb, gap⟩ := h (avoid S)
  refine ⟨n, kn, nb, fun bad ↦ gap ?_⟩
  obtain ⟨x, hx, lo, hi⟩ := bad
  exact ⟨x, excluded_avoid S anti x hx, lo, hi⟩

theorem graph_upper (hg : Growth g) (hl : Longest t g k l) : Bounds t g k (endpoint g k l) := by
  intro C
  apply upperOfSize hg _ (excluded C) (comparable_size C)
  rintro ⟨x, h⟩
  exact Nat.not_succ_le_self _ (hl.2 _ x h)

/-- Pass from an arbitrary uniform bound to a maximizing family. -/
theorem worst_of_bound (h : Bounds t g k b) : ∃ m, Worst t g k m := by
  obtain ⟨m, hm, leastBound⟩ := least (p := Bounds t g k) ⟨b, h⟩
  have attain : ∃ C : Family t, ∀ n, k ≤ n → Free g C n → m ≤ n := by
    by_cases zero : m = 0
    · exact ⟨avoid (fun _ ↦ False), fun _ _ _ ↦ by omega⟩
    apply Classical.byContradiction
    intro no
    have smaller : Bounds t g k (m - 1) := by
      intro C
      apply Classical.byContradiction
      intro fail
      exact no ⟨C, fun n kn gap ↦ Nat.le_of_not_gt fun lt ↦ fail ⟨n, kn, by omega, gap⟩⟩
    have := leastBound _ smaller
    omega
  obtain ⟨C, first⟩ := attain
  obtain ⟨n, kn, nm, gap⟩ := hm C
  have eq := Nat.le_antisymm nm (first n kn gap)
  subst n
  exact ⟨m, hm, C, kn, gap, first⟩

theorem worst_exists (rs : GraphMinorTheorem) (t : Nat) (hg : Growth g) (k : Nat) :
    ∃ m, Worst t g k m := by
  obtain ⟨_, hl⟩ := longest_exists rs t g k
  exact worst_of_bound (graph_upper hg hl)

/-- The inequalities themselves need only the defining properties of the extrema. -/
theorem graph_sandwich (hg : Growth g) (hl : Longest t g k l) (w : Worst t g k m)
    (w' : Worst t g (k + 1) b) :
    m ≤ endpoint g k l ∧ endpoint g k l < endpoint g (k + 1) l ∧
      endpoint g (k + 1) l ≤ b := by
  obtain ⟨x, bad⟩ := hl.1
  exact ⟨w.minimal (graph_upper hg hl), hg.shift _ _,
    lower hg Tagged.order_le (Tagged.padding t) bad w'.1.uniform⟩

/-- Theorem 20 including existence of all three extrema, relative to Robertson–Seymour. -/
theorem theorem20 (rs : GraphMinorTheorem) (t : Nat) (hg : Growth g) (k : Nat) :
    ∃ l m b, Longest t g k l ∧ Worst t g k m ∧ Worst t g (k + 1) b ∧
      m ≤ endpoint g k l ∧ endpoint g k l < endpoint g (k + 1) l ∧
      endpoint g (k + 1) l ≤ b := by
  obtain ⟨l, hl⟩ := longest_exists rs t g k
  obtain ⟨m, hm⟩ := worst_of_bound (graph_upper hg hl)
  obtain ⟨b, hb⟩ := worst_exists rs t hg (k + 1)
  exact ⟨l, m, b, hl, hm, hb, graph_sandwich hg hl hm hb⟩

/-- The composition inequality immediately after Theorem 20. -/
theorem compose_gaps (a : Worst s g k m) (b' : Worst t g m b) (c : Worst (s + t) g k l) :
    b ≤ l := by
  obtain ⟨A, _, _, firstA⟩ := a.2
  obtain ⟨B, _, _, firstB⟩ := b'.2
  let C : Family (s + t) := Fin.addCases A B
  obtain ⟨n, kn, nl, gap⟩ := c.1 C
  have freeA : Free g A n := by
    rintro ⟨⟨i, G⟩, h, lo, hi⟩
    apply gap
    refine ⟨(i.castAdd t, G), ?_, lo, hi⟩
    simpa [excluded, C, Fin.addCases_left] using h
  have freeB : Free g B n := by
    rintro ⟨⟨i, G⟩, h, lo, hi⟩
    apply gap
    refine ⟨(i.natAdd s, G), ?_, lo, hi⟩
    simpa [excluded, C, Fin.addCases_right] using h
  exact Nat.le_trans (firstB _ (firstA _ kn freeA) freeB) nl

end Consequences
