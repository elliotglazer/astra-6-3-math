import Consequences.Obstructions

/-! # Consecutive obstruction orders and exponential growth (Corollary 21) -/

namespace Consequences

variable {k a l : Nat}

theorem succ_growth : Growth Nat.succ := ⟨Nat.lt_succ_self, fun _ _ h ↦ Nat.succ_lt_succ h⟩

@[simp] theorem succ_endpoint (k i : Nat) : endpoint Nat.succ k i = k + i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [endpoint, ih]; rfl

/-- There are obstructions of all orders k+1 through k+a in one class. -/
def Run (k a : Nat) : Prop :=
  ∃ C : Family 1, ∀ i, i < a → ∃ x, excluded C x ∧ x.size = k + i + 1

def MaxRun (k a : Nat) : Prop := Run k a ∧ ∀ b, Run k b → b ≤ a

theorem maxRun_of_worst (h : Worst 1 Nat.succ k (k + a)) : MaxRun k a := by
  obtain ⟨C, _, _, first⟩ := h.2
  constructor
  · refine ⟨C, fun i hi ↦ ?_⟩
    apply Classical.byContradiction
    intro no
    have gap : Free Nat.succ C (k + i) := by
      rintro ⟨x, hx, lo, up⟩
      exact no ⟨x, hx, by omega⟩
    have := first (k + i) (by omega) gap
    omega
  · rintro b ⟨D, run⟩
    obtain ⟨n, kn, na, gap⟩ := h.1 D
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨x, hx, ord⟩ := run (n - k) (by omega)
    exact gap ⟨x, hx, by omega, by omega⟩

theorem worst_run_exists (rs : GraphMinorTheorem) (k : Nat) :
    ∃ a, Worst 1 Nat.succ k (k + a) := by
  obtain ⟨m, h⟩ := worst_exists rs 1 succ_growth k
  obtain ⟨_, le, _⟩ := h.2
  exact ⟨m - k, by rwa [Nat.add_sub_of_le le]⟩

private theorem tag_one (x y : Tagged 1) : x.1 = y.1 := Fin.ext (by omega)

/-- After the run, append edgeless graphs in decreasing order down to zero. -/
theorem run_lower (h : Run k a) (hl : Longest 1 Nat.succ k l) : k + 2 * a ≤ l := by
  obtain ⟨C, run⟩ := h
  let x (i : Fin (k + 2 * a)) : Tagged 1 :=
    if hi : i.val < a then Classical.choose (run i hi)
    else (0, Graph.emptyEdges (k + 2 * a - 1 - i.val))
  have head (i) (hi : i.val < a) : excluded C (x i) ∧ (x i).size = k + i.val + 1 := by
    simp only [x, dite_eq_left hi]
    exact Classical.choose_spec (run i hi)
  have tail (i) (hi : a ≤ i.val) :
      (x i).size = k + 2 * a - 1 - i.val ∧ ∀ u v, ¬ (x i).2.adj u v := by
    simp only [x, dite_eq_right (Nat.not_lt.mpr hi)]
    exact ⟨rfl, fun _ _ h ↦ h⟩
  apply hl.2 _ x
  constructor
  · intro i
    rw [succ_endpoint]
    by_cases hi : i.val < a
    · have := (head i hi).2
      omega
    · have := (tail i (by omega)).1
      omega
  · intro i j ij r
    have le := Tagged.order_le _ _ r
    by_cases hj : j.val < a
    · obtain ⟨hi', si⟩ := head i (by omega)
      obtain ⟨hj', sj⟩ := head j hj
      have := comparable_size C _ _ hi' hj' r
      omega
    obtain ⟨sj, empty⟩ := tail j (by omega)
    by_cases hi : i.val < a
    · obtain ⟨hi', si⟩ := head i hi
      have noEdge : ∀ u v, ¬ (x i).2.adj u v := by
        intro u v e
        obtain ⟨model⟩ := r.2
        obtain ⟨p, q, _, _, pq⟩ := model.link e
        exact empty p q pq
      let next : Fin (k + 2 * a) := ⟨i.val + 1, by omega⟩
      have ni : next.val = i.val + 1 := rfl
      obtain ⟨hn, sn⟩ := head next (by omega)
      have lt : (x i).size < (x next).size := by omega
      have eq := comparable_size C _ _ hi' hn
        ⟨tag_one _ _, Graph.edgeless_minor noEdge (Nat.le_of_lt lt)⟩
      omega
    · have := (tail i (by omega)).1
      omega

/-- Start of block i, with positions and blocks both counted from zero. -/
def offset (i : Nat) := i + 2 ^ i - 1

theorem offset_succ (i : Nat) : offset (i + 1) = offset i + 2 ^ i + 1 := by
  unfold offset
  rw [Nat.pow_succ]
  have := Nat.pow_pos (by decide : 0 < 2) (n := i)
  omega

theorem offset_mono (i j : Nat) (ij : i ≤ j) : offset i ≤ offset j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i = j + 1
    · subst i; exact Nat.le_refl _
    · rw [offset_succ]
      have := ih (by omega)
      have pos : 0 < 2 ^ j := Nat.pow_pos (by decide)
      omega

private theorem locate (j : Fin (offset l)) :
    ∃ i : Fin l, offset i ≤ j.val ∧ j.val < offset (i.val + 1) := by
  induction l with
  | zero => exact Fin.elim0 j
  | succ l ih =>
    by_cases h : j.val < offset l
    · obtain ⟨i, hi⟩ := ih ⟨j, h⟩
      exact ⟨⟨i, by omega⟩, hi⟩
    · exact ⟨⟨l, Nat.lt_succ_self _⟩, by dsimp; omega, j.isLt⟩

/-- Each block consists of the cone and successively fewer isolates. -/
theorem blocks {x : Fin l → Tagged 1} (bad : Bad Tagged.size Tagged.rel Nat.succ k l x) :
    ∃ y : Fin (offset l) → Tagged 1, Bad Tagged.size Tagged.rel Nat.succ (k + 2) (offset l) y := by
  let idx (j : Fin (offset l)) := Classical.choose (locate j)
  have pos (j) : offset (idx j) ≤ j.val ∧ j.val < offset ((idx j).val + 1) :=
    Classical.choose_spec (locate j)
  let n (j) := (x (idx j)).size + (offset ((idx j).val + 1) - j.val)
  let y (j) := (Tagged.padding 1).pad (x (idx j)) (n j)
  have room (j) : (x (idx j)).size < n j := by
    have := pos j
    unfold n
    omega
  have ord (j) : (y j).size = n j := (Tagged.padding 1).exactSize _ _ (room j)
  refine ⟨y, ?_, ?_⟩
  · intro j
    have le := bad.1 (idx j)
    obtain ⟨lo, hi⟩ := pos j
    rw [succ_endpoint] at le
    rw [ord, succ_endpoint]
    unfold n
    rw [offset_succ]
    have pos : 0 < 2 ^ (idx j).val := Nat.pow_pos (by decide)
    have start : offset (idx j) = (idx j).val + 2 ^ (idx j).val - 1 := rfl
    rw [start] at lo ⊢
    omega
  · intro i j ij comp
    obtain ⟨li, hi⟩ := pos i
    obtain ⟨lj, hj⟩ := pos j
    by_cases lt : (idx i).val < (idx j).val
    · exact bad.2 _ _ lt ((Tagged.padding 1).reflect _ _ _ _ (room i) (room j) comp)
    by_cases eq : idx i = idx j
    · have le := Tagged.order_le _ _ comp
      rw [ord, ord] at le
      unfold n at le
      rw [eq] at le
      omega
    · have diff : (idx i).val ≠ (idx j).val := fun e ↦ eq (Fin.ext e)
      have := offset_mono ((idx j).val + 1) (idx i) (by omega)
      omega

theorem block_growth {d : Nat} (hl : Longest 1 Nat.succ k l)
    (hd : Longest 1 Nat.succ (k + 2) d) : l + 2 ^ l - 1 ≤ d := by
  obtain ⟨x, hx⟩ := hl.1
  obtain ⟨y, hy⟩ := blocks hx
  exact hd.2 _ y hy

/-- Both bounds of Corollary 21 with the actual extremal run lengths. -/
theorem corollary21 (rs : GraphMinorTheorem) (k : Nat) :
    ∃ a b l d, MaxRun k a ∧ MaxRun (k + 1) b ∧ Longest 1 Nat.succ k l ∧
      Longest 1 Nat.succ (k + 2) d ∧ k + 2 * a ≤ l ∧ l ≤ b ∧ l + 2 ^ l - 1 ≤ d := by
  obtain ⟨a, wa⟩ := worst_run_exists rs k
  obtain ⟨b, wb⟩ := worst_run_exists rs (k + 1)
  obtain ⟨l, hl⟩ := longest_exists rs 1 Nat.succ k
  obtain ⟨d, hd⟩ := longest_exists rs 1 Nat.succ (k + 2)
  have ma := maxRun_of_worst wa
  have le := (graph_sandwich succ_growth hl wa wb).2.2
  rw [succ_endpoint] at le
  exact ⟨a, b, l, d, ma, maxRun_of_worst wb, hl, hd, run_lower ma.1 hl, by omega,
    block_growth hl hd⟩

end Consequences
