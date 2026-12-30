import Consequences.Scaling
import Consequences.Columns

/-! # The numerical estimates in Theorem 1, without expanding the towers -/

namespace Consequences.Budget
open Lines Rows

def tower (h : Nat) := endpoint (fun a ↦ 2 ^ a) 1 h
def height (n : Nat) := 2 ^ n - 6
def edgeHeight (n : Nat) := (grow n - n + 1) / 2
def D (L : Nat) := 1000 * (L + 1)
def C (L : Nat) := 4 ^ (D L + 1)
def P (L : Nat) := 1000 * (L + 1) ^ 2 * (C L + 2)
def H (L : Nat) := 10 ^ 6 * (L + 1)
def W (L : Nat) := 10 ^ 10 * (L + 1) ^ 5 * (C L + 2)
def X (L : Nat) := 2 ^ (L ^ 2)
def reserve (L : Nat) := 2 * W L * X L + 2 * W L + P L + 2 * L

theorem tower_succ (i : Nat) : tower (i + 1) = 2 ^ tower i := by
  unfold tower
  rw [endpoint]

theorem tower_mono {i j : Nat} (le : i ≤ j) : tower i ≤ tower j := by
  induction j generalizing i with
  | zero => have : i = 0 := by omega
            subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j + 1
    · subst i; exact Nat.le_refl _
    rw [tower_succ]
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt Nat.lt_two_pow_self)

theorem tower_gt (i : Nat) : i < tower i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [tower_succ]
    exact Nat.lt_of_le_of_lt ih Nat.lt_two_pow_self

theorem grow_lower {n : Nat} (hn : 0 < n) : tower (2 ^ n) ≤ grow n := by
  suffices ∀ i, tower i ≤ endpoint f n i from this _
  intro i
  induction i with
  | zero => exact hn
  | succ i ih =>
    rw [tower_succ, endpoint]
    have pos := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le i) (tower_gt _)) ih
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) ih) (Nat.le_mul_of_pos_left _ pos)

theorem square {n : Nat} (hn : 16 ≤ n) : 3 * n ^ 2 < 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases base : n = 15
    · subst n; decide
    have h := ih (by omega)
    have big := Nat.mul_le_mul_left n (by omega : 4 ≤ n)
    rw [Nat.pow_two] at h
    rw [Nat.pow_succ 2, Nat.pow_two, Nat.mul_add (n+1) n 1, Nat.add_one_mul n n, Nat.mul_one]
    omega

theorem height_min {n : Nat} (hn : 8 ≤ n) : 250 ≤ height n := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  unfold height
  omega

theorem enough_height {n : Nat} (hn : 8 ≤ n) : tower (height n + 2) < edgeHeight n := by
  have a := height_min hn
  have b := tower_gt (height n + 2)
  have c := square (n := tower (height n + 2)) (by omega)
  rw [← tower_succ] at c
  have large := Nat.mul_le_mul_right (tower (height n + 2)) (by omega :
    2 ≤ tower (height n + 2))
  rw [Nat.pow_two] at c
  have step : height n + 2 + 1 ≤ 2 ^ n := by unfold height at *; omega
  have d := Nat.le_trans (tower_mono step) (grow_lower (n := n) (by omega))
  have e : n < 2 ^ n := Nat.lt_two_pow_self
  have f : n ≤ height n + 6 := by unfold height; omega
  unfold edgeHeight
  omega

theorem large_L {h : Nat} (hh : 250 ≤ h) : 4096 ≤ tower h := by
  have a : 4096 ≤ tower 4 := by decide
  exact Nat.le_trans a (tower_mono (by omega))

set_option maxRecDepth 8192 in
theorem cost_le {L : Nat} (h : 4096 ≤ L) : W L ≤ X L := by
  have c : C L + 2 ≤ 2 ^ (2 * (D L + 1) + 1) := by
    have big : 2 ≤ C L := by
      have := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 1 ≤ D L + 1)
      unfold C
      omega
    rw [Nat.pow_succ, Nat.pow_mul]
    change C L + 2 ≤ C L * 2
    omega
  have wl : W L ≤ 2 ^ 34 * (2 ^ L) ^ 5 * 2 ^ (2 * (D L + 1) + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by decide : 10 ^ 10 ≤ 2 ^ 34)
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := L)) 5)) c
  rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add] at wl
  apply Nat.le_trans wl
  apply Nat.pow_le_pow_right (by decide)
  clear c wl
  have := Nat.mul_le_mul_right L h
  unfold D
  rw [Nat.pow_two]
  exact Nat.le_trans (by omega) this

theorem costs (L : Nat) : H L ≤ W L ∧ P L ≤ W L ∧ 2 * L ≤ W L ∧ 10 ≤ W L := by
  have ha : H L ≤ W L := by
    have p := Nat.pow_le_pow_right (by omega : 0 < L + 1) (by decide : 1 ≤ 5)
    rw [Nat.pow_one] at p
    exact Nat.le_trans (Nat.mul_le_mul (by decide : 10 ^ 6 ≤ 10 ^ 10) p)
      (Nat.le_mul_of_pos_right _ (by omega : 0 < C L + 2))
  have hp : P L ≤ W L := Nat.mul_le_mul_right _
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide)))
  unfold H at ha
  exact ⟨ha, hp, by omega, by omega⟩

theorem slack {L : Nat} (h : 4096 ≤ L) :
    H L + X L + reserve L + 10 < 2 ^ (3 * L ^ 2) := by
  have w := cost_le h
  obtain ⟨hh, hp, hl, ten⟩ := costs L
  have prod := Nat.mul_le_mul_right (X L) w
  have xs := Nat.mul_le_mul_right (X L) (Nat.le_trans ten w)
  have last : X L * X L * 8 < 2 ^ (3 * L ^ 2) := by
    unfold X
    rw [← Nat.pow_add]
    change 2 ^ (L ^ 2 + L ^ 2) * 2 ^ 3 < _
    rw [← Nat.pow_add]
    apply Nat.pow_lt_pow_right (by decide)
    have := Nat.pow_le_pow_left h 2
    omega
  unfold reserve
  rw [Nat.mul_assoc 2 (W L) (X L)]
  omega

theorem budget {n : Nat} (hn : 8 ≤ n) :
    let L := tower (height n)
    H L + (X L + reserve L) ≤ edgeHeight n := by
  have big := large_L (height_min hn)
  have middle := Nat.pow_lt_pow_right (by decide : 1 < 2)
    (square (by omega : 16 ≤ tower (height n)))
  rw [← tower_succ, ← tower_succ] at middle
  change _ < tower (height n + 2) at middle
  have enough := enough_height hn
  have small := slack big
  dsimp only
  omega

theorem f_double {n : Nat} (pos : 0 < n) : 2 * n ≤ f n := by
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide : 0 < 2) pos)

theorem f_twice {n : Nat} (pos : 0 < n) : 4 * n ≤ f (f n) := by
  have a := f_double pos
  have b := f_double (by omega : 0 < f n)
  omega

theorem scale_lower (r : Nat) : 4 ^ r ≤ Orbit.length r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 4)) ih
    have inc (i) : 0 < endpoint f (Orbit.length r) i := by
      induction i with
      | zero => exact pos
      | succ i h =>
        rw [endpoint]
        have := f_double h
        omega
    have lower (i) (hi : 2 ≤ i) : 4 * Orbit.length r ≤ endpoint f (Orbit.length r) i := by
      induction i with
      | zero => omega
      | succ i h =>
        by_cases e : i = 1
        · subst i; exact f_twice pos
        rw [endpoint]
        have := f_double (inc i)
        have := h (by omega)
        omega
    rw [Nat.pow_succ, Orbit.length]
    have le : 2 ≤ 2 ^ Orbit.length r := Nat.pow_le_pow_right (by decide : 0 < 2) pos
    exact Nat.le_trans (by omega) (lower _ le)

theorem base_min (r : Nat) : 8 ≤ baseLength r := by
  cases r with
  | zero => decide
  | succ r =>
    have s := scale_lower (r + 1)
    have p : 0 < 4 ^ r := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at s
    have := f_twice (by omega : 0 < Orbit.length (r + 1))
    unfold baseLength
    omega

theorem tower_index {r k : Nat} (hk : k ≤ 4 ^ (r + 2)) :
    max 250 k ≤ height (baseLength r) := by
  have min := height_min (base_min r)
  by_cases e : r = 0
  · subst r
    have : k ≤ 16 := hk
    omega
  have s := scale_lower r
  have four : 4 ≤ 4 ^ r := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 1 ≤ r)
  have enough : 4 ^ r + 7 ≤ baseLength r := by
    unfold baseLength
    have := f_twice (by omega : 0 < Orbit.length r)
    omega
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) enough
  rw [Nat.pow_add] at pow
  rw [Nat.pow_add] at hk
  have exp : 4 ^ r < 2 ^ (4 ^ r) := Nat.lt_two_pow_self
  unfold height
  omega

/-- In the projected table, given the output of Lemma 8, obtain the usable
starting column, all initial parameters, and the entire remaining game budget. -/
theorem game_chain {T : Rows} {B Y : Col} (r : Nat)
    (edge : T.Edge (edgeHeight (baseLength r)) B Y) :
    let L := tower (height (baseLength r))
    ∃ A : Nat → Col, A 0 = B ∧ A 1 = Y ∧
      T.Chain (H L) A (X L + reserve L + 1) ∧
      (∀ i, i ≤ X L + reserve L → T.Edge (H L) B (A (i + 1))) ∧
      (∀ a, a ≤ X L → T.Available (H L) B (A (X L + 1)) a) ∧
      X L < A (X L + 1) 0 ∧ A (X L + 1) 0 < T.cap := by
  intro L
  obtain ⟨A, first, second, chain, _⟩ := height_to_length edge (budget (base_min r))
  subst B
  have atX := chain.usable (Nat.le_add_right (X L) (reserve L))
  exact ⟨A, rfl, second, chain, fun _ hi ↦ (chain.usable hi).1,
    fun _ le ↦ atX.2.down le, atX.2.lt, (atX.1.dst.truncate (Nat.zero_le _)).top⟩

end Consequences.Budget
