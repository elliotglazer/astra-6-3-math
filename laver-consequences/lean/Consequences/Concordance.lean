import Consequences.Eventual
import Consequences.Schedule

/-! # Matching the paper's tree and the finite coloring request -/

namespace Consequences.Joint

variable {s t k l : Nat} {g : Nat → Nat} {R : Fin s → Nat → Prop}

/-- A node as in §7. Each slot supplies a failing test and argument or a
tagged graph. Graph entries of a common tag are pairwise incomparable. -/
def PaperLevel (t : Nat) (R : Fin s → Nat → Prop) (g : Nat → Nat) (k l : Nat) : Prop :=
  let a := endpoint g k
  ∃ x : Fin l → Option (Tagged t),
    (∀ i, match x i with
      | none => ∃ j z, a i < z ∧ z ≤ a (i.val + 1) ∧ ¬ R j z
      | some G => a i < G.size ∧ G.size ≤ a (i.val + 1)) ∧
    ∀ (i j : Fin l) G H, i.val < j.val → x i = some G → x j = some H →
      ¬ Tagged.rel G H ∧ ¬ Tagged.rel H G

theorem level_iff (hg : Growth g) : Level t R g k l ↔ PaperLevel t R g k l := by
  classical
  let ok (i : Fin l) := Good R g (endpoint g k i)
  constructor
  · rintro ⟨x, bounds, bad⟩
    refine ⟨fun i ↦ if hi : ok i then some (x i hi) else none, ?_, ?_⟩
    · intro i
      by_cases h : ok i
      · simp only [dite_eq_left h]; exact bounds i h
      · simp only [dite_eq_right h]
        apply Classical.byContradiction
        intro no
        apply h
        intro j z lo hi
        exact Classical.byContradiction fun fail ↦ no ⟨j, z, lo, hi, fail⟩
    intro i j G H lt gi hj
    dsimp only at gi hj
    split at gi <;> try contradiction
    split at hj <;> try contradiction
    rename_i a b
    cases gi
    cases hj
    refine ⟨bad i j a b lt, fun rev ↦ ?_⟩
    exact Nat.not_le_of_lt
      (Nat.lt_of_le_of_lt (Nat.le_trans (bounds i a).2 (hg.later lt)) (bounds j b).1)
      (Tagged.order_le _ _ rev)
  · rintro ⟨x, bounds, anti⟩
    have obtainGraph (i : Fin l) (hi : ok i) : ∃ G, x i = some G := by
      have h := bounds i
      cases e : x i with
      | some G => exact ⟨G, rfl⟩
      | none =>
        rw [e] at h
        obtain ⟨j,z,lo,high,fail⟩ := h
        exact False.elim (fail (hi j z lo high))
    have spec := fun i h ↦ Classical.choose_spec (obtainGraph i h)
    refine ⟨fun i h ↦ Classical.choose (obtainGraph i h), ?_, fun i j a b lt ↦
      (anti i j _ _ lt (spec i a) (spec j b)).1⟩
    intro i h
    have test := bounds i
    rw [spec i h] at test
    exact test

end Consequences.Joint

namespace Consequences.Hindman
open Game Budget Rows

/-- The five inputs and one output of Φ. The invalid branch is vacuous. -/
def phi : Requests Unit where
  inputs _ := 5
  replies _ := 1
  tests _ := 0
  matrix _ u v _ := match u, v with
    | [r,d,b,D,R], [M] => 1 ≤ r → 1 ≤ d → 1 ≤ b → 1 ≤ D → 2 ≤ R → Works r d b D R M
    | _, _ => False

theorem of_win {n limit x r d b D R : Nat} (w : Win phi limit n [] x) (pos : 0 < n)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hb : 1 ≤ b) (hD : 1 ≤ D) (hR : 2 ≤ R)
    (a : r ≤ x) (u : d ≤ x) (c : b ≤ x) (e : D ≤ x) (f : R ≤ x) :
    ∃ M, Works r d b D R M ∧ M < limit := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨v, len, low, next⟩ := w.2 () [r,d,b,D,R] ⟨rfl, by simp_all⟩
    change v.length = 1 at len
    obtain ⟨M, rfl⟩ := List.length_eq_one_iff.mp len
    have ans := safe_now next _ List.mem_cons_self [] ⟨rfl, by simp⟩
    exact ⟨M, ans hr hd hb hD hR, low M List.mem_cons_self⟩

/-- A single request at the paper's scale covers all five diagonal parameters. -/
theorem diagonal_of_win {r k q : Nat} (hk : k ≤ 4 ^ (r+2))
    (w : let x := X (tower (height (baseLength r))); Win phi (q-1) x [] x) :
    ∃ M, target (2^k) M ∧ M < q-1 := by
  let L := tower (height (baseLength r))
  have idx := tower_index hk
  have big : 4096 ≤ L := large_L (height_min (base_min r))
  have gt : k < L := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) idx) (tower_gt _)
  have sq : L ≤ L^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have fit : 2^k ≤ X L := Nat.pow_le_pow_right (by decide) (by omega : k ≤ L^2)
  have two : 2 ≤ X L := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ L^2)
  have pos := Nat.two_pow_pos k
  exact of_win (r := 2^k) (d := 2^k) (b := 2^k) (D := max 2 (2^k)) (R := max 2 (2^k))
    w (by change 0 < X L; omega) pos pos pos (by omega) (by omega) fit fit fit
    (by change _ ≤ X L; omega) (by change _ ≤ X L; omega)

/-- Alternative to Hu's growth estimate when the uniform request has a
finite-order proof. Ordinary existence suffices for the small exponents. -/
theorem period_of_games (bare : Bare) (e : Nat → Nat) (K : Nat)
    (games : ∀ k, K ≤ k → ∀ q, FirstHit e k q → ∃ r, k ≤ 4 ^ (r+2) ∧
      let x := X (tower (height (baseLength r))); Win phi (q-1) x [] x) :
    ∃ M, ∀ m, M ≤ m → target (2^(e m)) m := by
  have h (k) := finiteInterval bare (Nat.two_pow_pos k) (by omega : 1 ≤ max 2 (2^k))
    (by omega : 2 ≤ max 2 (2^k)) (2^k) (2^k)
  let W k := Classical.choose (h k)
  have spec (k) := Classical.choose_spec (h k)
  obtain ⟨M, large⟩ := period_transfer e W (by
    intro _
    refine ⟨K, fun k le q hit ↦ ?_⟩
    obtain ⟨r, hk, win⟩ := games k le q hit
    obtain ⟨N, found, low⟩ := diagonal_of_win hk win
    exact Nat.lt_of_le_of_lt ((spec k).2 N found) low)
  exact ⟨M, fun m hm ↦ larger (M := W (e m)) (spec _).1 (Nat.le_of_lt (large m hm))⟩

end Consequences.Hindman
