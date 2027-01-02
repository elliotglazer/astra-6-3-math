/-! A fixed menu of requests. Only the ordering of possible final bounds matters. -/

namespace Witness

variable {Q A : Type} {R : Q → A → Nat → Prop} {P : Nat → Prop} {n : Nat}

def Convex (R : Q → A → Nat → Prop) : Prop :=
  ∀ q a i j k, i ≤ j → j ≤ k → R q a i → R q a k → R q a j

/-- After n further questions, some candidate must satisfy all commitments.
The questioner chooses the next question after seeing earlier replies. -/
def Win (R : Q → A → Nat → Prop) : Nat → (Nat → Prop) → Prop
  | 0, P => ∃ i, P i
  | n+1, P => ∀ q, ∃ a, Win R n (fun i => P i ∧ R q a i)

def Common (R : Q → A → Nat → Prop) (i : Nat) : Prop := ∀ q, ∃ a, R q a i

/-- An answer that misses the midpoint lives entirely on one side. -/
theorem split (cv : Convex R) {q : Q} {a : A} {m : Nat} (miss : ¬R q a m) :
    (∀ i, R q a i → i < m) ∨ (∀ i, R q a i → m < i) := by
  by_cases right : ∃ j, m ≤ j ∧ R q a j
  · obtain ⟨j,le,h⟩ := right
    right
    intro i hi
    by_cases small : i ≤ m
    · exact False.elim (miss (cv q a i m j small le hi h))
    omega
  left
  intro i hi
  by_cases le : m ≤ i
  · exact False.elim (right ⟨i,le,hi⟩)
  omega

theorem bound [Nonempty Q] (cv : Convex R) (win : Win R n P) {l u : Nat}
    (inside : ∀ i, P i → l ≤ i ∧ i < u)
    (bad : ∀ i, l ≤ i → i < u → ¬Common R i) :
    2^n ≤ u-l := by
  induction n generalizing P l u with
  | zero =>
    obtain ⟨i,h⟩ := win
    have := inside i h
    omega
  | succ n ih =>
    by_cases ok : l < u
    · let m := l + (u-l)/2
      have lm : l ≤ m := by unfold m; omega
      have mu : m < u := by unfold m; omega
      have fail := bad m lm mu
      have ex : ∃ q, ¬∃ a, R q a m := by
        apply Classical.byContradiction
        intro ne
        exact fail fun q ↦ Classical.byContradiction fun no ↦ ne ⟨q,no⟩
      obtain ⟨q,miss⟩ := ex
      obtain ⟨a,sub⟩ := win q
      rw [Nat.pow_succ]
      rcases split cv (q := q) (a := a) (m := m) (fun hit ↦ miss ⟨a,hit⟩) with left | right
      · have b := ih sub (l := l) (u := m)
          (fun i hi ↦ ⟨(inside i hi.1).1,left i hi.2⟩)
          (fun i lo hi ↦ bad i lo (by omega))
        unfold m at b; omega
      · have b := ih sub (l := m+1) (u := u)
          (fun i hi ↦ ⟨right i hi.2,(inside i hi.1).2⟩)
          (fun i lo hi ↦ bad i (by omega) hi)
        unfold m at b; omega
    · -- Nonempty menus admit a play all the way to a leaf.
      have ne : ∃ i, P i := by
        have recur : ∀ t, ∀ p, Win R t p → ∃ i, p i := by
          intro t
          induction t with
          | zero => exact fun _ h ↦ h
          | succ t rec =>
            intro p h
            obtain ⟨a,ha⟩ := h (Classical.choice (inferInstance : Nonempty Q))
            obtain ⟨i,hi⟩ := rec _ ha
            exact ⟨i,hi.1⟩
        exact recur _ _ win
      obtain ⟨i,hi⟩ := ne
      have := inside i hi
      omega

/-- Genuine play keeps the actual running maximum and all earlier obligations.
At a leaf the maximum must belong to the advertised list of possible bounds. -/
def Play (cost : Q → A → Nat) (test : Q → A → Nat → Prop) (cut : Nat → Nat) :
    Nat → Nat → (Nat → Prop) → Prop
  | 0, b, P => ∃ i, P i ∧ cut i = b
  | n+1, b, P => ∀ q, ∃ a, Play cost test cut n (max b (cost q a))
      (fun i ↦ P i ∧ cost q a ≤ cut i ∧ test q a (cut i))

def accepts (cost : Q → A → Nat) (test : Q → A → Nat → Prop) (cut : Nat → Nat)
    (q : Q) (a : A) (i : Nat) := cost q a ≤ cut i ∧ test q a (cut i)

variable {cost : Q → A → Nat} {test : Q → A → Nat → Prop} {cut : Nat → Nat} {b : Nat}

theorem relax (h : Play cost test cut n b P) : Win (accepts cost test cut) n P := by
  induction n generalizing P b with
  | zero => obtain ⟨i,hi,_⟩ := h; exact ⟨i,hi⟩
  | succ n ih =>
    intro q
    obtain ⟨a,ha⟩ := h q
    exact ⟨a,ih ha⟩

theorem dichotomy [Nonempty Q] {N : Nat} (inc : ∀ i j, i ≤ j → cut i ≤ cut j)
    (down : ∀ q a i j, i ≤ j → test q a j → test q a i)
    (game : Play cost test cut n b (fun i ↦ i < N)) :
    (∃ i < N, Common (accepts cost test cut) i) ∨ 2^n ≤ N := by
  have cv : Convex (accepts cost test cut) := by
    intro q a i j k le le' hi hk
    exact ⟨Nat.le_trans hi.1 (inc _ _ le),down _ _ _ _ (inc _ _ le') hk.2⟩
  by_cases h : ∃ i < N, Common (accepts cost test cut) i
  · exact Or.inl h
  right
  exact bound cv (relax game) (l := 0) (u := N) (fun _ hi ↦ ⟨Nat.zero_le _,hi⟩)
    (fun i _ hi hc ↦ h ⟨i,hi,hc⟩)

/-- Every question c deletes just c. Choosing the left side costs zero,
choosing the right side costs c+1. -/
def price (c : Nat) (right : Bool) := if right then c+1 else 0
def guard (c : Nat) (right : Bool) (z : Nat) := right = true ∨ z < c

theorem no_common (i : Nat) : ¬Common (accepts price guard id) i := by
  intro h
  obtain ⟨a,ha⟩ := h i
  cases a <;> simp [accepts,price,guard] at ha <;> omega

theorem midpoint_game {l u : Nat} (width : l+2^n ≤ u)
    (lo : b ≤ l) (live : ∀ i, b ≤ i → i < u → P i) :
    Play price guard id n b P := by
  induction n generalizing b P l u with
  | zero => exact ⟨b,live b (Nat.le_refl _) (by omega),rfl⟩
  | succ n ih =>
    intro c
    rw [Nat.pow_succ] at width
    by_cases big : l+2^n ≤ c
    · refine ⟨false,?_⟩
      simp only [price,Bool.false_eq_true,ite_false,Nat.max_zero]
      exact ih (l := l) (u := min c u) (by omega) lo
        (fun i hi hu ↦ ⟨live i hi (by omega), Nat.zero_le _, Or.inr (by change i < c; omega)⟩)
    · refine ⟨true,?_⟩
      simp only [price,ite_true]
      exact ih (l := max l (c+1)) (u := u) (by omega) (by omega)
        (fun i hi hu ↦ ⟨live i (by omega) hu,by change c+1 ≤ i; omega,Or.inl rfl⟩)

theorem sharp (n : Nat) : Play price guard id n 0 (fun i ↦ i < 2^n) :=
  midpoint_game (l := 0) (u := 2^n) (by omega) (Nat.le_refl _) (fun _ _ hi ↦ hi)

theorem Play.restrict {Q' : Type} (f : Q' → Q) (h : Play cost test cut n b P) :
    Play (fun q ↦ cost (f q)) (fun q ↦ test (f q)) cut n b P := by
  induction n generalizing P b with
  | zero => exact h
  | succ n ih =>
    intro q
    obtain ⟨a,ha⟩ := h (f q)
    exact ⟨a,ih ha⟩

theorem finite_sharp (n : Nat) :
    let c := fun q : Fin (2^n) ↦ price q.val
    let t := fun q : Fin (2^n) ↦ guard q.val
    Play c t id n 0 (fun i ↦ i < 2^n) ∧
    ∀ i < 2^n, ¬Common (accepts c t id) i := by
  refine ⟨Play.restrict Fin.val (sharp n),?_⟩
  intro i hi h
  obtain ⟨a,ha⟩ := h ⟨i,hi⟩
  cases a <;> simp [accepts,price,guard] at ha <;> omega

end Witness
