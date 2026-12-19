import Consequences.Game

/-! # Extracting one common interval from the adaptive strategy (Theorem 12) -/

namespace Consequences.Game

variable {R : Type} {Q : Requests R} {p b n limit : Nat}
  {h : List (Commitment R)} {g : Nat → Nat}

abbrev Ask (R : Type) := R × List Nat

def Legal (Q : Requests R) (p : Nat) (a : Ask R) :=
  Fits p (Q.inputs a.1) a.2

def Answered (Q : Requests R) (h : List (Commitment R)) (p : Nat) (a : Ask R) :=
  ∃ v, v.length = Q.replies a.1 ∧ (∀ x ∈ v, x ≤ p) ∧
    (⟨a.1, a.2, v⟩ : Commitment R) ∈ h

theorem safe_now (w : Win Q limit b h p) : Safe Q h p := by
  cases b with
  | zero => exact w
  | succ b => exact w.1

theorem peak_lt {v : List Nat} (hp : p < limit) (hv : ∀ x ∈ v, x < limit) :
    peak p v < limit := by
  induction v generalizing p with
  | nil => exact hp
  | cons x xs ih =>
    have := hv x List.mem_cons_self
    exact ih (p := max p x) (by omega) fun _ hx ↦ hv _ (List.mem_cons_of_mem _ hx)

theorem batch (w : Win Q limit b h p) (hp : p < limit) (A : List (Ask R))
    (legal : ∀ a ∈ A, Legal Q p a) (cost : A.length ≤ b) :
    ∃ M H, p ≤ M ∧ M < limit ∧ Win Q limit (b - A.length) H M ∧ h ⊆ H ∧
      ∀ a ∈ A, Answered Q H M a := by
  induction A generalizing h b p with
  | nil => exact ⟨p, h, Nat.le_refl _, hp, w, fun _ e ↦ e, by simp⟩
  | cons a A ih =>
    simp only [List.length_cons] at cost
    cases b with
    | zero => omega
    | succ b =>
      obtain ⟨v, len, low, next⟩ := w.2 _ _ (legal a List.mem_cons_self)
      obtain ⟨m, members⟩ := peak_le (p := p) v
      obtain ⟨M, H, le, lt, win, sub, ans⟩ := ih next (peak_lt hp low) (by
        intro d hd
        obtain ⟨arity, xs⟩ := legal d (List.mem_cons_of_mem _ hd)
        exact ⟨arity, fun x hx ↦ Nat.le_trans (xs _ hx) m⟩) (by omega)
      refine ⟨M, H, Nat.le_trans m le, lt, by simpa using win,
        fun _ e ↦ sub (List.mem_cons_of_mem _ e), ?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with eq | mem
      · subst d
        exact ⟨v, len, fun x hx ↦ Nat.le_trans (members _ hx) le, sub List.mem_cons_self⟩
      exact ans _ mem

/-- At each maximum, one legal question forces the new peak to reach g p.
A certificate can be a genuine reply or a counterexample to a premise. -/
def Forces (Q : Requests R) (g : Nat → Nat) (limit : Nat) : Prop :=
  ∀ p, p < limit → ∃ a : Ask R, Legal Q p a ∧
    ∀ v, v.length = Q.replies a.1 →
      (∀ z, Fits (peak p v) (Q.tests a.1) z → Q.matrix a.1 a.2 v z) → g p ≤ peak p v

theorem push (w : Win Q limit b h p) (hp : p < limit) (force : Forces Q g limit)
    (mono : ∀ x y, x ≤ y → g x ≤ g y) (cost : n ≤ b) :
    ∃ m H, endpoint g p n ≤ m ∧ m < limit ∧ h ⊆ H ∧ Safe Q H m := by
  induction n generalizing p b h with
  | zero => exact ⟨p, h, Nat.le_refl _, hp, fun _ e ↦ e, safe_now w⟩
  | succ n ih =>
    cases b with
    | zero => omega
    | succ b =>
      obtain ⟨a, legal, step⟩ := force p hp
      obtain ⟨v, len, low, next⟩ := w.2 _ _ legal
      have lower := step v len (safe_now next _ List.mem_cons_self)
      obtain ⟨m, H, le, lt, sub, safe⟩ := ih next (peak_lt hp low) (by omega)
      have move (i) : endpoint g p (i+1) ≤ endpoint g (peak p v) i := by
        induction i with
        | zero => exact lower
        | succ i hi => exact mono _ _ hi
      exact ⟨m, H, Nat.le_trans (move n) le, lt,
        fun _ e ↦ sub (List.mem_cons_of_mem _ e), safe⟩

/-- The arithmetic content of Theorem 12. The implication decode can use
truth of premises. Neither the schedule A nor the strategy needs to decide it. -/
theorem common_interval (w : Win Q limit b [] p) (hp : p < limit)
    (A : List (Ask R)) (legal : ∀ a ∈ A, Legal Q p a)
    (force : Forces Q g limit) (mono : ∀ x y, x ≤ y → g x ≤ g y)
    (step : ∀ x, x < g x) (pos : 0 < n) (cost : A.length + n ≤ b)
    (ok : Ask R → Nat → Prop)
    (decode : ∀ a ∈ A, ∀ v, v.length = Q.replies a.1 →
      ∀ z, (∀ x ∈ v, x < z) →
      (∀ t, Fits z (Q.tests a.1) t → Q.matrix a.1 a.2 v t) → ok a z) :
    ∃ M, p ≤ M ∧ M < endpoint g M n ∧ endpoint g M n < limit ∧
      ∀ a ∈ A, ∀ z, M < z → z ≤ endpoint g M n → ok a z := by
  obtain ⟨M, H, le, lt, win, _, ans⟩ := batch w hp A legal (by omega)
  obtain ⟨m, F, high, small, sub, safe⟩ := push (n := n) win lt force mono (by omega)
  have rise (i : Nat) : M + i ≤ endpoint g M i := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (step _)
  have := rise n
  refine ⟨M, le, by omega, by omega, ?_⟩
  intro a ha z mz ze
  obtain ⟨v, len, low, mem⟩ := ans a ha
  refine decode a ha v len z (fun x hx ↦ Nat.lt_of_le_of_lt (low x hx) mz) ?_
  intro t ht
  exact safe _ (sub mem) t ⟨ht.1, fun x hx ↦ Nat.le_trans (ht.2 x hx) (by omega)⟩

end Consequences.Game
