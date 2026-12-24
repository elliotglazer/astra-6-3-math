import Consequences.Budget

/-!
# The adaptive witness argument

R indexes the allowed requests. A matrix keeps its syntactic identity through the
request index and the three tuples. Only the outer quantifier blocks are unfolded.
The finite interpretation is an explicit hypothesis, not an implementation of the
finite-order tableau calculus.
-/

namespace Consequences.Game

open Budget Rows

structure Requests (R : Type) where
  inputs : R → Nat
  replies : R → Nat
  tests : R → Nat
  matrix : R → List Nat → List Nat → List Nat → Prop

variable {R : Type}

inductive Form (R : Type) where
  | matrix (r : R) (u v z : List Nat)
  | all (body : Nat → Form R)
  | some (body : Nat → Form R)
  | negative (r : R)

def block (bind : (Nat → Form R) → Form R) : Nat → (List Nat → Form R) → Form R
  | 0, body => body []
  | n + 1, body => bind fun x ↦ block bind n (fun xs ↦ body (x :: xs))

structure Commitment (R : Type) where
  request : R
  input : List Nat
  reply : List Nat

def Commitment.form (c : Commitment R) (Q : Requests R) : Form R :=
  block .all (Q.tests c.request) (.matrix c.request c.input c.reply)

def statement (Q : Requests R) (r : R) : Form R :=
  block .all (Q.inputs r) (fun u ↦ block .some (Q.replies r)
    (fun v ↦ Commitment.form ⟨r, u, v⟩ Q))

def Fits (p n : Nat) (xs : List Nat) := xs.length = n ∧ ∀ x ∈ xs, x ≤ p

def peak (p : Nat) (v : List Nat) := v.foldl max p

theorem peak_le {p : Nat} (v : List Nat) :
    p ≤ peak p v ∧ ∀ x ∈ v, x ≤ peak p v := by
  induction v generalizing p with
  | nil => exact ⟨Nat.le_refl _, by simp⟩
  | cons x xs ih =>
    obtain ⟨le, all⟩ := ih (p := max p x)
    change p ≤ peak (max p x) xs ∧ ∀ y ∈ x :: xs, y ≤ peak (max p x) xs
    refine ⟨by omega, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with e | h
    · omega
    · exact all _ h

/-- The questioner may stop now. Every old test must hold up to today's maximum. -/
def Safe (Q : Requests R) (history : List (Commitment R)) (p : Nat) :=
  ∀ c ∈ history, ∀ z, Fits p (Q.tests c.request) z → Q.matrix c.request c.input c.reply z

/-- The reply is chosen before any further request or test tuple is known. -/
def Win (Q : Requests R) (limit : Nat) :
    Nat → List (Commitment R) → Nat → Prop
  | 0, history, p => Safe Q history p
  | n + 1, history, p => Safe Q history p ∧
      ∀ r u, Fits p (Q.inputs r) u →
        ∃ v, v.length = Q.replies r ∧ (∀ x ∈ v, x < limit) ∧
          Win Q limit n (⟨r, u, v⟩ :: history) (peak p v)

/-- Local consequences required of a finite interpretation (§3.1 and the
single-variable abstraction arguments of Lemma 9). Real Γ p b represents
simultaneous realization on b edges with the numerical peak p fixed.
The last two rules express closure by contradiction, not a global choice of
witnesses. No rule mentions histories, winning strategies or multiple rounds. -/
structure Interpretation (Q : Requests R) (L limit : Nat) where
  Real : List (Form R) → Nat → Nat → Prop
  arity : ∀ r, Q.inputs r ≤ L ∧ Q.replies r ≤ L ∧ Q.tests r ≤ L
  small : ∀ {Γ p b}, Real Γ p b → p < limit
  shorten : ∀ {Γ p b a}, Real Γ p b → a ≤ b → Real Γ p a
  correct : ∀ {Γ p b r u v z}, Real Γ p b → P L ≤ b →
    .matrix r u v z ∈ Γ → Q.matrix r u v z
  simulation : ∀ {Γ p b} r, W L ≤ b → ¬ Real (.negative r :: Γ) p b
  cut : ∀ {Γ p b} r, (¬ Real (statement Q r :: Γ) p b) →
    (¬ Real (.negative r :: Γ) p b) → ¬ Real Γ p (b + C L + 1)
  universal : ∀ {Γ p b body x}, .all body ∈ Γ → x ≤ p →
    (¬ Real (body x :: Γ) p b) → ¬ Real Γ p (b + 1)
  existential : ∀ {Γ p b body}, .some body ∈ Γ →
    (∀ x, ¬ Real (body x :: Γ) (max p x) b) → ¬ Real Γ p (b + 1)

variable {Q : Requests R} {L limit p b n : Nat} {Γ : List (Form R)}

namespace Interpretation

variable (I : Interpretation Q L limit)

theorem adjoin (r : R) (h : I.Real Γ p b) (enough : 2 * W L ≤ b) :
    I.Real (statement Q r :: Γ) p (b - W L) := by
  have overhead : C L + 1 ≤ W L := by
    have pos : 0 < 10 ^ 10 * (L + 1) ^ 5 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
    have := Nat.le_mul_of_pos_left (C L + 2) pos
    unfold W
    omega
  apply Classical.byContradiction
  intro no
  exact I.cut r no (I.simulation r (by omega)) (I.shorten h (by omega))

theorem instantiate {body : List Nat → Form R} (h : I.Real Γ p b)
    (f : block .all n body ∈ Γ) (enough : n ≤ b)
    {u : List Nat} (inputs : Fits p n u) :
    ∃ Δ, Γ ⊆ Δ ∧ body u ∈ Δ ∧ I.Real Δ p (b - n) := by
  induction u generalizing Γ b n body with
  | nil =>
    have eq : n = 0 := inputs.1.symm
    subst n
    exact ⟨Γ, fun _ h ↦ h, f, h⟩
  | cons x xs ih =>
    have eq : n = xs.length + 1 := inputs.1.symm
    subst n
    let next := block (R := R) .all xs.length (fun u ↦ body (x :: u))
    have step : I.Real (next :: Γ) p (b - 1) := by
      apply Classical.byContradiction
      intro no
      rw [block] at f
      exact I.universal f (inputs.2 x (by simp)) no (I.shorten h (by omega))
    have tail : Fits p xs.length xs :=
      ⟨rfl, fun y hy ↦ inputs.2 y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨Δ, sub, mem, real⟩ := ih (body := fun u ↦ body (x :: u)) step
      List.mem_cons_self (by omega) tail
    exact ⟨Δ, fun _ hx ↦ sub (List.mem_cons_of_mem _ hx), mem, I.shorten real (by omega)⟩

theorem answer {body : List Nat → Form R} (h : I.Real Γ p b)
    (f : block .some n body ∈ Γ) (enough : n ≤ b) :
    ∃ v Δ, v.length = n ∧ Γ ⊆ Δ ∧ body v ∈ Δ ∧ I.Real Δ (peak p v) (b - n) := by
  induction n generalizing Γ p b body with
  | zero => exact ⟨[], Γ, rfl, fun _ h ↦ h, f, h⟩
  | succ n ih =>
    let next (x) := block (R := R) .some n (fun v ↦ body (x :: v))
    have step : ∃ x, I.Real (next x :: Γ) (max p x) (b - 1) := by
      apply Classical.byContradiction
      intro no
      rw [block] at f
      exact I.existential (b := b - 1) f (fun x hx ↦ no ⟨x, hx⟩) (I.shorten h (by omega))
    obtain ⟨x, hx⟩ := step
    obtain ⟨v, Δ, len, sub, mem, real⟩ := ih (body := fun v ↦ body (x :: v)) hx
      List.mem_cons_self (by omega)
    exact ⟨x :: v, Δ, by simp [len], fun _ h ↦ sub (List.mem_cons_of_mem _ h), mem,
      I.shorten real (by omega)⟩

def Keeps (Q : Requests R) (Γ : List (Form R)) (history : List (Commitment R)) :=
  ∀ c ∈ history, c.form Q ∈ Γ

theorem terminal {history : List (Commitment R)} (h : I.Real Γ p b)
    (keep : Keeps Q Γ history) (enough : P L + L ≤ b) : Safe Q history p := by
  intro c hc z hz
  have := (I.arity c.request).2.2
  obtain ⟨_, _, mem, real⟩ := I.instantiate h (keep c hc) (by omega) hz
  exact I.correct real (by omega) mem

theorem play {history : List (Commitment R)} (h : I.Real Γ p b)
    (keep : Keeps Q Γ history) (enough : 2 * W L * n + P L + L ≤ b) :
    Win Q limit n history p := by
  induction n generalizing Γ history p b with
  | zero => exact I.terminal h keep (by omega)
  | succ n ih =>
    rw [Nat.mul_succ] at enough
    rw [Win]
    refine ⟨I.terminal h keep (by omega), ?_⟩
    intro r u inputs
    obtain ⟨ui, vi, _⟩ := I.arity r
    have cost := (costs L).2.2.1
    have openRequest := I.adjoin r h (by omega)
    unfold statement at openRequest
    obtain ⟨Δ, old, mem, real⟩ := I.instantiate openRequest List.mem_cons_self (by omega) inputs
    obtain ⟨v, E, len, sub, test, final⟩ := I.answer real mem (by omega)
    refine ⟨v, len, fun x hx ↦ Nat.lt_of_le_of_lt ((peak_le v).2 x hx) (I.small final), ?_⟩
    apply ih final _ (by omega)
    intro c hc
    rcases List.mem_cons.mp hc with eq | prev
    · subst c; exact test
    · exact sub (old (List.mem_cons_of_mem _ (keep c prev)))

end Interpretation

/-- Bridge to the local interpretation. An available fixed parameter can be
retained in an otherwise empty context on any chain of usable columns. -/
def Starts (T : Rows) (B : Col) (I : Interpretation Q L limit) : Prop :=
  ∀ (A : Nat → Col) n p, T.Chain (H L) A n → (∀ i, i ≤ n → T.Edge (H L) B (A i)) →
    T.Available (H L) B (A 0) p → I.Real [] p n

/-- Adaptive part of Theorem 1. In the projected table take limit = q(k) - 1.
The edge after insertion and the local proof interpretation are explicit inputs. -/
theorem adaptive {T : Rows} {B Y : Col} (r : Nat)
    (edge : T.Edge (edgeHeight (baseLength r)) B Y)
    (I : Interpretation Q (tower (height (baseLength r))) limit) (start : Starts T B I) :
    let L := tower (height (baseLength r))
    X L < limit ∧ Win Q limit (X L) [] (X L) := by
  intro L
  obtain ⟨A, _, _, chain, usable, available, _⟩ := game_chain r edge
  let tail (i : Nat) := A (X L + i + 1)
  have initial : I.Real [] (X L) (reserve L) := by
    apply start tail
    · intro i hi
      have e := chain (X L + i + 1) (Nat.succ_lt_succ (Nat.add_lt_add_left hi _))
      exact e
    · exact fun i hi ↦ usable (X L + i) (Nat.add_le_add_left hi _)
    · exact available _ (Nat.le_refl _)
  refine ⟨I.small initial, I.play initial ?_ ?_⟩
  · simp [Interpretation.Keeps]
  · unfold reserve L
    omega

end Consequences.Game
