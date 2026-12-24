import Consequences.Game

/-! # Conditional requests (Proposition 11)

A reply has a tag and L payload slots. Tag zero gives an ordinary reply, and
tag j+1 gives a counterexample to premise j. The unused slots contain zeros.
All tags are bounded by the starting maximum, so this coding preserves peaks.
-/

namespace Consequences.Game.Conditional

open Budget Rows

variable {R : Type}

structure Premises (R : Type) where
  count : R → Nat
  arity : R → Nat → Nat
  holds : R → Nat → List Nat → Prop

def code (L tag : Nat) (v : List Nat) := tag :: (v ++ List.replicate (L - v.length) 0)

def requests (Q : Requests R) (S : Premises R) (L : Nat) : Requests R where
  inputs := Q.inputs
  replies := fun _ ↦ L + 1
  tests := Q.tests
  matrix r u a z :=
    (∃ v, v.length = Q.replies r ∧ a = code L 0 v ∧ Q.matrix r u v z) ∨
    (∃ j w, j < S.count r ∧ w.length = S.arity r j ∧ a = code L (j + 1) w ∧ ¬ S.holds r j w)

variable {L limit p b n : Nat} {Q : Requests R} {S : Premises R}

theorem peak_code (v : List Nat) {tag : Nat} (h : tag ≤ p) :
    peak p (code L tag v) = peak p v := by
  have pad (m t : Nat) : (List.replicate t 0).foldl max m = m := by
    induction t with
    | zero => rfl
    | succ t ih => simp [List.replicate_succ, ih]
  simp [peak, code, List.foldl_append, pad, Nat.max_eq_left h]

abbrev Sign (R : Type) := R ⊕ (R × Nat)
abbrev Context (R : Type) := List (Form (Sign R))

def test (Q : Requests R) (r : R) (u v : List Nat) : Form (Sign R) :=
  block .all (Q.tests r) (.matrix (.inl r) u v)

def claim (Q : Requests R) (r : R) : Form (Sign R) :=
  block .all (Q.inputs r) (fun u ↦ block .some (Q.replies r) (test Q r u))

def counter (S : Premises R) (r : R) (j : Nat) : Form (Sign R) :=
  block .some (S.arity r j) (fun w ↦ .matrix (.inr (r, j)) [] w [])

/-- On a premise index the negative of the counterexample claim is the premise. -/
def Selected (Γ : Context R) (r : R) (m : Nat) :=
  ∀ j, j < m → Form.negative (.inr (r, j)) ∈ Γ

/-- Local rules. Only the simulation rule for the conclusion requires all the
positive premises. The other cut decides one premise at a time. -/
structure Local (Q : Requests R) (S : Premises R) (L limit : Nat) where
  Real : Context R → Nat → Nat → Prop
  arity : ∀ r, Q.inputs r ≤ L ∧ Q.replies r ≤ L ∧ Q.tests r ≤ L
  sizes : ∀ r, S.count r ≤ L ∧ ∀ j, j < S.count r → S.arity r j ≤ L
  small : ∀ {Γ p b}, Real Γ p b → p < limit
  shorten : ∀ {Γ p b a}, Real Γ p b → a ≤ b → Real Γ p a
  correct : ∀ {Γ p b r u v z}, Real Γ p b → P L ≤ b →
    .matrix (.inl r) u v z ∈ Γ → Q.matrix r u v z
  refute : ∀ {Γ p b r j w}, Real Γ p b → P L ≤ b →
    .matrix (.inr (r, j)) [] w [] ∈ Γ → j < S.count r → w.length = S.arity r j → ¬ S.holds r j w
  simulation : ∀ {Γ p b} r, Selected Γ r (S.count r) → W L ≤ b →
    ¬ Real (.negative (.inl r) :: Γ) p b
  cut : ∀ {Γ p b} r, (¬ Real (claim Q r :: Γ) p b) →
    (¬ Real (.negative (.inl r) :: Γ) p b) → ¬ Real Γ p (b + C L + 1)
  decideSign : ∀ {Γ p b} r j, j < S.count r → (¬ Real (counter S r j :: Γ) p b) →
    (¬ Real (.negative (.inr (r, j)) :: Γ) p b) → ¬ Real Γ p (b + C L + 1)
  universal : ∀ {Γ p b body x}, .all body ∈ Γ → x ≤ p →
    (¬ Real (body x :: Γ) p b) → ¬ Real Γ p (b + 1)
  existential : ∀ {Γ p b body}, .some body ∈ Γ →
    (∀ x, ¬ Real (body x :: Γ) (max p x) b) → ¬ Real Γ p (b + 1)

namespace Local

variable (I : Local Q S L limit) {Γ : Context R}

theorem instantiate {body : List Nat → Form (Sign R)} (h : I.Real Γ p b)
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
    let next := block (R := Sign R) .all xs.length (fun u ↦ body (x :: u))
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

theorem answer {body : List Nat → Form (Sign R)} (h : I.Real Γ p b)
    (f : block .some n body ∈ Γ) (enough : n ≤ b) :
    ∃ v Δ, v.length = n ∧ Γ ⊆ Δ ∧ body v ∈ Δ ∧ I.Real Δ (peak p v) (b - n) := by
  induction n generalizing Γ p b body with
  | zero => exact ⟨[], Γ, rfl, fun _ h ↦ h, f, h⟩
  | succ n ih =>
    let next (x) := block (R := Sign R) .some n (fun v ↦ body (x :: v))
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

theorem select (r : R) (h : I.Real Γ p b) (m : Nat) (size : m ≤ S.count r)
    (funds : m * (C L + 1) ≤ b) :
    ∃ Δ, Γ ⊆ Δ ∧ I.Real Δ p (b - m * (C L + 1)) ∧
      (Selected Δ r m ∨ ∃ j, j < m ∧ counter S r j ∈ Δ) := by
  induction m with
  | zero => exact ⟨Γ, fun _ h ↦ h, by simpa using h, .inl (by intro j hj; omega)⟩
  | succ m ih =>
    rw [Nat.succ_mul] at funds ⊢
    obtain ⟨Δ, sub, real, signs⟩ := ih (by omega) (by omega)
    rcases signs with all | ⟨j, lt, mem⟩
    · let a := b - (m * (C L + 1) + (C L + 1))
      by_cases neg : I.Real (counter S r m :: Δ) p a
      · exact ⟨_, fun _ h ↦ List.mem_cons_of_mem _ (sub h), neg,
          .inr ⟨m, by omega, List.mem_cons_self⟩⟩
      have pos : I.Real (.negative (.inr (r, m)) :: Δ) p a := by
        apply Classical.byContradiction
        intro no
        exact I.decideSign r m size neg no (I.shorten real (by unfold a; omega))
      refine ⟨_, fun _ h ↦ List.mem_cons_of_mem _ (sub h), pos, .inl ?_⟩
      intro j hj
      by_cases e : j = m
      · subst j
        exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (all j (by omega))
    · exact ⟨Δ, sub, I.shorten real (by omega), .inr ⟨j, by omega, mem⟩⟩

theorem signCost (L : Nat) : (L + 1) * (C L + 1) + 2 * L ≤ W L := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 3 ≤ 10 ^ 10)
    (Nat.pow_le_pow_right (by omega : 0 < L + 1) (by decide : 1 ≤ 5)))
    (by omega : C L + 1 ≤ C L + 2)
  rw [Nat.pow_one, Nat.mul_assoc 3] at h
  have := Nat.le_mul_of_pos_right (L + 1) (by omega : 0 < C L + 1)
  unfold W
  omega

/-- Retain universal evidence only in the ordinary branch. The negative branch
is already certified at the time the counterexample is produced. -/
def Held (Q : Requests R) (S : Premises R) (L : Nat) (Γ : Context R) (c : Commitment R) :=
  (∃ v, v.length = Q.replies c.request ∧ c.reply = code L 0 v ∧
    test Q c.request c.input v ∈ Γ) ∨
  (∃ j w, j < S.count c.request ∧ w.length = S.arity c.request j ∧
    c.reply = code L (j + 1) w ∧ ¬ S.holds c.request j w)

theorem terminal {history : List (Commitment R)} (h : I.Real Γ p b)
    (keep : ∀ c ∈ history, Held Q S L Γ c) (enough : P L + L ≤ b) :
    Safe (requests Q S L) history p := by
  intro c hc z hz
  rcases keep c hc with ⟨v, len, eq, t⟩ | neg
  · have := (I.arity c.request).2.2
    obtain ⟨_, _, mem, real⟩ := I.instantiate h t (by omega) hz
    exact .inl ⟨v, len, eq, I.correct real (by omega) mem⟩
  exact .inr neg

theorem move (r : R) (u : List Nat) (inputs : Fits p (Q.inputs r) u)
    (h : I.Real Γ p b) (enough : 4 * W L ≤ b) (large : L ≤ p) :
    ∃ a Δ, a.length = L + 1 ∧ Γ ⊆ Δ ∧ Held Q S L Δ ⟨r, u, a⟩ ∧
      I.Real Δ (peak p a) (b - 2 * W L) := by
  obtain ⟨ui, vi, _⟩ := I.arity r
  obtain ⟨le, ar⟩ := I.sizes r
  have sign := Nat.mul_le_mul_right (C L + 1) le
  have cost := signCost L
  rw [Nat.succ_mul] at cost
  obtain ⟨Δ, sub, real, signs⟩ := I.select r h _ (Nat.le_refl _) (by omega)
  have len (v : List Nat) (tag : Nat) (hv : v.length ≤ L) : (code L tag v).length = L + 1 := by
    simp [code, Nat.add_sub_of_le hv]
  rcases signs with all | ⟨j, hj, mem⟩
  · have openReq : I.Real (claim Q r :: Δ) p (b - S.count r * (C L + 1) - W L) := by
      apply Classical.byContradiction
      intro no
      exact I.cut r no (I.simulation r all (by omega)) (I.shorten real (by omega))
    unfold claim at openReq
    obtain ⟨E, old, mem, er⟩ := I.instantiate openReq List.mem_cons_self (by omega) inputs
    obtain ⟨v, F, vl, prev, t, fr⟩ := I.answer er mem (by omega)
    refine ⟨code L 0 v, F, len _ _ (by omega),
      fun _ h ↦ prev (old (List.mem_cons_of_mem _ (sub h))), .inl ⟨v, vl, rfl, t⟩, ?_⟩
    rw [peak_code v (Nat.zero_le _)]
    exact I.shorten fr (by omega)
  · have := ar j hj
    have := (costs L).2.1
    obtain ⟨w, E, wl, old, m, er⟩ := I.answer real mem (by omega)
    refine ⟨code L (j + 1) w, E, len _ _ (by omega), fun _ h ↦ old (sub h),
      .inr ⟨j, w, hj, wl, rfl, I.refute er (by omega) m hj wl⟩, ?_⟩
    rw [peak_code w (by omega : j + 1 ≤ p)]
    exact I.shorten er (by omega)

theorem play {history : List (Commitment R)} (h : I.Real Γ p b)
    (keep : ∀ c ∈ history, Held Q S L Γ c)
    (enough : 2 * W L * n + 2 * W L + P L + L ≤ b) (large : L ≤ p) :
    Win (requests Q S L) limit n history p := by
  induction n generalizing Γ history p b with
  | zero => exact I.terminal h keep (by omega)
  | succ n ih =>
    rw [Nat.mul_succ] at enough
    rw [Win]
    refine ⟨I.terminal h keep (by omega), ?_⟩
    intro r u inputs
    obtain ⟨a, Δ, len, sub, held, real⟩ := I.move r u inputs h (by omega) large
    refine ⟨a, len, fun x hx ↦ Nat.lt_of_le_of_lt ((peak_le a).2 x hx) (I.small real), ?_⟩
    apply ih real _ (by omega) (Nat.le_trans large (peak_le a).1)
    intro c hc
    rcases List.mem_cons.mp hc with eq | prev
    · subst c
      exact held
    rcases keep c prev with ⟨v, vl, eq, t⟩ | neg
    · exact .inl ⟨v, vl, eq, sub t⟩
    exact .inr neg

end Local

def Starts (T : Rows) (B : Col) (I : Local Q S L limit) : Prop :=
  ∀ (A : Nat → Col) n p, T.Chain (H L) A n → (∀ i, i ≤ n → T.Edge (H L) B (A i)) →
    T.Available (H L) B (A 0) p → I.Real [] p n

theorem adaptive {T : Rows} {B Y : Col} (r : Nat)
    (edge : T.Edge (edgeHeight (baseLength r)) B Y)
    (I : Local Q S (tower (height (baseLength r))) limit) (start : Starts T B I) :
    let L := tower (height (baseLength r))
    X L < limit ∧ Win (requests Q S L) limit (X L) [] (X L) := by
  intro L
  obtain ⟨A, _, _, chain, usable, available, _⟩ := game_chain r edge
  let tail (i : Nat) := A (X L + i + 1)
  have initial : I.Real [] (X L) (reserve L) := by
    apply start tail
    · intro i hi
      exact chain (X L + i + 1) (Nat.succ_lt_succ (Nat.add_lt_add_left hi _))
    · exact fun i hi ↦ usable (X L + i) (Nat.add_le_add_left hi _)
    · exact available _ (Nat.le_refl _)
  refine ⟨I.small initial, I.play initial (by simp) ?_ ?_⟩
  · unfold reserve L
    omega
  · change L ≤ X L
    have pos : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) (tower_gt _)
    have h := Nat.le_mul_of_pos_right L pos
    rw [← Nat.pow_two] at h
    exact Nat.le_trans h (Nat.le_of_lt Nat.lt_two_pow_self)

end Consequences.Game.Conditional
