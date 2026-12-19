import Consequences.Basic

/-!
# From row laws to amplification

The point action is totalized on natural numbers by fixing numbers above the cap.
Rows remain distinct from their actions. The only use of strict increase is where
the larger output is known to be below the cap.
-/

namespace Consequences

open Lines

structure Rows where
  Row : Type
  cap : Nat
  act : Row → Nat → Nat
  crit : Row → Nat
  app : Row → Row → Row
  unit : Row
  comp : Row → Row → Row
  identity : ∀ x, act unit x = x
  compose : ∀ r s x, act (comp r s) x = act r (act s x)
  transport : ∀ r s x, act (app r s) (act r x) = act r (act s x)
  critical : ∀ r s, crit (app r s) = act r (crit s)
  fix : ∀ r x, x < crit r → act r x = x
  mono : ∀ r x y, x ≤ y → act r x ≤ act r y
  strict : ∀ r x y, x < y → act r y < cap → act r x < act r y

namespace Rows

variable (T : Rows)

def Step (p x y : Nat) : Prop :=
  p < x ∧ x < y ∧ y < T.cap ∧
    ∃ r, T.crit r = p ∧ T.act r p = x ∧ T.act r x = y

def Action (x y : Nat) : Prop :=
  1 < x ∧ x < y ∧ y < T.cap ∧
    ∃ r, T.act r 0 = 1 ∧ T.act r 1 = x ∧ T.act r x = y

variable {T} {p x y z d : Nat}

theorem below (r : T.Row) {a b : Nat} (le : a ≤ b) (h : T.act r b < T.cap) :
    T.act r a < T.cap := by
  by_cases e : a = b
  · exact e.symm ▸ h
  exact Nat.lt_trans (T.strict r a b (Nat.lt_of_le_of_ne le e) h) h

theorem move (r : T.Row) (s : T.Step p x y) (h : T.act r y < T.cap) :
    T.Step (T.act r p) (T.act r x) (T.act r y) := by
  obtain ⟨px, xy, _, a, hp, hx, hy⟩ := s
  refine ⟨T.strict r _ _ px (below r (Nat.le_of_lt xy) h), T.strict r _ _ xy h,
    h, T.app r a, ?_, ?_, ?_⟩
  · rw [T.critical, hp]
  · rw [T.transport, hx]
  · rw [T.transport, hy]

theorem moveAction (r : T.Row) (fix0 : T.act r 0 = 0) (fix1 : T.act r 1 = 1)
    (s : T.Action x y) (h : T.act r y < T.cap) : T.Action (T.act r x) (T.act r y) := by
  obtain ⟨lo, xy, _, a, ha, hb, hc⟩ := s
  have lt := T.strict r _ _ lo (below r (Nat.le_of_lt xy) h)
  rw [fix1] at lt
  refine ⟨lt, T.strict r _ _ xy h, h, T.app r a, ?_, ?_, ?_⟩
  · exact (congrArg (T.act (T.app r a)) fix0.symm).trans (by rw [T.transport, ha, fix1])
  · exact (congrArg (T.act (T.app r a)) fix1.symm).trans (by rw [T.transport, hb])
  · rw [T.transport, hc]

theorem movePath (r : T.Row) (a : Path (T.Step p) x y d) (h : T.act r y < T.cap) :
    Path (T.Step (T.act r p)) (T.act r x) (T.act r y) d :=
  a.transport (fun _ _ s ↦ s.2.1) (T.act r) (fun _ _ s le ↦ move r s (below r le h))

/-- Discharge all three local transport hypotheses in the original Lines proof. -/
theorem rules (T : Rows) : Rules T.Step T.Action where
  inc _ _ _ s := s.2.1
  forward _ _ s := s.2.1
  image := by
    rintro i j ⟨_, _, h, r, h0, h1, hi⟩
    refine ⟨T.act r, h1, hi, fun u v s le ↦ ?_⟩
    have e := move r s (below r le (hi.symm ▸ h))
    rwa [h0] at e
  copyLine := by
    rintro i j ⟨_, _, h, r, hc, h1, hi⟩
    refine ⟨T.act r, h1, hi, fun u v s le ↦ ?_⟩
    have e := move r s (below r le (hi.symm ▸ h))
    rwa [T.fix r 0 (by omega)] at e
  copyAction := by
    rintro p i j hp ⟨_, _, h, r, hc, h1, hi⟩
    exact ⟨T.act r, h1, hi, fun u v s le ↦ moveAction r (T.fix r 0 (by omega))
      (T.fix r 1 (by omega)) s (below r le (hi.symm ▸ h))⟩

theorem extend (a : Path (T.Step 0) 1 x d) (s : T.Action x y) :
    Path (T.Step 0) 1 y (f d) := by
  obtain ⟨_, tail, eq⟩ := amplify T.rules a s
  exact eq ▸ a.append tail

def grow (d : Nat) := endpoint f d (2 ^ d)

/-- Lemma 4(3). Two transports by the same row produce the second line. -/
theorem four (a : Path (T.Step 0) 1 x d) (r : T.Row)
    (a0 : T.act r 0 = 1) (a1 : T.act r 1 = x) (ax : T.act r x = y)
    (ay : T.act r y = z) (lo : 1 < x) (xy : x < y) (hz : z < T.cap) :
    Path (T.Step 0) 1 z (grow d) := by
  have hy : y < T.cap := Nat.lt_trans (by
    have h := T.strict r _ _ xy (ay.symm ▸ hz)
    rwa [ax, ay] at h) hz
  have b := movePath (T.comp r r) a (by rw [T.compose, ax, ay]; exact hz)
  simp only [T.compose, a0, a1, ax, ay] at b
  obtain ⟨_, tail, len⟩ := iterated T.rules lo a ⟨lo, xy, hy, r, a0, a1, ax⟩ b
  unfold grow
  exact len ▸ a.append tail

end Rows
end Consequences
