import Q5Bounds.Q5.Lower.Cantor
import Q5Bounds.Q5.Lower.AtlasEntrance
import Q5Bounds.Q5.Lower.Lift

/-! Paths of actions, independently of the signatures of their owners.
The cases r = 1 and r = 4 produce the initial line and the outer iteration. -/

namespace TheoremD
open Q5Bounds FiniteTable Q5.Lower

variable {A : BinaryFamily} {m r a b c n t : Nat}

inductive Path (A : BinaryFamily) (m r : Nat) : Nat → Nat → Nat → Prop where
  | nil {a : Nat} : a < m → Path A m r 0 a a
  | cons {n a b c : Nat} (e : Nat) : act A m e 0 = r → act A m e 1 = a → act A m e a = b →
      a < b → Path A m r n b c → Path A m r (n+1) a c

namespace Path

theorem append (p : Path A m r n a b) (q : Path A m r t b c) :
    Path A m r (n+t) a c := by
  induction p with
  | nil => simpa using q
  | cons e h k l lt _ ih =>
    simpa only [Nat.succ_add] using cons e h k l lt (ih q)

theorem endpoints (path : Path A m r n a b) : a ≤ b ∧ b < m := by
  induction path with
  | nil h => exact ⟨le_rfl,h⟩
  | cons _ _ _ _ lt _ ih => exact ⟨lt.le.trans ih.1, ih.2⟩

theorem transport (p : Path A m r n a b) {e : Nat}
    (h0 : act A m e 0 = 0) (h1 : act A m e 1 = 1) (hr : act A m e r = r)
    (cap : act A m e b < m) : Path A m r n (act A m e a) (act A m e b) := by
  induction p with
  | nil => exact .nil cap
  | @cons n a b c u u0 u1 ua lt tail ih =>
    exact .cons ((A m).mul e u) ((application_at A m e u h0 u0).trans hr)
      (application_at A m e u h1 u1) (application_at A m e u rfl ua)
      (act_strict_below_cap A m e _ _ lt ((act_mono A m e tail.endpoints.1).trans_lt cap))
      (ih cap)

/-- Each link of the upper line doubles the current path, keeping the prefix. -/
theorem amplify (p : Path A m r t a b) (line : Lined A m a n b c)
    (one : 1 < a) (root : r < a) : Path A m r (t * 2^n) a c := by
  induction line generalizing t with
  | nil => simpa using p
  | @cons k b d c e sig ea eb _ tail ih =>
    have fix (i) (hi : i < a) := fixes_below_signature A m e i (sig ▸ hi)
    have cap := tail.endpoints.1.trans_lt tail.endpoints.2
    have im := p.transport (fix 0 (by omega)) (fix 1 one) (fix r root)
      (eb.trans_lt cap)
    rw [ea, eb] at im
    rw [Nat.pow_succ, Nat.mul_comm (2^k), ← Nat.mul_assoc, Nat.mul_two]
    exact ih (p.append im)

end Path

def grow (t : Nat) := t * 2^t
def block (t : Nat) := grow^[2^t] t

theorem usePath (p : Path A m 1 n a b) (line : Lined A m 0 t 1 a) :
    Lined A m 0 (grow^[n] t) 1 b := by
  induction p generalizing t with
  | nil => exact line
  | cons e e0 e1 ea lt tail ih =>
    have cap : ∀ {i j k}, Path A m 1 k i j → i < m := by
      intro i j k q
      induction q with
      | nil h => exact h
      | cons _ _ _ _ h _ h' => exact h.trans h'
    have upper := line.map e (ea.trans_lt (cap tail))
    rw [e0, e1, ea] at upper
    rw [Function.iterate_succ_apply]
    exact ih (line.multiply upper (by decide))

theorem growAlong {u e} (line : Lined A m 0 t 1 a)
    (e0 : act A m e 0 = 1) (e1 : act A m e 1 = a) (ea : act A m e a = b)
    (ha : 1 < a) (ab : a < b) (high : Lined A m a u b c) :
    Lined A m 0 (grow^[2^u] t) 1 c := by
  have single : Path A m 1 1 a b :=
    .cons e e0 e1 ea ab (.nil (high.endpoints.1.trans_lt high.endpoints.2))
  have steps := single.amplify high ha ha
  rw [Nat.one_mul] at steps
  exact usePath steps line

theorem two (hm : PeriodAtLeast32 (A m)) : Lined A m 0 2 1 4 := by
  have h := liftRows hm
  have sig (i : Nat) (odd : i % 2 = 1) : signature m i = 0 := by
    by_contra ne
    have h1 := (le_signature m i 1 (by have := h.large; omega)).mp (by omega)
    omega
  exact .cons 1 (sig 1 rfl) h.j0 h.j1 (by decide)
    (.cons 3 (sig 3 rfl) h.a30 h.a32 (by decide)
      (.nil (by have := h.large; omega)))

theorem j13 (hm : PeriodAtLeast32 (A m)) : act A m 13 1 = 4 :=
  act_from_low A m 13 1 496 4 (liftRows hm).large
    (LowProducts.v13_2 (A 9)) (by decide) (by decide)

theorem eight (hm : PeriodAtLeast32 (A m)) : Lined A m 0 8 1 (theta A m 4) := by
  have h := liftRows hm
  have cap : act A m 13 4 < m := h.a134.trans_lt
    ((fanSeed A m hm).points.below (i := 4) (by decide))
  have upper := (two hm).map 13 cap
  rw [h.a130, j13 hm, h.a134] at upper
  exact (two hm).multiply upper (by decide)

theorem initial (hm : PeriodAtLeast32 (A m)) :
    Lined A m 0 (grow^[4] 2) 1 (theta A m 5) := by
  let s := fanSeed A m hm
  have h := s.termData
  let u := (A m).mul s.b s.K
  have fix (i) (hi : i < 2) : act A m s.b i = i :=
    fixes_below_signature A m s.b i (by rw [h.b_signature]; exact hi)
  have u0 : act A m u 0 = 4 :=
    (application_at A m _ _ (fix 0 (by decide)) (s.K_image 0 (by decide))).trans h.b2
  have u1 : act A m u 1 = theta A m 4 :=
    (application_at A m _ _ (fix 1 (by decide)) (s.K_image 1 (by decide))).trans h.b3
  have u4 : act A m u 4 = theta A m 5 :=
    (application_at A m _ _ h.b2 (s.K_image 2 (by decide))).trans h.b4
  have upper := (two hm).map u (u4.trans_lt (s.points.below (i := 5) (by decide)))
  rw [u0,u1,u4] at upper
  have l := liftRows hm
  rw [show (4 : Nat) = 2^2 by decide]
  exact growAlong (u := 2) (t := 2) (a := 4) (b := theta A m 4)
    (two hm) l.a130 (j13 hm) l.a134 (by decide)
    (s.points.strict (i := 3) (j := 4) (by decide) (by decide)) upper

end TheoremD
