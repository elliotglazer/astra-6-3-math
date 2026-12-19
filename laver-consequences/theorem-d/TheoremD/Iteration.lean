import TheoremD.Renew

/-! Two successor steps with the extra link for the final payment. -/

namespace TheoremD
open Q5Bounds FiniteTable Q5.Lower Q5.Lower.Hierarchy

variable {A : BinaryFamily} {m a b c k n p d t : Nat}

def ReadySeed (A : BinaryFamily) (m c p : Nat) :=
  Seed A m c (room p) ∧ Seed A m c (bill (max allowance p))

/-- After k renewals there is still one link available. -/
theorem inner (hm : PeriodAtLeast32 (A m)) (line : Lined A m 4 n b c)
    (base : theta A m 5 ≤ b) (space : Seed A m b (room p)) (fit : k < n) :
    ReadySeed A m c (fastEpsilon^[k] p) := by
  induction k generalizing n b p with
  | zero =>
    cases line with
    | nil => omega
    | cons e sig start stop lt tail =>
      have h := tail.endpoints
      have q : Link A m b _ e := ⟨sig, start, stop, base, h.1.trans_lt h.2⟩
      exact ⟨space.raise (lt.le.trans h.1), (q.pay hm space).raise h.1⟩
  | succ k ih =>
    cases line with
    | nil => omega
    | cons e sig start stop lt tail =>
      have h := tail.endpoints
      have q : Link A m b _ e := ⟨sig, start, stop, base, h.1.trans_lt h.2⟩
      rw [Function.iterate_succ_apply]
      exact ih tail (base.trans lt.le) (q.renew hm space) (by omega)

theorem outerStep (hm : PeriodAtLeast32 (A m)) {e}
    (e0 : act A m e 0 = 4) (e1 : act A m e 1 = b) (eb : act A m e b = c)
    (base : theta A m 5 ≤ b) (live : c < m) (space : Seed A m b (room p)) :
    ReadySeed A m c (first p) := by
  have positive : 1 ≤ room p := by unfold room; omega
  obtain ⟨x, g, cap⟩ := space
  obtain ⟨t, z, line, count, top⟩ := g.lowLine (j := room p - 1)
    (by unfold room; omega) (by omega)
  have size := g.index_le (i := room p - 1) (by omega)
  have le := (act_mono A m e (top.trans ((g.mono (by omega) le_rfl).trans cap.le))).trans_eq eb
  have im := line.map e (le.trans_lt live)
  rw [e0, e1] at im
  have h := inner hm im base (p := p) ⟨x, g, cap⟩ (k := p+1) (by unfold room at *; omega)
  exact ⟨h.1.raise le, h.2.raise le⟩

theorem outer (hm : PeriodAtLeast32 (A m)) (path : Path A m 4 n b c)
    (base : theta A m 5 ≤ b) (space : Seed A m b (room p)) (fit : k+1 ≤ n) :
    ReadySeed A m c (first^[k+1] p) := by
  induction k generalizing n b p with
  | zero =>
    cases path with
    | nil => omega
    | cons e e0 e1 eb _ tail =>
      have h := tail.endpoints
      have done := outerStep hm e0 e1 eb base (h.1.trans_lt h.2) space
      exact ⟨done.1.raise h.1, done.2.raise h.1⟩
  | succ k ih =>
    cases path with
    | nil => omega
    | cons e e0 e1 eb lt tail =>
      have h := tail.endpoints
      have done := outerStep hm e0 e1 eb base (h.1.trans_lt h.2) space
      rw [Function.iterate_succ_apply]
      exact ih tail (base.trans lt.le) done.1 (by omega)

/-- Double the list while tracking the part that starts after its first step. -/
theorem amplifyTail (all : Path A m 4 (k+1) a b) (tail : Path A m 4 k t b)
    (line : Lined A m a n b c) (root : 4 < a) :
    Path A m 4 ((k+1) * 2^n - 1) t c := by
  induction line generalizing k with
  | nil => simpa using tail
  | @cons i b x c e sig ea eb lt part ih =>
    have fix (j) (hj : j < a) := fixes_below_signature A m e j (sig ▸ hj)
    have cap := part.endpoints.1.trans_lt part.endpoints.2
    have im := all.transport (fix 0 (by omega)) (fix 1 (by omega)) (fix 4 root)
      (eb.trans_lt cap)
    rw [ea, eb] at im
    have twice : Path A m 4 (k + (k+1) + 1) a x := by
      rw [show k + (k+1) + 1 = k+1+(k+1) by omega]
      exact all.append im
    have done := ih twice (tail.append im)
    rw [Nat.pow_succ, Nat.mul_comm (2^i), ← Nat.mul_assoc,
      show (k+1) * 2 = k + (k+1) + 1 by omega]
    exact done

/-- The extra row W' in §8.3. -/
theorem outerRow (hm : PeriodAtLeast32 (A m)) :
    ∃ w, act A m w 0 = theta A m 5 ∧ act A m w 1 = theta A m 6 ∧
      act A m w (theta A m 5) < theta A m 7 := by
  let s := fanSeed A m hm
  let x := s.points.point
  have h := s.termData
  have K (i) (hi : i ≤ 5) := s.K_image i hi
  have a2 : act A m s.a (x 2) = x 4 :=
    (application_at A m _ _ (K 0 (by decide)) (K 0 (by decide))).trans (K 2 (by decide))
  have a3 : act A m s.a (x 3) = x 5 :=
    (application_at A m _ _ (K 1 (by decide)) (K 1 (by decide))).trans (K 3 (by decide))
  have a4 : act A m s.a (x 4) = x 6 :=
    (application_at A m _ _ (K 2 (by decide)) (K 2 (by decide))).trans (K 4 (by decide))
  have a5 : act A m s.a (x 5) = x 7 :=
    (application_at A m _ _ (K 3 (by decide)) (K 3 (by decide))).trans (K 5 (by decide))
  have c4 : act A m s.c (x 4) = x 5 := (application_at A m _ _ a2 h.b2).trans a3
  have c6 : act A m s.c (x 6) = x 7 := (application_at A m _ _ a4 h.b4).trans a5
  have fix (i) (hi : i < 4) : act A m s.c (x i) = x i :=
    fixes_below_signature A m s.c _ (by rw [h.c_signature]; exact s.points.strict hi (by decide))
  let D := (A m).mul s.c s.a
  have d2 : act A m D (x 2) = x 5 := (application_at A m _ _ (fix 2 (by decide)) a2).trans c4
  have d3 : act A m D (x 3) = x 6 := (application_at A m _ _ (fix 3 (by decide)) a3).trans h.c5
  have d5 : act A m D (x 5) = x 7 := (application_at A m _ _ c4 a4).trans c6
  have ds : signature m D = x 2 := by
    unfold D
    rw [signature_mul]
    change act A m s.c (signature m ((A m).mul s.K s.K)) = _
    rw [signature_mul, s.K_signature, K 0 (by decide)]
    exact fix 2 (by decide)
  have low (i) (hi : i < 2) : act A m D (x i) = x i :=
    fixes_below_signature A m D _ (by rw [ds]; exact s.points.strict hi (by decide))
  have d4 : act A m D (x 4) < x 7 :=
    (act_strict_below_cap A m D _ _
      (s.points.strict (i := 4) (j := 5) (by decide) (by decide))
      (d5.trans_lt (s.points.below (i := 7) (by decide)))).trans_eq d5
  exact ⟨(A m).mul D s.K,
    (application_at A m _ _ (low 0 (by decide)) (K 0 (by decide))).trans d2,
    (application_at A m _ _ (low 1 (by decide)) (K 1 (by decide))).trans d3,
    (application_at A m _ _ d2 (K 2 (by decide))).trans_lt d4⟩

end TheoremD
