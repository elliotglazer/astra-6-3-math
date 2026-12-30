import Consequences.Rows

/-! # Combining square scales and constructing the long line in Proposition 6 -/

namespace Consequences.Rows

open Lines

variable {T : Rows} {r : Nat}

/-- Inputs used from the initial orbit and Hu's translation and square-scaling
lemmas. The parameter r selects the largest desired scale, 4^r. -/
structure Orbit (T : Rows) (r : Nat) where
  j : T.Row
  crit : T.crit j = 0
  zero : T.act j 0 = 1
  one : T.act j 1 = 2
  two : T.act j 2 = 4
  top : T.act j (4 ^ r * 4) < T.cap
  shift : ∀ i, i < 4 ^ r * 4 → ∃ D, T.act D 0 = i ∧ T.act D 1 = i + 1
  square : ∀ i, let E := 4 ^ (2 ^ i)
                E ≤ 4 ^ r → E * E < T.cap → ∃ D, T.crit D = 1 ∧ ∀ x, x ≤ E → T.act D x = E * x

theorem distance (a : T.Row) (n : Nat) (h : T.act a n < T.cap) :
    T.act a 0 + n ≤ T.act a n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have lt := T.strict a _ _ (Nat.lt_succ_self n) h
    exact Nat.lt_of_le_of_lt (ih (Nat.lt_trans lt h)) lt

namespace Orbit

variable (O : Orbit T r)

theorem active {x : Nat} (le : x ≤ 4 ^ r * 4) : T.act O.j x < T.cap :=
  below O.j le O.top

theorem increasing {x y : Nat} (lt : x < y) (le : y ≤ 4 ^ r * 4) :
    T.act O.j x < T.act O.j y := T.strict O.j _ _ lt (O.active le)

/-- A translated row forces the distance between consecutive orbit values. -/
theorem double {i : Nat} (hi : i < 4 ^ r * 4) :
    T.act O.j i + T.act O.j i ≤ T.act O.j (i + 1) := by
  obtain ⟨D, d0, d1⟩ := O.shift i hi
  let Y := T.app O.j D
  have y0 : T.act Y 0 = 0 := by
    apply T.fix
    unfold Y
    rw [T.critical]
    by_cases e : T.crit D = 0
    · rw [e, O.zero]; decide
    by_cases h : T.act O.j (T.crit D) < T.cap
    · have := T.strict O.j 0 _ (Nat.pos_of_ne_zero e) h
      rw [O.zero] at this
      omega
    · have := O.top
      omega
  have y1 : T.act Y 1 = T.act O.j i := by
    have h := T.transport O.j D 0
    rwa [O.zero, d0] at h
  have y2 : T.act Y 2 = T.act O.j (i + 1) := by
    have h := T.transport O.j D 1
    rwa [O.one, d1] at h
  have u0 := T.transport Y O.j 0
  rw [y0, O.zero, y1] at u0
  have ui := T.transport Y O.j 1
  rw [y1, O.one, y2] at ui
  have h := distance (T.app Y O.j) (T.act O.j i) (by rw [ui]; exact O.active hi)
  rwa [u0, ui] at h

theorem exponential {i : Nat} (hi : i ≤ 4 ^ r * 4) : 2 ^ i ≤ T.act O.j i := by
  induction i with
  | zero => simp [O.zero]
  | succ i ih =>
    have := O.double (i := i) hi
    have := ih (by omega)
    rw [Nat.pow_succ]
    omega

include O in
theorem room {E : Nat} (le : E ≤ 4 ^ r) : E * E < T.cap := by
  have lt : E ≤ 2 ^ E := Nat.le_of_lt Nat.lt_two_pow_self
  have h := Nat.mul_le_mul lt lt
  rw [← Nat.pow_add] at h
  have l := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : E + E ≤ 4 ^ r * 4)
  exact Nat.lt_of_le_of_lt (Nat.le_trans h (Nat.le_trans l (O.exponential (Nat.le_refl _)))) O.top

/-- W fixes 0 and 1 and scales the first five entries of the orbit. -/
structure Scales (O : Orbit T r) (W : T.Row) (N : Nat) : Prop where
  fix0 : T.act W 0 = 0
  fix1 : T.act W 1 = 1
  scale : ∀ t, t ≤ 4 → T.act W (T.act O.j t) = T.act O.j (N * t)

/-- Remove the highest set bit of a. The remaining product times four fits in
the next square scale because the remaining exponent is strictly smaller. -/
theorem scales (a : Nat) (le : a ≤ r) : ∃ W, O.Scales W (4 ^ a) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases z : a = 0
    · subst a
      exact ⟨T.unit, T.identity _, T.identity _, fun t _ ↦ by simp [T.identity]⟩
    let b := 2 ^ a.log2
    have left : b ≤ a := Nat.log2_self_le z
    have right : a < b * 2 := by
      unfold b
      rw [← Nat.pow_succ]
      exact (Nat.log2_lt z).mp (Nat.lt_succ_self _)
    obtain ⟨W, hw⟩ := ih (a - b) (by omega) (by omega)
    have fits : 4 ^ b ≤ 4 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨D, dc, scale⟩ := O.square a.log2 fits (O.room fits)
    let V := T.app O.j D
    have cv : T.crit V = 2 := by unfold V; rw [T.critical, dc, O.one]
    refine ⟨T.comp V W, ?_, ?_, ?_⟩
    · rw [T.compose, hw.fix0, T.fix V 0 (by omega)]
    · rw [T.compose, hw.fix1, T.fix V 1 (by omega)]
    · intro t ht
      have small : 4 ^ (a - b) * t ≤ 4 ^ b := by
        apply Nat.le_trans (Nat.mul_le_mul_left _ ht)
        rw [← Nat.pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      unfold V
      rw [T.compose, hw.scale _ ht, T.transport, scale _ small]
      change T.act O.j (4 ^ b * (4 ^ (a - b) * t)) = _
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le left]

variable {O} {W : T.Row} {N : Nat}

theorem Scales.chain (w : O.Scales W N) :
    let K := T.act (T.app W O.j)
    K 0 = 1 ∧ K 1 = T.act O.j N ∧ K (T.act O.j N) = T.act O.j (N * 2) ∧
      K (T.act O.j (N * 2)) = T.act O.j (N * 4) := by
  have s1 := w.scale 1 (by decide)
  rw [Nat.mul_one] at s1
  have s2 := w.scale 2 (by decide)
  have h0 := T.transport W O.j 0
  rw [w.fix0, O.zero, w.fix1] at h0
  have h1 := T.transport W O.j 1
  rw [w.fix1, s1] at h1
  have h2 := T.transport W O.j (T.act O.j 1)
  rw [s1, O.one, s2] at h2
  have h4 := T.transport W O.j (T.act O.j 2)
  rw [s2, O.two, w.scale 4 (by decide)] at h4
  exact ⟨h0, h1, h2, h4⟩

theorem Scales.four_eq (w : O.Scales W N) : T.act W 4 = T.act O.j (N * 2) := by
  have h := w.scale 2 (by decide)
  rwa [O.two] at h

variable (O)

theorem increasing_pair (pos : 0 < N) (le : N ≤ 4 ^ r) :
    1 < T.act O.j N ∧ T.act O.j N < T.act O.j (N * 2) ∧ T.act O.j (N * 4) < T.cap := by
  have lo := O.increasing pos (by omega)
  rw [O.zero] at lo
  exact ⟨lo, O.increasing (by omega) (by omega), O.active (by omega)⟩

def length : Nat → Nat
  | 0 => 1
  | i + 1 => grow (length i)

/-- Lemma 5 for every permitted power of four, with the exact recursive length. -/
theorem scaled_line (i : Nat) (le : i ≤ r) :
    Path (T.Step 0) 1 (T.act O.j (4 ^ i)) (length i) := by
  induction i with
  | zero =>
    have pos : 0 < 4 ^ r := Nat.pow_pos (by decide)
    have hi := O.active (x := 1) (by omega)
    rw [O.one] at hi
    rw [Nat.pow_zero, O.one, length]
    exact .snoc .nil ⟨by decide, by decide, hi, O.j, O.crit, O.zero, O.one⟩
  | succ i ih =>
    obtain ⟨W, w⟩ := O.scales i (by omega)
    obtain ⟨h0, h1, h2, h4⟩ := w.chain
    obtain ⟨lo, lt, top⟩ := O.increasing_pair (N := 4 ^ i) (Nat.pow_pos (by decide))
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.pow_succ, length]
    exact four (ih (by omega)) (T.app W O.j) h0 h1 h2 h4 lo lt top

end Orbit

/-- Exactly the part of configuration (5) used before insertion. -/
structure Low (T : Rows) (j : T.Row) where
  a : Nat
  b : Nat
  c : Nat
  u : Nat
  rho : Nat
  ab : a < b
  bc : b < c
  cu : c < u
  ur : u < rho
  high : rho < T.act j 4
  j13 : T.Row
  g : T.Row
  h : T.Row
  k : T.Row
  first : T.act j13 0 = 1 ∧ T.act j13 1 = 4 ∧ T.act j13 4 = a
  second : T.act g 0 = 1 ∧ T.act g 1 = a ∧ T.act g a = b
  image : T.act h 0 = a ∧ T.act h 1 = b ∧ T.act h a = c
  last : T.act k 0 = a ∧ T.act k a = u ∧ T.act k c = rho

def baseLength (r : Nat) := f (f (Orbit.length r))

/-- Proposition 6. The final line has precisely the length remaining after deleting
the first n steps. All upper endpoint comparisons are strict even with a finite cap. -/
theorem proposition6 (O : Orbit T r) (L : Low T O.j) :
    ∃ W, O.Scales W (4 ^ r) ∧ T.act W L.a < T.act W L.u ∧
      T.act W L.rho < T.act O.j (4 ^ r * 4) ∧ T.act O.j (4 ^ r * 4) < T.cap ∧
      Path (T.Step (T.act W L.a)) (T.act W L.u) (T.act W L.rho)
        (grow (baseLength r) - baseLength r) := by
  obtain ⟨W, w⟩ := O.scales r (Nat.le_refl _)
  have top : T.act W (T.act O.j 4) < T.cap := by rw [w.scale 4 (by decide)]; exact O.top
  have rho := T.strict W _ _ L.high top
  rw [w.scale 4 (by decide)] at rho
  have rc := Nat.lt_trans rho O.top
  have uc := below W (Nat.le_of_lt L.ur) rc
  have cc := below W (Nat.le_of_lt L.cu) uc
  have bc := below W (Nat.le_of_lt L.bc) cc
  have ac := below W (Nat.le_of_lt L.ab) bc
  have au := T.strict W _ _ (Nat.lt_trans L.ab (Nat.lt_trans L.bc L.cu)) uc
  refine ⟨W, w, au, rho, O.top, ?_⟩
  have four : 4 ≤ 4 ^ r * 4 := by
    have pos : 0 < 4 ^ r := Nat.pow_pos (by decide)
    omega
  have orig := Nat.lt_trans L.high (O.active four)
  have small := Nat.lt_trans L.ab (Nat.lt_trans L.bc (Nat.lt_trans L.cu (Nat.lt_trans L.ur orig)))
  have low : 4 < L.a := by
    have lt := T.strict L.j13 1 4 (by decide) (by rw [L.first.2.2]; exact small)
    rwa [L.first.2.1, L.first.2.2] at lt
  have a0 := O.scaled_line r (Nat.le_refl _)
  obtain ⟨lo, lt, _⟩ := O.increasing_pair (N := 4 ^ r) (Nat.pow_pos (by decide)) (Nat.le_refl _)
  obtain ⟨h0, h1, h2, _⟩ := w.chain
  have first : T.Action (T.act O.j (4 ^ r)) (T.act W 4) := by
    rw [w.four_eq]
    exact ⟨lo, lt, O.active (by omega), T.app W O.j, h0, h1, h2⟩
  have a1 := extend a0 first
  have j13 : T.Action 4 L.a := ⟨by decide, low, small, L.j13, L.first⟩
  have a2 : Path (T.Step 0) 1 (T.act W L.a) (baseLength r) :=
    extend a1 (moveAction W w.fix0 w.fix1 j13 ac)
  have lift (P : T.Row) (x y z : Nat)
      (e : T.act P 0 = x ∧ T.act P 1 = y ∧ T.act P L.a = z) :
      let F := T.act (T.app W P)
      F 0 = T.act W x ∧ F 1 = T.act W y ∧ F (T.act W L.a) = T.act W z := by
    have u := T.transport W P 0
    have v := T.transport W P 1
    rw [w.fix0, e.1] at u
    rw [w.fix1, e.2.1] at v
    exact ⟨u, v, by rw [T.transport, e.2.2]⟩
  obtain ⟨p0, p1, pa⟩ := lift L.h _ _ _ L.image
  have img := movePath (T.app W L.h) a2 (by rw [pa]; exact cc)
  rw [p0, p1, pa] at img
  obtain ⟨q0, q1, qa⟩ := lift L.g _ _ _ L.second
  rw [w.fix1] at q0
  have alo := Nat.lt_trans (Nat.lt_trans first.1 first.2.1) (T.strict W _ _ low ac)
  have act : T.Action (T.act W L.a) (T.act W L.b) :=
    ⟨alo, T.strict W _ _ L.ab bc, bc, T.app W L.g, q0, q1, qa⟩
  obtain ⟨s, tail, len⟩ := iterated T.rules alo a2 act img
  have k0 := T.transport W L.k 0
  rw [w.fix0, L.last.1] at k0
  have res := movePath (T.app W L.k) tail (by rw [T.transport, L.last.2.2]; exact rc)
  rw [k0, T.transport, L.last.2.1, T.transport, L.last.2.2] at res
  unfold grow
  rw [← len, Nat.add_sub_cancel_left]
  exact res

end Consequences.Rows
