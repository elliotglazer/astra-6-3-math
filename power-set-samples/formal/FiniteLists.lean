import Rules

/-! Finite samples satisfying (i), and (a) for nonempty faces, at every finite
depth. The samples are initial segments of `Nat`. The two halves of the papers'
label set, the empty face and clause (b) are omitted, so this example says
nothing about the strength of the schemes. -/

open Classical

namespace Samples.FiniteLists
open Tables

/-- Digits of `t` other than its leading one. Every finite set occurs
arbitrarily late as a row. -/
def Row (t x : Nat) : Prop := t.testBit x = true ∧ ∃ y, x < y ∧ t.testBit y = true

theorem Row.lt {t x : Nat} (h : Row t x) : x < t :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h.1)

theorem exists_row (A : Nat → Prop) (n : Nat) (h : ∀ x, A x → x ≤ n) :
    ∃ t, n < t ∧ ∀ x, Row t x ↔ A x := by
  obtain ⟨s, hs⟩ := exists_bits A (n+1)
  have bits : ∀ x, (s ||| 2^(n+1)).testBit x = true ↔ (x < n+1 ∧ A x) ∨ n+1 = x := by
    intro x; rw [Nat.testBit_or, Bool.or_eq_true, hs, Nat.testBit_two_pow]; simp
  have top := (bits (n+1)).2 (.inr rfl)
  refine ⟨s ||| 2^(n+1), Nat.lt_trans (Nat.lt_succ_self n)
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit top)), fun x => ?_⟩
  constructor
  · rintro ⟨a, y, l, b⟩
    rcases (bits x).1 a with a | a
    · exact a.2
    · rcases (bits y).1 b with b | b <;> omega
  · intro a
    have := h x a
    exact ⟨(bits x).2 (.inl ⟨by omega, a⟩), n+1, by omega, top⟩

noncomputable def nbit (p : Prop) : Nat := if p then 1 else 0
theorem nbit_cases (p : Prop) : (p ∧ nbit p = 1) ∨ (¬p ∧ nbit p = 0) := by
  by_cases h : p
  · exact .inl ⟨h, ite_eq_left h⟩
  · exact .inr ⟨h, ite_eq_right h⟩
theorem nbit_inj {p q : Prop} (h : nbit p = nbit q) : p ↔ q := by
  rcases nbit_cases p with ⟨a, e⟩ | ⟨a, e⟩ <;> rcases nbit_cases q with ⟨b, f⟩ | ⟨b, f⟩
  · exact ⟨fun _ => b, fun _ => a⟩
  · omega
  · omega
  · exact ⟨fun h => absurd h a, fun h => absurd h b⟩
theorem nbit_lt (p : Prop) : nbit p < 2 := by rcases nbit_cases p with h | h <;> omega

/-- Order and incidence of a pair, coded below sixteen. -/
noncomputable def base (x y : Nat) : Nat :=
  nbit (x < y) + 2 * nbit (y < x) + 4 * nbit (Row y x) + 8 * nbit (Row x y)

theorem base_lt (x y) : base x y < 16 := by
  have := nbit_lt (x < y); have := nbit_lt (y < x)
  have := nbit_lt (Row y x); have := nbit_lt (Row x y)
  unfold base; omega

theorem base_eq {x y x' y' : Nat} (h : base x y = base x' y') :
    (x < y ↔ x' < y') ∧ (y < x ↔ y' < x') ∧ (Row y x ↔ Row y' x') ∧ (Row x y ↔ Row x' y') := by
  have := nbit_lt (x < y); have := nbit_lt (y < x)
  have := nbit_lt (Row y x); have := nbit_lt (Row x y)
  have := nbit_lt (x' < y'); have := nbit_lt (y' < x')
  have := nbit_lt (Row y' x'); have := nbit_lt (Row x' y')
  unfold base at h
  exact ⟨nbit_inj (by omega), nbit_inj (by omega), nbit_inj (by omega), nbit_inj (by omega)⟩

/-- Types coded below `size r`. The next type records `base` and the set of
pairs of types attained through a middle label. -/
def size : Nat → Nat
  | 0 => 16
  | r+1 => 16 * 2 ^ (size r * size r)

/-- A number whose digits are the members of `A` below `n`, with no others. -/
theorem exists_code (A : Nat → Prop) (n : Nat) :
    ∃ t, t < 2^n ∧ ∀ x, t.testBit x = true ↔ x < n ∧ A x := by
  obtain ⟨t, h⟩ := exists_bits A n
  refine ⟨t, Nat.lt_pow_two_of_testBit t fun i hi => ?_, h⟩
  cases e : t.testBit i
  · rfl
  · have := ((h i).1 e).1; omega

noncomputable def code (A : Nat → Prop) (n : Nat) : Nat := (exists_code A n).choose
theorem code_lt (A n) : code A n < 2^n := (exists_code A n).choose_spec.1
theorem code_bit (A n x) : (code A n).testBit x = true ↔ x < n ∧ A x :=
  (exists_code A n).choose_spec.2 x

noncomputable def type : Nat → Nat → Nat → Nat
  | 0, x, y => base x y
  | r+1, x, y => base x y +
      16 * code (fun k => ∃ z, k = type r x z + size r * type r z y) (size r * size r)

theorem type_lt : ∀ r x y, type r x y < size r
  | 0, x, y => base_lt x y
  | r+1, x, y => by
    have := base_lt x y
    have := code_lt (fun k => ∃ z, k = type r x z + size r * type r z y) (size r * size r)
    show base x y + 16 * code _ _ < 16 * 2 ^ (size r * size r)
    omega

theorem type_base {r x y x' y'} (h : type r x y = type r x' y') : base x y = base x' y' := by
  cases r with
  | zero => exact h
  | succ r =>
    have := base_lt x y; have := base_lt x' y'
    unfold type at h; omega

theorem pair_inj {n a b a' b' : Nat} (ha : a < n) (ha' : a' < n) (h : a + n * b = a' + n * b') :
    a = a' ∧ b = b' := by
  have h1 : (a + n * b) % n = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have h2 : (a' + n * b') % n = a' := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha']
  have e : a = a' := by rw [← h1, ← h2, h]
  subst e
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)⟩

/-- Equal successor types attain the same pairs of types. -/
theorem type_step {r x y x' y'} (h : type (r+1) x y = type (r+1) x' y') (z : Nat) :
    ∃ z', type r x' z' = type r x z ∧ type r z' y' = type r z y := by
  have b := type_base h
  unfold type at h
  rw [b] at h
  have h := Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)
  have l1 := type_lt r x z
  have l2 := type_lt r z y
  have k := (code_bit (fun k => ∃ z, k = type r x z + size r * type r z y) (size r * size r)
    (type r x z + size r * type r z y)).2 ⟨by
      calc type r x z + size r * type r z y < size r + size r * type r z y := by omega
        _ = size r * (type r z y + 1) := by rw [Nat.mul_add]; omega
        _ ≤ size r * size r := Nat.mul_le_mul_left _ l2, z, rfl⟩
  rw [h] at k
  obtain ⟨_, z', e⟩ := (code_bit _ _ _).1 k
  have := pair_inj l1 (type_lt r x' z') e
  exact ⟨z', this.1.symm, this.2.symm⟩

/-- Finitely many bounds have a common one. -/
theorem bound {Q : Nat → Nat → Prop} (mono : ∀ k a b, a ≤ b → Q k a → Q k b) :
    ∀ n, (∀ k, k < n → ∃ N, Q k N) → ∃ N, ∀ k, k < n → Q k N
  | 0, _ => ⟨0, fun k h => by omega⟩
  | n+1, h => by
    obtain ⟨N, hN⟩ := bound mono n (fun k hk => h k (by omega))
    obtain ⟨M, hM⟩ := h n (by omega)
    refine ⟨N+M, fun k hk => ?_⟩
    by_cases e : k = n
    · exact mono _ _ _ (by omega) (e ▸ hM)
    · exact mono _ _ _ (by omega) (hN k (by omega))

/-- What the next bound must provide for the current bound `n`. -/
structure Next (r s n m : Nat) : Prop where
  grow : n < m
  turn : ∀ x, x < n+1 → ∀ y, y < n+1 → ∀ a, a < size r → ∀ b, b < size r →
    (∃ z, type r x z = a ∧ type r z y = b) → ∃ z, z ≤ m ∧ type r x z = a ∧ type r z y = b
  face : ∀ a, a < n+1 → ∀ B, B < 2 ^ size s →
    ((∃ x, B.testBit (type s x a) = true) →
      ∃ x, x ≤ m ∧ B.testBit (type s x a) = true ∧
        ∀ y, B.testBit (type s y a) = true → ¬y < x) ∧
    ((∃ x, B.testBit (type s x a) = true ∧ n < x) →
      ∃ x, x ≤ m ∧ B.testBit (type s x a) = true ∧ n < x) ∧
    ((∀ x, B.testBit (type s x a) = true → x ≤ n) →
      ∃ t, t ≤ m ∧ n < t ∧ ∀ x, Row t x ↔ B.testBit (type s x a) = true)

theorem exists_next (r s n : Nat) : ∃ m, Next r s n m := by
  have w : ∀ P : Nat → Prop, ∃ m, (∃ z, P z) → ∃ z, z ≤ m ∧ P z := fun P => by
    by_cases h : ∃ z, P z
    · obtain ⟨z, h⟩ := h; exact ⟨z, fun _ => ⟨z, Nat.le_refl _, h⟩⟩
    · exact ⟨0, fun k => absurd k h⟩
  obtain ⟨m1, h1⟩ := bound (Q := fun x m => ∀ y, y < n+1 → ∀ a, a < size r → ∀ b, b < size r →
      (∃ z, type r x z = a ∧ type r z y = b) → ∃ z, z ≤ m ∧ type r x z = a ∧ type r z y = b)
    (fun x _ _ l h y hy a ha b hb => by intro q; obtain ⟨z, k, p⟩ := (h y hy a ha b hb) q; exact ⟨z, Nat.le_trans k l, p⟩) (n+1) fun x _ =>
    bound (fun y _ _ l h a ha b hb => by intro q; obtain ⟨z, k, p⟩ := (h a ha b hb) q; exact ⟨z, Nat.le_trans k l, p⟩) (n+1) fun y _ =>
    bound (fun a _ _ l h b hb => by intro q; obtain ⟨z, k, p⟩ := (h b hb) q; exact ⟨z, Nat.le_trans k l, p⟩) (size r) fun a _ =>
    bound (fun b _ _ l h => by intro q; obtain ⟨z, k, p⟩ := h q; exact ⟨z, Nat.le_trans k l, p⟩) (size r) fun b _ => w _
  obtain ⟨m2, h2⟩ := bound (Q := fun a m => ∀ B, B < 2 ^ size s →
      ((∃ x, B.testBit (type s x a) = true) →
        ∃ x, x ≤ m ∧ B.testBit (type s x a) = true ∧
          ∀ y, B.testBit (type s y a) = true → ¬y < x) ∧
      ((∃ x, B.testBit (type s x a) = true ∧ n < x) →
        ∃ x, x ≤ m ∧ B.testBit (type s x a) = true ∧ n < x) ∧
      ((∀ x, B.testBit (type s x a) = true → x ≤ n) →
        ∃ t, t ≤ m ∧ n < t ∧ ∀ x, Row t x ↔ B.testBit (type s x a) = true))
    (fun a _ _ l h B hB => ⟨by intro q; obtain ⟨z, k, p⟩ := (h B hB).1 q; exact ⟨z, Nat.le_trans k l, p⟩, by intro q; obtain ⟨z, k, p⟩ := (h B hB).2.1 q; exact ⟨z, Nat.le_trans k l, p⟩,
      by intro q; obtain ⟨z, k, p⟩ := (h B hB).2.2 q; exact ⟨z, Nat.le_trans k l, p⟩⟩) (n+1) fun a _ =>
    bound (fun B _ _ l h => ⟨by intro q; obtain ⟨z, k, p⟩ := h.1 q; exact ⟨z, Nat.le_trans k l, p⟩, by intro q; obtain ⟨z, k, p⟩ := h.2.1 q; exact ⟨z, Nat.le_trans k l, p⟩, by intro q; obtain ⟨z, k, p⟩ := h.2.2 q; exact ⟨z, Nat.le_trans k l, p⟩⟩) _
      fun B _ => by
      obtain ⟨a1, k1⟩ := w (fun x => B.testBit (type s x a) = true ∧
          ∀ y, B.testBit (type s y a) = true → ¬y < x)
      obtain ⟨a2, k2⟩ := w (fun x => B.testBit (type s x a) = true ∧ n < x)
      obtain ⟨a3, k3⟩ := w (fun t => n < t ∧ ∀ x, Row t x ↔ B.testBit (type s x a) = true)
      exact ⟨a1+a2+a3, by intro q; obtain ⟨z, k, p⟩ := (fun h => k1 (nat_least h)) q; exact ⟨z, Nat.le_trans k (by omega), p⟩,
        by intro q; obtain ⟨z, k, p⟩ := k2 q; exact ⟨z, Nat.le_trans k (by omega), p⟩,
        by intro q; obtain ⟨z, k, p⟩ := (fun h => k3 (exists_row _ n h)) q; exact ⟨z, Nat.le_trans k (by omega), p⟩⟩
  refine ⟨n+1+m1+m2, by omega, fun x hx y hy a ha b hb =>
    by intro q; obtain ⟨z, k, p⟩ := (h1 x hx y hy a ha b hb) q; exact ⟨z, Nat.le_trans k (by omega), p⟩, fun a ha B hB => ?_⟩
  have := h2 a ha B hB
  exact ⟨by intro q; obtain ⟨z, k, p⟩ := this.1 q; exact ⟨z, Nat.le_trans k (by omega), p⟩, by intro q; obtain ⟨z, k, p⟩ := this.2.1 q; exact ⟨z, Nat.le_trans k (by omega), p⟩,
    by intro q; obtain ⟨z, k, p⟩ := this.2.2 q; exact ⟨z, Nat.le_trans k (by omega), p⟩⟩

/-- The largest label of each sample, for a list of depth `d`. -/
noncomputable def top (d : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => (exists_next (d-(i+1)) (d-(i+2)) (top d i)).choose

theorem top_next (d i : Nat) : Next (d-(i+1)) (d-(i+2)) (top d i) (top d (i+1)) :=
  (exists_next (d-(i+1)) (d-(i+2)) (top d i)).choose_spec

theorem one_le_top (d : Nat) : ∀ i, 1 ≤ top d i
  | 0 => Nat.le_refl _
  | i+1 => by have := one_le_top d i; have := (top_next d i).grow; omega

/-- A table is visible at `i` when it is constant on types of depth `d - i`. -/
def Visible (d i : Nat) (A : Nat → Nat → Int) : Prop :=
  ∀ x y x' y', x ≤ top d i → y ≤ top d i → x' ≤ top d i → y' ≤ top d i →
    type (d-i) x y = type (d-i) x' y' → A x y = A x' y'

theorem visible_prod {d i} {A B T : Nat → Nat → Int} (hi : i < d) (hA : Visible d (i+1) A)
    (hB : Visible d (i+1) B)
    (h : ∀ x y, x ≤ top d i → y ≤ top d i →
      (∃ z, z ≤ top d (i+1) ∧ T x y = A x z + B z y) ∧
      ∀ z, z ≤ top d (i+1) → T x y ≤ A x z + B z y) : Visible d i T := by
  have n := top_next d i
  have g := n.grow
  have half : ∀ x y x' y', x ≤ top d i → y ≤ top d i → x' ≤ top d i → y' ≤ top d i →
      type (d-i) x y = type (d-i) x' y' → T x' y' ≤ T x y := by
    intro x y x' y' hx hy hx' hy' e
    obtain ⟨⟨z, hz, t⟩, _⟩ := h x y hx hy
    rw [show d - i = d - (i+1) + 1 by omega] at e
    obtain ⟨w, w1, w2⟩ := type_step e z
    obtain ⟨z', hz', e1, e2⟩ := n.turn x' (by omega) y' (by omega) _ (type_lt _ x z) _
      (type_lt _ z y) ⟨w, w1, w2⟩
    have a := hA x z x' z' (by omega) hz (by omega) hz' e1.symm
    have b := hB z y z' y' hz (by omega) hz' (by omega) e2.symm
    have := (h x' y' hx' hy').2 z' hz'
    omega
  intro x y x' y' hx hy hx' hy' e
  have := half x y x' y' hx hy hx' hy' e
  have := half x' y' x y hx' hy' hx hy e.symm
  omega

/-- Every face is the trace of a union of types over its anchor. -/
theorem face_types {d i a} {A : Nat → Nat → Int} (hA : Visible d (i+2) A) (ha : a ≤ top d i) :
    ∃ B, B < 2 ^ size (d-(i+2)) ∧ ∀ x, x ≤ top d (i+2) →
      (B.testBit (type (d-(i+2)) x a) = true ↔ ∀ z, z ≤ top d (i+2) → A z a ≤ A x a) := by
  have g := (top_next d i).grow
  have g' : top d (i+1) < top d (i+2) := (top_next d (i+1)).grow
  let P (k : Nat) : Prop := ∃ x, x ≤ top d (i+2) ∧ k = type (d-(i+2)) x a ∧
    ∀ z, z ≤ top d (i+2) → A z a ≤ A x a
  refine ⟨code P (size (d-(i+2))), code_lt _ _, fun x hx => (code_bit _ _ _).trans
    ⟨fun ⟨_, y, hy, e, h⟩ z hz => ?_, fun h => ⟨type_lt _ _ _, x, hx, rfl, h⟩⟩⟩
  have := hA x a y a hx (by omega) hy (by omega) e
  have := h z hz
  omega

/-- The finite samples of depth `d`. -/
noncomputable def list (d : Nat) : OneLabel Nat where
  lt := (· < ·)
  irrefl := Nat.lt_irrefl
  trans := Nat.lt_trans
  tri := Nat.lt_trichotomy
  d := d
  D i x := x ≤ top d i
  mono {i _} h := Nat.le_trans h (Nat.le_of_lt (top_next d i).grow)
  p := 0
  q := 1
  p_mem := Nat.zero_le _
  q_mem := one_le_top d 0
  p_lt_q := Nat.zero_lt_one
  p_le _ := Nat.not_lt_zero _
  Vis := Visible d
  ext e h x y x' y' hx hy hx' hy' t := by
    rw [← e x y hx hy, ← e x' y' hx' hy']; exact h x y x' y' hx hy hx' hy' t
  const _ _ _ _ _ _ _ _ _ _ _ := rfl
  add h k x y x' y' hx hy hx' hy' t := by
    dsimp only; rw [h x y x' y' hx hy hx' hy' t, k x y x' y' hx hy hx' hy' t]
  smul c h x y x' y' hx hy hx' hy' t := by
    dsimp only; rw [h x y x' y' hx hy hx' hy' t]
  vis_lt _ _ _ _ _ _ _ _ _ t := congrArg bit (propext (base_eq (type_base t)).1)
  vis_gt _ _ _ _ _ _ _ _ _ t := congrArg bit (propext (base_eq (type_base t)).2.1)
  prod hi hA hB h := visible_prod hi hA hB h
  E := Row
  E_lt := Row.lt
  diag := 0
  matrix _ x y x' y' _ _ _ _ t := by
    have b := base_eq (type_base t)
    have e : x = y ↔ x' = y' := by have := b.1; have := b.2.1; omega
    dsimp only
    by_cases h : x = y
    · rw [ite_eq_left h, ite_eq_left (e.1 h)]
    · rw [ite_eq_right h, ite_eq_right (fun k => h (e.2 k)), propext b.2.2.1, propext b.2.2.2]
  first {i A a} _ ha hA := by
    rintro ⟨x, hx, h⟩
    obtain ⟨B, hB, f⟩ := face_types hA ha
    have g' : top d (i+1) < top d (i+2) := (top_next d (i+1)).grow
    obtain ⟨m, hm, bm, l⟩ := ((top_next d i).face a (Nat.lt_succ_of_le ha) B hB).1
      ⟨x, (f x hx).2 h⟩
    have hm' : m ≤ top d (i+2) := Nat.le_trans hm (Nat.le_of_lt g')
    exact ⟨m, hm, ⟨hm', (f m hm').1 bm⟩, fun y hy => l y ((f y hy.1).2 hy.2)⟩
  row {i A a} _ ha hA b := by
    obtain ⟨B, hB, f⟩ := face_types hA ha
    have g' : top d (i+1) < top d (i+2) := (top_next d (i+1)).grow
    obtain ⟨_, far, rows⟩ := (top_next d i).face a (Nat.lt_succ_of_le ha) B hB
    have low : ∀ x, B.testBit (type (d-(i+2)) x a) = true → x ≤ top d i := by
      intro x hx
      apply Classical.byContradiction
      intro n
      obtain ⟨y, hy, by', ly⟩ := far ⟨x, hx, by omega⟩
      have hy' : y ≤ top d (i+2) := Nat.le_trans hy (Nat.le_of_lt g')
      obtain ⟨c, hc, k⟩ := b y ⟨hy', (f y hy').1 by'⟩
      exact k (Nat.lt_of_le_of_lt hc ly)
    obtain ⟨t, ht, lt, r⟩ := rows low
    exact ⟨t, ht, fun c hc => Nat.lt_of_le_of_lt hc lt, fun x hx => (r x).trans
      ((f x hx).trans ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩)⟩

/-- The conditions in `OneLabel` hold for finite samples of every depth. -/
theorem exists_list (d : Nat) : ∃ S : OneLabel Nat, S.d = d ∧
    ∀ i, ∃ n, ∀ x, S.D i x ↔ x ≤ n :=
  ⟨list d, rfl, fun i => ⟨top d i, fun _ => Iff.rfl⟩⟩

end Samples.FiniteLists
