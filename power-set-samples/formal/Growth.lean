import Sizes
import Domination

/-! **Sizes grow faster in longer lists.** With `r` samples after the next two,
products measure distances up to `2 ^ r`, so every pattern of labels that close
to an old label is a face and needs its own row. -/

open Classical

namespace Samples.Choice
variable {d : ℕ} {C : Choice d}

theorem lower {i x : ℕ} (hi : i ≤ d) (h1 : 1 ≤ x) (h : x ≤ C.n i) : C.D i x := (D_iff hi).2 (.inl ⟨h1, h⟩)

/-- Products always have least values. -/
theorem exists_product (i : ℕ) (A B : ℕ → ℕ → ℤ) : ∃ T : ℕ → ℕ → ℤ, ∀ x y,
    (∃ z, C.D (i+1) z ∧ T x y = A x z + B z y) ∧ ∀ z, C.D (i+1) z → T x y ≤ A x z + B z y := by
  have : ∀ x y, ∃ t, (∃ z, C.D (i+1) z ∧ t = A x z + B z y) ∧ ∀ z, C.D (i+1) z → t ≤ A x z + B z y := fun x y => by
    obtain ⟨m, hm, l⟩ := exists_least (P := C.D (i+1)) (fun z => A x z + B z y) _ (fun _ => C.D_le) ⟨1, C.one_mem _⟩
    exact ⟨_, ⟨m, hm, rfl⟩, l⟩
  choose T h using this
  exact ⟨T, h⟩

/-- **Distances.** A visible table is `-min e (x - y)` for `y ≤ x`, unless this
leaves the lower labels, and is large for `x < y`. -/
theorem distance {M : ℕ} : ∀ k {j e : ℕ}, j + k ≤ d → 1 ≤ e → e ≤ 2 ^ k → 2 * e ≤ M →
    ∃ A, C.Vis j A ∧ ∀ x y, C.D j x → C.D j y →
      (x < y → (M : ℤ) - e ≤ A x y) ∧ (y ≤ x → -((min e (x - y) : ℕ) : ℤ) ≤ A x y) ∧
        (y ≤ x → y + min e (x - y) ≤ C.n j → A x y = -((min e (x - y) : ℕ) : ℤ))
  | 0, j, e, hj, h1, h2, hM => by
    obtain rfl : e = 1 := by simpa using le_antisymm h2 h1
    refine ⟨fun x y => (-1) * bit (y < x) + M * bit (x < y), .add (.smul _ (.gt hj)) (.smul _ (.lt hj)), fun x y _ _ => ?_⟩
    dsimp only
    rcases lt_trichotomy x y with h | rfl | h
    · rw [bit_true h, bit_false (by omega)]; omega
    · rw [bit_false (lt_irrefl _)]; simp
    · rw [bit_true h, bit_false (by omega), Nat.min_eq_left (by omega)]; omega
  | k+1, j, e, hj, h1, h2, hM => by
    by_cases e1 : e ≤ 2 ^ k
    · exact distance (k+1-1) (by omega) h1 e1 hM
    have p : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ] at h2
    obtain ⟨A, hA, a⟩ := distance (M := M) k (j := j+1) (e := 2 ^ k) (by omega) p le_rfl (by omega)
    obtain ⟨B, hB, b⟩ := distance (M := M) k (j := j+1) (e := e - 2 ^ k) (by omega) (by omega) (by omega) (by omega)
    generalize 2 ^ k = c at *
    obtain ⟨T, hT⟩ := C.exists_product j A B
    refine ⟨T, .prod (by omega) hA hB fun x y _ _ => hT x y, fun x y hx hy => ?_⟩
    obtain ⟨⟨z, hz, ez⟩, l⟩ := hT x y
    have ax := a x z (C.D_mono hx) hz
    have by_ := b z y hz (C.D_mono hy)
    refine ⟨fun h => ?_, fun h => ?_, fun h low => le_antisymm ?_ ?_⟩
    · rw [ez]
      rcases lt_or_ge x z with h1 | h1 <;> rcases lt_or_ge z y with h2 | h2 <;>
        [have q1 := ax.1 h1; have q1 := ax.1 h1; have q1 := ax.2.1 h1; have q1 := ax.2.1 h1] <;>
        [have q2 := by_.1 h2; have q2 := by_.2.1 h2; have q2 := by_.1 h2; have q2 := by_.2.1 h2] <;> omega
    · rw [ez]
      rcases lt_or_ge x z with h1 | h1 <;> rcases lt_or_ge z y with h2 | h2 <;>
        [have q1 := ax.1 h1; have q1 := ax.1 h1; have q1 := ax.2.1 h1; have q1 := ax.2.1 h1] <;>
        [have q2 := by_.1 h2; have q2 := by_.2.1 h2; have q2 := by_.1 h2; have q2 := by_.2.1 h2] <;> omega
    · have g := C.grow (i := j) (by omega)
      have y1 := C.D_pos hy
      have hw : C.D (j+1) (y + min (e - c) (x - y)) := lower (by omega) (by omega) (by omega)
      refine (l _ hw).trans ?_
      rw [(a x _ (C.D_mono hx) hw).2.2 (by omega) (by omega), (b _ y hw (C.D_mono hy)).2.2 (by omega) (by omega)]
      omega
    · rw [ez]
      rcases lt_or_ge x z with h1 | h1 <;> rcases lt_or_ge z y with h2 | h2 <;>
        [have q1 := ax.1 h1; have q1 := ax.1 h1; have q1 := ax.2.1 h1; have q1 := ax.2.1 h1] <;>
        [have q2 := by_.1 h2; have q2 := by_.2.1 h2; have q2 := by_.1 h2; have q2 := by_.2.1 h2] <;> omega

/-- **Every pattern near an old label is a face.** Here `Z` is a nonempty set of
distances less than `2 ^ r`. -/
theorem pattern {i r u : ℕ} (hi : i + 2 + r ≤ d) (hu : C.D i u) (low : u + 2 ^ r ≤ C.n (i+2)) {Z : Finset ℕ}
    (ne : Z.Nonempty) (hZ : ∀ z ∈ Z, z < 2 ^ r) :
    ∃ A, C.Vis (i+2) A ∧ ∀ x, C.D (i+2) x → (C.tables.Face (i+2) A u x ↔ u ≤ x ∧ x - u ∈ Z) := by
  have hu2 : C.D (i+2) u := C.D_mono (C.D_mono hu)
  have hj : i + 2 ≤ d := by omega
  -- the test that the distance is at least `e`
  have step : ∀ e ≤ 2 ^ r, ∃ B, C.Vis (i+2) B ∧ ∀ x, C.D (i+2) x → u ≤ x → B x u = bit (u + e ≤ x) := by
    intro e he
    have cut : ∀ e ≤ 2 ^ r, ∃ B, C.Vis (i+2) B ∧ ∀ x, C.D (i+2) x → u ≤ x → B x u = -((min e (x - u) : ℕ) : ℤ) := by
      intro e he
      rcases Nat.eq_zero_or_pos e with rfl | h
      · exact ⟨_, .const 0 hj, fun x _ _ => by simp⟩
      · obtain ⟨B, hB, b⟩ := distance (C := C) (M := 2 * e) r (j := i+2) hi h he le_rfl
        exact ⟨B, hB, fun x hx l => (b x u hx hu2).2.2 l (by omega)⟩
    rcases Nat.eq_zero_or_pos e with rfl | h
    · exact ⟨_, .const 1 hj, fun x _ l => (bit_true (by omega)).symm⟩
    · obtain ⟨A, hA, a⟩ := cut (e-1) (by omega)
      obtain ⟨B, hB, b⟩ := cut e he
      refine ⟨_, .add hA (.smul (-1) hB), fun x hx l => ?_⟩
      rw [a x hx l, b x hx l]
      rcases bit_cases (u + e ≤ x) with ⟨h, k⟩ | ⟨h, k⟩ <;> rw [k] <;> omega
  -- sums of the tests for single distances
  have sums : ∀ Z : Finset ℕ, (∀ z ∈ Z, z < 2 ^ r) →
      ∃ B, C.Vis (i+2) B ∧ ∀ x, C.D (i+2) x → u ≤ x → B x u = bit (x - u ∈ Z) := by
    intro Z
    induction Z using Finset.induction_on with
    | empty => exact fun _ => ⟨_, .const 0 hj, fun x _ _ => (bit_false (by simp)).symm⟩
    | insert z Z nz ih =>
      intro hZ
      have hz := hZ z (Finset.mem_insert_self ..)
      obtain ⟨B, hB, b⟩ := ih fun w hw => hZ w (Finset.mem_insert_of_mem hw)
      obtain ⟨P, hP, p⟩ := step z hz.le
      obtain ⟨Q, hQ, q⟩ := step (z+1) hz
      refine ⟨_, .add hB (.add hP (.smul (-1) hQ)), fun x hx l => ?_⟩
      rw [b x hx l, p x hx l, q x hx l]
      by_cases e : x - u = z
      · rw [bit_false (e ▸ nz), bit_true (by omega), bit_false (by omega), bit_true (by rw [e]; exact Finset.mem_insert_self ..)]
        rfl
      · have m : x - u ∈ insert z Z ↔ x - u ∈ Z := by rw [Finset.mem_insert]; exact or_iff_right e
        rw [propext m]
        rcases bit_cases (u + z ≤ x) with ⟨h, k⟩ | ⟨h, k⟩
        · rw [k, bit_true (p := u + (z+1) ≤ x) (by omega)]; omega
        · rw [k, bit_false (p := u + (z+1) ≤ x) (by omega)]; omega
  obtain ⟨B, hB, b⟩ := sums Z hZ
  -- earlier labels are excluded by a large penalty
  obtain ⟨H, hH⟩ : ∃ H : ℕ, ∀ x, x < u → B x u ≤ H := by
    refine ⟨∑ x ∈ Finset.range u, (B x u).natAbs, fun x hx => ?_⟩
    have := Finset.single_le_sum (f := fun x => (B x u).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hx)
    omega
  refine ⟨_, .add hB (.smul (-(H+1 : ℕ)) (.lt hj)), fun x hx => ?_⟩
  have val : ∀ x, C.D (i+2) x → u ≤ x → B x u + -((H+1 : ℕ) : ℤ) * bit (x < u) = bit (x - u ∈ Z) := fun x hx l => by
    rw [b x hx l, bit_false (p := x < u) (by omega)]; ring
  have neg : ∀ x, x < u → B x u + -((H+1 : ℕ) : ℤ) * bit (x < u) < 0 := fun x l => by
    have := hH x l; rw [bit_true l]; push_cast; omega
  constructor
  · rintro ⟨_, f⟩
    obtain ⟨z, hz⟩ := ne
    have lz := hZ z hz
    have u1 := C.D_pos hu
    have hw : C.D (i+2) (u+z) := lower hj (by omega) (by omega)
    have := f _ hw
    dsimp only at this
    rw [val _ hw (by omega), bit_true (by rwa [Nat.add_sub_cancel_left])] at this
    rcases lt_or_ge x u with l | l
    · have := neg x l; omega
    · rw [val x hx l] at this
      refine ⟨l, ?_⟩
      by_contra n
      rw [bit_false n] at this; omega
  · rintro ⟨l, m⟩
    refine ⟨hx, fun y hy => ?_⟩
    dsimp only
    rw [val x hx l, bit_true m]
    rcases lt_or_ge y u with k | k
    · have := neg y k; omega
    · rw [val y hy k]; exact (Rule.bit_range _).2

/-- **Growth with `r` further samples.** Each size is more than `2 ^ (2 ^ r - 1)`
times the one before, if `r + 2` samples follow. -/
theorem Passes.fast {s : ℕ} (h : C.Passes s) (ev : C.Even) : ∀ r {i : ℕ}, i + 2 + r ≤ d →
    C.n i + C.n i * 2 ^ (2 ^ r - 1) ≤ C.n (i+1) := by
  intro r
  induction r with
  | zero =>
    intro i hi
    have := h.grow (i := i) hi (ev i (by omega)) (ev (i+1) (by omega))
    simp only [pow_zero, Nat.sub_self, mul_one]; omega
  | succ r ih =>
    intro i hi
    have n0 : 0 < C.n i := Nat.lt_of_lt_of_le C.pos (C.n_mono (Nat.zero_le i) (by omega))
    have g0 := C.grow (i := i) (by omega)
    have gd := C.n_mono (i := i+2) (j := d) (by omega) le_rfl
    have room : C.n i + 2 ^ (r+1) ≤ C.n (i+2) := by
      have a : C.n (i+1) + C.n (i+1) * 2 ^ (2 ^ r - 1) ≤ C.n (i+2) := ih (i := i+1) (by omega)
      have b : 2 * 2 ^ (2 ^ r - 1) = 2 ^ 2 ^ r := by
        rw [← pow_succ']; congr 1; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
      have c : 2 ^ (r+1) ≤ 2 ^ 2 ^ r := Nat.pow_le_pow_right (by omega) Nat.lt_two_pow_self
      have e : 2 * 2 ^ (2 ^ r - 1) ≤ C.n (i+1) * 2 ^ (2 ^ r - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have L1 : 1 ≤ 2 ^ (r+1) := Nat.one_le_two_pow
    have hj : i + 2 ≤ d := by omega
    have hq : C.D i (C.n d + 1) := C.level.mono_le (Nat.zero_le i) C.tables.q_mem
    have fin : ∀ i, {x | C.Up i x}.Finite := fun i => (Finset.finite_toSet (Finset.range (2 * C.n d + 1))).subset fun x h =>
      Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (C.up h).2))
    let U (i : ℕ) : Finset ℕ := (fin i).toFinset
    have mU : ∀ {i x}, x ∈ U i ↔ C.Up i x := fun {i x} => (fin i).mem_toFinset
    have cU : ∀ i, (U i).card = {x | C.Up i x}.ncard := fun i => (Set.ncard_eq_toFinset_card _ (fin i)).symm
    let I := Finset.Icc 1 (C.n i) ×ˢ (Finset.range (2 ^ (r+1) - 1)).powerset
    have lowD : ∀ {x}, 1 ≤ x → x ≤ C.n (i+2) → C.D (i+2) x := fun h1 h2 => lower hj h1 h2
    have rows : ∀ p ∈ I, ∃ t ∈ U (i+1) \ U i, ∀ x, C.D (i+2) x →
        (C.E t x ↔ p.1 ≤ x ∧ x - p.1 ∈ insert (2 ^ (r+1) - 1) p.2) := by
      rintro ⟨u, Y⟩ hp
      obtain ⟨hu, hY⟩ := Finset.mem_product.1 hp
      obtain ⟨u1, u2⟩ := Finset.mem_Icc.1 hu
      have hY := Finset.mem_powerset.1 hY
      have small : ∀ z ∈ insert (2 ^ (r+1) - 1) Y, z < 2 ^ (r+1) := fun z hz => by
        rcases Finset.mem_insert.1 hz with rfl | hz
        · omega
        · have := Finset.mem_range.1 (hY hz); omega
      obtain ⟨A, hA, f⟩ := pattern (r := r+1) (by omega) (lower (by omega) u1 u2) (by omega)
        (Finset.insert_nonempty (2 ^ (r+1) - 1) Y) small
      obtain ⟨t, ht, l, k⟩ := h.row hj (lower (by omega) u1 u2) hA fun x hx => ⟨_, hq, by
        have := small _ ((f x hx.1).1 hx).2; omega⟩
      refine ⟨t, Finset.mem_sdiff.2 ⟨mU.2 (((D_iff (by omega)).1 ht).resolve_left fun k => ?_), fun k => ?_⟩,
        fun x hx => (k x hx).trans (f x hx)⟩
      · have := l _ hq
        have := C.n_mono (i := i+1) (j := d) (by omega) le_rfl
        omega
      · exact absurd (l t ((D_iff (by omega)).2 (.inr (mU.1 k)))) (lt_irrefl _)
    choose! f fG fr using rows
    have key : ∀ p ∈ I, ∀ q ∈ I, f p = f q → q.1 ≤ p.1 := fun p hp q hq e => by
      have hu := Finset.mem_Icc.1 (Finset.mem_product.1 hp).1
      have hY := Finset.mem_powerset.1 (Finset.mem_product.1 hq).2
      have hv := Finset.mem_Icc.1 (Finset.mem_product.1 hq).1
      -- the greatest label in one row lies in the other
      have m := (fr p hp (q.1 + (2 ^ (r+1) - 1)) (lowD (by omega) (by omega))).1
        (e ▸ (fr q hq _ (lowD (by omega) (by omega))).2 ⟨by omega, by rw [Nat.add_sub_cancel_left]; exact Finset.mem_insert_self ..⟩)
      have hX := Finset.mem_powerset.1 (Finset.mem_product.1 hp).2
      rcases Finset.mem_insert.1 m.2 with k | k
      · omega
      · have := Finset.mem_range.1 (hX k); omega
    have inj : Set.InjOn f I := fun p hp q hq e => by
      have hp := Finset.mem_coe.1 hp
      have hq := Finset.mem_coe.1 hq
      have e1 : p.1 = q.1 := le_antisymm (key q hq p hp e.symm) (key p hp q hq e)
      have hu := Finset.mem_Icc.1 (Finset.mem_product.1 hp).1
      have sub : ∀ p ∈ I, ∀ q ∈ I, f p = f q → p.1 = q.1 → p.2 ⊆ q.2 := fun p hp q hq e e1 z hz => by
        have hu := Finset.mem_Icc.1 (Finset.mem_product.1 hp).1
        have l := Finset.mem_range.1 (Finset.mem_powerset.1 (Finset.mem_product.1 hp).2 hz)
        have w := lowD (x := p.1 + z) (by omega) (by omega)
        have m := (fr q hq _ w).1 (e ▸ (fr p hp _ w).2 ⟨by omega, by
          rw [Nat.add_sub_cancel_left]; exact Finset.mem_insert_of_mem hz⟩)
        rw [← e1, Nat.add_sub_cancel_left] at m
        exact (Finset.mem_insert.1 m.2).resolve_left (by omega)
      exact Prod.ext e1 (Finset.Subset.antisymm (sub p hp q hq e e1) (sub q hq p hp e.symm e1.symm))
    have c := Finset.card_le_card_of_injOn f fG inj
    rw [Finset.card_product, Nat.card_Icc, Finset.card_powerset, Finset.card_range,
      Finset.card_sdiff_of_subset fun x hx => mU.2 (C.up_mono (by omega) (mU.1 hx)), cU, cU,
      ev i (by omega), ev (i+1) (by omega), Nat.add_sub_cancel] at c
    omega

/-- For lists with `d+1` samples this bounds the second size. -/
theorem Passes.second {s : ℕ} (h : C.Passes s) (ev : C.Even) (hd : 2 ≤ d) : 2 ^ (2 ^ (d-2) - 1) < C.n 1 := by
  have := h.fast ev (d-2) (i := 0) (by omega)
  have p := C.pos
  have q : 2 ^ (2 ^ (d-2) - 1) ≤ C.n 0 * 2 ^ (2 ^ (d-2) - 1) := Nat.le_mul_of_pos_left _ p
  simp only [Nat.zero_add] at this
  omega

end Samples.Choice
