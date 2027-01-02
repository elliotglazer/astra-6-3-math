/-! Integer tables on nested samples, closed under linear operations and
one-stage min-plus products. No finiteness is assumed. -/

open Classical

namespace Samples

/-- Indicator of a proposition, as an integer. -/
noncomputable def bit (p : Prop) : Int := if p then 1 else 0

theorem bit_true {p : Prop} (h : p) : bit p = 1 := ite_eq_left h
theorem bit_false {p : Prop} (h : ¬p) : bit p = 0 := ite_eq_right h
theorem bit_comm {α : Sort u} (a b : α) : bit (a = b) = bit (b = a) :=
  congrArg bit (propext ⟨Eq.symm, Eq.symm⟩)
theorem bit_cases (p : Prop) : (p ∧ bit p = 1) ∨ (¬p ∧ bit p = 0) := by
  by_cases h : p
  · exact .inl ⟨h, bit_true h⟩
  · exact .inr ⟨h, bit_false h⟩

/-- A strict linear order with increasing samples `D 0, ..., D d` and a set
of visible tables on each. A table is a function on all pairs, considered
only on its sample. -/
structure Tables (U : Type u) where
  lt : U → U → Prop
  irrefl : ∀ x, ¬lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  tri : ∀ x y, lt x y ∨ x = y ∨ lt y x
  d : Nat
  D : Nat → U → Prop
  mono : ∀ {i x}, D i x → D (i+1) x
  /-- The first label and one other label belong to every sample. -/
  p : U
  q : U
  p_mem : D 0 p
  q_mem : D 0 q
  p_lt_q : lt p q
  p_le : ∀ {i x}, D i x → ¬lt x p
  Vis : Nat → (U → U → Int) → Prop
  ext : ∀ {i A B}, (∀ x y, D i x → D i y → A x y = B x y) → Vis i A → Vis i B
  const : ∀ {i} (c : Int), i ≤ d → Vis i (fun _ _ => c)
  add : ∀ {i A B}, Vis i A → Vis i B → Vis i (fun x y => A x y + B x y)
  smul : ∀ {i A} (c : Int), Vis i A → Vis i (fun x y => c * A x y)
  vis_lt : ∀ {i}, i ≤ d → Vis i (fun x y => bit (lt x y))
  vis_gt : ∀ {i}, i ≤ d → Vis i (fun x y => bit (lt y x))
  /-- Closure under the product with turns in the next sample. -/
  prod : ∀ {i A B T}, i < d → Vis (i+1) A → Vis (i+1) B →
    (∀ x y, D i x → D i y →
      (∃ z, D (i+1) z ∧ T x y = A x z + B z y) ∧
      ∀ z, D (i+1) z → T x y ≤ A x z + B z y) → Vis i T

namespace Tables
variable {U : Type u} (S : Tables U)

theorem mono_le {i j x} (h : i ≤ j) (hx : S.D i x) : S.D j x := by
  induction h with
  | refl => exact hx
  | step _ ih => exact S.mono ih

theorem asymm {x y} (h : S.lt x y) : ¬S.lt y x := fun k => S.irrefl _ (S.trans h k)
theorem ne_of_lt {x y} (h : S.lt x y) : x ≠ y := fun e => S.irrefl y (e ▸ h)

/-- Visible together with the transpose. -/
def V (i : Nat) (A : U → U → Int) : Prop := S.Vis i A ∧ S.Vis i (fun x y => A y x)

variable {S}

theorem V.congr {i A B} (h : S.V i A) (e : ∀ x y, S.D i x → S.D i y → A x y = B x y) :
    S.V i B := ⟨S.ext e h.1, S.ext (fun x y hx hy => e y x hy hx) h.2⟩
theorem V.flip {i A} (h : S.V i A) : S.V i (fun x y => A y x) := ⟨h.2, h.1⟩
theorem V.add {i A B} (h : S.V i A) (k : S.V i B) : S.V i (fun x y => A x y + B x y) :=
  ⟨S.add h.1 k.1, S.add h.2 k.2⟩
theorem V.smul {i A} (c : Int) (h : S.V i A) : S.V i (fun x y => c * A x y) :=
  ⟨S.smul c h.1, S.smul c h.2⟩
theorem V.sub {i A B} (h : S.V i A) (k : S.V i B) : S.V i (fun x y => A x y - B x y) :=
  (h.add (k.smul (-1))).congr (fun _ _ _ _ => by omega)
theorem V.const {i} (c : Int) (h : i ≤ S.d) : S.V i (fun _ _ => c) := ⟨S.const c h, S.const c h⟩
theorem V.lt {i} (h : i ≤ S.d) : S.V i (fun x y => bit (S.lt x y)) := ⟨S.vis_lt h, S.vis_gt h⟩
theorem V.gt {i} (h : i ≤ S.d) : S.V i (fun x y => bit (S.lt y x)) := ⟨S.vis_gt h, S.vis_lt h⟩
theorem V.eq {i} (h : i ≤ S.d) : S.V i (fun x y => bit (x = y)) :=
  (((V.const 1 h).sub (V.lt h)).sub (V.gt h)).congr fun x y _ _ => by
    rcases S.tri x y with k | k | k
    · rw [bit_true k, bit_false (S.asymm k), bit_false (S.ne_of_lt k)]; rfl
    · subst k; rw [bit_false (S.irrefl x), bit_true rfl]; rfl
    · rw [bit_true k, bit_false (S.asymm k), bit_false (S.ne_of_lt k).symm]; rfl
theorem V.not {i} {R : U → U → Prop} (h : i ≤ S.d) (k : S.V i (fun x y => bit (R x y))) :
    S.V i (fun x y => bit (¬R x y)) :=
  ((V.const 1 h).sub k).congr fun x y _ _ => by
    rcases bit_cases (R x y) with ⟨h, e⟩ | ⟨h, e⟩
    · rw [e, bit_false (fun k => k h)]; rfl
    · rw [e, bit_true h]; rfl

theorem V.prod {i A B T} (hi : i < S.d) (hA : S.V (i+1) A) (hB : S.V (i+1) B)
    (h : ∀ x y, S.D i x → S.D i y →
      (∃ z, S.D (i+1) z ∧ T x y = A x z + B z y) ∧
      ∀ z, S.D (i+1) z → T x y ≤ A x z + B z y) : S.V i T :=
  ⟨S.prod hi hA.1 hB.1 h, S.prod hi hB.2 hA.2 fun x y hx hy => by
    obtain ⟨⟨z, hz, e⟩, k⟩ := h y x hy hx
    exact ⟨⟨z, hz, by omega⟩, fun z hz => by have := k z hz; omega⟩⟩

/-- Multiplication by a large off-diagonal penalty restricts a bounded table. -/
theorem V.down {i A} (hi : i < S.d) (h : S.V (i+1) A) (L : Int)
    (hL : ∀ x y, S.D (i+1) x → S.D (i+1) y → -L ≤ A x y ∧ A x y ≤ L) : S.V i A :=
  V.prod hi (((V.const 1 hi).sub (V.eq hi)).smul (2*L)) h fun x y hx hy => by
    refine ⟨⟨x, S.mono hx, by rw [bit_true rfl]; omega⟩, fun z hz => ?_⟩
    have a := hL x y (S.mono hx) (S.mono hy)
    have b := hL z y hz (S.mono hy)
    rcases bit_cases (x = z) with ⟨h, e⟩ | ⟨h, e⟩
    · subst h; rw [e]; omega
    · rw [e]; omega

theorem V.restrict {i j A} (hij : i ≤ j) (hj : j ≤ S.d) (h : S.V j A) (L : Int)
    (hL : ∀ x y, S.D j x → S.D j y → -L ≤ A x y ∧ A x y ≤ L) : S.V i A := by
  induction hij with
  | refl => exact h
  | step k ih =>
    exact ih (Nat.le_of_lt hj) (h.down hj L hL) (fun x y hx hy => hL x y (S.mono hx) (S.mono hy))

theorem V.restrict_bit {i j} {R : U → U → Prop} (hij : i ≤ j) (hj : j ≤ S.d)
    (h : S.V j (fun x y => bit (R x y))) : S.V i (fun x y => bit (R x y)) :=
  h.restrict hij hj 1 fun x y _ _ => by rcases bit_cases (R x y) with ⟨_, e⟩ | ⟨_, e⟩ <;> omega

/-- Column `y` carries its diagonal entry. -/
theorem V.readDiag {i A} (hi : i < S.d) (h : S.V (i+1) A)
    (b : ∀ x y, S.D (i+1) x → S.D (i+1) y → 0 ≤ A x y ∧ A x y ≤ 2) :
    S.V i (fun _ y => A y y) :=
  V.prod hi (V.const 0 hi) (h.add (((V.const 1 hi).sub (V.eq hi)).smul 5)) fun x y hx hy => by
    refine ⟨⟨y, S.mono hy, by rw [bit_true rfl]; omega⟩, fun z hz => ?_⟩
    have a := b y y (S.mono hy) (S.mono hy)
    have c := b z y hz (S.mono hy)
    rcases bit_cases (z = y) with ⟨h, e⟩ | ⟨h, e⟩
    · subst h; rw [e]; omega
    · rw [e]; omega

/-- The first label is visible as a column. -/
theorem V.first {i} (hi : i < S.d) : S.V i (fun _ y => bit (y = S.p)) :=
  V.prod hi (V.const 0 hi) (V.not hi (V.lt hi)) fun x y hx hy => by
    rcases bit_cases (y = S.p) with ⟨h, e⟩ | ⟨h, e⟩
    · subst h
      refine ⟨⟨S.p, S.mono hy, by rw [e, bit_true (S.irrefl _)]; rfl⟩, fun z hz => ?_⟩
      rw [e, bit_true (S.p_le hz)]; omega
    · have k : S.lt S.p y := by
        rcases S.tri S.p y with k | k | k
        · exact k
        · exact absurd k.symm h
        · exact absurd k (S.p_le hy)
      refine ⟨⟨S.p, S.mono_le (Nat.zero_le _) S.p_mem, by
        rw [e, bit_false (fun h => h k)]; rfl⟩, fun z hz => ?_⟩
      rcases bit_cases (¬S.lt z y) with ⟨_, f⟩ | ⟨_, f⟩ <;> rw [e, f] <;> omega

private theorem turn {i} (hi : i < S.d) (b : U → Int) (hb : S.V (i+1) (fun _ y => b y))
    (h : ∀ y, S.D (i+1) y → 0 ≤ b y ∧ b y ≤ 2) (hf : S.V (i+1) (fun _ y => bit (y = S.p))) :
    S.V i (fun x y => if x = y then (if x = S.p then b x else 15 + b x) else
      (10 * (1 - bit (x = S.p)) + 10 * (1 - bit (y = S.p)) + b S.p)) :=
  V.prod hi
    ((((V.const 1 hi).sub (V.eq hi)).smul 10).add
      ((((V.const 1 hi).sub hf).smul 15).add hb))
    (((V.const 1 hi).sub (V.eq hi)).smul 10) fun x y hx hy => by
    have hp : S.D (i+1) S.p := S.mono_le (Nat.zero_le _) S.p_mem
    have bp := h _ hp
    have bx := h _ (S.mono hx)
    constructor
    · by_cases e : x = y
      · subst e
        refine ⟨x, S.mono hx, ?_⟩
        rw [ite_eq_left rfl, bit_true rfl]
        by_cases k : x = S.p
        · rw [ite_eq_left k, bit_true k]; omega
        · rw [ite_eq_right k, bit_false k]; omega
      · refine ⟨S.p, hp, ?_⟩
        have : bit (S.p = y) = bit (y = S.p) := bit_comm _ _
        rw [ite_eq_right e, bit_true (rfl : S.p = S.p), this]; omega
    · intro z hz
      have bz := h _ hz
      by_cases e : x = y
      · subst e
        rw [ite_eq_left rfl]
        by_cases k : x = z
        · subst k
          rw [bit_true (rfl : x = x)]
          by_cases k : x = S.p
          · rw [ite_eq_left k, bit_true k]; omega
          · rw [ite_eq_right k, bit_false k]; omega
        · rw [bit_false k, bit_false (fun h : z = x => k h.symm)]
          by_cases l : x = S.p
          · rw [ite_eq_left l]
            rcases bit_cases (z = S.p) with ⟨_, f⟩ | ⟨_, f⟩ <;> rw [f] <;> omega
          · rw [ite_eq_right l]
            rcases bit_cases (z = S.p) with ⟨_, f⟩ | ⟨_, f⟩ <;> rw [f] <;> omega
      · rw [ite_eq_right e]
        by_cases l : z = S.p
        · subst l
          have : bit (S.p = y) = bit (y = S.p) := bit_comm _ _
          rw [bit_true (rfl : S.p = S.p), this]; omega
        · rw [bit_false l]
          rcases bit_cases (x = z) with ⟨k1, f1⟩ | ⟨k1, f1⟩ <;>
          rcases bit_cases (z = y) with ⟨k2, f2⟩ | ⟨k2, f2⟩ <;>
          rcases bit_cases (x = S.p) with ⟨_, f3⟩ | ⟨_, f3⟩ <;>
          rcases bit_cases (y = S.p) with ⟨_, f4⟩ | ⟨_, f4⟩ <;>
          first
          | exact absurd (k1.trans k2) e
          | (rw [f1, f2, f3, f4]; omega)

/-- Put a visible column function on the diagonal and zero elsewhere. -/
theorem V.toDiag {i} (hi : i < S.d) (b : U → Int) (hb : S.V (i+1) (fun _ y => b y))
    (h : ∀ y, S.D (i+1) y → 0 ≤ b y ∧ b y ≤ 2) (hf : S.V (i+1) (fun _ y => bit (y = S.p))) :
    S.V i (fun x y => if x = y then b x else 0) :=
  have hi' := Nat.le_of_lt hi
  (((turn hi b hb h hf).sub (turn hi (fun _ => 0) (V.const 0 hi) (fun _ _ => by omega) hf)).sub
    (((V.const 1 hi').sub (V.eq hi')).smul (b S.p))).congr fun x y _ _ => by
    by_cases e : x = y
    · subst e
      simp only [ite_true, bit_true]
      by_cases k : x = S.p
      · simp only [ite_eq_left k]; omega
      · simp only [ite_eq_right k]; omega
    · simp only [ite_eq_right e, bit_false e]; omega

/-- Clip off the diagonal, for a table with zero diagonal. -/
theorem V.clipOff {i A} (hi : i < S.d) (h : S.V (i+1) A)
    (b : ∀ x y, S.D (i+1) x → S.D (i+1) y → 0 ≤ A x y ∧ A x y ≤ 2)
    (z0 : ∀ x, S.D (i+1) x → A x x = 0) : S.V i (fun x y => min (A x y) 1) :=
  have hi' := Nat.le_of_lt hi
  have k : S.V i (fun x y => if x = y then 1 else 5 + min (A x y) 1) :=
    V.prod hi (((V.const 1 hi).sub (V.eq hi)).smul 5)
      ((h.add (((V.const 1 hi).sub (V.eq hi)).smul 5)).add (V.eq hi)) fun x y hx hy => by
      have bxy := b x y (S.mono hx) (S.mono hy)
      have zx := z0 x (S.mono hx)
      have zy := z0 y (S.mono hy)
      constructor
      · by_cases e : x = y
        · subst e; exact ⟨x, S.mono hx, by rw [ite_eq_left rfl, bit_true rfl]; omega⟩
        · rw [ite_eq_right e]
          by_cases l : A x y ≤ 1
          · exact ⟨x, S.mono hx, by rw [bit_true rfl, bit_false e]; omega⟩
          · exact ⟨y, S.mono hy, by rw [bit_true rfl, bit_false e]; omega⟩
      · intro z hz
        have bz := b z y hz (S.mono hy)
        by_cases e : x = y
        · subst e; rw [ite_eq_left rfl]
          rcases bit_cases (x = z) with ⟨k1, f1⟩ | ⟨k1, f1⟩
          · subst k1; rw [bit_true rfl]; omega
          · rw [f1, bit_false (fun h => k1 h.symm)]; omega
        · rw [ite_eq_right e]
          rcases bit_cases (x = z) with ⟨k1, f1⟩ | ⟨k1, f1⟩
          · subst k1; rw [bit_true rfl, bit_false e]; omega
          · rcases bit_cases (z = y) with ⟨k2, f2⟩ | ⟨k2, f2⟩
            · subst k2; rw [f1, bit_true rfl]; omega
            · rw [f1, f2]; omega
  ((k.sub (V.const 5 hi')).add ((V.eq hi').smul 4)).congr fun x y hx _ => by
    by_cases e : x = y
    · subst e; simp only [ite_true, bit_true, z0 x (S.mono hx)]; omega
    · simp only [ite_eq_right e, bit_false e]; omega

/-- Entrywise truncation at one takes five stages. -/
theorem V.clip {i A} (hi : i + 5 ≤ S.d) (h : S.V (i+5) A)
    (b : ∀ x y, S.D (i+5) x → S.D (i+5) y → 0 ≤ A x y ∧ A x y ≤ 2) :
    S.V i (fun x y => min (A x y) 1) := by
  have up : ∀ {k x}, k ≤ 5 → S.D (i+k) x → S.D (i+5) x := fun hk hx => S.mono_le (by omega) hx
  have bA : ∀ k, k ≤ 5 → ∀ x y, S.D (i+k) x → S.D (i+k) y → 0 ≤ A x y ∧ A x y ≤ 2 :=
    fun k hk x y hx hy => b x y (up hk hx) (up hk hy)
  have ba : ∀ k, k ≤ 5 → ∀ y, S.D (i+k) y → 0 ≤ A y y ∧ A y y ≤ 2 :=
    fun k hk y hy => bA k hk y y hy hy
  have col : S.V (i+4) (fun _ y => A y y) := h.readDiag (by omega) b
  have dia : S.V (i+3) (fun x y => if x = y then A x x else 0) :=
    V.toDiag (by omega) (fun y => A y y) col (ba 4 (by omega)) (V.first (by omega))
  have A3 : S.V (i+3) A := h.restrict (by omega) (by omega) 2
    fun x y hx hy => by have := b x y hx hy; omega
  have col3 : S.V (i+3) (fun _ y => A y y) := col.restrict (by omega) (by omega) 2
    fun x y _ hy => by have := ba 4 (by omega) y hy; omega
  have off : ∀ {B : U → U → Int}, S.V (i+3) B → (∀ x, B x x = A x x) →
      (∀ x y, S.D (i+3) x → S.D (i+3) y → 0 ≤ B x y ∧ B x y ≤ 2) →
      S.V (i+2) (fun x y => if x = y then 0 else min (B x y) 1) := fun {B} hB e c =>
    (V.clipOff (by omega) (hB.sub dia) (fun x y hx hy => by
      by_cases k : x = y
      · subst k; simp only [ite_true, e]; omega
      · have := c x y hx hy; simp only [ite_eq_right k]; omega)
      (fun x _ => by simp only [ite_true, e]; omega)).congr fun x y _ _ => by
      by_cases k : x = y
      · subst k; simp only [ite_true, e]; omega
      · simp only [ite_eq_right k, Int.sub_zero]
  have o1 := off A3 (fun _ => rfl) (bA 3 (by omega))
  have o2 := off col3 (fun _ => rfl) (fun _ y _ hy => ba 3 (by omega) y hy)
  have c1 : S.V (i+1) (fun _ y => min (A y y) 1) :=
    V.prod (by omega) (V.const 0 (by omega)) (o2.add ((V.eq (by omega)).smul 3))
      fun x y _ hy => by
        have a := ba 1 (by omega) y hy
        constructor
        · have : ∃ z, S.D (i+2) z ∧ z ≠ y := by
            by_cases k : S.p = y
            · exact ⟨S.q, S.mono_le (Nat.zero_le _) S.q_mem,
                fun e => S.ne_of_lt S.p_lt_q (k.trans e.symm)⟩
            · exact ⟨S.p, S.mono_le (Nat.zero_le _) S.p_mem, k⟩
          obtain ⟨z, hz, k⟩ := this
          exact ⟨z, hz, by simp only [ite_eq_right k, bit_false k]; omega⟩
        · intro z _
          by_cases k : z = y
          · simp only [ite_eq_left k, bit_true k]; omega
          · simp only [ite_eq_right k, bit_false k]; omega
  have d1 : S.V i (fun x y => if x = y then min (A x x) 1 else 0) :=
    V.toDiag (by omega) (fun y => min (A y y) 1) c1
      (fun y hy => by have := ba 1 (by omega) y hy; omega) (V.first (by omega))
  have o0 := o1.restrict (i := i) (by omega) (by omega) 2 fun x y hx hy => by
    have := bA 2 (by omega) x y hx hy
    by_cases k : x = y
    · simp only [ite_eq_left k]; omega
    · simp only [ite_eq_right k]; omega
  exact (o0.add d1).congr fun x y _ _ => by
    by_cases k : x = y
    · subst k; simp only [ite_true]; omega
    · simp only [ite_eq_right k]; omega

theorem V.and {i} {R T : U → U → Prop} (hi : i + 5 ≤ S.d)
    (h : S.V (i+5) (fun x y => bit (R x y))) (k : S.V (i+5) (fun x y => bit (T x y))) :
    S.V i (fun x y => bit (R x y ∧ T x y)) :=
  have c := ((V.not hi h).add (V.not hi k)).clip hi fun x y _ _ => by
    rcases bit_cases (¬R x y) with ⟨_, e⟩ | ⟨_, e⟩ <;>
    rcases bit_cases (¬T x y) with ⟨_, f⟩ | ⟨_, f⟩ <;> rw [e, f] <;> omega
  ((V.const 1 (by omega)).sub c).congr fun x y _ _ => by
    by_cases a : R x y <;> by_cases b : T x y <;> simp [bit, a, b] <;> omega

end Tables
end Samples
