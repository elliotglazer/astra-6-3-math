import Sections

/-! The rule with one motion. Only squares of a table are available, in place
of products of two tables. Blocks of labels separate the two factors. -/

open Classical

namespace Samples

/-- Infinite chains with squares. Tables are on positive labels, the origin
having been removed in `OneMotion`. A square is read through any function of
its entries. -/
structure Squares (U : Type u) where
  lt : U → U → Prop
  irrefl : ∀ x, ¬lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  tri : ∀ x y, lt x y ∨ x = y ∨ lt y x
  D : Nat → U → Prop
  mono1 : ∀ {i x}, D i x → D (i+1) x
  cover : ∀ x, ∃ i, D i x
  p : U
  q : U
  p_mem : D 0 p
  q_mem : D 0 q
  p_lt_q : lt p q
  p_le : ∀ x, ¬lt x p
  E : U → U → Prop
  E_lt : ∀ {t x}, E t x → lt x t
  Vis : Nat → (U → U → Int) → Prop
  ext : ∀ {i A B}, (∀ x y, D i x → D i y → A x y = B x y) → Vis i A → Vis i B
  bdd : ∀ {i A}, Vis i A → ∃ L : Int, 0 ≤ L ∧ ∀ x y, D i x → D i y → -L ≤ A x y ∧ A x y ≤ L
  flip : ∀ {i A}, Vis i A → Vis i (fun x y => A y x)
  const : ∀ {i} (c : Int), Vis i (fun _ _ => c)
  add : ∀ {i A B}, Vis i A → Vis i B → Vis i (fun x y => A x y + B x y)
  smul : ∀ {i A} (c : Int), Vis i A → Vis i (fun x y => c * A x y)
  vis_lt : ∀ {i}, Vis i (fun x y => bit (lt x y))
  vis_inc : ∀ {i}, Vis i (fun x y => bit (¬x = y ∧ ¬(E x y ∨ E y x)))
  vis_first : ∀ {i}, Vis i (fun x _ => bit (x = p))
  sq : ∀ {i A T} (G : Int → Int), Vis (i+1) A →
    (∀ x y, D i x → D i y → ∃ m, (∃ z, D (i+1) z ∧ m = A x z + A z y) ∧
      (∀ z, D (i+1) z → m ≤ A x z + A z y) ∧ T x y = G m) → Vis i T
  /-- Clause (i), with one old label. -/
  first : ∀ {i A a}, D i a → Vis (i+2) A →
    ∃ m, D (i+1) m ∧ (∀ z, D (i+2) z → A z a ≤ A m a) ∧
      ∀ x, D (i+2) x → (∀ z, D (i+2) z → A z a ≤ A x a) → ¬lt x m
  /-- Clause (a), with the empty face separately. -/
  row : ∀ {i A a}, D i a → Vis (i+2) A →
    (∀ x, D (i+2) x → (∀ z, D (i+2) z → A z a ≤ A x a) → ¬lt a x) →
    ∃ t, D (i+1) t ∧ (∀ c, D i c → lt c t) ∧
      ∀ x, D (i+2) x → (E t x ↔ ∀ z, D (i+2) z → A z a ≤ A x a)
  empty : ∀ i, ∃ t, D (i+1) t ∧ (∀ c, D i c → lt c t) ∧ ∀ x, D (i+2) x → ¬E t x

theorem bit_range (p : Prop) : 0 ≤ bit p ∧ bit p ≤ 1 := by
  rcases bit_cases p with h | h <;> omega
theorem bit_one {p : Prop} : bit p = 1 ↔ p := by
  by_cases h : p <;> simp [bit, h]

namespace Squares
variable {U : Type u} {S : Squares U}

theorem mono {i j x} (h : i ≤ j) (k : S.D i x) : S.D j x := by
  induction h with
  | refl => exact k
  | step _ ih => exact S.mono1 ih
theorem p_in (i : Nat) : S.D i S.p := mono (Nat.zero_le i) S.p_mem
theorem lt_le {x y : U} (h : S.lt x y) : ¬S.lt y x := fun k => S.irrefl _ (S.trans h k)
theorem le_trans {x y z : U} (h : ¬S.lt y x) (k : ¬S.lt z y) : ¬S.lt z x := fun l => by
  rcases S.tri z y with e | e | e
  · exact k e
  · exact h (e ▸ l)
  · exact h (S.trans e l)
theorem lt_of_le_lt {x y z : U} (h : ¬S.lt y x) (k : S.lt y z) : S.lt x z := by
  rcases S.tri x y with e | e | e
  · exact S.trans e k
  · exact e ▸ k
  · exact absurd e h
theorem lt_of_lt_le {x y z : U} (h : S.lt x y) (k : ¬S.lt z y) : S.lt x z := by
  rcases S.tri y z with e | e | e
  · exact S.trans h e
  · exact e ▸ h
  · exact absurd e k
theorem antisymm {x y : U} (h : ¬S.lt x y) (k : ¬S.lt y x) : x = y := by
  rcases S.tri x y with e | e | e
  · exact absurd e h
  · exact e
  · exact absurd e k

theorem sub {i A B} (h : S.Vis i A) (k : S.Vis i B) : S.Vis i (fun x y => A x y - B x y) :=
  S.ext (fun _ _ _ _ => by omega) (S.add h (S.smul (-1) k))
theorem vis_eq {i} : S.Vis i (fun x y => bit (x = y)) :=
  S.ext (fun x y _ _ => by
    rcases S.tri x y with k | k | k
    · rw [bit_true k, bit_false (lt_le k), bit_false (fun e : x = y => S.irrefl y (e ▸ k))]; rfl
    · subst k; rw [bit_false (S.irrefl x), bit_true rfl]; rfl
    · rw [bit_true k, bit_false (lt_le k), bit_false (fun e : x = y => S.irrefl y (e ▸ k))]; rfl)
    (sub (sub (S.const 1) S.vis_lt) (S.flip S.vis_lt))

/-- The least entry of a square exists. -/
theorem least_turn {i A} (hA : S.Vis (i+1) A) (x y : U) (hx : S.D i x) (hy : S.D i y) :
    ∃ m, (∃ z, S.D (i+1) z ∧ m = A x z + A z y) ∧ ∀ z, S.D (i+1) z → m ≤ A x z + A z y := by
  obtain ⟨L, _, h⟩ := S.bdd hA
  obtain ⟨z, hz, l⟩ := exists_min (S.D (i+1)) (fun z => A x z + A z y + 2 * L) ⟨S.p, p_in _⟩
    fun z hz => by
      have := h x z (S.mono1 hx) hz; have := h z y hz (S.mono1 hy); omega
  exact ⟨_, ⟨z, hz, rfl⟩, fun w hw => by have := l w hw; omega⟩

/-- Reading a square from a description of its least entries. -/
theorem read {i A T} (hA : S.Vis (i+1) A) (G : Int → Int)
    (h : ∀ x y m, S.D i x → S.D i y → (∃ z, S.D (i+1) z ∧ m = A x z + A z y) →
      (∀ z, S.D (i+1) z → m ≤ A x z + A z y) → T x y = G m) : S.Vis i T :=
  S.sq G hA fun x y hx hy =>
    let ⟨m, a, b⟩ := least_turn hA x y hx hy
    ⟨m, a, b, h x y m hx hy a b⟩

/-! ### Available tables -/

/-- Visible on every sample. -/
def Av (S : Squares U) (A : U → U → Int) : Prop := ∀ i, S.Vis i A

theorem Av.diag {A : U → U → Int} (h : S.Av A) (F : Int → Int) :
    S.Av (fun x y => if x = y then F (A x x) else 0) := fun i => by
  obtain ⟨L, L0, b⟩ := S.bdd (h (i+1))
  refine read (S.add (h (i+1)) (S.smul (4*L+1) (sub (S.const 1) vis_eq)))
    (fun m => if m ≤ 2*L then F (m/2) else 0) fun x y m hx hy ⟨z, hz, e⟩ l => ?_
  have b1 := b x z (S.mono1 hx) hz
  have b2 := b z y hz (S.mono1 hy)
  have bx := b x x (S.mono1 hx) (S.mono1 hx)
  have lx := l x (S.mono1 hx)
  have bxy := b x y (S.mono1 hx) (S.mono1 hy)
  by_cases k : x = y
  · subst k
    have : m = 2 * A x x := by
      by_cases q : x = z
      · subst q; rw [bit_true rfl] at e; omega
      · rw [bit_true rfl] at lx; rw [bit_false q, bit_false (Ne.symm q)] at e; omega
    rw [ite_eq_left rfl, ite_eq_left (by omega)]
    congr 1; omega
  · rw [ite_eq_right k, ite_eq_right]
    by_cases q : x = z
    · subst q; rw [bit_true rfl, bit_false k] at e; omega
    · rw [bit_false q] at e
      rcases bit_cases (z = y) with ⟨_, f⟩ | ⟨_, f⟩ <;> rw [f] at e <;> omega

/-- Available tables admit any function of their entries. -/
theorem Av.map {A : U → U → Int} (h : S.Av A) (F : Int → Int) : S.Av (fun x y => F (A x y)) := by
  have h0 : S.Av (fun x y => A x y - if x = y then A x x else 0) := fun i =>
    sub (h i) (h.diag (fun x => x) i)
  have off : S.Av (fun x y => if x = y then 0 else F (A x y)) := fun i => by
    obtain ⟨L, L0, b⟩ := S.bdd (h0 (i+1))
    refine read (S.add (h0 (i+1)) (S.smul (4*L+1) (sub (S.const 1) vis_eq)))
      (fun m => if m < 3*L+1 then 0 else F (m-(4*L+1))) fun x y m hx hy ⟨z, hz, e⟩ l => ?_
    have b1 := b x z (S.mono1 hx) hz
    have b2 := b z y hz (S.mono1 hy)
    have lx := l x (S.mono1 hx)
    have bxy := b x y (S.mono1 hx) (S.mono1 hy)
    by_cases k : x = y
    · subst k
      rw [ite_eq_left rfl, bit_true rfl] at lx
      rw [ite_eq_left rfl, ite_eq_left (by omega)]
    · rw [ite_eq_left rfl, ite_eq_right k, bit_true rfl, bit_false k] at lx
      rw [ite_eq_right k] at bxy
      have : m = 4*L+1 + A x y := by
        by_cases q : x = z
        · subst q
          rw [ite_eq_left rfl, ite_eq_right k, bit_true rfl, bit_false k] at e; omega
        · rcases bit_cases (z = y) with ⟨g, f⟩ | ⟨g, f⟩
          · subst g
            rw [ite_eq_right q, ite_eq_left rfl, bit_false q, bit_true rfl] at e; omega
          · rw [bit_false q, f] at e; omega
      rw [ite_eq_right k, ite_eq_right (by omega)]
      congr 1; omega
  exact fun i => S.ext (fun x y _ _ => by
    by_cases k : x = y
    · subst k; rw [ite_eq_left rfl, ite_eq_left rfl]; omega
    · rw [ite_eq_right k, ite_eq_right k]; omega) (S.add (off i) (h.diag F i))

/-- Relations with available indicators. -/
def B (S : Squares U) (R : U → U → Prop) : Prop := S.Av fun x y => bit (R x y)

theorem B.iff {R Q : U → U → Prop} (h : S.B R) (e : ∀ x y, R x y ↔ Q x y) : S.B Q := by
  have : R = Q := funext fun x => funext fun y => propext (e x y)
  exact this ▸ h
theorem B.flip {R : U → U → Prop} (h : S.B R) : S.B (fun x y => R y x) := fun i => S.flip (h i)
theorem B.not {R : U → U → Prop} (h : S.B R) : S.B (fun x y => ¬R x y) := fun i =>
  S.ext (fun x y _ _ => by
    dsimp only
    rcases bit_cases (R x y) with ⟨a, e⟩ | ⟨a, e⟩
    · rw [e, bit_false (not_not_intro a)]; rfl
    · rw [e, bit_true a]; rfl) (sub (S.const 1) (h i))
theorem B.and {R Q : U → U → Prop} (h : S.B R) (k : S.B Q) : S.B (fun x y => R x y ∧ Q x y) :=
  fun i => S.ext (fun x y _ _ => by
    dsimp only
    rcases bit_cases (R x y) with ⟨a, e⟩ | ⟨a, e⟩ <;> rcases bit_cases (Q x y) with ⟨b, f⟩ | ⟨b, f⟩ <;>
      rw [e, f] <;> simp [bit, a, b])
    (Av.map (A := fun x y => bit (R x y) + bit (Q x y)) (fun i => S.add (h i) (k i))
      (fun m => if m = 2 then 1 else 0) i)
theorem B.or {R Q : U → U → Prop} (h : S.B R) (k : S.B Q) : S.B (fun x y => R x y ∨ Q x y) :=
  (h.not.and k.not).not.iff fun x y => by
    by_cases a : R x y <;> by_cases b : Q x y <;> simp [a, b]
theorem B.const (p : Prop) : S.B (fun _ _ => p) := fun _ => S.const _
theorem B.eq : S.B (fun x y => x = y) := fun _ => vis_eq
theorem B.lt : S.B S.lt := fun _ => S.vis_lt
theorem B.exLt {R : Nat → U → U → Prop} (h : ∀ n, S.B (R n)) :
    ∀ N, S.B (fun x y => ∃ n, n < N ∧ R n x y)
  | 0 => (B.const False).iff fun _ _ => ⟨False.elim, fun ⟨_, h, _⟩ => by omega⟩
  | N+1 => ((B.exLt h N).or (h N)).iff fun x y => by
    constructor
    · rintro (⟨n, a, b⟩ | b)
      · exact ⟨n, by omega, b⟩
      · exact ⟨N, by omega, b⟩
    · rintro ⟨n, a, b⟩
      by_cases e : n = N
      · exact .inr (e ▸ b)
      · exact .inl ⟨n, by omega, b⟩
theorem B.E : S.B S.E :=
  (B.lt.flip.and (B.not (R := fun x y => ¬x = y ∧ ¬(S.E x y ∨ S.E y x)) fun _ => S.vis_inc)).iff
    fun x y => by
      constructor
      · rintro ⟨l, n⟩
        apply Classical.byContradiction
        intro e
        refine n ⟨fun h => S.irrefl y (h ▸ l), fun h => ?_⟩
        rcases h with h | h
        · exact e h
        · exact lt_le l (S.E_lt h)
      · exact fun h => ⟨S.E_lt h, fun n => n.2 (.inl h)⟩
theorem B.isp : S.B (fun x _ => x = S.p) := fun _ => S.vis_first

/-- The column at the first label, as a unary class. -/
theorem B.una {R : U → U → Prop} (h : S.B R) : S.B (fun x _ => R x S.p) := by
  have hN : S.B (fun x z => x = S.p ∨ (z = S.p ∧ R x z)) := B.isp.or (B.isp.flip.and h)
  have k : S.B (fun x _ => x = S.p ∨ R x S.p) := fun i => by
    refine read (sub (S.const 1) (hN (i+1))) (fun m => if m = 0 then 1 else 0)
      fun x y m hx hy ⟨z, hz, e⟩ l => ?_
    dsimp only at e l
    by_cases c : x = S.p ∨ R x S.p
    · have := l S.p (p_in _)
      rw [bit_true (c.imp id fun h => ⟨rfl, h⟩), bit_true (.inl rfl)] at this
      have := bit_range (x = S.p ∨ (z = S.p ∧ R x z))
      have := bit_range (z = S.p ∨ (y = S.p ∧ R z y))
      rw [bit_true c, ite_eq_left (by omega)]
    · have : ¬(x = S.p ∨ (z = S.p ∧ R x z)) := fun h => c (h.imp id fun h : z = S.p ∧ R x z => h.1 ▸ h.2)
      rw [bit_false this] at e
      have := bit_range (z = S.p ∨ (y = S.p ∧ R z y))
      rw [bit_false c, ite_eq_right (by omega)]
  refine (k.and (B.isp.not.or (B.const (R S.p S.p)))).iff fun x _ => ?_
  by_cases e : x = S.p
  · subst e; simp
  · simp [e]

/-! ### First occurrence -/

/-- One descent for a cost visible on one sample. -/
theorem one {i a K} (ha : S.D i a) (hK : S.Vis (i+2) K) (k0 : ∀ x, S.D (i+2) x → 0 ≤ K x a)
    {x} (hx : S.D (i+2) x) (h : K x a = 0) :
    ∃ m, S.D (i+1) m ∧ K m a = 0 ∧ ∀ z, S.D (i+2) z → K z a = 0 → ¬S.lt z m := by
  obtain ⟨m, hm, a1, l⟩ := S.first ha (S.smul (-1) hK)
  have := a1 x hx
  have := k0 m (S.mono1 hm)
  refine ⟨m, hm, by omega, fun z hz e => l z hz fun w hw => ?_⟩
  have := k0 w hw; omega

theorem B.least {R : U → U → Prop} (h : S.B R) {i a} (ha : S.D i a) (k : ∃ x, R x a) :
    ∃ m, S.D (i+1) m ∧ R m a ∧ ∀ z, R z a → ¬S.lt z m := by
  -- a witness is replaced by one that is no larger, one stage at a time
  have down : ∀ n x, S.D (i+1+n) x → R x a → ∃ m, S.D (i+1) m ∧ R m a ∧ ¬S.lt x m := by
    intro n
    induction n with
    | zero => exact fun x hx r => ⟨x, hx, r, S.irrefl x⟩
    | succ n ih =>
      intro x hx r
      obtain ⟨m, hm, m0, l⟩ := one (i := i+n) (K := fun x y => bit (¬R x y)) (mono (by omega) ha)
        (h.not _) (fun _ _ => (bit_range _).1) (x := x) (by
          rwa [show i+n+2 = i+1+(n+1) by omega]) (bit_false (not_not_intro r))
      have rm : R m a := Classical.byContradiction fun q => by rw [bit_true q] at m0; omega
      obtain ⟨m', hm', r', l'⟩ := ih m (by rwa [show i+1+n = i+n+1 by omega]) rm
      exact ⟨m', hm', r', le_trans l' (l x (by rwa [show i+n+2 = i+1+(n+1) by omega])
        (bit_false (not_not_intro r)))⟩
  obtain ⟨x, r⟩ := k
  obtain ⟨n, hn⟩ := S.cover x
  obtain ⟨y, hy, ry, _⟩ := down n x (mono (by omega) hn) r
  obtain ⟨m, hm, m0, l⟩ := one (i := i) (K := fun x y => bit (¬R x y)) ha (h.not _)
    (fun _ _ => (bit_range _).1) (S.mono1 hy) (bit_false (not_not_intro ry))
  refine ⟨m, hm, Classical.byContradiction fun q => by rw [bit_true q] at m0; omega, fun z rz => ?_⟩
  obtain ⟨n, hn⟩ := S.cover z
  obtain ⟨z', hz', rz', l'⟩ := down n z (mono (by omega) hn) rz
  exact le_trans (l z' (S.mono1 hz') (bit_false (not_not_intro rz'))) l'

/-- A bounded section is a row on the next two samples. -/
theorem request {R : U → U → Prop} (h : S.B R) {i a} (ha : S.D i a) (b : ∀ x, R x a → ¬S.lt a x) :
    ∃ t, S.D (i+1) t ∧ (∀ c, S.D i c → S.lt c t) ∧ ∀ x, S.D (i+2) x → (S.E t x ↔ R x a) := by
  by_cases ne : ∃ x, S.D (i+2) x ∧ R x a
  · obtain ⟨m, hm, rm⟩ := ne
    have f : ∀ x, S.D (i+2) x → ((∀ z, S.D (i+2) z → bit (R z a) ≤ bit (R x a)) ↔ R x a) := by
      intro x _
      refine ⟨fun k => ?_, fun k z _ => by rw [bit_true k]; exact (bit_range _).2⟩
      have := k m hm
      rw [bit_true rm] at this
      exact bit_one.1 (by have := bit_range (R x a); omega)
    obtain ⟨t, ht, l, r⟩ := S.row ha (h (i+2)) fun x hx k => b x ((f x hx).1 k)
    exact ⟨t, ht, l, fun x hx => (r x hx).trans (f x hx)⟩
  · obtain ⟨t, ht, l, r⟩ := S.empty i
    exact ⟨t, ht, l, fun x hx => ⟨fun e => absurd e (r x hx), fun e => absurd ⟨x, hx, e⟩ ne⟩⟩

/-! ### Blocks -/

/-- The first label, the labels whose row omits it, and those whose row has it. -/
noncomputable def κ (S : Squares U) (x : U) : Nat := if x = S.p then 0 else if S.E x S.p then 2 else 1

theorem κ_zero {x : U} : S.κ x = 0 ↔ x = S.p := by
  unfold κ
  by_cases h : x = S.p <;> by_cases k : S.E x S.p <;> simp [h, k]
theorem κ_two {x : U} : S.κ x = 2 ↔ S.E x S.p := by
  unfold κ
  by_cases h : x = S.p
  · subst h; simp only [ite_true]
    exact ⟨fun h => by omega, fun h => absurd (S.E_lt h) (S.irrefl _)⟩
  · by_cases k : S.E x S.p <;> simp [h, k]
theorem κ_lt (x : U) : S.κ x < 3 := by
  unfold κ
  by_cases h : x = S.p <;> by_cases k : S.E x S.p <;> simp [h, k]
theorem B.κ (a : Nat) : S.B (fun x _ => S.κ x = a) := by
  have h0 : S.B (fun x _ => S.κ x = 0) := B.isp.iff fun _ _ => κ_zero.symm
  have h2 : S.B (fun x _ => S.κ x = 2) := B.E.una.iff fun _ _ => κ_two.symm
  match a with
  | 0 => exact h0
  | 2 => exact h2
  | 1 => exact (h0.not.and h2.not).iff fun x _ => by have := κ_lt (S := S) x; omega
  | n+3 => exact (B.const False).iff fun x _ => ⟨False.elim, fun h => by
      have := κ_lt (S := S) x; rw [h] at this; omega⟩

/-- **The zero test between blocks.** Zero paths of a nonnegative table are
visible in one step, with endpoints in prescribed blocks. -/
theorem paths {i M} (a c : Nat) (hM : S.Vis (i+1) M) (M0 : ∀ x y, S.D (i+1) x → S.D (i+1) y → 0 ≤ M x y) :
    S.Vis i (fun x y => bit (S.κ x = a ∧ S.κ y = c ∧ ∃ z, S.D (i+1) z ∧ M x z = 0 ∧ M z y = 0)) := by
  obtain ⟨L, L0, b⟩ := S.bdd hM
  by_cases ac : a = c
  · subst ac
    -- a discount on the diagonal outside the block
    refine read (sub hM (S.smul (2*L+1) (B.and B.eq (B.κ a).not (i+1))))
      (fun m => if m = 0 then 1 else 0) fun x y m hx hy ⟨z, hz, e⟩ l => ?_
    have b1 := b x z (S.mono1 hx) hz
    have b2 := b z y hz (S.mono1 hy)
    have p1 := M0 x z (S.mono1 hx) hz
    have p2 := M0 z y hz (S.mono1 hy)
    dsimp only at e l
    by_cases kx : S.κ x = a
    · by_cases ky : S.κ y = a
      · have q1 : ∀ w, bit (x = w ∧ ¬S.κ x = a) = 0 := fun w => bit_false fun h => h.2 kx
        have q2 : ∀ w, bit (w = y ∧ ¬S.κ w = a) = 0 := fun w => bit_false fun h => h.2 (h.1 ▸ ky)
        rw [q1, q2] at e
        by_cases m0 : m = 0
        · rw [ite_eq_left m0, bit_true ⟨kx, ky, z, hz, by omega, by omega⟩]
        · rw [ite_eq_right m0, bit_false]
          rintro ⟨_, _, w, hw, e1, e2⟩
          have := l w hw
          rw [q1, q2, e1, e2] at this; omega
      · have := l y (S.mono1 hy)
        rw [bit_true (p := y = y ∧ ¬S.κ y = a) ⟨rfl, ky⟩] at this
        have := (b x y (S.mono1 hx) (S.mono1 hy)).2
        have := (b y y (S.mono1 hy) (S.mono1 hy)).2
        have r := bit_range (x = y ∧ ¬S.κ x = a)
        have := Int.mul_nonneg (by omega : 0 ≤ 2*L+1) r.1
        rw [ite_eq_right (by omega), bit_false fun h => ky h.2.1]
    · have := l x (S.mono1 hx)
      rw [bit_true (p := x = x ∧ ¬S.κ x = a) ⟨rfl, kx⟩] at this
      have := (b x x (S.mono1 hx) (S.mono1 hx)).2
      have := (b x y (S.mono1 hx) (S.mono1 hy)).2
      have r := bit_range (x = y ∧ ¬S.κ x = a)
      have := Int.mul_nonneg (by omega : 0 ≤ 2*L+1) r.1
      rw [ite_eq_right (by omega), bit_false fun h => kx h.1]
  · -- potentials separating the two blocks
    have hv := S.smul (2*L+1) (sub (sub (B.κ (S := S) a (i+1)) (B.κ (S := S) c (i+1)))
      (S.flip (sub (B.κ (S := S) a (i+1)) (B.κ (S := S) c (i+1)))))
    refine read (S.add hM hv) (fun m => if m = 2*(2*L+1) then 1 else 0) fun x y m hx hy ⟨z, hz, e⟩ l => ?_
    have b1 := b x z (S.mono1 hx) hz
    have b2 := b z y hz (S.mono1 hy)
    have p1 := M0 x z (S.mono1 hx) hz
    have p2 := M0 z y hz (S.mono1 hy)
    dsimp only at e l
    have tel : ∀ u v w N : Int, N * (u - v) + N * (v - w) = N * (u - w) := by
      intro u v w N; rw [← Int.mul_add]; congr 1; omega
    have e' : m = M x z + M z y + (2*L+1) * (bit (S.κ x = a) - bit (S.κ x = c) -
        (bit (S.κ y = a) - bit (S.κ y = c))) := by rw [← tel _ (bit (S.κ z = a) - bit (S.κ z = c))]; omega
    by_cases k : S.κ x = a ∧ S.κ y = c
    · have f1 := bit_true k.1
      have f2 := bit_true k.2
      have f3 := bit_false (p := S.κ x = c) fun h => ac (k.1.symm.trans h)
      have f4 := bit_false (p := S.κ y = a) fun h => ac (h.symm.trans k.2)
      rw [f1, f2, f3, f4] at e'
      by_cases m0 : m = 2*(2*L+1)
      · rw [ite_eq_left m0, bit_true ⟨k.1, k.2, z, hz, by omega, by omega⟩]
      · rw [ite_eq_right m0, bit_false]
        rintro ⟨_, _, w, hw, e1, e2⟩
        have := l w hw
        have t := tel (bit (S.κ x = a) - bit (S.κ x = c)) (bit (S.κ w = a) - bit (S.κ w = c))
          (bit (S.κ y = a) - bit (S.κ y = c)) (2*L+1)
        rw [f1, f2, f3, f4] at this t
        omega
    · rw [bit_false fun h => k ⟨h.1, h.2.1⟩, ite_eq_right]
      rcases bit_cases (S.κ x = a) with ⟨h1, f1⟩ | ⟨h1, f1⟩ <;>
      rcases bit_cases (S.κ y = c) with ⟨h2, f2⟩ | ⟨h2, f2⟩ <;>
      rcases bit_cases (S.κ x = c) with ⟨h3, f3⟩ | ⟨h3, f3⟩ <;>
      rcases bit_cases (S.κ y = a) with ⟨h4, f4⟩ | ⟨h4, f4⟩ <;>
      rw [f1, f2, f3, f4] at e' <;> first | omega | exact absurd ⟨h1, h2⟩ k

/-- A product of an available relation and the zeros of a cost, through a
middle block. The cost is one off its rectangle. -/
theorem leg {i a b c K} {R : U → U → Prop} (ne : ¬(a = b ∧ b = c)) (hR : S.B R)
    (hK : S.Vis (i+1) K) (K0 : ∀ x y, 0 ≤ K x y) (off : ∀ x y, ¬(S.κ x = b ∧ S.κ y = c) → K x y = 1) :
    S.Vis i (fun x y => bit (S.κ x = a ∧ S.κ y = c ∧
      ∃ z, S.D (i+1) z ∧ S.κ z = b ∧ R x z ∧ K z y = 0)) := by
  have hN : S.B (fun x z => S.κ x = a ∧ S.κ z = b ∧ R x z) := (B.κ a).and ((B.κ b).flip.and hR)
  have zero : ∀ x z, K x z - bit (S.κ x = a ∧ S.κ z = b ∧ R x z) = 0 ↔
      (S.κ x = a ∧ S.κ z = b ∧ R x z) ∨ K x z = 0 := by
    intro x z
    rcases bit_cases (S.κ x = a ∧ S.κ z = b ∧ R x z) with ⟨h, e⟩ | ⟨h, e⟩
    · have := off x z fun k => ne ⟨h.1.symm.trans k.1, h.2.1.symm.trans k.2⟩
      exact ⟨fun _ => .inl h, fun _ => by omega⟩
    · rw [e]; exact ⟨fun k => .inr (by omega), fun k => by
        have := k.resolve_left h; omega⟩
  have on : ∀ {x y}, K x y = 0 → S.κ x = b ∧ S.κ y = c := fun {x y} h =>
    Classical.byContradiction fun n => by have := off x y n; omega
  refine S.ext (fun x y _ _ => congrArg bit (propext ?_)) (paths a c (sub hK (hN (i+1))) fun x y _ _ => ?_)
  · constructor
    · rintro ⟨hx, hy, z, hz, e1, e2⟩
      refine ⟨hx, hy, z, hz, ?_⟩
      rcases (zero _ _).1 e1 with h | h <;> rcases (zero _ _).1 e2 with k | k
      · exact absurd ⟨k.1.symm.trans h.2.1, k.2.1.symm.trans hy⟩ ne
      · exact ⟨h.2.1, h.2.2, k⟩
      · have := on h; have := k.1; have := k.2.1; exact absurd (by omega) ne
      · have := on h; have := on k; exact absurd (by omega) ne
    · rintro ⟨hx, hy, z, hz, k, r, e⟩
      exact ⟨hx, hy, z, hz, (zero _ _).2 (.inl ⟨hx, k, r⟩), (zero _ _).2 (.inr e)⟩
  · dsimp only
    rcases bit_cases (S.κ x = a ∧ S.κ y = b ∧ R x y) with ⟨h, e⟩ | ⟨h, e⟩
    · have := off x y fun k => ne ⟨h.1.symm.trans k.1, h.2.1.symm.trans k.2⟩
      omega
    · have := K0 x y; omega

/-- Composition through a block of the next sample. -/
theorem comp1 {a b c : Nat} {R Q : U → U → Prop} (ne : ¬(a = b ∧ b = c)) (hR : S.B R) (hQ : S.B Q) (i : Nat) :
    S.Vis i (fun x y => bit (S.κ x = a ∧ S.κ y = c ∧
      ∃ z, S.D (i+1) z ∧ S.κ z = b ∧ R x z ∧ Q z y)) := by
  refine S.ext (fun x y _ _ => congrArg bit (propext ?_)) (leg (K := fun x y =>
    bit (¬(S.κ x = b ∧ S.κ y = c ∧ Q x y))) ne hR (((B.κ b).and ((B.κ c).flip.and hQ)).not (i+1))
    (fun _ _ => (bit_range _).1) fun x y h => bit_true fun k => h ⟨k.1, k.2.1⟩)
  have z0 : ∀ q : Prop, bit (¬q) = 0 ↔ q := fun q => by
    by_cases h : q
    · simp [bit, h]
    · simp [bit, h]
  constructor
  · rintro ⟨hx, hy, z, hz, k, r, e⟩
    exact ⟨hx, hy, z, hz, k, r, ((z0 _).1 e).2.2⟩
  · rintro ⟨hx, hy, z, hz, k, r, e⟩
    exact ⟨hx, hy, z, hz, k, r, (z0 _).2 ⟨k, hy, e⟩⟩

/-- A visible bit between different blocks restricts to earlier samples. -/
theorem restrict {i j a c} {R : U → U → Prop} (ac : a ≠ c) (hij : i ≤ j)
    (h : S.Vis j (fun x y => bit (R x y))) (s : ∀ x y, R x y → S.κ x = a ∧ S.κ y = c) :
    S.Vis i (fun x y => bit (R x y)) := by
  induction hij with
  | refl => exact h
  | step k ih =>
    refine ih (S.ext (fun x y hx _ => congrArg bit (propext ?_)) (leg (a := a) (b := a) (c := c)
      (K := fun x y => 1 - bit (R x y)) (fun h => ac h.2) B.eq (sub (S.const 1) h)
      (fun x y => by have := bit_range (R x y); omega)
      fun x y n => by rw [bit_false fun r => n (s x y r)]; rfl))
    constructor
    · rintro ⟨_, _, z, _, _, rfl, e⟩
      exact bit_one.1 (by omega)
    · intro r
      exact ⟨(s x y r).1, (s x y r).2, x, S.mono1 hx, (s x y r).1, rfl, by rw [bit_true r]; rfl⟩

end Squares
end Samples
