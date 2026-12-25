import Cycle

/-! A chain satisfying every clause, built from a long well-order in which all
bounded sets occur as rows arbitrarily late. The samples are initial segments. -/

open Classical

namespace Samples

/-- Names for tables, closed under the operations in `Tables`. -/
inductive Code
  | const (c : Int) | lt | gt | row | wor
  | add (a b : Code) | smul (c : Int) (a : Code) | prod (a b : Code)

/-- The properties of the ordinals used below. `small` bounds any family
indexed by table names and two labels from an initial segment. -/
structure Long (U : Type u) where
  lt : U → U → Prop
  irrefl : ∀ x, ¬lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  tri : ∀ x y, lt x y ∨ x = y ∨ lt y x
  least : ∀ A : U → Prop, (∃ x, A x) → ∃ m, A m ∧ ∀ x, A x → ¬lt x m
  E : U → U → Prop
  E_lt : ∀ {t x}, E t x → lt x t
  late : ∀ (A : U → Prop) b, (∀ x, A x → ¬lt b x) → ∀ h, ∃ t, lt h t ∧ ∀ x, E t x ↔ A x
  twins : ∀ X : U → Prop, (∀ b, ∃ x, X x ∧ lt b x) → ∀ c, ∃ u v, X u ∧ X v ∧ u ≠ v ∧
    ∀ k, ¬lt c k → (E u k ↔ E v k)
  small : ∀ (c : U) (f : Code → U → U → U), ∃ b, ∀ T x y, ¬lt c x → ¬lt c y → ¬lt b (f T x y)
  w : U
  z : U
  z_lt : lt z w
  limit : ∀ x, lt x w → ∃ y, lt x y ∧ lt y w

namespace Long
variable {U : Type u} (O : Long U)

/-- The least value of a function, when it is attained. -/
noncomputable def minOf (f : U → Int) : Int :=
  if h : ∃ z, ∀ w, f z ≤ f w then f h.choose else 0

noncomputable def eval : Code → U → U → Int
  | .const c, _, _ => c
  | .lt, x, y => bit (O.lt x y)
  | .gt, x, y => bit (O.lt y x)
  | .row, x, t => bit (O.E t x)
  | .wor, t, x => bit (O.E t x)
  | .add a b, x, y => eval a x y + eval b x y
  | .smul c a, x, y => c * eval a x y
  | .prod a b, x, y => minOf fun z => eval a x z + eval b z y

theorem minOf_spec {f : U → Int} (ne : Nonempty U) {L : Int} (h : ∀ x, -L ≤ f x) :
    (∃ z, minOf f = f z) ∧ ∀ z, minOf f ≤ f z := by
  obtain ⟨x0⟩ := ne
  obtain ⟨m, _, hm⟩ := exists_min (fun _ : U => True) (fun x => f x + L) ⟨x0, trivial⟩
    (fun x _ => by have := h x; omega)
  have k : ∃ z, ∀ w, f z ≤ f w := ⟨m, fun w => by have := hm w trivial; omega⟩
  have e : minOf f = f k.choose := dite_eq_left k
  exact ⟨⟨_, e⟩, fun z => e ▸ k.choose_spec z⟩

theorem bounded : ∀ T, ∃ L, ∀ x y, -L ≤ O.eval T x y ∧ O.eval T x y ≤ L
  | .const c => ⟨c.natAbs, fun _ _ => by simp only [eval]; omega⟩
  | .lt => ⟨1, fun x y => by have := bit_cases (O.lt x y); simp only [eval]; omega⟩
  | .gt => ⟨1, fun x y => by have := bit_cases (O.lt y x); simp only [eval]; omega⟩
  | .row => ⟨1, fun x y => by have := bit_cases (O.E y x); simp only [eval]; omega⟩
  | .wor => ⟨1, fun x y => by have := bit_cases (O.E x y); simp only [eval]; omega⟩
  | .add a b => by
    obtain ⟨L, h⟩ := bounded a
    obtain ⟨M, k⟩ := bounded b
    exact ⟨L+M, fun x y => by have := h x y; have := k x y; simp only [eval]; omega⟩
  | .smul c a => by
    obtain ⟨L, h⟩ := bounded a
    refine ⟨c.natAbs * L, fun x y => ?_⟩
    have := h x y
    simp only [eval]
    have p : (0:Int) ≤ c.natAbs := by omega
    have h1 := Int.mul_le_mul_of_nonneg_left this.1 p
    have h2 := Int.mul_le_mul_of_nonneg_left this.2 p
    rw [Int.mul_neg] at h1
    rcases Int.natAbs_eq c with e | e
    · rw [← e] at h1 h2 ⊢; exact ⟨h1, h2⟩
    · have : c * O.eval a x y = -(c.natAbs * O.eval a x y) := by
        rw [← Int.neg_mul, ← e]
      omega
  | .prod a b => by
    obtain ⟨L, h⟩ := bounded a
    obtain ⟨M, k⟩ := bounded b
    refine ⟨L+M, fun x y => ?_⟩
    obtain ⟨⟨z, e⟩, _⟩ := minOf_spec (f := fun z => O.eval a x z + O.eval b z y) ⟨O.w⟩ (L := L+M)
      (fun z => by have := h x z; have := k z y; omega)
    have := h x z; have := k z y
    simp only [eval]; omega

/-- The global maximizers of a column. -/
def Max (T : Code) (a x : U) : Prop := ∀ z, O.eval T z a ≤ O.eval T x a

theorem exists_Max (T : Code) (a : U) : ∃ x, O.Max T a x := by
  obtain ⟨L, h⟩ := O.bounded T
  obtain ⟨m, _, hm⟩ := exists_min (fun _ : U => True) (fun x => L - O.eval T x a) ⟨O.w, trivial⟩
    (fun x _ => by have := h x a; omega)
  exact ⟨m, fun z => by have := hm z trivial; omega⟩

/-- Everything the sample after the one ending at `c` must contain. -/
structure Next (c c' : U) : Prop where
  grow : O.lt c c'
  turn : ∀ a b x y, ¬O.lt c x → ¬O.lt c y → ∃ z, ¬O.lt c' z ∧
    ∀ v, O.eval a x z + O.eval b z y ≤ O.eval a x v + O.eval b v y
  first : ∀ T a, ¬O.lt c a → ∃ m, ¬O.lt c' m ∧ O.Max T a m ∧ ∀ x, O.Max T a x → ¬O.lt x m
  far : ∀ T a, ¬O.lt c a → (∃ x, O.Max T a x ∧ O.lt c x) → ∃ x, ¬O.lt c' x ∧ O.Max T a x ∧ O.lt c x
  row : ∀ T a, ¬O.lt c a → (∀ x, O.Max T a x → ¬O.lt c x) →
    ∃ t, ¬O.lt c' t ∧ O.lt c t ∧ ∀ x, O.E t x ↔ O.Max T a x
  empty : ∃ t, ¬O.lt c' t ∧ O.lt c t ∧ ∀ x, ¬O.E t x
  unbounded : ∀ T a, ¬O.lt c a → (∃ g, ¬O.lt c' g ∧ ∀ x, O.Max T a x → ¬O.lt g x) ∨
    ∃ u v, (¬O.lt c' u ∧ ¬O.lt c' v) ∧ O.Max T a u ∧ O.Max T a v ∧ u ≠ v ∧
      ∀ k, ¬O.lt c k → (O.E u k ↔ O.E v k)

theorem le_trans {x y z : U} (h : ¬O.lt y x) (k : ¬O.lt z y) : ¬O.lt z x := fun l => by
  rcases O.tri z y with e | e | e
  · exact k e
  · exact h (e ▸ l)
  · exact h (O.trans e l)
theorem lt_of_le_lt {x y z : U} (h : ¬O.lt y x) (k : O.lt y z) : O.lt x z := by
  rcases O.tri x y with e | e | e
  · exact O.trans e k
  · exact e ▸ k
  · exact absurd e h
theorem lt_le {x y : U} (h : O.lt x y) : ¬O.lt y x := fun k => O.irrefl _ (O.trans h k)
theorem ub (a b : U) : ∃ m, ¬O.lt m a ∧ ¬O.lt m b := by
  rcases O.tri a b with l | l | l
  · exact ⟨b, O.lt_le l, O.irrefl b⟩
  · exact ⟨a, O.irrefl a, l ▸ O.irrefl a⟩
  · exact ⟨a, O.irrefl a, O.lt_le l⟩

/-- Bound one kind of request over a whole sample. -/
theorem request (c : U) (P : Code → U → U → U → Prop) :
    ∃ b, ∀ b', ¬O.lt b' b → ∀ T x y, ¬O.lt c x → ¬O.lt c y → (∃ z, P T x y z) →
      ∃ z, ¬O.lt b' z ∧ P T x y z := by
  obtain ⟨b, hb⟩ := O.small c fun T x y => if h : ∃ z, P T x y z then h.choose else c
  refine ⟨b, fun b' l T x y hx hy h => ⟨h.choose, ?_, h.choose_spec⟩⟩
  have := hb T x y hx hy
  rw [dite_eq_left h] at this
  exact O.le_trans this l

theorem exists_next (c : U) : ∃ c', O.Next c c' := by
  obtain ⟨b1, h1⟩ := O.request c fun T x y z => ∀ a b, T = .prod a b →
    ∀ v, O.eval a x z + O.eval b z y ≤ O.eval a x v + O.eval b v y
  obtain ⟨b2, h2⟩ := O.request c fun T a _ m => O.Max T a m ∧ ∀ x, O.Max T a x → ¬O.lt x m
  obtain ⟨b3, h3⟩ := O.request c fun T a _ x => O.Max T a x ∧ O.lt c x
  obtain ⟨b4, h4⟩ := O.request c fun T a _ t => O.lt c t ∧ ∀ x, O.E t x ↔ O.Max T a x
  obtain ⟨e, le, he⟩ := O.late (fun _ => False) c (fun _ h => h.elim) c
  obtain ⟨b5, h5⟩ := O.request c fun T a _ g => ∀ x, O.Max T a x → ¬O.lt g x
  obtain ⟨b6, h6⟩ := O.request c fun T a _ m => ∃ u v, (¬O.lt m u ∧ ¬O.lt m v) ∧ O.Max T a u ∧
    O.Max T a v ∧ u ≠ v ∧ ∀ k, ¬O.lt c k → (O.E u k ↔ O.E v k)
  obtain ⟨m1, a1, a2⟩ := O.ub b1 b2
  obtain ⟨m2, a3, a4⟩ := O.ub b3 b4
  obtain ⟨m3, a5, a6⟩ := O.ub b5 b6
  obtain ⟨m4, a7, a8⟩ := O.ub m1 m2
  obtain ⟨m5, a9, a10⟩ := O.ub m3 e
  obtain ⟨m, a11, a12⟩ := O.ub m4 m5
  have l1 := O.le_trans a7 a11
  have l2 := O.le_trans a8 a11
  have l3 := O.le_trans a9 a12
  have l4 := O.le_trans a10 a12
  refine ⟨m, ?_, fun a b x y hx hy => ?_, fun T a ha => ?_, fun T a ha h => ?_, fun T a ha h => ?_,
    ⟨e, l4, le, fun x h => (he x).1 h⟩, fun T a ha => ?_⟩
  · rcases O.tri c m with t | t | t
    · exact t
    · exact absurd (t ▸ le) l4
    · exact absurd (O.trans t le) l4
  · obtain ⟨L, hL⟩ := O.bounded (.add (.const 0) a)
    obtain ⟨La, ha⟩ := O.bounded a
    obtain ⟨Lb, hb⟩ := O.bounded b
    obtain ⟨z, _, hz⟩ := exists_min (fun _ : U => True)
      (fun z => O.eval a x z + O.eval b z y + (La + Lb)) ⟨c, trivial⟩
      (fun z _ => by have := ha x z; have := hb z y; omega)
    obtain ⟨z, lz, r⟩ := h1 m (O.le_trans a1 l1) (.prod a b) x y hx hy ⟨z, fun a' b' e v => by
      cases e; have := hz v trivial; omega⟩
    exact ⟨z, lz, r a b rfl⟩
  · exact h2 m (O.le_trans a2 l1) T a a ha ha (O.least _ (O.exists_Max T a))
  · exact h3 m (O.le_trans a3 l2) T a a ha ha h
  · exact h4 m (O.le_trans a4 l2) T a a ha ha (O.late _ c h c)
  · by_cases k : ∃ g, ∀ x, O.Max T a x → ¬O.lt g x
    · exact .inl (h5 m (O.le_trans a5 l3) T a a ha ha k)
    · obtain ⟨u, v, hu, hv, ne, r⟩ := O.twins (O.Max T a) (fun b =>
        Classical.byContradiction fun n => k ⟨b, fun x hx l => n ⟨x, hx, l⟩⟩) c
      obtain ⟨g, g1, g2⟩ := O.ub u v
      obtain ⟨g', lg, u, v, ⟨p, q⟩, r⟩ := h6 m (O.le_trans a6 l3) T a a ha ha
        ⟨g, u, v, ⟨g1, g2⟩, hu, hv, ne, r⟩
      exact .inr ⟨u, v, ⟨O.le_trans p lg, O.le_trans q lg⟩, r⟩

/-- The greatest label of each sample. -/
noncomputable def last : Nat → U
  | 0 => O.w
  | i+1 => (O.exists_next (last i)).choose
theorem next (i : Nat) : O.Next (O.last i) (O.last (i+1)) := (O.exists_next (O.last i)).choose_spec

abbrev Label : Type u := {x : U // ∃ i, ¬O.lt (O.last i) x}
def In (i : Nat) (x : O.Label) : Prop := ¬O.lt (O.last i) x.1
def Vis (i : Nat) (A : O.Label → O.Label → Int) : Prop :=
  ∃ T, ∀ x y, O.In i x → O.In i y → A x y = O.eval T x.1 y.1

theorem In.up {O : Long U} {i x} (h : O.In i x) : O.In (i+1) x := O.le_trans h (O.lt_le (O.next i).grow)

/-- Faces with an old anchor are traces of global maximizers. -/
theorem face {i a} {A : O.Label → O.Label → Int} {T : Code} (ha : O.In i a)
    (h : ∀ x y, O.In (i+2) x → O.In (i+2) y → A x y = O.eval T x.1 y.1) (x : O.Label) :
    (O.In (i+2) x ∧ ∀ z, O.In (i+2) z → A z a ≤ A x a) ↔ O.In (i+2) x ∧ O.Max T a.1 x.1 := by
  have ha2 : O.In (i+2) a := ha.up.up
  refine and_congr_right fun hx => ⟨fun k => ?_, fun k z hz => ?_⟩
  · obtain ⟨m, hm, mm, _⟩ := (O.next i).first T a.1 ha
    have := k ⟨m, i+1, hm⟩ (In.up (x := ⟨m, i+1, hm⟩) hm)
    rw [h _ _ hx ha2, h _ _ (In.up (x := ⟨m, i+1, hm⟩) hm) ha2] at this
    exact fun z => Int.le_trans (mm z) this
  · rw [h _ _ hx ha2, h _ _ hz ha2]; exact k z.1

/-- Each truncation, as a rule. -/
noncomputable def rule (n : Nat) : Rule O.Label :=
  let P := O.least (fun _ => True) ⟨O.w, trivial⟩
  have p0 : ∀ x, ¬O.lt x P.choose := fun x => P.choose_spec.2 x trivial
  { lt := fun x y => O.lt x.1 y.1
    irrefl := fun x => O.irrefl x.1
    trans := O.trans
    tri := fun x y => (O.tri x.1 y.1).imp id (fun h => h.imp Subtype.ext id)
    d := n
    D := O.In
    mono := In.up
    p := ⟨P.choose, 0, p0 _⟩
    q := ⟨O.w, 0, O.irrefl _⟩
    p_mem := p0 _
    q_mem := O.irrefl _
    p_lt_q := O.lt_of_le_lt (p0 O.z) O.z_lt
    p_le := fun _ => p0 _
    Vis := O.Vis
    ext := fun e ⟨T, h⟩ => ⟨T, fun x y hx hy => (e x y hx hy).symm.trans (h x y hx hy)⟩
    const := fun c _ => ⟨.const c, fun _ _ _ _ => rfl⟩
    add := fun ⟨T, h⟩ ⟨T', h'⟩ => ⟨.add T T', fun x y hx hy => by
      dsimp only; rw [h x y hx hy, h' x y hx hy]; rfl⟩
    smul := fun c ⟨T, h⟩ => ⟨.smul c T, fun x y hx hy => by
      dsimp only; rw [h x y hx hy]; rfl⟩
    vis_lt := fun _ => ⟨.lt, fun _ _ _ _ => rfl⟩
    vis_gt := fun _ => ⟨.gt, fun _ _ _ _ => rfl⟩
    prod := fun {i A B S} _ ⟨T, h⟩ ⟨T', h'⟩ s => ⟨.prod T T', fun x y hx hy => by
      obtain ⟨⟨z, hz, e⟩, l⟩ := s x y hx hy
      rw [h _ _ hx.up hz, h' _ _ hz hy.up] at e
      obtain ⟨m, hm, mm⟩ := (O.next i).turn T T' x.1 y.1 hx hy
      have hle : S x y ≤ O.eval T x.1 m + O.eval T' m y.1 := by
        have := l ⟨m, i+1, hm⟩ hm
        rwa [h x ⟨m, i+1, hm⟩ hx.up hm, h' ⟨m, i+1, hm⟩ y hm hy.up] at this
      obtain ⟨L, hL⟩ := O.bounded T
      obtain ⟨L', hL'⟩ := O.bounded T'
      obtain ⟨⟨v, ev⟩, lv⟩ := minOf_spec (f := fun z => O.eval T x.1 z + O.eval T' z y.1) ⟨O.w⟩
        (L := L+L') (fun z => by have := hL x.1 z; have := hL' z y.1; omega)
      have := mm v
      have := lv z.1
      show S x y = minOf fun z => O.eval T x.1 z + O.eval T' z y.1
      omega⟩
    E := fun t x => O.E t.1 x.1
    E_lt := O.E_lt
    vis_E := fun _ => ⟨⟨.row, fun _ _ _ _ => rfl⟩, ⟨.wor, fun _ _ _ _ => rfl⟩⟩
    first := fun {i A a} _ ha hA _ => by
      obtain ⟨T, h⟩ := hA.1
      obtain ⟨m, hm, mm, l⟩ := (O.next i).first T a.1 ha
      exact ⟨⟨m, i+1, hm⟩, hm, (O.face ha h _).2 ⟨In.up (x := ⟨m, i+1, hm⟩) hm, mm⟩,
        fun x hx => l x.1 ((O.face ha h x).1 hx).2⟩
    row := fun {i A a} _ ha hA _ b => by
      obtain ⟨T, h⟩ := hA.1
      have low : ∀ x, O.Max T a.1 x → ¬O.lt (O.last i) x := fun x hx l => by
        obtain ⟨y, hy, my, ly⟩ := (O.next i).far T a.1 ha ⟨x, hx, l⟩
        exact O.le_trans (b ⟨y, i+1, hy⟩ ((O.face ha h _).2
          ⟨In.up (x := ⟨y, i+1, hy⟩) hy, my⟩)) ha ly
      obtain ⟨t, ht, _, r⟩ := (O.next i).row T a.1 ha low
      exact ⟨⟨t, i+1, ht⟩, ht, fun x hx => (r x.1).trans
        ⟨fun k => (O.face ha h x).2 ⟨hx, k⟩, fun k => ((O.face ha h x).1 k).2⟩⟩ }

/-- Two labels of `Y` with the same row on `K` exclude a certificate. -/
theorem no_twins {V : Type u} {lt E : V → V → Prop} {K Y : V → Prop} (h : Certificate lt E K Y) {u v}
    (hu : Y u) (hv : Y v) (ne : u ≠ v) (e : ∀ k, K k → (E u k ↔ E v k)) : False := by
  obtain ⟨z, y, zi, hz, _, edge, split, h, nest⟩ := h
  have ez : ∀ i j, E (y i) (z j) ↔ j = i ∨ j = i+1 := fun i j =>
    (edge i (z j) (hz j)).trans (or_congr ⟨zi _ _, congrArg z⟩ ⟨zi _ _, congrArg z⟩)
  have cyc : ∀ {u v}, Y v → u ≠ v → (∀ k, K k → (E u k ↔ E v k)) → ∀ i, u ≠ y i := by
    rintro u v hv ne e i rfl
    have a := (e _ (hz i)).1 ((ez i i).2 (.inl rfl))
    rcases split v hv with ⟨j, rfl⟩ | n
    · have b := (e _ (hz j)).2 ((ez j j).2 (.inl rfl))
      exact ne (congrArg y (fin_aux i j ((ez j i).1 a) ((ez i j).1 b)))
    · exact n i a
  have nu := (split u hu).resolve_left fun ⟨i, k⟩ => cyc hv ne e i k
  have nv := (split v hv).resolve_left fun ⟨i, k⟩ => cyc hu ne.symm (fun k h => (e k h).symm) i k
  obtain ⟨⟨k, hk, _, d⟩, _⟩ := nest u v hu hv nu nv ne
  exact d (e k hk)

/-- **A chain satisfying every clause**, for any number `s` of further samples. -/
noncomputable def chain (s : Nat) : ClauseChain O.Label s where
  at_ := O.rule
  depth _ := rfl
  lt x y := O.lt x.1 y.1
  E t x := O.E t.1 x.1
  D := O.In
  Vis := O.Vis
  lt_eq _ := rfl
  E_eq _ := rfl
  D_eq _ := rfl
  Vis_eq _ := rfl
  cover x := x.2
  limit := by
    have old : ∀ {x}, O.lt x O.w → ∃ i, ¬O.lt (O.last i) x := fun h => ⟨0, O.lt_le h⟩
    refine ⟨⟨O.w, 0, O.irrefl _⟩, ⟨O.z, old O.z_lt⟩, O.z_lt, fun x hx => ?_⟩
    obtain ⟨y, l, k⟩ := O.limit x.1 hx
    exact ⟨⟨y, old k⟩, l, k⟩
  top i := ⟨⟨O.last i, i, O.irrefl _⟩, O.irrefl _, fun _ h => h⟩
  late {i A a} ha hA b := by
    obtain ⟨T, h⟩ := hA.1
    have low : ∀ x, O.Max T a.1 x → ¬O.lt (O.last i) x := fun x hx l => by
      obtain ⟨y, hy, my, ly⟩ := (O.next i).far T a.1 ha ⟨x, hx, l⟩
      obtain ⟨c, hc, k⟩ := b ⟨y, i+1, hy⟩ ((O.face ha h _).2 ⟨In.up (x := ⟨y, i+1, hy⟩) hy, my⟩)
      exact O.le_trans k hc ly
    obtain ⟨t, ht, lt, r⟩ := (O.next i).row T a.1 ha low
    exact ⟨⟨t, i+1, ht⟩, ht, fun c hc => O.lt_of_le_lt hc lt, fun x hx => (r x.1).trans
      ⟨fun k => (O.face ha h x).2 ⟨hx, k⟩, fun k => ((O.face ha h x).1 k).2⟩⟩
  empty i := by
    obtain ⟨t, ht, lt, r⟩ := (O.next i).empty
    exact ⟨⟨t, i+1, ht⟩, ht, fun c hc => O.lt_of_le_lt hc lt, fun x _ => r x.1⟩
  six {i A c} hc _ hA _ cert x hx := by
    obtain ⟨T, h⟩ := hA.1
    rcases (O.next i).unbounded T c.1 hc with ⟨g, hg, b⟩ | ⟨u, v, ⟨hu, hv⟩, mu, mv, ne, r⟩
    · exact ⟨⟨g, i+1, hg⟩, hg, b x.1 ((O.face hc h x).1 hx).2⟩
    · refine (no_twins cert (u := ⟨u, i+1, hu⟩) (v := ⟨v, i+1, hv⟩)
        ⟨hu, (O.face hc h _).2 ⟨In.up (x := ⟨u, i+1, hu⟩) hu, mu⟩⟩
        ⟨hv, (O.face hc h _).2 ⟨In.up (x := ⟨v, i+1, hv⟩) hv, mv⟩⟩
        (fun e => ne (congrArg Subtype.val e)) fun k hk => r k.1 (O.le_trans hk.2 hc)).elim

end Long
end Samples
