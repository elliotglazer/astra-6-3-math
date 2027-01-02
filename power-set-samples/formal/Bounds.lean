import Strong

/-! Definable functions on initial segments are bounded. With one further
sample in the projection, so are the canonical labels of their subsets. -/

open Classical

namespace Samples.Chain
variable {U : Type u} {C : Chain U} {S : U → Prop}

theorem Def.una {A : U → Prop} (h : C.Avail (fun x _ => A x)) {n} {τ : (Fin n → U) → U}
    (a : Term S τ) : C.Def S (fun e => A (τ e)) := .rel h a a

macro_rules
  | `(tactic| dfn_atom) =>
    `(tactic| (with_reducible refine Def.una (by assumption) ?_) <;> dfn_term)

/-- A point defined from definable points is definable. -/
theorem pt_of_unique {A : U → Prop} (h : C.Def C.Pt (fun e : Fin 1 → U => A (e 0))) {m}
    (a : A m) (u : ∀ x, A x → x = m) : C.Pt m := by
  obtain ⟨m', p, a', _⟩ := h.least_pt ⟨m, a⟩
  exact u m' a' ▸ p

end Samples.Chain

namespace Samples.SetChain
open Chain
variable {U : Type u} {s : Nat} {C : SetChain U s}

/-- There is no last label. -/
theorem exists_gt (h : U) : ∃ t, C.lt h t := by
  obtain ⟨t, l, _⟩ := late_unary (C := C) (A := fun x => ¬x = x)
    (Def.avail (C := C.toChain) (R := fun x _ => ¬x = x) (.not (.eq (.var 0) (.var 0))))
    (b := h) (fun x k => absurd rfl k) h
  exact ⟨t, l⟩

theorem exists_ub (a b : U) : ∃ m, ¬C.lt m a ∧ ¬C.lt m b := by
  rcases C.tri a b with l | l | l
  · exact ⟨b, lt_le l, C.irrefl b⟩
  · exact ⟨a, C.irrefl a, l ▸ C.irrefl a⟩
  · exact ⟨a, C.irrefl a, lt_le l⟩

/-- Six definable labels above a definable label, with a definable bound. -/
theorem six_above {h : U} (hh : C.Pt h) : ∃ (z : Fin 6 → U) (b : U), C.Pt b ∧ (∀ i, C.Pt (z i)) ∧
    (∀ i j, z i = z j → i = j) ∧ (∀ i, C.lt h (z i)) ∧ (∀ i, C.lt (z i) b) ∧ C.lt h b := by
  have next : ∀ n, ∃ (z : Fin n → U) (b : U), C.Pt b ∧ (∀ i, C.Pt (z i)) ∧
      (∀ i j, z i = z j → i = j) ∧ (∀ i, C.lt h (z i)) ∧ (∀ i, C.lt (z i) b) ∧ C.lt h b := by
    have up : ∀ {a : U}, C.Pt a → ∃ b, C.Pt b ∧ C.lt a b := by
      intro a ha
      obtain ⟨b, hb, l, _⟩ := Def.least_pt (C := C.toChain) (A := fun b => C.lt a b) (by dfn)
        (exists_gt a)
      exact ⟨b, hb, l⟩
    intro n
    induction n with
    | zero =>
      obtain ⟨b, hb, l⟩ := up hh
      exact ⟨fun i => i.elim0, b, hb, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, l⟩
    | succ n ih =>
      obtain ⟨z, b, hb, hz, inj, lo, hi, l⟩ := ih
      obtain ⟨b', hb', l'⟩ := up hb
      refine ⟨Fin.cases b z, b', hb', fun i => Fin.cases hb hz i, ?_, fun i => Fin.cases l lo i,
        fun i => Fin.cases l' (fun i => C.trans (hi i) l') i, C.trans l l'⟩
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun _ => rfl
      · intro e; have e : b = z j := e; exact absurd (hi j) (e ▸ C.irrefl b)
      · intro e; have e : z i = b := e; exact absurd (hi i) (e.symm ▸ C.irrefl b)
      · intro e; exact congrArg Fin.succ (inj i j e)
  exact next 6

/-- A definable functional relation on `[p, h]` is bounded, without parameters. -/
theorem collect_unary {F : U → U → Prop} (hF : C.Avail F) {h : U} (hh : C.Pt h)
    (fn : ∀ x y y', F x y → F x y' → y = y') :
    ∃ b, ∀ x y, ¬C.lt h x → F x y → ¬C.lt b y := by
  obtain ⟨z, b, hb, hz, inj, lo, hi, lb⟩ := six_above hh
  let Ro (x y t : U) : Prop := ∀ k, ¬k = z 0 → (C.Row t k ↔ ¬C.lt x k ∨ k = y)
  let Φ : U → Prop := fun t => ∃ x, ¬C.lt h x ∧ ∃ y, F x y ∧ C.lt b y ∧ Ro x y t
  have a0 := hz 0
  have hΦ : C.Def C.Pt (fun e : Fin 1 → U => Φ (e 0)) := by
    show C.Def C.Pt (fun e : Fin 1 → U => ∃ x, ¬C.lt h x ∧ ∃ y, F x y ∧ C.lt b y ∧
      ∀ k, ¬k = z 0 → (C.Row (e 0) k ↔ ¬C.lt x k ∨ k = y))
    dfn
  -- the greatest member through `h`
  let Last : U → U → Prop := fun k t => (¬C.lt h k ∧ C.Row t k) ∧
    ∀ m, ¬C.lt h m → C.Row t m → ¬C.lt k m
  have hL : C.Avail Last := Def.avail <| by dfn
  have off0 : ∀ k, ¬C.lt h k → ¬k = z 0 := fun k hk e => hk (e ▸ lo 0)
  obtain ⟨g, bound⟩ := C.bounded hΦ hz inj hh lo (by
      rintro t t' e ⟨x, hx, y, f, ly, r⟩
      exact ⟨x, hx, y, f, ly, fun k n => (e k n).symm.trans (r k n)⟩) (by
      rintro t ⟨x, hx, y, _, ly, r⟩ i i0 e
      rcases (r _ fun k => i0 (inj _ _ k)).1 e with k | k
      · exact k (lt_of_le_lt hx (lo i))
      · exact C.irrefl _ (C.trans ly (k ▸ hi i))) (by
      have off : ∀ {y}, C.lt b y → ∀ k, ¬C.lt h k → k ≠ y := fun l k hk e =>
        hk (e ▸ C.trans lb l)
      -- below `h` a member of the family is an initial segment
      have mem : ∀ {t x y}, C.lt b y → Ro x y t → ∀ k, ¬C.lt h k → (C.Row t k ↔ ¬C.lt x k) :=
        fun ly r k hk => (r k (off0 k hk)).trans (or_iff_left (off ly k hk))
      refine ⟨?_, ?_, .inr ⟨Last, hL, ?_⟩⟩
      · rintro t t' ⟨x, hx, y, f, ly, r⟩ ⟨x', hx', y', f', ly', r'⟩
        by_cases l : C.lt x' x
        · exact .inr fun k hk e => (mem ly r k hk).2 (le_trans ((mem ly' r' k hk).1 e) (lt_le l))
        · exact .inl fun k hk e => (mem ly' r' k hk).2 (le_trans ((mem ly r k hk).1 e) l)
      · rintro t t' ⟨x, hx, y, f, ly, r⟩ ⟨x', hx', y', f', ly', r'⟩ ne
        rcases C.tri x x' with l | l | l
        · exact ⟨x', hx', fun e => (mem ly r x' hx').1 (e.2 ((mem ly' r' x' hx').2 (C.irrefl _))) l⟩
        · subst l
          have := fn x y y' f f'
          subst this
          exact absurd (fun k n => (r k n).trans (r' k n).symm) ne
        · exact ⟨x, hx, fun e => (mem ly' r' x hx).1 (e.1 ((mem ly r x hx).2 (C.irrefl _))) l⟩
      · rintro t t' ⟨x, hx, y, f, ly, r⟩ ⟨x', hx', y', f', ly', r'⟩ _ ⟨k, hk, e, n⟩
        have top := (mem ly' r' x' hx').2 (C.irrefl _)
        refine ⟨⟨x', ⟨hx', top⟩, fun m hm e => (mem ly' r' m hm).1 e⟩, fun m ⟨⟨lm, em⟩, h⟩ =>
          ⟨lm, em, fun e' => n ((mem ly r k hk).2 ?_)⟩⟩
        exact le_trans ((mem ly' r' k hk).1 e) (le_trans (h x' hx' top) ((mem ly r m lm).1 e')))
  -- every large value occurs in a row of the family
  have large : ∀ x y, ¬C.lt h x → F x y → C.lt b y → ¬C.lt g y := by
    intro x y hx f ly
    have : ∃ t, Ro x y t := by
      obtain ⟨t, _, r⟩ := late_row (C := C) (A := fun k => ¬C.lt x k ∨ k = y) (b := y) (by
        have : Any x := trivial
        have : Any y := trivial
        dfn) (by
        rintro k (k' | k')
        · exact lt_le (lt_of_le_lt (le_trans k' hx) (C.trans lb ly))
        · exact k' ▸ C.irrefl _) y
      exact ⟨t, fun k _ => r k⟩
    obtain ⟨t, r⟩ := this
    exact bound t ⟨x, hx, y, f, ly, r⟩ y ((r y fun e => C.irrefl _ (C.trans ly (e ▸ hi 0))).2 (.inr rfl))
  rcases C.tri b g with l | l | l
  · refine ⟨g, fun x y hx f k => ?_⟩
    exact large x y hx f (C.trans l k) k
  · refine ⟨g, fun x y hx f k => ?_⟩
    exact large x y hx f (l ▸ k) k
  · refine ⟨b, fun x y hx f k => large x y hx f k (C.trans l k)⟩

/-- **Collection on initial segments**, for definitions with parameters. -/
theorem collect {R : U → U → Prop} (hR : C.Def Any (fun e : Fin 2 → U => R (e 0) (e 1))) (h : U)
    (tot : ∀ x, ¬C.lt h x → ∃ y, R x y) :
    ∃ b, ∀ x, ¬C.lt h x → ∃ y, ¬C.lt b y ∧ R x y := by
  obtain ⟨T, d, hT, hTR⟩ := hR.param
  apply Classical.byContradiction
  intro none
  have h0 := avail_Entry (C := C.toChain) 0
  have h1 := avail_Entry (C := C.toChain) 1
  have hl := avail_Left (C := C.toChain)
  have hr := avail_Right (C := C.toChain)
  let G : U → U → U → Prop := fun x y d => ∃ c, C.Entry 0 x c ∧ C.Entry 1 y c ∧ T c d
  have GR : ∀ x y, G x y d ↔ R x y := by
    intro x y
    constructor
    · rintro ⟨c, a, b, t⟩
      exact (hTR (cons x (cons y Fin.elim0)) c fun i =>
        Fin.cases a (fun i => Fin.cases b (fun i => i.elim0) i) i).1 t
    · intro r
      obtain ⟨c, hc⟩ := C.exists_code (cons x (cons y Fin.elim0))
      exact ⟨c, hc 0, hc 1, (hTR _ c hc).2 r⟩
  -- the least code of a bound and parameters for which collection fails
  let Off : U → Prop := fun k => ∃ h, C.Left h k ∧ ∃ d, C.Right d k ∧
    (∀ x, ¬C.lt h x → ∃ y, G x y d) ∧ ¬∃ b, ∀ x, ¬C.lt h x → ∃ y, ¬C.lt b y ∧ G x y d
  have hO : C.Def C.Pt (fun e : Fin 1 → U => Off (e 0)) := by
    show C.Def C.Pt (fun e : Fin 1 → U => ∃ h, C.Left h (e 0) ∧ ∃ d, C.Right d (e 0) ∧
      (∀ x, ¬C.lt h x → ∃ y, ∃ c, C.Entry 0 x c ∧ C.Entry 1 y c ∧ T c d) ∧
      ¬∃ b, ∀ x, ¬C.lt h x → ∃ y, ¬C.lt b y ∧ ∃ c, C.Entry 0 x c ∧ C.Entry 1 y c ∧ T c d)
    dfn
  obtain ⟨k0, hk0⟩ := C.exists_pair h d
  obtain ⟨k, hk, ⟨h', l', d', r', tot', no⟩, _⟩ := hO.least_pt ⟨k0, h, hk0.1, d, hk0.2,
    fun x hx => (tot x hx).imp fun y r => (GR x y).2 r,
    fun ⟨b, hb⟩ => none ⟨b, fun x hx => (hb x hx).imp fun y r => ⟨r.1, (GR x y).1 r.2⟩⟩⟩
  have ph : C.Pt h' := pt_of_unique (A := fun x => C.Left x k) (by dfn) l' fun x a => Left.unique a l'
  have pd : C.Pt d' := pt_of_unique (A := fun x => C.Right x k) (by dfn) r'
    fun x a => Right.unique a r'
  have hG : C.Avail (fun x y => G x y d') := Def.avail <| by
    show C.Def C.Pt (fun e : Fin 2 → U => ∃ c, C.Entry 0 (e 0) c ∧ C.Entry 1 (e 1) c ∧ T c d')
    dfn
  have hF : C.Avail (fun x y => G x y d' ∧ ∀ v, C.lt v y → ¬G x v d') := Def.avail <| by
    refine .and (.rel hG (.var 0) (.var 1)) (.all (.imp (.lt (.var 0) (.var 2))
      (.not (.rel hG (.var 1) (.var 0)))))
  obtain ⟨b, hb⟩ := collect_unary hF ph fun x y y' a a' => by
    rcases C.tri y y' with e | e | e
    · exact absurd a.1 (a'.2 y e)
    · exact e
    · exact absurd a'.1 (a.2 y' e)
  refine no ⟨b, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := C.cover x
  obtain ⟨y, _, g, m⟩ := hG.flip.least hi (tot' x hx)
  exact ⟨y, hb x y hx ⟨g, fun v l g' => m v g' l⟩, g⟩

/-! ### Rows made extensional -/

/-- `x` is a limit label. -/
def Lim (C : SetChain U s) (x : U) : Prop :=
  (∃ z, C.lt z x) ∧ ∀ v, C.lt v x → ∃ y, C.lt v y ∧ C.lt y x

theorem exists_omega : ∃ w, C.Pt w ∧ C.Lim w ∧ ∀ z, C.Lim z → ¬C.lt z w := by
  refine Def.least_pt ?_ ?_
  · show C.Def C.Pt (fun e : Fin 1 → U => (∃ z, C.lt z (e 0)) ∧
      ∀ v, C.lt v (e 0) → ∃ y, C.lt v y ∧ C.lt y (e 0))
    dfn
  · obtain ⟨w, z, l, h⟩ := C.limit
    exact ⟨w, ⟨z, l⟩, h⟩

/-- The first limit label. -/
noncomputable def omega (C : SetChain U s) : U := (exists_omega (C := C)).choose
theorem omega_pt : C.Pt C.omega := (exists_omega (C := C)).choose_spec.1
theorem omega_lim : C.Lim C.omega := (exists_omega (C := C)).choose_spec.2.1
theorem omega_least {z} (h : C.Lim z) : ¬C.lt z C.omega :=
  (exists_omega (C := C)).choose_spec.2.2 z h

/-- Rows past the first limit, and initial segments through it. -/
def Q (C : SetChain U s) (v x : U) : Prop :=
  (C.lt C.omega v ∧ C.Row v x) ∨ (¬C.lt C.omega v ∧ C.lt x v)

theorem Q_lt {v x} (h : C.Q v x) : C.lt x v := h.elim (fun h => C.Row_lt h.2) (fun h => h.2)

theorem avail_Q : C.Avail C.Q := Def.avail <| by
  have := omega_pt (C := C)
  show C.Def C.Pt (fun e : Fin 2 → U => (C.lt C.omega (e 0) ∧ C.Row (e 0) (e 1)) ∨
    (¬C.lt C.omega (e 0) ∧ C.lt (e 1) (e 0)))
  dfn

/-- The first label with its row. -/
def Can (C : SetChain U s) (v : U) : Prop := ∀ u, C.lt u v → ∃ x, ¬(C.Q u x ↔ C.Q v x)

theorem avail_Can : C.Avail (fun v _ => C.Can v) := Def.avail <| by
  have := avail_Q (C := C)
  show C.Def C.Pt (fun e : Fin 2 → U => ∀ u, C.lt u (e 0) → ∃ x, ¬(C.Q u x ↔ C.Q (e 0) x))
  dfn

theorem Can.ext {u v} (h : C.Can u) (k : C.Can v) (e : ∀ x, C.Q u x ↔ C.Q v x) : u = v := by
  rcases C.tri u v with l | l | l
  · obtain ⟨x, n⟩ := k u l; exact absurd (e x) n
  · exact l
  · obtain ⟨x, n⟩ := h v l; exact absurd (e x).symm n

/-- Every bounded definable class has a canonical label. -/
theorem exists_can {A : U → Prop} (hA : C.Def Any (fun e : Fin 1 → U => A (e 0))) {b : U}
    (hb : ∀ x, A x → ¬C.lt b x) : ∃ v, C.Can v ∧ ∀ x, C.Q v x ↔ A x := by
  have hQ := avail_Q (C := C)
  obtain ⟨t, l, r⟩ := late_row hA hb C.omega
  have hB : C.Def Any (fun e : Fin 1 → U => ∀ x, C.Q (e 0) x ↔ A x) :=
    .all (.bi (.rel hQ (.var 1) (.var 0)) (hA.sub1 (.var 0)))
  obtain ⟨v, hv, m⟩ := Def.least (A := fun v => ∀ x, C.Q v x ↔ A x) hB
    ⟨t, fun x => ⟨fun h => h.elim (fun h => (r x).1 h.2) (fun h => absurd l h.1),
      fun h => .inl ⟨l, (r x).2 h⟩⟩⟩
  refine ⟨v, fun u lu => Classical.byContradiction fun n => m u (fun x => ?_) lu, hv⟩
  exact (Classical.byContradiction fun k => n ⟨x, k⟩ : C.Q u x ↔ C.Q v x).trans (hv x)

end Samples.SetChain
