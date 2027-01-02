import Strong

/-! Chains satisfying the clauses of the six-vertex problem. The bound comes
from clause (b). `Sixes` is the part shared with the rule for one motion. -/

open Classical

namespace Samples

/-- Six rows of `Y` restrict on `K` to the edges of a six-cycle on columns
avoided by every other row. On the columns up to some label `h` the other rows
are distinct and form a chain. For finite samples this gives exactly the relation space of
clause (b), by `Cycle.relations`. -/
def Certificate {U : Type u} (lt E : U → U → Prop) (K Y : U → Prop) : Prop :=
  ∃ z y : Fin 6 → U, (∀ i j, z i = z j → i = j) ∧ (∀ i, K (z i)) ∧ (∀ i, Y (y i)) ∧
    (∀ i k, K k → (E (y i) k ↔ k = z i ∨ k = z (i+1))) ∧
    (∀ t, Y t → (∃ i, t = y i) ∨ ∀ i, ¬E t (z i)) ∧
    ∃ h, ∀ t t', Y t → Y t' → (∀ i, ¬E t (z i)) → (∀ i, ¬E t' (z i)) → t ≠ t' →
      (∃ k, K k ∧ ¬lt h k ∧ ¬(E t k ↔ E t' k)) ∧
        ((∀ k, K k → ¬lt h k → E t k → E t' k) ∨ ∀ k, K k → ¬lt h k → E t' k → E t k)

/-- What a rule with clause (b) gives for available relations. The samples `D`
are those of the finite rule and can differ from those of the chain. -/
structure Sixes {U : Type u} (C : Chain U) (D : Nat → U → Prop) (s : Nat) : Prop where
  mono1 : ∀ {i x}, D i x → D (i+1) x
  cover : ∀ x, ∃ i, D i x
  top : ∀ i, ∃ c, D i c ∧ ∀ x, D i x → ¬C.lt c x
  late : ∀ {A : U → Prop}, C.Avail (fun x _ => A x) → ∀ {b}, (∀ x, A x → ¬C.lt b x) →
    ∀ h, ∃ t, C.lt h t ∧ ∀ x, C.E t x ↔ A x
  least : ∀ {R : U → U → Prop}, C.Avail R → ∀ {i a}, D i a → (∃ x, R x a) →
    ∃ m, D (i+1) m ∧ R m a ∧ ∀ z, R z a → ¬C.lt z m
  six : ∀ {i c} {X : U → U → Prop}, D i c → (∀ x, D i x → ¬C.lt c x) → C.Avail X →
    (∀ x, X x c → C.lt c x) → (∃ x, D (i+1) x ∧ X x c) →
    Certificate C.lt C.E (fun k => D (i+2+s) k ∧ ¬C.lt c k) (fun t => D (i+1) t ∧ X t c) →
    ∀ x, D (i+2) x → X x c → ∃ g, D (i+1) g ∧ ¬C.lt g x

namespace Sixes
open Chain
variable {U : Type u} {C : Chain U} {D : Nat → U → Prop} {s : Nat} (S : Sixes C D s)
include S

theorem mono {i j x} (h : i ≤ j) (k : D i x) : D j x := by
  induction h with
  | refl => exact k
  | step _ ih => exact S.mono1 ih

/-- **The bound from clause (b).** Take a family of rows defined without
parameters, depending only on the row and avoiding six definable labels.
Suppose any two different rows of the family indexed in `D (i+1)` differ below
`h` on `D (i+2+s)`, and are nested below `h`. Then the union of the family is
bounded. -/
theorem bounded_family {Φ : U → Prop} (hΦ : C.Def C.Pt (fun e : Fin 1 → U => Φ (e 0)))
    (inv : ∀ t t', (∀ k, C.E t k ↔ C.E t' k) → Φ t → Φ t')
    {z : Fin 6 → U} (hz : ∀ i, C.Pt (z i)) (inj : ∀ i j, z i = z j → i = j)
    (av : ∀ t, Φ t → ∀ i, ¬C.E t (z i)) (h : U)
    (nest : ∀ i, 3 ≤ i → D i h → ∀ t t', D (i+1) t → D (i+1) t' → Φ t → Φ t' →
      (¬∀ k, C.E t k ↔ C.E t' k) →
      (∃ k, D (i+2+s) k ∧ ¬C.lt h k ∧ ¬(C.E t k ↔ C.E t' k)) ∧
        ((∀ k, ¬C.lt h k → C.E t k → C.E t' k) ∨ ∀ k, ¬C.lt h k → C.E t' k → C.E t k)) :
    ∃ g, ∀ t, Φ t → ∀ k, C.E t k → ¬C.lt g k := by
  -- A sample containing the fixed labels.
  obtain ⟨i, hi, hh, hzi⟩ : ∃ i, 3 ≤ i ∧ D i h ∧ ∀ j, D i (z j) := by
    have : ∀ n (f : Fin n → U), ∃ i, ∀ j, D i (f j) := by
      intro n
      induction n with
      | zero => intro f; exact ⟨0, fun j => j.elim0⟩
      | succ n ih =>
        intro f
        obtain ⟨a, ha⟩ := ih (fun j => f j.succ)
        obtain ⟨b, hb⟩ := S.cover (f 0)
        exact ⟨a+b, fun j => Fin.cases (S.mono (by omega) hb) (fun j => S.mono (by omega) (ha j)) j⟩
    obtain ⟨a, ha⟩ := this 6 z
    obtain ⟨b, hb⟩ := S.cover h
    exact ⟨a+b+3, by omega, S.mono (by omega) hb, fun j => S.mono (by omega) (ha j)⟩
  obtain ⟨c, hc, tc⟩ := S.top i
  obtain ⟨g, hg, tg⟩ := S.top (i+1)
  let Edge (j : Fin 6) (t : U) : Prop := ∀ k, C.E t k ↔ k = z j ∨ k = z (j+1)
  have hEdge : ∀ (j : Fin 6) {n} {τ : (Fin n → U) → U}, Term C.Pt τ →
      C.Def C.Pt (fun e => Edge j (τ e)) := by
    intro j n τ hτ
    have a := hz j
    have b := hz (j+1)
    refine Def.sub1 (P := Edge j) ?_ hτ
    show C.Def C.Pt (fun e : Fin 1 → U => ∀ k, C.E (e 0) k ↔ k = z j ∨ k = z (j+1))
    dfn
  let X : U → U → Prop := fun t c => C.lt c t ∧ (Φ t ∨ ∃ j, Edge j t) ∧
    ∀ r, C.lt c r → C.lt r t → ¬∀ k, C.E r k ↔ C.E t k
  have hX : C.Avail X := Def.avail <| by
    refine .and (.lt (.var 1) (.var 0)) (.and (.or (hΦ.sub1 (.var 0))
      (.fin fun j => hEdge j (.var 0))) ?_)
    dfn
  -- First copies above `c` are determined by their rows.
  have same : ∀ {t t'}, X t c → X t' c → (∀ k, C.E t k ↔ C.E t' k) → t = t' := by
    intro t t' a b e
    rcases C.tri t t' with l | l | l
    · exact absurd e (b.2.2 t a.1 l)
    · exact l
    · exact absurd (fun k => (e k).symm) (a.2.2 t' b.1 l)
  -- The six cycle rows occur in `D (i+1)`.
  have cyc : ∀ j, ∃ y, D (i+1) y ∧ X y c ∧ Edge j y := by
    intro j
    have hZ : C.Avail (fun t c => C.lt c t ∧ Edge j t) :=
      Def.avail (.and (.lt (.var 1) (.var 0)) (hEdge j (.var 0)))
    have hU : C.Avail (fun x _ => x = z j ∨ x = z (j+1)) :=
      Def.avail (.or (.eq (.var 0) (.con (hz j))) (.eq (.var 0) (.con (hz (j+1)))))
    obtain ⟨t, l, e⟩ := S.late (b := c) hU (fun x k => by
      rcases k with k | k <;> exact k ▸ tc _ (hzi _)) c
    obtain ⟨y, hy, ⟨ly, ey⟩, m⟩ := S.least hZ hc ⟨t, l, e⟩
    exact ⟨y, hy, ⟨ly, .inr ⟨j, ey⟩, fun r lr hr e' =>
      m r ⟨lr, fun k => (e' k).trans (ey k)⟩ hr⟩, ey⟩
  let y j := (cyc j).choose
  have hy : ∀ j, D (i+1) (y j) ∧ X (y j) c ∧ Edge j (y j) := fun j => (cyc j).choose_spec
  have bound := S.six hc tc hX (fun x k => k.1) ⟨y 0, (hy 0).1, (hy 0).2.1⟩ <| by
    refine ⟨z, y, inj, fun j => ⟨S.mono (by omega) (hzi j), tc _ (hzi j)⟩,
      fun j => ⟨(hy j).1, (hy j).2.1⟩,
      fun j k _ => (hy j).2.2 k, fun t ⟨_, ht⟩ => ?_,
      h, ?_⟩
    · rcases ht.2.1 with a | ⟨j, a⟩
      · exact .inr (av t a)
      · exact .inl ⟨j, same ht (hy j).2.1 fun k => (a k).trans ((hy j).2.2 k).symm⟩
    · rintro t t' ⟨ht, a⟩ ⟨ht', a'⟩ n n' ne
      have isΦ : ∀ {t}, X t c → (∀ i, ¬C.E t (z i)) → Φ t := by
        intro t a n
        rcases a.2.1 with b | ⟨j, b⟩
        · exact b
        · exact absurd ((b _).2 (.inl rfl)) (n j)
      obtain ⟨⟨k, hk, lk, d⟩, o⟩ := nest i hi hh t t' ht ht' (isΦ a n) (isΦ a' n')
        (fun e => ne (same a a' e))
      exact ⟨⟨k, ⟨hk, le_top tc hh lk⟩, lk, d⟩, o.imp (fun o k _ => o k) (fun o k _ => o k)⟩
  -- The least index of a row passing `g` would be a first copy.
  refine ⟨g, fun t pt k ek lk => ?_⟩
  have hZ : C.Avail (fun t g => Φ t ∧ ∃ k, C.E t k ∧ C.lt g k) :=
    Def.avail (.and (hΦ.sub1 (.var 0)) (by dfn))
  obtain ⟨t0, h0, ⟨p0, k0, e0, l0⟩, m0⟩ := S.least hZ hg ⟨t, pt, k, ek, lk⟩
  have l1 : C.lt g t0 := C.trans l0 (C.E_lt e0)
  have l2 : C.lt c t0 := by
    rcases C.tri c g with l | l | l
    · exact C.trans l l1
    · exact l ▸ l1
    · exact absurd l (tg c (S.mono (by omega) hc))
  obtain ⟨g', hg', lg⟩ := bound t0 h0 ⟨l2, .inl p0, fun r _ lr e =>
    m0 r ⟨inv t0 r (fun k => (e k).symm) p0, k0, (e k0).2 e0, l0⟩ lr⟩
  exact le_top tg hg' lg l1

/-- Stagewise form of `SetChain.bounded`, for a sample of the finite rule. -/
theorem bounded {Φ : U → Prop} (hΦ : C.Def C.Pt (fun e : Fin 1 → U => Φ (e 0)))
    {z : Fin 6 → U} (hz : ∀ i, C.Pt (z i)) (inj : ∀ i j, z i = z j → i = j) {h : U}
    (inv : ∀ t t', (∀ k, ¬k = z 0 → (C.E t k ↔ C.E t' k)) → Φ t → Φ t')
    (av : ∀ t, Φ t → ∀ i, i ≠ 0 → ¬C.E t (z i))
    (nest : ∀ i, 3 ≤ i → ∀ t t', D (i+1) t → D (i+1) t' → Φ t → Φ t' →
      (¬∀ k, ¬k = z 0 → (C.E t k ↔ C.E t' k)) →
      (∃ k, D (i+2+s) k ∧ ¬C.lt h k ∧ ¬(C.E t k ↔ C.E t' k)) ∧
        ((∀ k, ¬C.lt h k → C.E t k → C.E t' k) ∨ ∀ k, ¬C.lt h k → C.E t' k → C.E t k)) :
    ∃ g, ∀ t, Φ t → ∀ k, C.E t k → ¬C.lt g k := by
  have a0 := hz 0
  have drop : ∀ t, Φ t → ∃ t', (Φ t' ∧ ¬C.E t' (z 0)) ∧ ∀ k, C.E t' k ↔ C.E t k ∧ ¬k = z 0 := by
    intro t ht
    have at' : Any t := trivial
    have az : Any (z 0) := trivial
    obtain ⟨t', _, r⟩ := late_of (C := C) avail_E S.late
      (A := fun k => C.E t k ∧ ¬k = z 0) (b := t) (by dfn) (fun k e l => C.irrefl _ (C.trans l (C.E_lt e.1))) t
    exact ⟨t', ⟨inv t t' (fun k n => ⟨fun e => (r k).2 ⟨e, n⟩, fun e => ((r k).1 e).1⟩) ht,
      fun e => ((r _).1 e).2 rfl⟩, r⟩
  obtain ⟨g, hg⟩ := S.bounded_family (Φ := fun t => Φ t ∧ ¬C.E t (z 0))
    (.and hΦ (by dfn))
    (fun t t' e a => ⟨inv t t' (fun k _ => e k) a.1, fun k => a.2 ((e _).2 k)⟩) hz inj
    (fun t a i => by
      by_cases k : i = 0
      · subst k; exact a.2
      · exact av t a.1 i k) h
    (fun i hi _ t t' ht ht' a a' ne => nest i hi t t' ht ht' a.1 a'.1 fun e =>
      ne fun k => by
        by_cases n : k = z 0
        · subst n; exact ⟨fun e => absurd e a.2, fun e => absurd e a'.2⟩
        · exact e k n)
  have main : ∀ t, Φ t → ∀ k, C.E t k → ¬k = z 0 → ¬C.lt g k := by
    intro t ht k e n
    obtain ⟨t', a, r⟩ := drop t ht
    exact hg t' a k ((r k).2 ⟨e, n⟩)
  rcases C.tri g (z 0) with l | l | l
  · refine ⟨z 0, fun t ht k e lk => ?_⟩
    exact main t ht k e (fun n => C.irrefl _ (n ▸ lk)) (C.trans l lk)
  · refine ⟨g, fun t ht k e lk => ?_⟩
    exact main t ht k e (fun n => C.irrefl _ (l ▸ n ▸ lk)) lk
  · refine ⟨g, fun t ht k e lk => ?_⟩
    exact main t ht k e (fun n => C.irrefl _ (C.trans l (n ▸ lk))) lk

end Sixes

/-- A chain with all the clauses. The projection in `six` uses the sample `s`
stages after the one carrying the face. -/
structure ClauseChain (U : Type u) (s : Nat) extends Chain U where
  /-- A limit label, given by the first upper label of a list with two halves. -/
  limit : ∃ w z, lt z w ∧ ∀ x, lt x w → ∃ y, lt x y ∧ lt y w
  top : ∀ i, ∃ c, D i c ∧ ∀ x, D i x → ¬lt c x
  late : ∀ {i A a}, D i a → (at_ (i+2)).V (i+2) A →
    (∀ x, (at_ (i+2)).Face (i+2) A a x → ∃ c, D i c ∧ ¬lt c x) →
    ∃ t, D (i+1) t ∧ (∀ c, D i c → lt c t) ∧
      ∀ x, D (i+2) x → (E t x ↔ (at_ (i+2)).Face (i+2) A a x)
  empty : ∀ i, ∃ t, D (i+1) t ∧ (∀ c, D i c → lt c t) ∧ ∀ x, D (i+2) x → ¬E t x
  six : ∀ {i A c}, D i c → (∀ x, D i x → ¬lt c x) → (at_ (i+2)).V (i+2) A →
    (∀ x, (at_ (i+2)).Face (i+2) A c x → lt c x) →
    Certificate lt E (fun k => D (i+2+s) k ∧ ¬lt c k)
      (fun t => D (i+1) t ∧ (at_ (i+2)).Face (i+2) A c t) →
    ∀ x, (at_ (i+2)).Face (i+2) A c x → ∃ g, D (i+1) g ∧ ¬lt g x

namespace ClauseChain
open Chain
variable {U : Type u} {s : Nat} {C : ClauseChain U s}

/-- A bounded class available without parameters is a row beyond any label. -/
theorem late_unary {A : U → Prop} (hA : C.Avail (fun x _ => A x)) {b : U}
    (hb : ∀ x, A x → ¬C.lt b x) (h : U) : ∃ t, C.lt h t ∧ ∀ x, C.E t x ↔ A x := by
  obtain ⟨i, _, hbi, hhi⟩ := C.common b h
  have done := fun t ht => row_ext (C := C.toChain) hA (i := i) (t := t) ht
  by_cases ne : ∃ x, A x
  · obtain ⟨m, hm, am, _⟩ := hA.least hbi ne
    have f := face (C := C.toChain) (R := fun x _ => A x) (j := i+2) (a := b) (i+2)
      ⟨m, mono (by omega) hm, am⟩
    obtain ⟨t, ht, l, r⟩ := C.late hbi (hA (i+2) (i+2)) fun x k => ⟨b, hbi, hb x ((f x).1 k).2⟩
    exact ⟨t, l h hhi, done t ht fun x hx => (r x hx).trans
      ((f x).trans ⟨fun k => k.2, fun k => ⟨hx, k⟩⟩)⟩
  · obtain ⟨t, ht, l, r⟩ := C.empty i
    exact ⟨t, l h hhi, done t ht fun x hx =>
      ⟨fun k => absurd k (r x hx), fun k => absurd ⟨x, k⟩ ne⟩⟩

theorem sixes (C : ClauseChain U s) : Sixes C.toChain C.D s where
  mono1 := mono (Nat.le_succ _)
  cover := C.cover
  top := C.top
  late := late_unary
  least h := h.least
  six := by
    intro i c X hc tc hX ab ⟨y, hy, Xy⟩ cert x hx Xx
    have f := face (C := C.toChain) (R := X) (j := i+2) (a := c) (i+2) ⟨y, mono (by omega) hy, Xy⟩
    have e : (fun t => C.D (i+1) t ∧ X t c) = fun t => C.D (i+1) t ∧
        (C.at_ (i+2)).Face (i+2) (fun x y => bit (X x y)) c t :=
      funext fun t => propext (and_congr_right fun h =>
        ⟨fun k => (f t).2 ⟨mono (by omega) h, k⟩, fun k => ((f t).1 k).2⟩)
    exact C.six hc tc (hX (i+2) (i+2)) (fun x k => ab x ((f x).1 k).2) (e ▸ cert) x ((f x).2 ⟨hx, Xx⟩)

/-- The clauses give the two principles, with the rows themselves. -/
def toSetChain (C : ClauseChain U s) : SetChain U s where
  toChain := C.toChain
  Row := C.E
  avail_Row := avail_E
  Row_lt := C.E_lt
  limit := C.limit
  late := late_unary
  bounded hΦ _ hz inj _ hh _ inv av d := C.sixes.bounded hΦ hz inj inv av
    fun _ hi _ _ ht ht' f f' ne => d.at avail_E hh (by omega) ht ht' f f' ne

end ClauseChain
end Samples
