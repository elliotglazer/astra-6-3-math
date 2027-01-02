import Tables

/-! First occurrence for sections of visible relations, and the first two
members of a row. -/

open Classical

namespace Samples

/-- Nonnegative integer costs attain a minimum. -/
theorem exists_min {α : Type u} (P : α → Prop) (f : α → Int) (h : ∃ x, P x)
    (h0 : ∀ x, P x → 0 ≤ f x) : ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  obtain ⟨x, hx⟩ := h
  generalize hn : (f x).toNat = n
  induction n using Nat.strongRecOn generalizing x with
  | _ n ih =>
    by_cases k : ∀ y, P y → f x ≤ f y
    · exact ⟨x, hx, k⟩
    · obtain ⟨y, k⟩ := Classical.not_forall.mp k
      obtain ⟨hy, k⟩ := Classical.not_imp.mp k
      have := h0 y hy
      exact ih _ (by omega) y hy rfl

namespace Tables
variable {U : Type u}

/-- The maximizers of column `a` on `D j`. -/
def Face (S : Tables U) (j : Nat) (A : U → U → Int) (a x : U) : Prop :=
  S.D j x ∧ ∀ z, S.D j z → A z a ≤ A x a

variable {S : Tables U}

theorem not_lt_trans {x y z : U} (h : ¬S.lt x y) (k : ¬S.lt y z) : ¬S.lt x z := fun l => by
  rcases S.tri x y with e | e | e
  · exact h e
  · exact k (e ▸ l)
  · exact k (S.trans e l)

/-- The min-plus product of two nonnegative visible tables. -/
theorem V.exists_prod {i A B} (hi : i < S.d) (hA : S.V (i+1) A) (hB : S.V (i+1) B)
    (h : ∀ x y, S.D (i+1) x → S.D (i+1) y → 0 ≤ A x y ∧ 0 ≤ B x y) :
    ∃ T, S.V i T ∧ ∀ x y, S.D i x → S.D i y →
      (∃ z, S.D (i+1) z ∧ T x y = A x z + B z y) ∧
      ∀ z, S.D (i+1) z → T x y ≤ A x z + B z y := by
  have m : ∀ x y, ∃ t : Int, S.D i x → S.D i y →
      (∃ z, S.D (i+1) z ∧ t = A x z + B z y) ∧ ∀ z, S.D (i+1) z → t ≤ A x z + B z y := by
    intro x y
    by_cases k : S.D i x ∧ S.D i y
    · obtain ⟨z, hz, m⟩ := exists_min (S.D (i+1)) (fun z => A x z + B z y)
        ⟨S.p, S.mono_le (Nat.zero_le _) S.p_mem⟩ (fun z hz => by
          have := h x z (S.mono k.1) hz
          have := h z y hz (S.mono k.2)
          omega)
      exact ⟨A x z + B z y, fun _ _ => ⟨⟨z, hz, rfl⟩, m⟩⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ k⟩
  let T x y := Classical.choose (m x y)
  have hT : ∀ x y, S.D i x → S.D i y →
      (∃ z, S.D (i+1) z ∧ T x y = A x z + B z y) ∧
      ∀ z, S.D (i+1) z → T x y ≤ A x z + B z y :=
    fun x y hx hy => Classical.choose_spec (m x y) hx hy
  exact ⟨T, V.prod hi hA hB hT, hT⟩

/-- Relational composition through the next sample, after clipping. -/
theorem V.comp {m} {Q R : U → U → Prop} (hm : m + 6 ≤ S.d)
    (hQ : S.V (m+6) (fun x y => bit (Q x y))) (hR : S.V (m+6) (fun x y => bit (R x y))) :
    S.V m (fun x y => bit (∃ z, S.D (m+6) z ∧ Q x z ∧ R z y)) := by
  obtain ⟨T, hT, s⟩ := V.exists_prod (i := m+5) (by omega) (V.not hm hQ) (V.not hm hR)
    (fun x y _ _ => by
      rcases bit_cases (¬Q x y) with ⟨_, e⟩ | ⟨_, e⟩ <;>
      rcases bit_cases (¬R x y) with ⟨_, f⟩ | ⟨_, f⟩ <;> omega)
  have b : ∀ x y, S.D (m+5) x → S.D (m+5) y → 0 ≤ T x y ∧ T x y ≤ 2 := by
    intro x y hx hy
    obtain ⟨⟨z, _, e⟩, _⟩ := s x y hx hy
    rcases bit_cases (¬Q x z) with ⟨_, f⟩ | ⟨_, f⟩ <;>
    rcases bit_cases (¬R z y) with ⟨_, g⟩ | ⟨_, g⟩ <;> rw [e, f, g] <;> omega
  refine ((V.const 1 (by omega)).sub (hT.clip (by omega) b)).congr fun x y hx hy => ?_
  have hx := S.mono_le (j := m+5) (by omega) hx
  have hy := S.mono_le (j := m+5) (by omega) hy
  obtain ⟨⟨z, hz, e⟩, l⟩ := s x y hx hy
  have := b x y hx hy
  by_cases k : ∃ z, S.D (m+6) z ∧ Q x z ∧ R z y
  · obtain ⟨w, hw, q, r⟩ := k
    have := l w hw
    rw [bit_false (not_not_intro q), bit_false (not_not_intro r)] at this
    rw [bit_true ⟨w, hw, q, r⟩]; omega
  · rw [bit_false k]
    rcases bit_cases (¬Q x z) with ⟨u, f⟩ | ⟨u, f⟩
    · rcases bit_cases (¬R z y) with ⟨_, g⟩ | ⟨_, g⟩ <;> rw [f, g] at e <;> omega
    · rcases bit_cases (¬R z y) with ⟨_, g⟩ | ⟨v, g⟩
      · rw [f, g] at e; omega
      · exact absurd ⟨z, hz, Classical.not_not.mp u, Classical.not_not.mp v⟩ k

end Tables

/-- The conditions used by the witness bound. `E t x` says that `x` belongs to
the row `P(t)`. Clause `first` is (i) with one anchor. Clause `row` is (a), only
for nonempty faces that do not extend past their own anchor. The six-vertex and
diameter clauses are absent. -/
structure Rule (U : Type u) extends Tables U where
  E : U → U → Prop
  E_lt : ∀ {t x}, E t x → lt x t
  vis_E : ∀ {i}, i ≤ d → toTables.V i (fun x t => bit (E t x))
  first : ∀ {i A a}, i + 2 ≤ d → D i a → toTables.V (i+2) A →
    (∃ x, toTables.Face (i+2) A a x) →
    ∃ m, D (i+1) m ∧ toTables.Face (i+2) A a m ∧
      ∀ x, toTables.Face (i+2) A a x → ¬lt x m
  row : ∀ {i A a}, i + 2 ≤ d → D i a → toTables.V (i+2) A →
    (∃ x, toTables.Face (i+2) A a x) → (∀ x, toTables.Face (i+2) A a x → ¬lt a x) →
    ∃ t, D (i+1) t ∧ ∀ x, D (i+2) x → (E t x ↔ toTables.Face (i+2) A a x)

namespace Rule
open Tables
variable {U : Type u} {S : Rule U}

/-- The least zero of a nonnegative column on a late sample is one stage past
the anchor. -/
theorem descend {i j a T} (L : Int) (hij : i + 2 ≤ j) (hj : j ≤ S.d) (ha : S.D i a)
    (hT : S.V j T) (b : ∀ x y, S.D j x → S.D j y → 0 ≤ T x y ∧ T x y ≤ L)
    {x} (hx : S.D j x) (h0 : T x a = 0) :
    ∃ m, S.D (i+1) m ∧ T m a = 0 ∧ ∀ z, S.D j z → T z a = 0 → ¬S.lt z m := by
  have one : ∀ {i a x}, i + 2 ≤ S.d → S.D i a → S.V (i+2) T →
      (∀ x y, S.D (i+2) x → S.D (i+2) y → 0 ≤ T x y ∧ T x y ≤ L) → S.D (i+2) x → T x a = 0 →
      ∃ m, S.D (i+1) m ∧ T m a = 0 ∧ ∀ z, S.D (i+2) z → T z a = 0 → ¬S.lt z m := by
    intro i a x hi ha hT b hx h0
    have ha' := S.mono_le (Nat.le_add_right i 2) ha
    have f : ∀ z, S.Face (i+2) (fun x y => -1 * T x y) a z ↔ S.D (i+2) z ∧ T z a = 0 := by
      intro z
      constructor
      · intro ⟨hz, k⟩
        have := k x hx
        dsimp only at this
        have := (b z a hz ha').1
        exact ⟨hz, by omega⟩
      · intro ⟨hz, k⟩
        refine ⟨hz, fun w hw => ?_⟩
        have := (b w a hw ha').1
        simp only [k]; omega
    obtain ⟨m, hm, k, l⟩ := S.first hi ha (hT.smul (-1)) ⟨x, (f x).2 ⟨hx, h0⟩⟩
    exact ⟨m, hm, ((f m).1 k).2, fun z hz h => l z ((f z).2 ⟨hz, h⟩)⟩
  induction hij generalizing x with
  | refl => exact one hj ha hT b hx h0
  | @step j hij ih =>
    have hij : i + 2 ≤ j := hij
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j-1, by omega⟩
    obtain ⟨m, hm, m0, l⟩ := one (i := n) hj (S.mono_le (by omega) ha) hT b hx h0
    obtain ⟨m', hm', m0', l'⟩ := ih (by omega)
      (hT.down (by omega) L (fun x y hx hy => by have := b x y hx hy; omega))
      (fun x y hx hy => b x y (S.mono hx) (S.mono hy)) hm m0
    exact ⟨m', hm', m0', fun z hz z0 => not_lt_trans (l z hz z0) (l' m hm m0)⟩

/-- Relational form of `descend`. -/
theorem least {i j a} {R : U → U → Prop} (hij : i + 2 ≤ j) (hj : j ≤ S.d) (ha : S.D i a)
    (hR : S.V j (fun x y => bit (R x y))) {x} (hx : S.D j x) (h : R x a) :
    ∃ m, S.D (i+1) m ∧ R m a ∧ ∀ z, S.D j z → R z a → ¬S.lt z m := by
  obtain ⟨m, hm, m0, l⟩ := descend 1 hij hj ha (V.not hj hR) (fun x y _ _ => by
    rcases bit_cases (¬R x y) with ⟨_, e⟩ | ⟨_, e⟩ <;> omega) hx (bit_false (not_not_intro h))
  refine ⟨m, hm, ?_, fun z hz k => l z hz (bit_false (not_not_intro k))⟩
  rcases bit_cases (¬R m a) with ⟨_, e⟩ | ⟨k, _⟩
  · omega
  · exact Classical.not_not.mp k

/-- `y` is the first point of the section of `R` at `t`, as seen on `D e`. -/
def FirstOf (S : Rule U) (e : Nat) (R : U → U → Prop) (y t : U) : Prop :=
  R y t ∧ ∀ w, S.D e w → R w t → ¬S.lt w y

theorem FirstOf.unique {e R y z t} (hy : S.D e y) (hz : S.D e z) (h : S.FirstOf e R y t)
    (k : S.FirstOf e R z t) : y = z := by
  rcases S.tri y z with l | l | l
  · exact absurd l (k.2 y hy h.1)
  · exact l
  · exact absurd l (h.2 z hz k.1)

/-- First points form a visible relation, by subtracting the bits for a member
strictly below `y` from those for a member at most `y`. -/
theorem V.firstOf {m} {R : U → U → Prop} (hm : m + 6 ≤ S.d)
    (hR : S.V (m+6) (fun x y => bit (R x y))) :
    S.V m (fun y t => bit (S.FirstOf (m+6) R y t)) :=
  ((V.comp hm (V.not hm (V.lt hm)) hR).sub (V.comp hm (V.gt hm) hR)).congr fun y t hy _ => by
    have hy := S.mono_le (j := m+6) (by omega) hy
    by_cases k : ∃ w, S.D (m+6) w ∧ S.lt w y ∧ R w t
    · have k' : ∃ w, S.D (m+6) w ∧ ¬S.lt y w ∧ R w t := by
        obtain ⟨w, hw, l, r⟩ := k; exact ⟨w, hw, S.asymm l, r⟩
      rw [bit_true k, bit_true k', bit_false]; · rfl
      obtain ⟨w, hw, l, r⟩ := k
      exact fun h => h.2 w hw r l
    · rw [bit_false k, Int.sub_zero]
      refine congrArg bit (propext ⟨fun ⟨w, hw, l, r⟩ => ?_, fun h => ⟨y, hy, S.irrefl y, h.1⟩⟩)
      rcases S.tri w y with g | g | g
      · exact absurd ⟨w, hw, g, r⟩ k
      · exact g ▸ ⟨r, fun v hv r' l' => k ⟨v, hv, g ▸ l', r'⟩⟩
      · exact absurd g l

/-- First row member. -/
def Fst (S : Rule U) : U → U → Prop := S.FirstOf S.d (fun y t => S.E t y)
/-- Row members after the first. -/
def Rest (S : Rule U) (y t : U) : Prop := S.E t y ∧ ¬S.Fst y t
/-- Second row member, among those on the sample six stages from the end. -/
def Snd (S : Rule U) : U → U → Prop := S.FirstOf (S.d - 6) S.Rest

theorem vis_Fst {m} (hm : m + 6 ≤ S.d) : S.V m (fun y t => bit (S.Fst y t)) := by
  obtain ⟨n, hn⟩ : ∃ n, S.d = n + 6 := ⟨S.d - 6, by omega⟩
  have := V.firstOf (S := S) (m := n) (by omega) (S.vis_E (by omega))
  rw [← hn] at this
  exact this.restrict_bit (by omega) (by omega)

theorem vis_Rest {m} (hm : m + 6 ≤ S.d) : S.V m (fun y t => bit (S.Rest y t)) :=
  ((S.vis_E (by omega)).sub (vis_Fst hm)).congr fun y t _ _ => by
    by_cases a : S.Fst y t
    · rw [bit_true a, bit_true a.1, bit_false (fun h => h.2 a)]; rfl
    · rw [bit_false a, Int.sub_zero]
      exact congrArg bit (propext ⟨fun h => ⟨h, a⟩, fun h => h.1⟩)

theorem vis_Snd {m} (hm : m + 12 ≤ S.d) : S.V m (fun y t => bit (S.Snd y t)) := by
  obtain ⟨n, hn⟩ : ∃ n, S.d = n + 12 := ⟨S.d - 12, by omega⟩
  have := V.firstOf (S := S) (m := n) (by omega) (vis_Rest (by omega))
  rw [show n + 6 = S.d - 6 by omega] at this
  exact this.restrict_bit (by omega) (by omega)

theorem Fst.lt_Snd {x y t} (hy : S.D S.d y) (h : S.Fst x t) (k : S.Snd y t) : S.lt x y := by
  rcases S.tri x y with l | l | l
  · exact l
  · exact absurd (l ▸ h) k.1.2
  · exact absurd l (h.2 y hy k.1.1)

/-- A singleton row, one stage later. -/
theorem singleton {i y} (hi : i + 3 ≤ S.d) (hy : S.D i y) : ∃ t, S.D (i+1) t ∧ S.Fst y t := by
  have hy2 : S.D (i+2) y := S.mono_le (by omega) hy
  have f : ∀ x, S.Face (i+2) (fun x y => bit (x = y)) y x ↔ x = y := by
    intro x
    constructor
    · intro ⟨_, k⟩
      have := k y hy2
      dsimp only at this
      rcases bit_cases (x = y) with ⟨h, _⟩ | ⟨_, e⟩
      · exact h
      · rw [bit_true rfl, e] at this; omega
    · intro h; subst h
      refine ⟨hy2, fun z _ => ?_⟩
      rcases bit_cases (z = x) with ⟨_, e⟩ | ⟨_, e⟩ <;> simp only [e, bit_true] <;> omega
  obtain ⟨t, ht, k⟩ := S.row (by omega) hy (V.eq (by omega)) ⟨y, (f y).2 rfl⟩
    (fun x h => (f x).1 h ▸ S.irrefl y)
  have hyt := (k y hy2).2 ((f y).2 rfl)
  refine ⟨t, ht, hyt, fun w hw e l => ?_⟩
  obtain ⟨m, hm, em, lm⟩ := least (i := i+1) (by omega) (Nat.le_refl _) ht
    (S.vis_E (Nat.le_refl _)) hw e
  have := (f m).1 ((k m hm).1 em)
  exact lm w hw e (this ▸ l)

/-- If a row on the next sample is `{b, a}`, then these are its first two members. -/
theorem first_two {i t b a} (hi : i + 8 ≤ S.d) (ht : S.D i t) (hb : S.D (i+1) b)
    (ha : S.D (i+1) a) (l : S.lt b a) (h : ∀ x, S.D (i+1) x → (S.E t x ↔ x = b ∨ x = a)) :
    S.Fst b t ∧ S.Snd a t := by
  have f : S.Fst b t := by
    refine ⟨(h b hb).2 (.inl rfl), fun w hw e k => ?_⟩
    obtain ⟨m, hm, em, lm⟩ := least (i := i) (by omega) (Nat.le_refl _) ht
      (S.vis_E (Nat.le_refl _)) hw e
    rcases (h m hm).1 em with r | r
    · exact lm w hw e (r ▸ k)
    · exact lm w hw e (r ▸ S.trans k l)
  refine ⟨f, ⟨(h a ha).2 (.inr rfl), fun k => k.2 b (S.mono_le (by omega) hb) f.1 l⟩,
    fun w hw e k => ?_⟩
  obtain ⟨m, hm, em, lm⟩ := least (i := i) (j := S.d - 6) (by omega) (by omega) ht
    (vis_Rest (by omega)) hw e
  rcases (h m hm).1 em.1 with r | r
  · exact em.2 (r ▸ f)
  · exact lm w hw e (r ▸ k)

end Rule
end Samples
