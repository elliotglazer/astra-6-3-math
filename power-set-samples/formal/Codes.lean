import Squares

/-! Composition of available relations for the rule with one motion, through
codes for pairs of labels from different blocks. A common witness for two
sections appears within six stages. -/

open Classical

namespace Samples.Squares
variable {U : Type u} {S : Squares U}

/-- Composition between blocks `a` and `c` through `b`. -/
def Cmp (S : Squares U) (a b c : Nat) (R Q : U → U → Prop) (x y : U) : Prop :=
  S.κ x = a ∧ S.κ y = c ∧ ∃ z, S.κ z = b ∧ R x z ∧ Q z y

theorem cmp_one {a b c : Nat} {R Q : U → U → Prop} (ne : ¬(a = b ∧ b = c)) (hR : S.B R) (hQ : S.B Q)
    (w : ∀ {i x y z}, S.D i x → S.D i y → S.κ z = b → R x z → Q z y →
      ∃ z, S.D (i+1) z ∧ S.κ z = b ∧ R x z ∧ Q z y) : S.B (S.Cmp a b c R Q) := fun i =>
  S.ext (fun _ _ hx hy => congrArg bit (propext
    ⟨fun ⟨a, c, z, _, h⟩ => ⟨a, c, z, h⟩, fun ⟨a, c, _, k, r, q⟩ => ⟨a, c, w hx hy k r q⟩⟩))
    (comp1 ne hR hQ i)

theorem cmp_far {a b c r i0 : Nat} {R Q : U → U → Prop} (ac : a ≠ c) (hR : S.B R) (hQ : S.B Q)
    (w : ∀ {i x y z}, i0 ≤ i → S.D i x → S.D i y → S.κ z = b → R x z → Q z y →
      ∃ z, S.D (i+r+1) z ∧ S.κ z = b ∧ R x z ∧ Q z y) : S.B (S.Cmp a b c R Q) := fun i => by
  have h := restrict (i := i+i0) (j := i+i0+r) ac (by omega)
    (comp1 (b := b) (fun h => ac (h.1.trans h.2)) hR hQ (i+i0+r)) fun x y h => ⟨h.1, h.2.1⟩
  exact restrict ac (Nat.le_add_right i i0) (S.ext (fun x y hx hy => congrArg bit (propext
    ⟨fun ⟨a, c, z, _, h⟩ => ⟨a, c, z, h⟩, fun ⟨a, c, _, k, r, q⟩ =>
      ⟨a, c, w (by omega) hx hy k r q⟩⟩)) h) fun x y h => ⟨h.1, h.2.1⟩

/-- The first row member in block `a`, for a label of another block `a'`. -/
def Lam (S : Squares U) (a a' : Nat) (t x : U) : Prop :=
  (S.κ t = a' ∧ S.κ x = a ∧ S.E t x) ∧ ¬∃ z, S.κ z = a ∧ S.E t z ∧ S.lt z x

theorem B.mem (a : Nat) : S.B (fun x t => S.κ x = a ∧ S.E t x) := (B.κ a).and B.E.flip

theorem B.Lam {a a' : Nat} (ne : a' ≠ a) : S.B (S.Lam a a') := by
  have h : S.B (S.Cmp a' a a S.E S.lt) := cmp_one (fun h => ne h.1) B.E B.lt
    fun {_ _ _ z} ht _ kz e l => by
      obtain ⟨m, hm, ⟨km, em⟩, lm⟩ := (B.mem a).least ht ⟨z, kz, e⟩
      exact ⟨m, hm, km, em, lt_of_le_lt (lm z ⟨kz, e⟩) l⟩
  have k : S.B (fun t x => S.κ t = a' ∧ S.κ x = a ∧ S.E t x) := (B.κ a').and ((B.κ a).flip.and B.E)
  exact (k.and h.not).iff fun t x => and_congr_right fun h => not_congr
    ⟨fun h => h.2.2, fun k => ⟨h.1, h.2.1, k⟩⟩

theorem Lam.fun {a a' : Nat} {t x y : U} (h : S.Lam a a' t x) (k : S.Lam a a' t y) : x = y :=
  antisymm (fun l => k.2 ⟨x, h.1.2.1, h.1.2.2, l⟩) fun l => h.2 ⟨y, k.1.2.1, k.1.2.2, l⟩

theorem Lam.val {a a' i : Nat} {t x : U} (h : S.Lam a a' t x) (ht : S.D i t) : S.D (i+1) x := by
  obtain ⟨m, hm, ⟨km, em⟩, lm⟩ := (B.mem a).least ht ⟨x, h.1.2.1, h.1.2.2⟩
  have : m = x := antisymm (fun l => h.2 ⟨m, km, em, l⟩) (lm x ⟨h.1.2.1, h.1.2.2⟩)
  exact this ▸ hm

theorem Lam.surj {a a' i : Nat} {x : U} (ha : a ≠ 0) (ha' : a' = 1 ∨ a' = 2)
    (hx : S.D i x) (kx : S.κ x = a) : ∃ t, S.D (i+1) t ∧ S.Lam a a' t x := by
  have xp : x ≠ S.p := fun e => ha (kx.symm.trans (κ_zero.2 e))
  obtain ⟨t, ht, l, r⟩ := request (R := fun z y => z = y ∨ (a' = 2 ∧ z = S.p))
    (B.eq.or ((B.const _).and B.isp)) hx (by
      rintro z (e | ⟨_, e⟩)
      · exact e ▸ S.irrefl _
      · exact e ▸ S.p_le x)
  have ep : S.E t S.p ↔ a' = 2 := (r S.p (p_in _)).trans
    ⟨fun h => (h.resolve_left (Ne.symm xp)).1, fun h => .inr ⟨h, rfl⟩⟩
  have kt : S.κ t = a' := by
    have tp : S.κ t ≠ 0 := fun h => S.p_le x (κ_zero.1 h ▸ l x hx)
    rcases ha' with h | h
    · have : S.κ t ≠ 2 := fun k => by have := ep.1 (κ_two.1 k); omega
      have := κ_lt (S := S) t; omega
    · rw [h]; exact κ_two.2 (ep.2 h)
  refine ⟨t, ht, ⟨kt, kx, (r x (mono (by omega) hx)).2 (.inl rfl)⟩, fun ⟨z, kz, ez, lz⟩ => ?_⟩
  obtain ⟨m, hm, ⟨km, em⟩, lm⟩ := (B.mem a).least ht ⟨z, kz, ez⟩
  rcases (r m hm).1 em with e | ⟨_, e⟩
  · exact lm z ⟨kz, ez⟩ (e ▸ lz)
  · exact ha (km.symm.trans (κ_zero.2 e))

/-- Composition with both endpoints in one block goes through another block. -/
theorem cmp_same {a b r i0 : Nat} {R Q : U → U → Prop} (ha : a = 1 ∨ a = 2) (hR : S.B R) (hQ : S.B Q)
    (w : ∀ {i x y z}, i0 ≤ i → S.D i x → S.D i y → S.κ z = b → R x z → Q z y →
      ∃ z, S.D (i+r+1) z ∧ S.κ z = b ∧ R x z ∧ Q z y) : S.B (S.Cmp a b a R Q) := by
  obtain ⟨a', ha', ne⟩ : ∃ a', (a' = 1 ∨ a' = 2) ∧ a' ≠ a := ⟨3 - a, by omega, by omega⟩
  have hL := B.Lam (S := S) ne
  have h1 : S.B (S.Cmp a' a b (S.Lam a a') R) := cmp_one (fun h => ne h.1) hL hR
    fun ht _ kz l r => ⟨_, l.val ht, kz, l, r⟩
  have h2 : S.B (S.Cmp a' b a (S.Cmp a' a b (S.Lam a a') R) Q) := cmp_far (r := r+1) (i0 := i0) ne h1 hQ
    fun {i t y z} hi ht hy kz ⟨kt, _, x, kx, l, rx⟩ q => by
      obtain ⟨z, hz, kz, rz, qz⟩ := w (by omega) (l.val ht) (S.mono1 hy) kz rx q
      exact ⟨z, by rwa [show i+(r+1)+1 = i+1+r+1 by omega], kz, ⟨kt, kz, x, kx, l, rz⟩, qz⟩
  refine (cmp_one (a := a) (b := a') (c := a) (fun h => ne h.1.symm) hL.flip h2
    fun {i x y t} hx _ kt l ⟨_, ky, z, kz, ⟨_, _, x', kx, l', rx⟩, q⟩ => ?_).iff fun x y => ?_
  · obtain ⟨t', ht', l1⟩ := Lam.surj (by omega) ha' hx l.1.2.1
    have := l.fun l'
    subst this
    exact ⟨t', ht', l1.1.1, l1, l1.1.1, ky, z, kz, ⟨l1.1.1, kz, x, kx, l1, rx⟩, q⟩
  · constructor
    · rintro ⟨kx, ky, t, _, l, _, _, z, kz, ⟨_, _, x', _, l', rx⟩, q⟩
      exact ⟨kx, ky, z, kz, l.fun l' ▸ rx, q⟩
    · rintro ⟨kx, ky, z, kz, rx, q⟩
      obtain ⟨i, hi⟩ := S.cover x
      obtain ⟨t, _, l⟩ := Lam.surj (by omega) ha' hi kx
      exact ⟨kx, ky, t, l.1.1, l, l.1.1, ky, z, kz, ⟨l.1.1, kz, x, kx, l, rx⟩, q⟩

/-- Bounded composition. -/
theorem B.comp_of {r i0 : Nat} {R Q : U → U → Prop} (hR : S.B R) (hQ : S.B Q)
    (w : ∀ {b i x y z}, i0 ≤ i → S.D i x → S.D i y → S.κ z = b → R x z → Q z y →
      ∃ z, S.D (i+r+1) z ∧ S.κ z = b ∧ R x z ∧ Q z y) : S.B (fun x y => ∃ z, R x z ∧ Q z y) := by
  have h : ∀ a b c, S.B (S.Cmp a b c R Q) := by
    intro a b c
    by_cases ac : a = c
    · subst ac
      by_cases a0 : a = 0
      · subst a0
        refine ((B.isp.and B.isp.flip).and (B.const (∃ z, S.κ z = b ∧ R S.p z ∧ Q z S.p))).iff fun x y => ?_
        constructor
        · rintro ⟨⟨e, f⟩, h⟩; exact ⟨κ_zero.2 e, κ_zero.2 f, by rw [e, f]; exact h⟩
        · rintro ⟨e, f, h⟩
          have e := κ_zero.1 e; have f := κ_zero.1 f
          subst e; subst f; exact ⟨⟨rfl, rfl⟩, h⟩
      · by_cases a3 : a < 3
        · exact cmp_same (by omega) hR hQ w
        · exact (B.const False).iff fun x y => ⟨False.elim, fun h => by
            have := κ_lt (S := S) x; have := h.1; omega⟩
    · exact cmp_far ac hR hQ w
  refine (B.exLt (fun a => B.exLt (fun b => B.exLt (fun c => h a b c) 3) 3) 3).iff fun x y => ?_
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, z, _, h⟩; exact ⟨z, h⟩
  · rintro ⟨z, h⟩
    exact ⟨_, κ_lt x, _, κ_lt z, _, κ_lt y, rfl, rfl, z, rfl, h⟩

/-- Here smaller witnesses are better. -/
theorem B.comp_low {R Q : U → U → Prop} (hR : S.B R) (hQ : S.B Q)
    (dn : ∀ {x z z'}, R x z → ¬S.lt z z' → R x z') : S.B (fun x y => ∃ z, R x z ∧ Q z y) :=
  B.comp_of (r := 0) (i0 := 0) hR hQ fun {b _ _ _ z} _ _ hy kz r q => by
    obtain ⟨m, hm, ⟨km, qm⟩, l⟩ := ((B.κ b).and hQ).least hy ⟨z, kz, q⟩
    exact ⟨m, hm, km, dn r (l z ⟨kz, q⟩), qm⟩

/-- Substitution of a partial function. -/
theorem B.comp_fun {R Q : U → U → Prop} (hR : S.B R) (hQ : S.B Q)
    (fn : ∀ {y z z'}, Q z y → Q z' y → z = z') : S.B (fun x y => ∃ z, R x z ∧ Q z y) :=
  B.comp_of (r := 0) (i0 := 0) hR hQ fun _ _ hy kz r q => by
    obtain ⟨m, hm, qm, _⟩ := hQ.least hy ⟨_, q⟩
    have := fn q qm
    subst this
    exact ⟨_, hm, kz, r, q⟩

theorem B.ex {Q : U → U → Prop} (hQ : S.B Q) : S.B (fun _ y => ∃ z, Q z y) :=
  (B.comp_low (B.const True) hQ fun _ _ => trivial).iff fun _ _ =>
    ⟨fun ⟨z, h⟩ => ⟨z, h.2⟩, fun ⟨z, h⟩ => ⟨z, trivial, h⟩⟩

/-- The first point of a section. -/
def Fst (S : Squares U) (R : U → U → Prop) (y t : U) : Prop := R y t ∧ ¬∃ z, S.lt z y ∧ R z t

theorem B.Fst {R : U → U → Prop} (h : S.B R) : S.B (S.Fst R) :=
  h.and (B.comp_low B.lt.flip h fun a b => lt_of_le_lt b a).not

theorem Fst.fun {R : U → U → Prop} {y z t : U} (h : S.Fst R y t) (k : S.Fst R z t) : y = z :=
  antisymm (fun l => k.2 ⟨y, l, h.1⟩) fun l => h.2 ⟨z, l, k.1⟩
theorem Fst.val {R : U → U → Prop} (hR : S.B R) {i y t} (h : S.Fst R y t) (ht : S.D i t) : S.D (i+1) y := by
  obtain ⟨m, hm, rm, l⟩ := hR.least ht ⟨y, h.1⟩
  have : m = y := antisymm (fun k => h.2 ⟨m, k, rm⟩) (l y h.1)
  exact this ▸ hm
/-- The first point is found on the next sample. -/
theorem Fst.of {R : U → U → Prop} (hR : S.B R) {i y t} (ht : S.D i t) (h : R y t)
    (l : ∀ z, S.D (i+1) z → R z t → ¬S.lt z y) : S.Fst R y t := by
  refine ⟨h, fun ⟨z, lz, rz⟩ => ?_⟩
  obtain ⟨m, hm, rm, k⟩ := hR.least ht ⟨z, rz⟩
  exact l m hm rm (lt_of_le_lt (k z rz) lz)

/-- **Exposing a pair from one anchor.** The first zero `β` of a cost in the
column `t`, with a second label `u ≤ t`, are the only members of a row. -/
theorem expose {i a b K} {J : U → U → Prop} (ab : a ≠ b) (hK : S.Vis (i+3) K) (K0 : ∀ x y, 0 ≤ K x y)
    (off : ∀ x y, ¬(S.κ x = a ∧ S.κ y = b) → K x y = 1) {t u y0 : U} (ht : S.D i t) (kt : S.κ t = b)
    (hJ : S.B J) (hu : S.D (i+2) u) (ut : ¬S.lt t u) (Ju : ∀ y, J y t ↔ y = u)
    (hy : S.D (i+3) y0) (zy : K y0 t = 0) (lo : ∀ y, S.D (i+3) y → K y t = 0 → S.lt y u) :
    ∃ β v, S.D (i+2) β ∧ S.κ β = a ∧ K β t = 0 ∧ S.lt β u ∧ S.D (i+1) v ∧ (∀ c, S.D i c → S.lt c v) ∧
      ∀ x, S.D (i+2) x → (S.E v x ↔ x = β ∨ x = u) := by
  obtain ⟨β, hβ, zβ, lβ⟩ := one (i := i+1) (S.mono1 ht) hK (fun _ _ => K0 _ _) hy zy
  have on : ∀ {x y}, K x y = 0 → S.κ x = a ∧ S.κ y = b := fun {x y} h =>
    Classical.byContradiction fun n => by have := off x y n; omega
  have bu := lo β (S.mono1 hβ) zβ
  have ne : ¬(a = a ∧ a = b) := fun h => ab h.2
  have h1 := leg (i := i+2) ne B.eq hK K0 off
  have h2 := leg (i := i+2) ne B.lt.flip hK K0 off
  let w : Int := if S.κ u = a then 2 else 1
  -- values of the score in the column `t`
  have b1 : ∀ x, S.D (i+2) x → ((S.κ x = a ∧ S.κ t = b ∧ ∃ z, S.D (i+3) z ∧ S.κ z = a ∧ x = z ∧ K z t = 0) ↔
      K x t = 0) := fun x hx =>
    ⟨fun ⟨_, _, z, _, _, e, h⟩ => e ▸ h, fun h => ⟨(on h).1, kt, x, S.mono1 hx, (on h).1, rfl, h⟩⟩
  have b2 : ∀ x, ((S.κ x = a ∧ S.κ t = b ∧ ∃ z, S.D (i+3) z ∧ S.κ z = a ∧ S.lt z x ∧ K z t = 0) ↔
      S.κ x = a ∧ S.lt β x) := fun x =>
    ⟨fun ⟨k, _, z, hz, _, l, h⟩ => ⟨k, lt_of_le_lt (lβ z hz h) l⟩,
      fun ⟨k, l⟩ => ⟨k, kt, β, S.mono1 hβ, (on zβ).1, l, zβ⟩⟩
  have hs := S.add (sub h1 h2) (S.smul w (hJ (i+2)))
  have val : ∀ x, S.D (i+2) x → (x = β ∨ x = u →
      bit (K x t = 0) - bit (S.κ x = a ∧ S.lt β x) + w * bit (J x t) = 1) ∧
      (¬(x = β ∨ x = u) → bit (K x t = 0) - bit (S.κ x = a ∧ S.lt β x) + w * bit (J x t) ≤ 0) := by
    intro x hx
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | h
      · subst h
        rw [bit_true zβ, bit_false fun h => S.irrefl _ h.2,
          bit_false fun h => S.irrefl u ((Ju x).1 h ▸ bu)]
        omega
      · subst h
        rw [bit_true ((Ju x).2 rfl), bit_false fun h => S.irrefl _ (lo x (S.mono1 hx) h)]
        by_cases k : S.κ x = a
        · have : w = 2 := ite_eq_left k
          rw [bit_true ⟨k, bu⟩, this]; rfl
        · have : w = 1 := ite_eq_right k
          rw [bit_false fun h => k h.1, this]; rfl
    · rw [bit_false (p := J x t) fun k => h (.inr ((Ju x).1 k)), Int.mul_zero, Int.add_zero]
      by_cases z : K x t = 0
      · have : S.lt β x := by
          rcases S.tri β x with l | l | l
          · exact l
          · exact absurd (.inl l.symm) h
          · exact absurd l (lβ x (S.mono1 hx) z)
        rw [bit_true z, bit_true ⟨(on z).1, this⟩]; decide
      · rw [bit_false z]
        have := bit_range (S.κ x = a ∧ S.lt β x); omega
  have score : ∀ x, S.D (i+2) x → ((∀ z, S.D (i+2) z →
      bit (S.κ z = a ∧ S.κ t = b ∧ ∃ z', S.D (i+3) z' ∧ S.κ z' = a ∧ z = z' ∧ K z' t = 0) -
        bit (S.κ z = a ∧ S.κ t = b ∧ ∃ z', S.D (i+3) z' ∧ S.κ z' = a ∧ S.lt z' z ∧ K z' t = 0) +
        w * bit (J z t) ≤
      bit (S.κ x = a ∧ S.κ t = b ∧ ∃ z', S.D (i+3) z' ∧ S.κ z' = a ∧ x = z' ∧ K z' t = 0) -
        bit (S.κ x = a ∧ S.κ t = b ∧ ∃ z', S.D (i+3) z' ∧ S.κ z' = a ∧ S.lt z' x ∧ K z' t = 0) +
        w * bit (J x t)) ↔ x = β ∨ x = u) := by
    intro x hx
    rw [propext (b1 x hx), propext (b2 x)]
    constructor
    · intro h
      apply Classical.byContradiction
      intro n
      have := h β hβ
      rw [propext (b1 β hβ), propext (b2 β), (val β hβ).1 (.inl rfl)] at this
      have := (val x hx).2 n; omega
    · intro h z hz
      rw [propext (b1 z hz), propext (b2 z), (val x hx).1 h]
      by_cases k : z = β ∨ z = u
      · rw [(val z hz).1 k]; exact Int.le_refl _
      · have := (val z hz).2 k; omega
  obtain ⟨v, hv, l, r⟩ := S.row ht hs fun x hx h => by
    rcases (score x hx).1 h with h | h
    · exact h ▸ fun l => ut (S.trans l bu)
    · exact h ▸ ut
  exact ⟨β, v, hβ, (on zβ).1, zβ, bu, hv, l, fun x hx => (r x hx).trans (score x hx)⟩

/-- **Codes for pairs from different blocks**, four stages later. -/
theorem code {i x y} (hx : S.D i x) (hy : S.D i y) (kx : S.κ x = 1) (ky : S.κ y = 2) :
    ∃ v, S.D (i+4) v ∧ S.Fst (fun z t => S.κ z = 1 ∧ S.E t z) x v ∧
      S.Fst (fun z t => S.κ z = 2 ∧ S.E t z) y v := by
  have main : ∀ {a b x y}, a ≠ 0 → b ≠ 0 → a ≠ b → S.D i x → S.D i y → S.κ x = a → S.κ y = b → S.lt x y →
      ∃ v, S.D (i+4) v ∧ S.Fst (fun z t => S.κ z = a ∧ S.E t z) x v ∧
        S.Fst (fun z t => S.κ z = b ∧ S.E t z) y v := by
    intro a b x y a0 b0 ab hx hy kx ky l
    apply Classical.byContradiction
    intro none
    let P : U → U → Prop := fun y t => S.κ y = a ∧ S.κ t = b ∧ ∃ v, S.D (i+4) v ∧ S.κ v = 1 ∧
      S.Fst (fun z t => S.κ z = a ∧ S.E t z) y v ∧ S.Fst (fun z t => S.κ z = b ∧ S.E t z) t v
    have hP : S.Vis (i+3) (fun x y => bit (P x y)) :=
      comp1 (a := a) (b := 1) (c := b) (fun h => ab (h.1.trans h.2)) (B.mem a).Fst (B.mem b).Fst.flip (i+3)
    have rect : S.B (fun y t => S.κ y = a ∧ S.κ t = b) := (B.κ a).and (B.κ b).flip
    let K : U → U → Int := fun y t => 1 - bit (S.κ y = a ∧ S.κ t = b) + bit (P y t) +
      bit ((S.κ y = a ∧ S.κ t = b) ∧ ¬S.lt y t)
    have hK : S.Vis (i+3) K := S.add (S.add (sub (S.const 1) (rect _)) hP) (rect.and B.lt.not _)
    have K0 : ∀ y t, 0 ≤ K y t := fun y t => by
      have := bit_range (S.κ y = a ∧ S.κ t = b); have := bit_range (P y t)
      have := bit_range ((S.κ y = a ∧ S.κ t = b) ∧ ¬S.lt y t)
      dsimp only [K]; omega
    have Kz : ∀ y t, K y t = 0 → S.lt y t ∧ ¬P y t := fun y t h => by
      have := bit_range (S.κ y = a ∧ S.κ t = b)
      have h1 := bit_range (P y t)
      have h2 := bit_range ((S.κ y = a ∧ S.κ t = b) ∧ ¬S.lt y t)
      dsimp only [K] at h
      have r := bit_one.1 (show bit (S.κ y = a ∧ S.κ t = b) = 1 by omega)
      refine ⟨Classical.byContradiction fun n => ?_, fun n => ?_⟩
      · rw [bit_true (p := (S.κ y = a ∧ S.κ t = b) ∧ ¬S.lt y t) ⟨r, n⟩] at h; omega
      · rw [bit_true n] at h; omega
    have nP : ¬P x y := fun ⟨_, _, v, hv, _, h⟩ => none ⟨v, hv, h⟩
    obtain ⟨β, v, hβ, kβ, zβ, lu, hv, lv, r⟩ := expose (a := a) (b := b) ab hK K0
      (fun y t n => by
        dsimp only [K]
        rw [bit_false n, bit_false fun h : P y t => n ⟨h.1, h.2.1⟩,
          bit_false fun h : (S.κ y = a ∧ S.κ t = b) ∧ ¬S.lt y t => n h.1]; rfl)
      hy ky B.eq (mono (by omega) hy) (S.irrefl y) (fun _ => Iff.rfl) (mono (by omega) hx)
      (by dsimp only [K]; rw [bit_true ⟨kx, ky⟩, bit_false nP, bit_false fun h => h.2 l]; rfl)
      fun z _ h => (Kz z y h).1
    have hy2 : S.D (i+2) y := mono (by omega) hy
    have kv : S.κ v = 1 := by
      have h0 : S.κ v ≠ 0 := fun h => S.p_le y (κ_zero.1 h ▸ lv y hy)
      have h2 : S.κ v ≠ 2 := fun h => by
        rcases (r S.p (p_in _)).1 (κ_two.1 h) with e | e
        · exact a0 (kβ.symm.trans (κ_zero.2 e.symm))
        · exact b0 (ky.symm.trans (κ_zero.2 e.symm))
      have := κ_lt (S := S) v; omega
    refine (Kz β y zβ).2 ⟨kβ, ky, v, mono (by omega) hv, kv,
      Fst.of (B.mem a) hv ⟨kβ, (r β hβ).2 (.inl rfl)⟩ fun z hz ⟨kz, ez⟩ lz => ?_,
      Fst.of (B.mem b) hv ⟨ky, (r y hy2).2 (.inr rfl)⟩ fun z hz ⟨kz, ez⟩ lz => ?_⟩
    · rcases (r z hz).1 ez with e | e
      · exact S.irrefl _ (e ▸ lz)
      · exact ab (kz.symm.trans (e ▸ ky))
    · rcases (r z hz).1 ez with e | e
      · exact ab (kβ.symm.trans (e ▸ kz))
      · exact S.irrefl _ (e ▸ lz)
  rcases S.tri x y with l | l | l
  · exact main (by omega) (by omega) (by omega) hx hy kx ky l
  · subst l; omega
  · obtain ⟨v, hv, h, k⟩ := main (by omega) (by omega) (by omega) hy hx ky kx l
    exact ⟨v, hv, k, h⟩

/-- The label represented by `s`: its first row member after the first label,
or the first label if there is none. -/
def Dec (S : Squares U) (x s : U) : Prop :=
  S.Fst (fun z s => ¬z = S.p ∧ S.E s z) x s ∨ (x = S.p ∧ ¬∃ z, ¬z = S.p ∧ S.E s z)

theorem B.Dec : S.B S.Dec :=
  have h : S.B (fun z s => ¬z = S.p ∧ S.E s z) := B.isp.not.and B.E.flip
  h.Fst.or (B.isp.and h.ex.not)

theorem Dec.fun {x y s : U} (h : S.Dec x s) (k : S.Dec y s) : x = y := by
  rcases h with h | h <;> rcases k with k | k
  · exact Fst.fun h k
  · exact absurd ⟨x, h.1⟩ k.2
  · exact absurd ⟨y, k.1⟩ h.2
  · exact h.1.trans k.1.symm

/-- Every label is represented in both large blocks of the next sample. -/
theorem Dec.surj {a i x} (ha : a = 1 ∨ a = 2) (hx : S.D i x) : ∃ s, S.D (i+1) s ∧ S.κ s = a ∧ S.Dec x s := by
  obtain ⟨s, hs, l, r⟩ := request (R := fun z y => (z = y ∧ ¬z = S.p) ∨ (a = 2 ∧ z = S.p))
    ((B.eq.and B.isp.not).or ((B.const _).and B.isp)) hx (by
      rintro z (⟨e, _⟩ | ⟨_, e⟩)
      · exact e ▸ S.irrefl _
      · exact e ▸ S.p_le x)
  have ep : S.E s S.p ↔ a = 2 := (r S.p (p_in _)).trans
    ⟨fun h => (h.resolve_left fun h => h.2 rfl).1, fun h => .inr ⟨h, rfl⟩⟩
  have ks : S.κ s = a := by
    have h0 : S.κ s ≠ 0 := fun h => S.p_le x (κ_zero.1 h ▸ l x hx)
    rcases ha with h | h
    · have : S.κ s ≠ 2 := fun k => by have := ep.1 (κ_two.1 k); omega
      have := κ_lt (S := S) s; omega
    · rw [h]; exact κ_two.2 (ep.2 h)
  have hB : S.B (fun z s => ¬z = S.p ∧ S.E s z) := B.isp.not.and B.E.flip
  have only : ∀ z, S.D (i+2) z → ¬z = S.p → S.E s z → z = x := fun z hz n e =>
    (((r z hz).1 e).resolve_right fun h => n h.2).1
  refine ⟨s, hs, ks, ?_⟩
  by_cases xp : x = S.p
  · refine .inr ⟨xp, fun h => ?_⟩
    obtain ⟨m, hm, ⟨n, e⟩, _⟩ := hB.least hs h
    exact n ((only m hm n e).trans xp)
  · refine .inl (Fst.of hB hs ⟨xp, (r x (mono (by omega) hx)).2 (.inl ⟨rfl, xp⟩)⟩ fun z hz ⟨n, e⟩ lz => ?_)
    exact S.irrefl _ (only z hz n e ▸ lz)

/-- A projection of a pair code, read in block `a`. -/
def Proj (S : Squares U) (a : Nat) (x c : U) : Prop :=
  ∃ s, S.Dec x s ∧ S.Fst (fun z t => S.κ z = a ∧ S.E t z) s c

theorem B.Proj (a : Nat) : S.B (S.Proj a) := B.comp_fun B.Dec (B.mem a).Fst fun h k => Fst.fun h k
theorem Proj.fun {a : Nat} {x y c : U} (h : S.Proj a x c) (k : S.Proj a y c) : x = y := by
  obtain ⟨s, h, k1⟩ := h
  obtain ⟨t, k, k2⟩ := k
  have := Fst.fun k1 k2
  subst this
  exact h.fun k

theorem pair {i x y} (hx : S.D i x) (hy : S.D i y) : ∃ c, S.D (i+5) c ∧ S.Proj 1 x c ∧ S.Proj 2 y c := by
  obtain ⟨s, hs, ks, ds⟩ := Dec.surj (a := 1) (.inl rfl) hx
  obtain ⟨t, ht, kt, dt⟩ := Dec.surj (a := 2) (.inr rfl) hy
  obtain ⟨c, hc, f, g⟩ := code hs ht ks kt
  exact ⟨c, mono (by omega) hc, ⟨s, ds, f⟩, ⟨t, dt, g⟩⟩

/-- **Common witnesses six stages later.** -/
theorem six_steps {R Q : U → U → Prop} (hR : S.B R) (hQ : S.B Q) {i x y} (hx : S.D i x) (hy : S.D i y)
    (h : ∃ z, R x z ∧ Q z y) : ∃ z, S.D (i+6) z ∧ R x z ∧ Q z y := by
  obtain ⟨c, hc, f, g⟩ := pair hx hy
  have h1 : S.B (fun z c => ∃ x, R x z ∧ S.Proj 1 x c) :=
    B.comp_fun hR.flip (B.Proj 1) fun h k => Proj.fun h k
  have h2 : S.B (fun z c => ∃ y, Q z y ∧ S.Proj 2 y c) :=
    B.comp_fun hQ (B.Proj 2) fun h k => Proj.fun h k
  obtain ⟨z, r, q⟩ := h
  obtain ⟨m, hm, ⟨⟨x', rx, px⟩, ⟨y', qy, py⟩⟩, _⟩ := (h1.and h2).least hc ⟨z, ⟨x, r, f⟩, ⟨y, q, g⟩⟩
  exact ⟨m, hm, px.fun f ▸ rx, py.fun g ▸ qy⟩

/-- Available relations are closed under composition. -/
theorem B.comp {R Q : U → U → Prop} (hR : S.B R) (hQ : S.B Q) : S.B (fun x y => ∃ z, R x z ∧ Q z y) :=
  B.comp_of (r := 5) (i0 := 0) hR hQ fun {b _ _ _ z} _ hx hy kz r q => by
    obtain ⟨z, hz, ⟨kz, r⟩, q⟩ := six_steps (hR.and (B.κ b).flip |>.iff fun _ _ => and_comm) hQ hx hy
      ⟨z, ⟨kz, r⟩, q⟩
    exact ⟨z, hz, kz, r, q⟩

/-- A bounded section is a row, exactly, of a label one stage later. The least
counterexample would be definable, and its row could be requested alone. -/
theorem exact_row {R : U → U → Prop} (hR : S.B R) (b : ∀ x a, R x a → ¬S.lt a x) {i a} (ha : S.D i a) :
    ∃ t, S.D (i+1) t ∧ ∀ x, S.E t x ↔ R x a := by
  have hG : S.B (fun t a => ∀ x, S.E t x ↔ R x a) :=
    ((B.comp B.E hR.not).or (B.comp B.E.not hR)).not.iff fun t a => by
      constructor
      · intro h x
        exact ⟨fun e => Classical.byContradiction fun n => h (.inl ⟨x, e, n⟩),
          fun e => Classical.byContradiction fun n => h (.inr ⟨x, n, e⟩)⟩
      · rintro h (⟨x, e, n⟩ | ⟨x, n, e⟩)
        · exact n ((h x).1 e)
        · exact n ((h x).2 e)
  have all : ∀ a, ∃ t, ∀ x, S.E t x ↔ R x a := by
    apply Classical.byContradiction
    intro no
    obtain ⟨a, na⟩ := Classical.not_forall.mp no
    have hN : S.B (fun a _ => ¬∃ t, ∀ x, S.E t x ↔ R x a) := hG.ex.not.flip
    obtain ⟨a0, h0, n0, l0⟩ := hN.least (S.p_mem) ⟨a, na⟩
    have hA : S.B (fun x _ => R x a0) :=
      (B.comp_fun hR hN.Fst fun h k => Fst.fun h k).iff fun x y => by
        have f : S.Fst (fun a _ => ¬∃ t, ∀ x, S.E t x ↔ R x a) a0 y := ⟨n0, fun ⟨z, l, h⟩ => l0 z h l⟩
        exact ⟨fun ⟨z, r, g⟩ => Fst.fun g f ▸ r, fun r => ⟨a0, r, f⟩⟩
    obtain ⟨t, ht, _, r⟩ := request hA h0 fun x h => b x a0 h
    refine n0 ⟨t, fun x => Classical.byContradiction fun n => ?_⟩
    have hX : S.B (fun x t => ¬(S.E t x ↔ R x a0)) :=
      ((B.E.flip.and hA.not).or (B.E.flip.not.and hA)).iff fun x t => by
        by_cases e : S.E t x <;> by_cases f : R x a0 <;> simp [e, f]
    obtain ⟨m, hm, k, _⟩ := hX.least ht ⟨x, n⟩
    exact k (r m hm)
  obtain ⟨t, h⟩ := all a
  obtain ⟨m, hm, h, _⟩ := hG.least ha ⟨t, h⟩
  exact ⟨m, hm, h⟩

end Samples.Squares
