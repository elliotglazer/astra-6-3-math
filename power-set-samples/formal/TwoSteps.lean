import Sections

/-! Common witnesses two stages later (Paper I, Lemma 2). -/

open Classical

namespace Samples.Rule
open Tables
variable {U : Type u} {S : Rule U}

/-- A failure table with a failure on `D (k+3)` has a failure at some `β < u`
with `u` two stages earlier. The row of `{β, u}` occurs by stage `k+2`. -/
theorem expose {k} (hk : k + 4 ≤ S.d) {Bad : U → U → Prop}
    (hB : S.V (k+4) (fun y x => bit (Bad y x))) (irr : ∀ x, S.D (k+4) x → ¬Bad x x)
    {a b} (ha : S.D (k+3) a) (hb : S.D (k+3) b) (hba : S.lt b a) (bad : Bad b a) :
    ∃ β u t, S.D (k+3) β ∧ S.D (k+1) u ∧ S.lt β u ∧ Bad β u ∧
      S.D (k+2) t ∧ ∀ x, S.D (k+3) x → (S.E t x ↔ x = β ∨ x = u) := by
  -- `C y x` is zero exactly at failures with `y < x`.
  let C : U → U → Int := fun y x => 1 - bit (Bad y x) + bit (¬S.lt y x)
  have hC : S.V (k+4) C := ((V.const 1 hk).sub hB).add (V.not hk (V.lt hk))
  have C2 : ∀ y x, 0 ≤ C y x ∧ C y x ≤ 2 := by
    intro y x
    rcases bit_cases (Bad y x) with ⟨_, e⟩ | ⟨_, e⟩ <;>
    rcases bit_cases (¬S.lt y x) with ⟨_, f⟩ | ⟨_, f⟩ <;> simp only [C, e, f] <;> omega
  have C0 : ∀ y x, C y x = 0 ↔ Bad y x ∧ S.lt y x := by
    intro y x
    rcases bit_cases (Bad y x) with ⟨g, e⟩ | ⟨g, e⟩ <;>
    rcases bit_cases (¬S.lt y x) with ⟨h, f⟩ | ⟨h, f⟩ <;> simp only [C, e, f]
    · exact ⟨fun h => by omega, fun k => absurd k.2 h⟩
    · exact ⟨fun _ => ⟨g, Classical.not_not.mp h⟩, fun _ => by omega⟩
    · exact ⟨fun h => by omega, fun k => absurd k.2 h⟩
    · exact ⟨fun h => by omega, fun k => absurd k.1 g⟩
  have Cd : ∀ x, S.D (k+4) x → C x x = 2 := by
    intro x hx
    simp only [C, bit_false (irr x hx), bit_true (S.irrefl x)]; rfl
  -- Locate a bad column two stages earlier, using one table `q`.
  obtain ⟨q, hq, sq⟩ := V.exists_prod (i := k+3) (by omega) hC.flip (V.const 0 hk)
    (fun x y _ _ => ⟨(C2 y x).1, by omega⟩)
  have hp : ∀ i, S.D i S.p := fun i => S.mono_le (Nat.zero_le _) S.p_mem
  have qb : ∀ x y, S.D (k+3) x → S.D (k+3) y → 0 ≤ q x y ∧ q x y ≤ 2 := by
    intro x y hx hy
    obtain ⟨⟨z, _, e⟩, _⟩ := sq x y hx hy
    have := C2 z x; omega
  have qa : q a S.p = 0 := by
    have := (sq a S.p ha (hp _)).2 b (S.mono hb)
    have := (C0 b a).2 ⟨bad, hba⟩
    have := qb a S.p ha (hp _)
    omega
  obtain ⟨u, hu, u0, _⟩ := descend 2 (i := k) (by omega) (by omega) (hp k) hq qb ha qa
  -- Its first failure.
  obtain ⟨y, hy, e⟩ := (sq u S.p (S.mono_le (by omega) hu) (hp _)).1
  obtain ⟨β, hβ, β0, lβ⟩ := descend 2 (i := k+2) (Nat.le_refl _) hk (S.mono hu) hC
    (fun x y _ _ => C2 x y) hy (show C y u = 0 by omega)
  have hβ4 : S.D (k+4) β := S.mono hβ
  have hu3 : S.D (k+3) u := S.mono_le (by omega) hu
  have hu4 : S.D (k+4) u := S.mono hu3
  obtain ⟨bβ, lu⟩ := (C0 β u).1 β0
  -- The score whose maximizers are `β` and `u`.
  obtain ⟨M, hM, sM⟩ := V.exists_prod (i := k+3) (by omega) (V.not hk (V.gt hk)) hC
    (fun x y _ _ => ⟨by rcases bit_cases (¬S.lt y x) with ⟨_, e⟩ | ⟨_, e⟩ <;> omega,
      (C2 x y).1⟩)
  have Mle : ∀ x, S.D (k+3) x → ¬S.lt β x → M x u = 1 := by
    intro x hx h
    obtain ⟨⟨z, hz, e⟩, l⟩ := sM x u hx hu3
    have h1 := l β hβ4
    rw [bit_true h, β0] at h1
    have := C2 z u
    rcases bit_cases (¬S.lt z x) with ⟨g, f⟩ | ⟨g, f⟩
    · omega
    · have : C z u ≠ 0 := fun c => not_lt_trans (lβ z hz c) h (Classical.not_not.mp g)
      omega
  have Mgt : ∀ x, S.D (k+3) x → S.lt β x → M x u = 0 := by
    intro x hx h
    obtain ⟨⟨z, _, e⟩, l⟩ := sM x u hx hu3
    have h1 := l β hβ4
    rw [bit_false (not_not_intro h), β0] at h1
    have := C2 z u
    rcases bit_cases (¬S.lt z x) with ⟨g, f⟩ | ⟨g, f⟩ <;> omega
  let score : U → U → Int := fun x y => M x y - C x y + 3 * bit (x = y)
  have hscore : S.V (k+3) score :=
    (hM.sub (hC.down (by omega) 2 (fun x y _ _ => by have := C2 x y; omega))).add
      ((V.eq (by omega)).smul 3)
  have sβ : score β u = 1 := by
    simp only [score, Mle β hβ (S.irrefl β), β0, bit_false (S.ne_of_lt lu)]; rfl
  have su : score u u = 1 := by
    simp only [score, Mgt u hu3 lu, Cd u hu4, bit_true]; rfl
  have so : ∀ x, S.D (k+3) x → x ≠ β → x ≠ u → score x u ≤ 0 := by
    intro x hx nβ nu
    have c := C2 x u
    simp only [score, bit_false nu]
    rcases S.tri x β with h | h | h
    · have : C x u ≠ 0 := fun c => lβ x (S.mono hx) c h
      rw [Mle x hx (S.asymm h)]; omega
    · exact absurd h nβ
    · rw [Mgt x hx h]; omega
  have f : ∀ x, S.Face (k+3) score u x ↔ x = β ∨ x = u := by
    intro x
    constructor
    · intro ⟨hx, h⟩
      apply Classical.byContradiction
      intro n
      have := h u hu3
      have := so x hx (fun e => n (.inl e)) (fun e => n (.inr e))
      omega
    · intro h
      have hs : S.D (k+3) x ∧ score x u = 1 := by
        rcases h with h | h
        · exact h ▸ ⟨hβ, sβ⟩
        · subst h; exact ⟨hu3, su⟩
      refine ⟨hs.1, fun z hz => ?_⟩
      rw [hs.2]
      by_cases g : z = β
      · rw [g, sβ]; omega
      · by_cases g' : z = u
        · rw [g', su]; omega
        · have := so z hz g g'; omega
  obtain ⟨t, ht, r⟩ := S.row (i := k+1) (by omega) hu hscore ⟨u, (f u).2 (.inr rfl)⟩
    (fun x h => by
      rcases (f x).1 h with h | h
      · exact h ▸ S.asymm lu
      · exact h ▸ S.irrefl u)
  exact ⟨β, u, t, hβ, hu, lu, bβ, ht, fun x hx => (r x hx).trans (f x)⟩

/-- Zeros of a sum of two bits of negations. -/
theorem bits_zero {p q : Prop} (h : bit (¬p) + bit (¬q) = 0) : p ∧ q := by
  rcases bit_cases (¬p) with ⟨_, e⟩ | ⟨g, e⟩ <;>
  rcases bit_cases (¬q) with ⟨_, f⟩ | ⟨h, f⟩
  · omega
  · omega
  · omega
  · exact ⟨Classical.not_not.mp g, Classical.not_not.mp h⟩

theorem bits_sum {p q : Prop} (h : p ∧ q) : bit (¬p) + bit (¬q) = 0 := by
  rw [bit_false (not_not_intro h.1), bit_false (not_not_intro h.2)]; rfl

theorem bit_range (p : Prop) : 0 ≤ bit p ∧ bit p ≤ 1 := by
  rcases bit_cases p with h | h <;> omega

/-- **Lemma 2(1).** Every `b < a` in `D j`, `j ≥ 3`, are the first two members
of a row in `D (j+2)`. -/
theorem pair_code {j} (hj : 3 ≤ j) (hd : j + 14 ≤ S.d) {a b} (ha : S.D j a) (hb : S.D j b)
    (h : S.lt b a) : ∃ t, S.D (j+2) t ∧ S.Fst b t ∧ S.Snd a t := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
  apply Classical.byContradiction
  intro none
  let Bad : U → U → Prop := fun y x => S.lt y x ∧ ¬∃ t, S.D (k+5) t ∧ S.Fst y t ∧ S.Snd x t
  obtain ⟨T, hT, s⟩ := V.exists_prod (i := k+4) (by omega)
    (V.not (by omega) (vis_Fst (S := S) (by omega)))
    (V.not (by omega) (vis_Snd (S := S) (by omega))).flip
    (fun x y _ _ => ⟨(bit_range _).1, (bit_range _).1⟩)
  have hB : S.V (k+4) (fun y x => bit (Bad y x)) :=
    (hT.sub (V.not (by omega) (V.lt (by omega)))).congr fun y x hy hx => by
      obtain ⟨⟨z, hz, e⟩, l⟩ := s y x hy hx
      -- the singleton row of `y` costs at most one
      obtain ⟨v, hv, fv⟩ := singleton (S := S) (i := k+4) (by omega) hy
      have h1 := l v hv
      rw [bit_false (not_not_intro fv)] at h1
      have h2 := bit_range (¬S.Snd x v)
      have h3 := bit_range (¬S.Fst y z)
      have h4 := bit_range (¬S.Snd x z)
      by_cases c : ∃ t, S.D (k+5) t ∧ S.Fst y t ∧ S.Snd x t
      · obtain ⟨t, ht, f, g⟩ := c
        have h5 := l t ht
        rw [bits_sum ⟨f, g⟩] at h5
        have hyx := f.lt_Snd (S.mono_le (by omega) hx) g
        rw [bit_false (not_not_intro hyx), bit_false (fun h : Bad y x => h.2 ⟨t, ht, f, g⟩)]
        omega
      · have : T y x ≠ 0 := fun h => c ⟨z, hz, bits_zero (by omega)⟩
        by_cases hyx : S.lt y x
        · rw [bit_false (not_not_intro hyx), bit_true (⟨hyx, c⟩ : Bad y x)]; omega
        · rw [bit_true hyx, bit_false (fun h : Bad y x => hyx h.1)]; omega
  obtain ⟨β, u, t, hβ, hu, lu, bad, ht, r⟩ := expose (by omega) hB
    (fun x _ h => S.irrefl x h.1) ha hb h ⟨h, none⟩
  exact bad.2 ⟨t, S.mono_le (by omega) ht,
    first_two (i := k+2) (by omega) ht hβ (S.mono_le (by omega) hu) lu r⟩

/-- **Lemma 2(2).** Let `R` and `Q` be visible, with their transposes, on
`D (l+1)`. A solution of `R z a ∧ Q z b` in `D l` with `a, b` in `D j`, `j ≥ 3`,
yields one in `D (j+2)`. The bound does not depend on `l`. -/
theorem two_steps {j l} (hj : 3 ≤ j) (hd : l + 13 ≤ S.d) {R Q : U → U → Prop}
    (hR : S.V (l+1) (fun z x => bit (R z x))) (hQ : S.V (l+1) (fun z x => bit (Q z x)))
    {a b} (ha : S.D j a) (hb : S.D j b) (h : ∃ z, S.D l z ∧ R z a ∧ Q z b) :
    ∃ z, S.D (j+2) z ∧ R z a ∧ Q z b := by
  -- The larger parameter becomes the anchor.
  have main : ∀ {R Q : U → U → Prop}, S.V (l+1) (fun z x => bit (R z x)) →
      S.V (l+1) (fun z x => bit (Q z x)) → ∀ {a b}, S.D j a → S.D j b → S.lt b a →
      (∃ z, S.D l z ∧ R z a ∧ Q z b) → ∃ z, S.D (j+2) z ∧ R z a ∧ Q z b := by
    intro R Q hR hQ a b ha hb hba ⟨z, hz, sol⟩
    by_cases hl : l ≤ j + 2
    · exact ⟨z, S.mono_le hl hz, sol⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
    apply Classical.byContradiction
    intro none
    have hRd : ∀ i, i ≤ n + 2 → S.V i (fun z x => bit (R z x)) :=
      fun i hi => hR.restrict_bit hi (by omega)
    have hQd : ∀ i, i ≤ n + 2 → S.V i (fun z x => bit (Q z x)) :=
      fun i hi => hQ.restrict_bit hi (by omega)
    let W (r : Nat) (y x : U) : Prop := ∃ z, S.D r z ∧ R z x ∧ Q z y
    let Bad : U → U → Prop := fun y x => W (n+1) y x ∧ ¬W (k+5) y x
    have cost : ∀ r, r + 1 ≤ n + 1 → ∃ T, S.V r T ∧ ∀ y x, S.D r y → S.D r x →
        (∃ z, S.D (r+1) z ∧ T y x = bit (¬Q z y) + bit (¬R z x)) ∧
        ∀ z, S.D (r+1) z → T y x ≤ bit (¬Q z y) + bit (¬R z x) := fun r hr =>
      V.exists_prod (by omega) (V.not (by omega) (hQd (r+1) (by omega))).flip
        (V.not (by omega) (hRd (r+1) (by omega)))
        (fun x y _ _ => ⟨(bit_range _).1, (bit_range _).1⟩)
    obtain ⟨T, hT, s⟩ := cost (k+4) (by omega)
    obtain ⟨T', hT', s'⟩ := cost n (Nat.le_refl _)
    have hT' : S.V (k+4) T' := hT'.restrict (by omega) (by omega) 2 fun x y hx hy => by
      obtain ⟨⟨z, _, e⟩, _⟩ := s' x y hx hy
      have := bit_range (¬Q z x); have := bit_range (¬R z y); omega
    have hB : S.V (k+4) (fun y x => bit (Bad y x)) :=
      (hT.sub hT').congr fun y x hy hx => by
        obtain ⟨⟨z, hz, e⟩, l⟩ := s y x hy hx
        obtain ⟨⟨z', hz', e'⟩, l'⟩ := s' y x (S.mono_le (by omega) hy) (S.mono_le (by omega) hx)
        have hzn : S.D (n+1) z := S.mono_le (by omega) hz
        have le := l' z hzn
        have h1 := bit_range (¬Q z y); have h2 := bit_range (¬R z x)
        have h3 := bit_range (¬Q z' y); have h4 := bit_range (¬R z' x)
        have z0 : T y x = 0 ↔ W (k+5) y x := by
          constructor
          · intro h; have := bits_zero (e.symm.trans h); exact ⟨z, hz, this.2, this.1⟩
          · intro ⟨w, hw, r, q⟩
            have := l w hw; rw [bits_sum ⟨q, r⟩] at this; omega
        have z0' : T' y x = 0 ↔ W (n+1) y x := by
          constructor
          · intro h; have := bits_zero (e'.symm.trans h); exact ⟨z', hz', this.2, this.1⟩
          · intro ⟨w, hw, r, q⟩
            have := l' w hw; rw [bits_sum ⟨q, r⟩] at this; omega
        -- one nonempty section already gives cost at most one by the next stage
        have one : T' y x ≤ 1 → T y x ≤ 1 := by
          intro h
          by_cases c : Q z' y
          · obtain ⟨m, hm, q, _⟩ := least (i := k+4) (j := n+1) (by omega) (by omega) hy
              (hQd _ (by omega)) hz' c
            have := l m hm; rw [bit_false (not_not_intro q)] at this
            have := bit_range (¬R m x); omega
          · by_cases c' : R z' x
            · obtain ⟨m, hm, q, _⟩ := least (i := k+4) (j := n+1) (by omega) (by omega) hx
                (hRd _ (by omega)) hz' c'
              have := l m hm; rw [bit_false (not_not_intro q)] at this
              have := bit_range (¬Q m y); omega
            · rw [bit_true c, bit_true c'] at e'; omega
        by_cases c : W (k+5) y x
        · rw [bit_false (fun h : Bad y x => h.2 c), z0.2 c]
          have := z0.2 c; omega
        · have t0 : T y x ≠ 0 := fun h => c (z0.1 h)
          by_cases c' : W (n+1) y x
          · rw [bit_true (⟨c', c⟩ : Bad y x)]
            have := z0'.2 c'; omega
          · rw [bit_false (fun h : Bad y x => c' h.1)]
            have : T' y x ≠ 0 := fun h => c' (z0'.1 h)
            omega
    -- On the diagonal the conjunction is a single section.
    have irr : ∀ x, S.D (k+4) x → ¬Bad x x := by
      intro x hx ⟨⟨w, hw, r, q⟩, no⟩
      obtain ⟨m, hm, e, _⟩ := descend 2 (i := k+4) (j := n+1) (by omega) (by omega) hx
        ((V.not (by omega) (hRd _ (by omega))).add (V.not (by omega) (hQd _ (by omega))))
        (fun x y _ _ => by
          have := bit_range (¬R x y); have := bit_range (¬Q x y); omega) hw (bits_sum ⟨r, q⟩)
      exact no ⟨m, hm, bits_zero e⟩
    obtain ⟨β, u, t, hβ, hu, lu, bad, ht, r⟩ := expose (by omega) hB irr ha hb hba
      ⟨⟨z, hz, sol⟩, none⟩
    have hu3 : S.D (k+3) u := S.mono_le (by omega) hu
    obtain ⟨f, g⟩ := first_two (i := k+2) (by omega) ht hβ hu3 lu r
    obtain ⟨⟨w, hw, rw', qw⟩, no⟩ := bad
    -- Pull both sections back to the one label `t`.
    have pull : ∀ {R X : U → U → Prop}, S.V (n+2) (fun z x => bit (R z x)) →
        S.V (n+2) (fun z x => bit (X z x)) → ∃ N, S.V (n+1) N ∧
        (∀ z t, S.D (n+1) z → S.D (n+1) t → 0 ≤ N z t ∧ N z t ≤ 2) ∧
        ∀ z t, S.D (n+1) z → S.D (n+1) t → (N z t = 0 ↔ ∃ v, S.D (n+2) v ∧ R z v ∧ X v t) := by
      intro R X hR hX
      obtain ⟨N, hN, s⟩ := V.exists_prod (i := n+1) (by omega) (V.not (by omega) hR)
        (V.not (by omega) hX) (fun x y _ _ => ⟨(bit_range _).1, (bit_range _).1⟩)
      refine ⟨N, hN, fun z t hz ht => ?_, fun z t hz ht => ?_⟩
      · obtain ⟨⟨v, _, e⟩, _⟩ := s z t hz ht
        have := bit_range (¬R z v); have := bit_range (¬X v t); omega
      · obtain ⟨⟨v, hv, e⟩, l⟩ := s z t hz ht
        have h1 := bit_range (¬R z v); have h2 := bit_range (¬X v t)
        constructor
        · intro h; exact ⟨v, hv, bits_zero (e.symm.trans h)⟩
        · intro ⟨w, hw, c⟩
          have := l w hw; rw [bits_sum c] at this; omega
    obtain ⟨N, hN, bN, zN⟩ := pull hR (vis_Snd (by omega))
    obtain ⟨N', hN', bN', zN'⟩ := pull hQ (vis_Fst (by omega))
    have ht' : S.D (n+1) t := S.mono_le (by omega) ht
    have e0 := (zN w t hw ht').2 ⟨u, S.mono_le (by omega) hu, rw', g⟩
    have e0' := (zN' w t hw ht').2 ⟨β, S.mono_le (by omega) hβ, qw, f⟩
    obtain ⟨m, hm, e, _⟩ := descend 4 (i := k+2) (j := n+1) (by omega) (by omega) ht
      (hN.add hN') (fun x y hx hy => by
        have := bN x y hx hy; have := bN' x y hx hy; omega) hw
      (show N w t + N' w t = 0 by omega)
    have hm' : S.D (n+1) m := S.mono_le (by omega) hm
    have := bN m t hm' ht'; have := bN' m t hm' ht'
    obtain ⟨v, hv, rv, gv⟩ := (zN m t hm' ht').1 (by omega)
    obtain ⟨v', hv', qv, fv⟩ := (zN' m t hm' ht').1 (by omega)
    have := FirstOf.unique (S.mono_le (by omega) hv) (S.mono_le (by omega) hu) gv g
    subst this
    have := FirstOf.unique (S.mono_le (by omega) hv') (S.mono_le (by omega) hβ) fv f
    subst this
    exact no ⟨m, S.mono_le (by omega) hm, rv, qv⟩
  rcases S.tri b a with k | k | k
  · exact main hR hQ ha hb k h
  · subst k
    by_cases hl : l ≤ j + 1
    · obtain ⟨z, hz, h⟩ := h; exact ⟨z, S.mono_le (by omega) hz, h⟩
    obtain ⟨w, hw, r, q⟩ := h
    have hR := hR.restrict_bit (i := l) (by omega) (by omega)
    have hQ := hQ.restrict_bit (i := l) (by omega) (by omega)
    obtain ⟨m, hm, e, _⟩ := descend 2 (i := j) (j := l) (by omega) (by omega) hb
      ((V.not (by omega) hR).add (V.not (by omega) hQ))
      (fun x y _ _ => by
        have := bit_range (¬R x y); have := bit_range (¬Q x y); omega) hw (bits_sum ⟨r, q⟩)
    exact ⟨m, S.mono hm, bits_zero e⟩
  · obtain ⟨z, hz, r, q⟩ := main hQ hR hb ha k (by
      obtain ⟨z, hz, r, q⟩ := h; exact ⟨z, hz, q, r⟩)
    exact ⟨z, hz, q, r⟩

end Samples.Rule
