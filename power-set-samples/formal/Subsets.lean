import Bounds

/-! The labels of the subsets of an initial segment are bounded when the
projection uses one more sample. The argument uses the label order directly. -/

open Classical

namespace Samples.SetChain
open Chain
variable {U : Type u} {s : Nat} {C : SetChain U s}

/-- All members of `u` are below `h`. -/
def Below (C : SetChain U s) (u h : U) : Prop := ∀ x, C.Q u x → C.lt x h

theorem avail_Below : C.Avail C.Below := Def.avail <| by
  have := avail_Q (C := C)
  show C.Def C.Pt (fun e : Fin 2 → U => ∀ x, C.Q (e 0) x → C.lt x (e 1))
  dfn

/-- Lexicographic order by the first difference. -/
def Lex (C : SetChain U s) (u v : U) : Prop :=
  ∃ ξ, (C.Q v ξ ∧ ¬C.Q u ξ) ∧ ∀ k, C.lt k ξ → (C.Q u k ↔ C.Q v k)

theorem avail_Lex : C.Avail C.Lex := Def.avail <| by
  have := avail_Q (C := C)
  show C.Def C.Pt (fun e : Fin 2 → U => ∃ ξ, (C.Q (e 1) ξ ∧ ¬C.Q (e 0) ξ) ∧
    ∀ k, C.lt k ξ → (C.Q (e 0) k ↔ C.Q (e 1) k))
  dfn

theorem Lex.trans {a b c : U} (h : C.Lex a b) (k : C.Lex b c) : C.Lex a c := by
  obtain ⟨x, ⟨x1, x2⟩, x3⟩ := h
  obtain ⟨y, ⟨y1, y2⟩, y3⟩ := k
  rcases C.tri x y with l | l | l
  · exact ⟨x, ⟨(y3 x l).1 x1, x2⟩, fun k hk => (x3 k hk).trans (y3 k (C.trans hk l))⟩
  · subst l; exact absurd x1 y2
  · exact ⟨y, ⟨y1, fun h => y2 ((x3 y l).1 h)⟩, fun k hk => (x3 k (C.trans hk l)).trans (y3 k hk)⟩

theorem lex_total {u v : U} (h : ¬∀ x, C.Q u x ↔ C.Q v x) : C.Lex u v ∨ C.Lex v u := by
  have hQ := avail_Q (C := C)
  obtain ⟨x, hx⟩ := Classical.not_forall.mp h
  obtain ⟨ξ, d, m⟩ := Def.least (C := C.toChain) (A := fun x => ¬(C.Q u x ↔ C.Q v x)) (by
    have : Any u := trivial
    have : Any v := trivial
    dfn) ⟨x, hx⟩
  have m : ∀ k, C.lt k ξ → (C.Q u k ↔ C.Q v k) := fun k l =>
    Classical.byContradiction fun n => m k n l
  by_cases a : C.Q u ξ
  · exact .inr ⟨ξ, ⟨a, fun b => d ⟨fun _ => b, fun _ => a⟩⟩, fun k l => (m k l).symm⟩
  · refine .inl ⟨ξ, ⟨Classical.byContradiction fun b => d ⟨fun h => absurd h a, fun h => absurd h b⟩,
      a⟩, m⟩

/-- **Bounded subsets.** The canonical labels of subsets of an initial segment
are bounded. This uses the extra sample `s ≥ 1`. -/
theorem subsets_bounded (hs : 1 ≤ s) (h : U) :
    ∃ b, ∀ u, C.Can u → C.Below u h → ¬C.lt b u := by
  have hQ := avail_Q (C := C)
  have hC := avail_Can (C := C)
  have hB := avail_Below (C := C)
  have hL := avail_Lex (C := C)
  apply Classical.byContradiction
  intro none
  -- the least initial segment for which this fails
  obtain ⟨a, pa, na, la⟩ := Def.least_pt (C := C.toChain)
    (A := fun h => ¬∃ b, ∀ u, C.Can u → C.Below u h → ¬C.lt b u) (by dfn) ⟨h, none⟩
  have small : ∀ ξ, C.lt ξ a → ∃ b, ∀ u, C.Can u → C.Below u ξ → ¬C.lt b u :=
    fun ξ l => Classical.byContradiction fun n => la ξ n l
  -- it has no last member, since one more member can be collected
  have lim : ∀ ξ, C.lt ξ a → ∃ v, C.lt ξ v ∧ C.lt v a := by
    intro ξ l
    apply Classical.byContradiction
    intro last
    have low : ∀ x, C.lt x a → x ≠ ξ → C.lt x ξ := by
      intro x lx n
      rcases C.tri x ξ with t | t | t
      · exact t
      · exact absurd t n
      · exact absurd ⟨x, t, lx⟩ last
    obtain ⟨b, hb⟩ := small ξ l
    have aξ : Any ξ := trivial
    obtain ⟨b', hb'⟩ := collect (C := C)
      (R := fun T y => (C.Can T ∧ C.Below T ξ) → C.Can y ∧ ∀ x, C.Q y x ↔ C.Q T x ∨ x = ξ)
      (by dfn) b (by
        intro T _
        by_cases k : C.Can T ∧ C.Below T ξ
        · have aT : Any T := trivial
          obtain ⟨y, hy⟩ := exists_can (C := C) (A := fun x => C.Q T x ∨ x = ξ) (b := ξ) (by dfn) (by
            rintro x (e | e)
            · exact lt_le (k.2 x e)
            · exact e ▸ C.irrefl _)
          exact ⟨y, fun _ => hy⟩
        · exact ⟨T, fun h => absurd h k⟩)
    obtain ⟨m, m1, m2⟩ := exists_ub (C := C) b b'
    refine na ⟨m, fun u cu bu => ?_⟩
    by_cases e : C.Q u ξ
    · have au : Any u := trivial
      obtain ⟨T, cT, hT⟩ := exists_can (C := C) (A := fun x => C.Q u x ∧ ¬x = ξ) (b := ξ) (by dfn)
        (fun x k => lt_le (low x (bu x k.1) k.2))
      have bT : C.Below T ξ := fun x k => low x (bu x ((hT x).1 k).1) ((hT x).1 k).2
      obtain ⟨y, ly, r⟩ := hb' T (hb T cT bT)
      obtain ⟨cy, hy⟩ := r ⟨cT, bT⟩
      have : y = u := cy.ext cu fun x => (hy x).trans <| by
        rw [hT]
        by_cases k : x = ξ
        · exact ⟨fun _ => k ▸ e, fun _ => .inr k⟩
        · exact ⟨fun h => h.elim (fun h => h.1) (fun h => absurd h k), fun h => .inl ⟨h, k⟩⟩
      exact le_trans (this ▸ ly) m2
    · exact le_trans (hb u cu fun x k => low x (bu x k) fun t => e (t ▸ k)) m1
  -- the subsets with a strict bound below `a` are collected by a definable label
  let Short : U → Prop := fun S => C.Can S ∧ ∃ ξ, C.lt ξ a ∧ C.Below S ξ
  have hS : C.Avail (fun S _ => Short S) := Def.avail <| by
    show C.Def C.Pt (fun e : Fin 2 → U => C.Can (e 0) ∧ ∃ ξ, C.lt ξ a ∧ C.Below (e 0) ξ)
    dfn
  obtain ⟨β, pβ, hβ, _⟩ := Def.least_pt (C := C.toChain) (A := fun b => ∀ S, Short S → ¬C.lt b S)
    (by dfn) (by
      have aa : Any a := trivial
      obtain ⟨b, hb⟩ := collect (C := C)
        (R := fun ξ y => C.lt ξ a → ∀ u, C.Can u → C.Below u ξ → ¬C.lt y u) (by dfn) a (by
          intro ξ _
          by_cases l : C.lt ξ a
          · obtain ⟨b, hb⟩ := small ξ l; exact ⟨b, fun _ => hb⟩
          · exact ⟨ξ, fun h => absurd h l⟩)
      refine ⟨b, fun S ⟨cS, ξ, l, bS⟩ => ?_⟩
      obtain ⟨y, ly, r⟩ := hb ξ (lt_le l)
      exact le_trans (r l S cS bS) ly)
  obtain ⟨z, b, pb, hz, inj, lo, hi, lb⟩ := six_above pβ
  -- the lexicographic cut of each large subset, marked by its label
  let Ro (u t : U) : Prop :=
    ∀ k, ¬k = z 0 → (C.Row t k ↔ (¬C.lt β k ∧ Short k ∧ ¬C.Lex u k) ∨ k = u)
  let Φ : U → Prop := fun t => ∃ u, (C.Can u ∧ C.Below u a) ∧ C.lt b u ∧ Ro u t
  have a0 := hz 0
  have hΦ : C.Def C.Pt (fun e : Fin 1 → U => Φ (e 0)) := by
    show C.Def C.Pt (fun e : Fin 1 → U => ∃ u, (C.Can u ∧ C.Below u a) ∧ C.lt b u ∧
      ∀ k, ¬k = z 0 → (C.Row (e 0) k ↔ (¬C.lt β k ∧ Short k ∧ ¬C.Lex u k) ∨ k = u))
    dfn
  have off0 : ∀ k, ¬C.lt β k → ¬k = z 0 := fun k hk e => hk (e ▸ lo 0)
  obtain ⟨g, bound⟩ := C.bounded hΦ hz inj pβ lo (by
      rintro t t' e ⟨u, hu, lu, r⟩
      exact ⟨u, hu, lu, fun k n => (e k n).symm.trans (r k n)⟩) (by
      rintro t ⟨u, _, lu, r⟩ i i0 e
      rcases (r _ fun k => i0 (inj _ _ k)).1 e with k | k
      · exact k.1 (lo i)
      · exact C.irrefl _ (C.trans lu (k ▸ hi i))) (by
      have step : ∀ {t t' u u'}, C.Below u' a → C.Can u' →
          C.lt b u → C.lt b u' → Ro u t → Ro u' t' → C.Lex u u' →
          (∃ k, ¬C.lt β k ∧ ¬(C.Row t k ↔ C.Row t' k)) ∧
            ∀ k, ¬C.lt β k → C.Row t k → C.Row t' k := by
        intro t t' u u' bu' cu' lu lu' r r' lx
        have off : ∀ {u}, C.lt b u → ∀ k, ¬C.lt β k → k ≠ u := fun l k hk e =>
          hk (e ▸ C.trans lb l)
        refine ⟨?_, fun k hk e => ?_⟩
        · obtain ⟨ξ, ⟨x1, x2⟩, x3⟩ := lx
          obtain ⟨v, lv, va⟩ := lim ξ (bu' ξ x1)
          have au : Any u' := trivial
          have aξ : Any ξ := trivial
          -- the prefix of `u'` through the first difference separates the cuts
          obtain ⟨S, cS, hS'⟩ := exists_can (C := C) (A := fun x => C.Q u' x ∧ ¬C.lt ξ x) (b := ξ)
            (by dfn) (fun x k => k.2)
          have sh : Short S := ⟨cS, v, va, fun x k => lt_of_le_lt ((hS' x).1 k).2 lv⟩
          have e' : C.Row t' S := (r' S (off0 S (hβ S sh))).2 (.inl ⟨hβ S sh, sh, fun ⟨η, ⟨y1, y2⟩, _⟩ =>
            y2 ((hS' η).1 y1).1⟩)
          have ne : ¬C.Row t S := fun e => by
            rcases (r S (off0 S (hβ S sh))).1 e with e | e
            · refine e.2.2 ⟨ξ, ⟨(hS' ξ).2 ⟨x1, C.irrefl _⟩, x2⟩, fun k lk => ?_⟩
              exact (x3 k lk).trans ⟨fun q => (hS' k).2 ⟨q, lt_le lk⟩, fun q => ((hS' k).1 q).1⟩
            · exact off lu S (hβ S sh) e
          exact ⟨S, hβ S sh, fun e => ne (e.2 e')⟩
        · rcases (r k (off0 k hk)).1 e with e | e
          · exact (r' k (off0 k hk)).2 (.inl ⟨e.1, e.2.1, fun l => e.2.2 (lx.trans l)⟩)
          · exact absurd e (off lu k hk)
      have all : ∀ {t t'}, Φ t → Φ t' → (∀ k, ¬k = z 0 → (C.Row t k ↔ C.Row t' k)) ∨
          (∃ k, ¬C.lt β k ∧ ¬(C.Row t k ↔ C.Row t' k)) ∧
            ((∀ k, ¬C.lt β k → C.Row t k → C.Row t' k) ∨ ∀ k, ¬C.lt β k → C.Row t' k → C.Row t k) := by
        rintro t t' ⟨u, hu, lu, r⟩ ⟨u', hu', lu', r'⟩
        by_cases e : ∀ x, C.Q u x ↔ C.Q u' x
        · have := hu.1.ext hu'.1 e
          subst this
          exact .inl fun k n => (r k n).trans (r' k n).symm
        · rcases lex_total e with l | l
          · obtain ⟨x, y⟩ := step hu'.2 hu'.1 lu lu' r r' l
            exact .inr ⟨x, .inl y⟩
          · obtain ⟨⟨k, a2, a3⟩, y⟩ := step hu.2 hu.1 lu' lu r' r l
            exact .inr ⟨⟨k, a2, fun e => a3 e.symm⟩, .inr y⟩
      exact ⟨fun t t' f f' => (all f f').elim (fun e => .inl fun k hk => (e k (off0 k hk)).1)
        fun h => h.2, fun t t' f f' ne => ((all f f').resolve_left ne).1, .inl hs⟩)
  obtain ⟨m, m1, m2⟩ := exists_ub (C := C) b g
  refine na ⟨m, fun u cu bu l => ?_⟩
  have lu := lt_of_le_lt m1 l
  have au : Any u := trivial
  have aβ : Any β := trivial
  obtain ⟨t, _, r⟩ := late_row (C := C)
    (A := fun k => (¬C.lt β k ∧ Short k ∧ ¬C.Lex u k) ∨ k = u) (b := u) (by dfn) (by
      rintro k (e | e)
      · exact lt_le (lt_of_le_lt e.1 (C.trans lb lu))
      · exact e ▸ C.irrefl _) u
  exact bound t ⟨u, ⟨cu, bu⟩, lu, fun k _ => r k⟩ u ((r u).2 (.inr rfl)) (lt_of_le_lt m2 l)

end Samples.SetChain
