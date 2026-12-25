import Strong

/-! Chains satisfying the diameter-edge condition. Rows lose their greatest
member, which makes them occur arbitrarily late. -/

open Classical

namespace Samples

/-- Rows of `Y` contain `b`. On the columns of `K` up to some `h` below `b`
they are distinct and form a chain. For a simplex with the two prescribed
lengths, projection to the span of `K ∩ [1, b]` then preserves dimension. -/
def Nested {U : Type u} (lt E : U → U → Prop) (K Y : U → Prop) (b : U) : Prop :=
  (∀ t, Y t → E t b) ∧ ∃ h, lt h b ∧ ∀ t t', Y t → Y t' → t ≠ t' →
    (∃ k, K k ∧ ¬lt h k ∧ ¬(E t k ↔ E t' k)) ∧
      ((∀ k, K k → ¬lt h k → E t k → E t' k) ∨ ∀ k, K k → ¬lt h k → E t' k → E t k)

/-- A chain for the diameter-edge condition. Dimension is tested on the part of
the face in sample `i+r`, and the projection uses the sample `s+1` stages later.
The conditions in `Rule` cover faces within `[1, b]` and single points. -/
structure EdgeChain (U : Type u) (r s : Nat) extends Chain U where
  limit : ∃ w z, lt z w ∧ ∀ x, lt x w → ∃ y, lt x y ∧ lt y w
  edge : ∀ {i A b}, D i b → (at_ (i+2)).V (i+2) A → (∃ x, (at_ (i+2)).Face (i+2) A b x) →
    Nested lt E (D (i+r+1+s)) (fun t => D (i+r) t ∧ (at_ (i+2)).Face (i+2) A b t) b →
    ∃ g, D (i+1) g ∧ ∀ x, (at_ (i+2)).Face (i+2) A b x → lt x g

namespace EdgeChain
open Chain
variable {U : Type u} {r s : Nat} {C : EdgeChain U r s}

/-- Row membership below the greatest member. -/
def Trim (C : EdgeChain U r s) (t x : U) : Prop := C.E t x ∧ ∃ y, C.E t y ∧ C.lt x y

theorem avail_Trim : C.Avail (fun t x => C.Trim t x) := Def.avail <| by
  show C.Def C.Pt (fun e : Fin 2 → U => C.E (e 0) (e 1) ∧ ∃ y, C.E (e 0) y ∧ C.lt (e 1) y)
  dfn

theorem exists_gt (x : U) : ∃ t, C.lt x t := by
  obtain ⟨t, h, _⟩ := C.exists_Fst x
  exact ⟨t, C.E_lt h⟩

theorem late {A : U → Prop} (hA : C.Avail (fun x _ => A x)) {b : U}
    (hb : ∀ x, A x → ¬C.lt b x) (h : U) : ∃ t, C.lt h t ∧ ∀ x, C.Trim t x ↔ A x := by
  obtain ⟨m, mb, mh⟩ : ∃ m, C.lt b m ∧ C.lt h m := by
    obtain ⟨u, hu⟩ := exists_gt (C := C) b
    obtain ⟨v, hv⟩ := exists_gt (C := C) h
    rcases C.tri u v with l | l | l
    · exact ⟨v, C.trans hu l, hv⟩
    · exact ⟨v, l ▸ hu, hv⟩
    · exact ⟨u, hu, C.trans hv l⟩
  have low : ∀ x, A x → C.lt x m := fun x a => by
    rcases C.tri b x with l | l | l
    · exact absurd l (hb x a)
    · exact l ▸ mb
    · exact C.trans l mb
  have hX : C.Avail (fun x a => A x ∨ x = a) :=
    Def.avail (.or (.rel hA (.var 0) (.var 0)) (.eq (.var 0) (.var 1)))
  obtain ⟨t, r'⟩ := row_of_section hX m m ⟨m, .inr rfl⟩ (fun x k => by
    rcases k with k | k
    · exact lt_le (low x k)
    · exact k ▸ C.irrefl _)
  have em : C.E t m := (r' m).2 (.inr rfl)
  refine ⟨t, C.trans mh (C.E_lt em), fun x => ⟨fun ⟨e, y, ey, l⟩ => ?_, fun a =>
    ⟨(r' x).2 (.inl a), m, em, low x a⟩⟩⟩
  rcases (r' x).1 e with k | k
  · exact k
  · subst k
    rcases (r' y).1 ey with k | k
    · exact absurd (low y k) (fun l' => C.irrefl _ (C.trans l l'))
    · exact absurd l (k ▸ C.irrefl _)

/-- The two principles, with trimmed rows. -/
def toSetChain (C : EdgeChain U r s) (hr : 1 ≤ r) : SetChain U s where
  toChain := C.toChain
  Row := C.Trim
  avail_Row := avail_Trim
  Row_lt h := C.E_lt h.1
  limit := C.limit
  late := late
  bounded := by
    intro Φ hΦ z hz _ h hh lo inv _ diff
    have nest := fun j hj t t' ht ht' f f' ne =>
      diff.at (j := j) (t := t) (t' := t') (avail_Trim (C := C)) hh hj ht ht' f f' ne
    have hR := avail_Trim (C := C)
    generalize hb : z 0 = b at *
    have pb : C.Pt b := hb ▸ hz 0
    have lb : C.lt h b := hb ▸ lo 0
    have trim : ∀ {t}, C.E t b → ∀ k, ¬C.lt h k → (C.Trim t k ↔ C.E t k) := fun e k hk =>
      ⟨fun h => h.1, fun h => ⟨h, b, e, lt_of_le_lt hk lb⟩⟩
    -- first indices of the rows of the family that contain `b`
    let Same (w t : U) : Prop := ∀ k, ¬k = b → (C.Trim w k ↔ C.Trim t k)
    let T (t : U) : Prop := C.E t b ∧ Φ t ∧ ∀ w, C.lt w t → C.E w b → Φ w → ¬Same w t
    have hS : C.Avail Same := Def.avail <| by
      show C.Def C.Pt (fun e : Fin 2 → U => ∀ k, ¬k = b → (C.Trim (e 0) k ↔ C.Trim (e 1) k))
      dfn
    have hT : C.Avail (fun t _ => T t) := Def.avail <| by
      refine .and (.mem (.var 0) (.con pb)) (.and (hΦ.sub1 (.var 0)) (.all (.imp (.lt (.var 0) (.var 1))
        (.imp (.mem (.var 0) (.con pb)) (.imp (hΦ.sub1 (.var 0)) (.not (.rel hS (.var 0) (.var 1))))))))
    have uniq : ∀ {t t'}, T t → T t' → Same t t' → t = t' := by
      intro t t' a a' e
      rcases C.tri t t' with l | l | l
      · exact absurd e (a'.2.2 t l a.1 a.2.1)
      · exact l
      · exact absurd (fun k n => (e k n).symm) (a.2.2 t' l a'.1 a'.2.1)
    -- these indices are bounded
    have key : ∃ g, ∀ t, T t → ¬C.lt g t := by
      by_cases ne : ∃ t, T t
      · obtain ⟨i, hi, hh, hbi⟩ := C.common h b
        obtain ⟨m, hm, tm, _⟩ := hT.least hbi ne
        have f := face (C := C.toChain) (j := i+2) (a := b) (R := fun t _ => T t) (i+2)
          ⟨m, mono (by omega) hm, tm⟩
        obtain ⟨g, hg, l⟩ := C.edge hbi (hT (i+2) (i+2)) ⟨m, (f m).2 ⟨mono (by omega) hm, tm⟩⟩ <| by
          refine ⟨fun t ht => ((f t).1 ht.2).2.1, h, lb, fun t t' ht ht' n => ?_⟩
          have a := ((f t).1 ht.2).2
          have a' := ((f t').1 ht'.2).2
          obtain ⟨⟨k, hk, lk, d⟩, o⟩ := nest (i+r) (by omega) t t' ht.1 ht'.1 a.2.1 a'.2.1
            fun e => n (uniq a a' e)
          refine ⟨⟨k, hk, lk, fun e => d ((trim a.1 k lk).trans (e.trans (trim a'.1 k lk).symm))⟩,
            o.imp (fun o k _ lk e => ?_) (fun o k _ lk e => ?_)⟩
          · exact (o k lk ((trim a.1 k lk).2 e)).1
          · exact (o k lk ((trim a'.1 k lk).2 e)).1
        refine ⟨g, fun t ht lt => ?_⟩
        have hZ : C.Avail (fun t g => T t ∧ C.lt g t) := hT.and avail_lt.flip
        obtain ⟨t', ht', a, _⟩ := hZ.least hg ⟨t, ht, lt⟩
        exact C.irrefl _ (C.trans a.2 (l t' ((f t').2 ⟨ht', a.1⟩)))
      · exact ⟨b, fun t ht => absurd ⟨t, ht⟩ ne⟩
    obtain ⟨g, hg⟩ := key
    obtain ⟨g', g1, g2⟩ : ∃ g', ¬C.lt g' g ∧ ¬C.lt g' b := by
      rcases C.tri g b with l | l | l
      · exact ⟨b, lt_le l, C.irrefl _⟩
      · exact ⟨b, l ▸ C.irrefl _, C.irrefl _⟩
      · exact ⟨g, C.irrefl _, lt_le l⟩
    refine ⟨g', fun t ht k e lk => ?_⟩
    have n : ¬k = b := fun n => g2 (n ▸ lk)
    -- add `b` to the row, then take its first index
    have at' : Any t := trivial
    have ab : Any b := trivial
    obtain ⟨m, m1, m2⟩ : ∃ m, ¬C.lt m t ∧ ¬C.lt m b := by
      rcases C.tri t b with l | l | l
      · exact ⟨b, lt_le l, C.irrefl _⟩
      · exact ⟨b, l ▸ C.irrefl _, C.irrefl _⟩
      · exact ⟨t, C.irrefl _, lt_le l⟩
    obtain ⟨t', _, r'⟩ := late_of (C := C.toChain) hR late (A := fun x => C.Trim t x ∨ x = b) (b := m)
      (by dfn) (by
        rintro x (k | k)
        · exact le_trans (lt_le (C.E_lt k.1)) m1
        · exact k ▸ m2) t
    have s' : Same t' t := fun x n => (r' x).trans ⟨fun h => h.resolve_right n, .inl⟩
    have hΦ' := hΦ.weaken fun _ _ => (trivial : Any _)
    obtain ⟨w, ⟨w1, w2, w3⟩, wl⟩ := Def.least (C := C.toChain)
      (A := fun w => C.E w b ∧ Φ w ∧ Same w t)
      (.and (.mem (.var 0) (.con ab)) (.and (hΦ'.sub1 (.var 0)) (.rel hS (.var 0) (.con at'))))
      ⟨t', ((r' b).2 (.inr rfl)).1, inv t t' (fun k n => (s' k n).symm) ht, s'⟩
    have tw : T w := ⟨w1, w2, fun v lv ev fv sv => wl v ⟨ev, fv, fun k n => (sv k n).trans (w3 k n)⟩ lv⟩
    have ew := ((w3 k n).2 e).1
    exact hg w tw (lt_of_le_lt g1 (C.trans lk (C.E_lt ew)))

end EdgeChain
end Samples
