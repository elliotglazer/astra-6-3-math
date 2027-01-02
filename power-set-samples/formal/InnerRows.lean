import InnerTypes

/-! Rows below the first uncountable ordinal `κ` of a model of ZFC. They are a set
of the model, and the types that define them have any rank of the model. Each
bounded union of a row and a class of labels with one type is a row arbitrarily late. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples.Uni
variable {M : Type u} [Uni M]

/-- Types in `δ` depend on the relation inside `δ` only. -/
theorem ty_congr' {e e' δ : M} (h : ∀ x y, x ε δ → y ε δ → (OnPair Uni.mem e x y ↔ OnPair Uni.mem e' x y)) :
    ∀ k : M, Num Uni.mem k → ∀ x y x' y', Ty e δ k x y x' y' ↔ Ty e' δ k x y x' y' := by
  refine num_ind (by show Cl _; cl) (fun z hz x y x' y' => ?_) fun k k' nk ih sk x y x' y' => ?_
  · rw [ty_zero hz, ty_zero hz]
    refine and_congr_right fun ⟨⟨a, b⟩, c, d⟩ => and_congr_right fun _ => ?_
    rw [h x y a b, h y x b a, h x' y' c d, h y' x' d c]
  · rw [ty_succ nk sk, ty_succ nk sk]; simp only [ih]

/-- The label sets indexed by an earlier row `t`, a parameter `a` and a representative `s`. -/
def Cx (d e δ p x : M) : Prop := x ε δ ∧ ∃ q s t a, (IsPair Uni.mem p q s ∧ IsPair Uni.mem q t a) ∧ (OnPair Uni.mem e t x ∨ Ty e δ d x a s a)
def Vx (δ p : M) : Prop := ∃ q s t a, (IsPair Uni.mem p q s ∧ IsPair Uni.mem q t a) ∧ (t ε δ ∧ a ε δ) ∧ (s ε δ ∨ s = δ)
theorem cl_cx : C5 (Cx (M := M)) := by show Cl _; unfold Cx; cl
theorem cl_vx : C2 (Vx (M := M)) := by show Cl _; unfold Vx; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of5 (P := Cx) cl_cx ?_ ?_ ?_ ?_ ?_) <;> vt)
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of2 (P := Vx) cl_vx ?_ ?_) <;> vt)

/-- The set with index `δ`, `p` is a row between `δ` and `t`. -/
def Lx (d e t δ p : M) : Prop := ∃ u, u ε t ∧ (δ ε u ∨ δ = u) ∧ ∀ x, OnPair Uni.mem e u x ↔ Cx d e δ p x
theorem cl_lx : C5 (Lx (M := M)) := by show Cl _; unfold Lx; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of5 (P := Lx) cl_lx ?_ ?_ ?_ ?_ ?_) <;> vt)

/-- The first index not listed before `t`. Indices with the same `δ` are ordered by `r`. -/
def Px (d r e t δ p : M) : Prop := (((δ ε t ∨ δ = t) ∧ Vx δ p) ∧ ¬Lx d e t δ p) ∧
  ∀ δ' p', (δ' ε t ∨ δ' = t) ∧ Vx δ' p' → (δ' ε δ ∨ (δ' = δ ∧ OnPair Uni.mem r p' p)) → Lx d e t δ' p'
theorem cl_px : C6 (Px (M := M)) := by show Cl _; unfold Px; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of6 (P := Px) cl_px ?_ ?_ ?_ ?_ ?_ ?_) <;> vt)

def Rx (d r e t x : M) : Prop := ∃ δ p, Px d r e t δ p ∧ Cx d e δ p x
theorem cl_rx : C5 (Rx (M := M)) := by show Cl _; unfold Rx; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of5 (P := Rx) cl_rx ?_ ?_ ?_ ?_ ?_) <;> vt)

theorem Rx.congr {d : Om M} {r e e' : M} (t : Od M) (h : ∀ s, s ε t.1 → ∀ x, OnPair Uni.mem e s x ↔ OnPair Uni.mem e' s x) (x : M) :
    Rx d.1 r e t.1 x ↔ Rx d.1 r e' t.1 x := by
  have lt : ∀ {s δ}, s ε δ → (δ ε t.1 ∨ δ = t.1) → s ε t.1 := by
    rintro s δ k (l | rfl)
    · exact t.2.tr k l
    · exact k
  have hc : ∀ {δ p}, (δ ε t.1 ∨ δ = t.1) ∧ Vx δ p → ∀ x, Cx d.1 e δ p x ↔ Cx d.1 e' δ p x := by
    rintro δ p ⟨l, q0, s0, t0, a0, ⟨hp, hq⟩, ⟨ht, _⟩, _⟩ x
    refine and_congr_right fun _ => exists_congr fun q => exists_congr fun s => exists_congr fun u => exists_congr fun a => and_congr_right fun ⟨hp', hq'⟩ => ?_
    obtain ⟨rfl, rfl⟩ := axm.pair_inj hp hp'
    obtain ⟨rfl, rfl⟩ := axm.pair_inj hq hq'
    rw [h _ (lt ht l) x, ty_congr' (fun x y hx _ => h x (lt hx l) y) d.1 d.2]
  have hl : ∀ {δ p}, (δ ε t.1 ∨ δ = t.1) ∧ Vx δ p → (Lx d.1 e t.1 δ p ↔ Lx d.1 e' t.1 δ p) := fun l =>
    exists_congr fun u => and_congr_right fun hu => and_congr_right fun _ => forall_congr' fun x => iff_congr (h u hu x) (hc l x)
  refine exists_congr fun δ => exists_congr fun p => ?_
  by_cases l : (δ ε t.1 ∨ δ = t.1) ∧ Vx δ p
  · refine and_congr (and_congr (and_congr_right fun _ => not_congr (hl l)) ?_) (hc l x)
    exact forall_congr' fun δ' => forall_congr' fun p' => imp_congr_right fun l' => imp_congr_right fun _ => hl l'
  · exact ⟨fun h => absurd h.1.1.1 l, fun h => absurd h.1.1.1 l⟩

theorem Rx.low {d r e x : M} {t : Od M} : Rx d r e t.1 x → x ε t.1 := by
  rintro ⟨δ, p, ⟨⟨⟨l, _⟩, _⟩, _⟩, k, _⟩
  rcases l with l | rfl
  · exact t.2.tr k l
  · exact k

theorem Px.unique {κ : Od M} {I d r e : M} (hI : ∀ δ p, δ ε κ.1 → Vx δ p → p ε I) (wr : WellOrders Uni.mem r I) {t : Od M} (ht : t < κ)
    {δ p δ' p' : M} (h : Px d r e t.1 δ p) (k : Px d r e t.1 δ' p') : δ = δ' ∧ p = p' := by
  have o : ∀ {δ}, (δ ε t.1 ∨ δ = t.1) → IsOrd δ := fun l => l.elim t.2.mem fun e => e ▸ t.2
  have oκ : ∀ {δ}, (δ ε t.1 ∨ δ = t.1) → δ ε κ.1 := fun l => l.elim (fun l => κ.2.tr l ht) fun e => e ▸ ht
  have e : δ = δ' := by
    rcases tri (o h.1.1.1) (o k.1.1.1) with l | l | l
    · exact absurd (k.2 _ _ h.1.1 (.inl l)) h.1.2
    · exact l
    · exact absurd (h.2 _ _ k.1.1 (.inl l)) k.1.2
  subst e
  refine ⟨rfl, ?_⟩
  rcases wr.2.2.1 p p' (hI _ _ (oκ h.1.1.1) h.1.1.2) (hI _ _ (oκ k.1.1.1) k.1.1.2) with l | l | l
  · exact absurd (k.2 _ _ h.1.1 (.inr ⟨rfl, l⟩)) h.1.2
  · exact l
  · exact absurd (h.2 _ _ k.1.1 (.inr ⟨rfl, l⟩)) k.1.2

theorem Px.exists {κ : Od M} {I d r e : M} (hI : ∀ δ p, δ ε κ.1 → Vx δ p → p ε I) (wr : WellOrders Uni.mem r I) {t : Od M} (ht : t < κ)
    {δ p : M} (l : (δ ε t.1 ∨ δ = t.1) ∧ Vx δ p) (n : ¬Lx d e t.1 δ p) : ∃ δ' p', (δ' ε δ ∨ δ' = δ) ∧ Px d r e t.1 δ' p' := by
  have o : ∀ {δ}, (δ ε t.1 ∨ δ = t.1) → IsOrd δ := fun l => l.elim t.2.mem fun e => e ▸ t.2
  have oκ : ∀ {δ}, (δ ε t.1 ∨ δ = t.1) → δ ε κ.1 := fun l => l.elim (fun l => κ.2.tr l ht) fun e => e ▸ ht
  obtain ⟨c, ⟨lc, q, vq, nq⟩, mc⟩ := least (P := fun δ => (δ ε t.1 ∨ δ = t.1) ∧ ∃ p, Vx δ p ∧ ¬Lx d e t.1 δ p) (by show Cl _; cl)
    ⟨⟨δ, o l.1⟩, l.1, p, l.2, n⟩
  obtain ⟨B, hB⟩ := sep (P := fun p => Vx c.1 p ∧ ¬Lx d e t.1 c.1 p) (by show Cl _; cl) I
  obtain ⟨m, hm, u⟩ := wr.2.2.2 B (fun x hx => ((hB x).1 hx).1) ⟨q, (hB q).2 ⟨hI _ _ (oκ lc) vq, vq, nq⟩⟩
  obtain ⟨_, vm, nm⟩ := (hB m).1 hm
  refine ⟨c.1, m, le_def.1 (mc ⟨δ, o l.1⟩ ⟨l.1, p, l.2, n⟩), ⟨⟨lc, vm⟩, nm⟩, fun δ' p' l' b => ?_⟩
  by_contra q'
  rcases b with b | ⟨rfl, b⟩
  · exact absurd (mc ⟨δ', o l'.1⟩ ⟨l'.1, p', l'.2, q'⟩) (not_le.2 b)
  · exact u p' ((hB p').2 ⟨hI _ _ (oκ l'.1) l'.2, l'.2, q'⟩) b

section
variable {κ : Od M} (h : Fst κ)
include h

/-- Every index is listed. -/
theorem Fst.listed {I r e : M} {d : Om M} (hI : ∀ δ p, δ ε κ.1 → Vx δ p → p ε I) (wr : WellOrders Uni.mem r I)
    (he : ∀ t, t ε κ.1 → ∀ x, OnPair Uni.mem e t x ↔ Rx d.1 r e t x) {δ : Od M} {p : M} (hδ : δ < κ) (vp : Vx δ.1 p) :
    ∃ t : Od M, t < κ ∧ δ ≤ t ∧ ∀ x, OnPair Uni.mem e t.1 x ↔ Cx d.1 e δ.1 p x := by
  by_contra n
  push Not at n
  have pick : ∀ t : Od M, t < κ → δ ≤ t → ∃ δ' p', (δ' ε δ.1 ∨ δ' = δ.1) ∧ Px d.1 r e t.1 δ' p' := fun t ht l =>
    Px.exists hI wr ht ⟨le_def.1 l, vp⟩ fun ⟨u, hu, k, g⟩ => by
      obtain ⟨x, hx⟩ := n ⟨u, t.2.mem hu⟩ (κ.2.tr hu ht) (le_def.2 k)
      have := g x
      tauto
  obtain ⟨δ1, sδ⟩ := axm.exists_succ δ.1
  have cδ := h.ctb (h.succ hδ sδ)
  have unb : ∀ β < κ, ∃ t < κ, β < t ∧ (δ.1 ε t.1 ∨ δ.1 = t.1) := fun β hβ => by
    obtain ⟨t, l, lt, _⟩ := h.gt (max_lt hβ hδ)
    exact ⟨t, lt, (le_max_left _ _).trans_lt l, .inl ((le_max_right _ _).trans_lt l)⟩
  -- one index is picked at two places
  obtain ⟨δ', _, u1⟩ := h.fiber (X := fun t => δ.1 ε t ∨ δ.1 = t) (R := fun t δ' => ∃ p', Px d.1 r e t δ' p') (by show Cl _; cl) (by show Cl _; cl)
    cδ unb fun t ht l => by
      obtain ⟨δ', p', l', k⟩ := pick t ht (le_def.2 l)
      exact ⟨δ', (sδ δ').2 l', p', k⟩
  obtain ⟨t0, ht0, _, _, p0, k0⟩ := u1 δ hδ
  have hδ' : δ' ε κ.1 := k0.1.1.1.elim (fun l => κ.2.tr l ht0) fun e => e ▸ ht0
  obtain ⟨δ2, sδ'⟩ := axm.exists_succ δ'
  have cδ' := h.ctb (h.succ hδ' sδ')
  have u1 : ∀ β < κ, ∃ t < κ, β < t ∧ ∃ p', Px d.1 r e t.1 δ' p' := fun β hβ => let ⟨t, a, b, c⟩ := u1 β hβ; ⟨t, a, b, c.2⟩
  obtain ⟨w, _, u2⟩ := h.fiber (X := fun t => ∃ p', Px d.1 r e t δ' p') (R := fun t w => ∃ p' q s a, (IsPair Uni.mem p' q s ∧ IsPair Uni.mem q w a) ∧ Px d.1 r e t δ' p')
    (by show Cl _; cl) (by show Cl _; cl) cδ' u1 fun t _ ⟨p', k⟩ => by
      obtain ⟨q, s, w, a, hp, ⟨hw, ha⟩, hs⟩ := k.1.1.2
      exact ⟨w, (sδ' w).2 (.inl hw), p', q, s, a, hp, k⟩
  have u2 : ∀ β < κ, ∃ t < κ, β < t ∧ ∃ p' q s a, (IsPair Uni.mem p' q s ∧ IsPair Uni.mem q w a) ∧ Px d.1 r e t.1 δ' p' := fun β hβ => let ⟨t, a, b, c⟩ := u2 β hβ; ⟨t, a, b, c.2⟩
  obtain ⟨a, _, u3⟩ := h.fiber (X := fun t => ∃ p' q s a, (IsPair Uni.mem p' q s ∧ IsPair Uni.mem q w a) ∧ Px d.1 r e t δ' p')
    (R := fun t a => ∃ p' q s, (IsPair Uni.mem p' q s ∧ IsPair Uni.mem q w a) ∧ Px d.1 r e t δ' p')
    (by show Cl _; cl) (by show Cl _; cl) cδ' u2 fun t _ ⟨p', q, s, a, ⟨hp, hq⟩, k⟩ => by
      obtain ⟨q', s', w', a', ⟨hp', hq'⟩, ⟨hw, ha⟩, hs⟩ := k.1.1.2
      obtain ⟨rfl, rfl⟩ := axm.pair_inj hp hp'
      obtain ⟨rfl, rfl⟩ := axm.pair_inj hq hq'
      exact ⟨a, (sδ' a).2 (.inl ha), p', q, s, ⟨hp, hq⟩, k⟩
  have u3 : ∀ β < κ, ∃ t < κ, β < t ∧ ∃ p' q s, (IsPair Uni.mem p' q s ∧ IsPair Uni.mem q w a) ∧ Px d.1 r e t.1 δ' p' := fun β hβ => let ⟨t, a, b, c⟩ := u3 β hβ; ⟨t, a, b, c.2⟩
  obtain ⟨s, _, u4⟩ := h.fiber (X := fun t => ∃ p' q s, (IsPair Uni.mem p' q s ∧ IsPair Uni.mem q w a) ∧ Px d.1 r e t δ' p')
    (R := fun t s => ∃ p' q, (IsPair Uni.mem p' q s ∧ IsPair Uni.mem q w a) ∧ Px d.1 r e t δ' p')
    (by show Cl _; cl) (by show Cl _; cl) cδ' u3 fun t _ ⟨p', q, s, ⟨hp, hq⟩, k⟩ => by
      obtain ⟨q', s', w', a', ⟨hp', hq'⟩, _, hs⟩ := k.1.1.2
      obtain ⟨rfl, rfl⟩ := axm.pair_inj hp hp'
      exact ⟨s, (sδ' s).2 hs, p', q, ⟨hp, hq⟩, k⟩
  obtain ⟨t1, h1, _, _, p1, q1, ⟨a1, b1⟩, k1⟩ := u4 δ hδ
  obtain ⟨t2, h2, l, _, p2, q2, ⟨a2, b2⟩, k2⟩ := u4 t1 h1
  obtain rfl : q1 = q2 := ext fun x => (b1 x).trans (b2 x).symm
  obtain rfl : p1 = p2 := ext fun x => (a1 x).trans (a2 x).symm
  refine k2.1.2 ⟨t1.1, l, k1.1.1.1, fun x => (he t1.1 h1 x).trans ⟨fun ⟨_, _, i, c⟩ => ?_, fun c => ⟨_, _, k1, c⟩⟩⟩
  obtain ⟨rfl, rfl⟩ := k1.unique hI wr h1 i
  exact c

/-- Types of ranks up to `d` reflect to closure points. -/
theorem Fst.reflect (e : M) (d : Om M) {c : Od M} (hc : c < κ) : ∃ δ < κ, c < δ ∧ ∀ k ≤ d, ∀ x y x' y',
    ((x ε δ.1 ∧ y ε δ.1) ∧ x' ε δ.1 ∧ y' ε δ.1) → (Ty e δ.1 k.1 x y x' y' ↔ Ty e κ.1 k.1 x y x' y') := by
  let B1 x y γ := ∀ z, z ε κ.1 → ∃ z', z' ε γ ∧ Ty e κ.1 d.1 x z x z' ∧ Ty e κ.1 d.1 z y z' y
  have hB : C3 B1 := by show Cl _; cl
  have m1 : ∀ x y {β γ : Od M}, β ≤ γ → B1 x y β.1 → B1 x y γ.1 := fun x y β γ l k z hz => by
    obtain ⟨z', hz', r⟩ := k z hz
    exact ⟨z', (lt_of_lt_of_le (a := (⟨z', β.2.mem hz'⟩ : Od M)) hz' l : _), r⟩
  obtain ⟨q, hq⟩ := lz_sz e κ d
  obtain ⟨δ, hδ, l, cl⟩ := h.closure (B := fun β γ => ∀ x, x ε β → ∀ y, y ε β → B1 x y γ) (by show Cl _; cl) (fun β hβ => by
    have lκ : ∀ {x}, x ε β.1 → x ε κ.1 := fun hx => κ.2.tr hx hβ
    obtain ⟨γ, lγ, k⟩ := h.common (R := fun x γ => ∀ y, y ε β.1 → B1 x y γ) (by show Cl _; cl) (fun x _ _ l h y hy => m1 x y l (h y hy)) (h.ctb hβ)
      fun x hx => h.common (R := fun y γ => B1 x y γ) (by show Cl _; cl) (fun y _ _ l h => m1 x y l h) (h.ctb hβ) fun y hy => by
        obtain ⟨Q, sQ, hQ⟩ := hq x y (lκ hx) (lκ hy)
        obtain ⟨γ, lγ, k⟩ := h.bound (R := fun z z' => z = z') (by show Cl _; cl) (Fi.ctb ⟨_, q.2, sQ⟩) fun z hz => ⟨z, ((hQ z).1 hz).1, rfl⟩
        refine ⟨γ, lγ, fun z hz => ?_⟩
        obtain ⟨m, hm, _, r⟩ := exists_lz (e := e) d (lκ hx) (lκ hy) hz
        obtain ⟨_, k1, rfl⟩ := k m ((hQ m).2 hm)
        exact ⟨m, k1, r⟩
    obtain ⟨γ', l, lγ', _⟩ := h.gt (max_lt hβ lγ)
    exact ⟨γ', lγ', (le_max_left _ _).trans_lt l, fun x hx y hy => m1 x y ((le_max_right _ _).trans l.le) (k x hx y hy)⟩) c hc
  have sκ : ∀ {x}, x ε δ.1 → x ε κ.1 := fun hx => κ.2.tr hx hδ
  have wit : ∀ x, x ε δ.1 → ∀ y, y ε δ.1 → ∀ z, z ε κ.1 → ∃ z', z' ε δ.1 ∧ Ty e κ.1 d.1 x z x z' ∧ Ty e κ.1 d.1 z y z' y := fun x hx y hy z hz => by
    obtain ⟨β, hβ, γ, hγ, l, b⟩ := cl (max ⟨x, δ.2.mem hx⟩ ⟨y, δ.2.mem hy⟩) (max_lt hx hy)
    obtain ⟨z', k, r⟩ := b x ((le_max_left _ _).trans_lt l) y ((le_max_right _ _).trans_lt l) z hz
    exact ⟨z', δ.2.tr k hγ, r⟩
  refine ⟨δ, hδ, l, fun k => ?_⟩
  refine Om.ind' (P := fun k : Om M => k ≤ d → ∀ x y x' y', ((x ε δ.1 ∧ y ε δ.1) ∧ x' ε δ.1 ∧ y' ε δ.1) → (Ty e δ.1 k.1 x y x' y' ↔ Ty e κ.1 k.1 x y x' y'))
    (Q := fun k => (k ε d.1 ∨ k = d.1) → ∀ x y x' y', ((x ε δ.1 ∧ y ε δ.1) ∧ x' ε δ.1 ∧ y' ε δ.1) → (Ty e δ.1 k x y x' y' ↔ Ty e κ.1 k x y x' y'))
    (by show Cl _; cl) (fun k => imp_congr (or_congr_right (Subtype.ext_iff (a1 := k.o) (a2 := d.o)).symm) Iff.rfl)
    (fun _ x y x' y' i => ?_) (fun k ih hk x y x' y' i => ?_) k
  · rw [ty_zero Om.zero_spec, ty_zero Om.zero_spec, and_iff_right i, and_iff_right ⟨⟨sκ i.1.1, sκ i.1.2⟩, sκ i.2.1, sκ i.2.2⟩]
  · have kd : k ≤ d := le_trans (by rw [Om.s_eq]; exact le_self_add) hk
    have ih := ih kd
    have iκ : (x ε κ.1 ∧ y ε κ.1) ∧ x' ε κ.1 ∧ y' ε κ.1 := ⟨⟨sκ i.1.1, sκ i.1.2⟩, sκ i.2.1, sκ i.2.2⟩
    rw [ty_succ k.2 k.succ_spec, ty_succ k.2 k.succ_spec, and_iff_right i, and_iff_right iκ, ih _ _ _ _ i]
    have tr := ty_trans (e := e) (δ := κ.1) k.1 k.2
    have sy := ty_symm (e := e) (δ := κ.1) k.1 k.2
    have go : ∀ {x y x' y'}, ((x ε δ.1 ∧ y ε δ.1) ∧ x' ε δ.1 ∧ y' ε δ.1) →
        ((∀ z, z ε δ.1 → ∃ z', z' ε δ.1 ∧ Ty e δ.1 k.1 x z x' z' ∧ Ty e δ.1 k.1 z y z' y') ↔
          ∀ z, z ε κ.1 → ∃ z', z' ε κ.1 ∧ Ty e κ.1 k.1 x z x' z' ∧ Ty e κ.1 k.1 z y z' y') := fun {x y x' y'} i => by
      constructor
      · intro f z hz
        obtain ⟨z1, l1, r1, r2⟩ := wit x i.1.1 y i.1.2 z hz
        obtain ⟨z', l2, r3, r4⟩ := f z1 l1
        exact ⟨z', sκ l2, tr _ _ _ _ _ _ (ty_mono kd r1) ((ih _ _ _ _ ⟨⟨i.1.1, l1⟩, i.2.1, l2⟩).1 r3),
          tr _ _ _ _ _ _ (ty_mono kd r2) ((ih _ _ _ _ ⟨⟨l1, i.1.2⟩, l2, i.2.2⟩).1 r4)⟩
      · intro f z hz
        obtain ⟨z1, l1, r1, r2⟩ := f z (sκ hz)
        obtain ⟨z', l2, r3, r4⟩ := wit x' i.2.1 y' i.2.2 z1 l1
        exact ⟨z', l2, (ih _ _ _ _ ⟨⟨i.1.1, hz⟩, i.2.1, l2⟩).2 (tr _ _ _ _ _ _ r1 (ty_mono kd r3)),
          (ih _ _ _ _ ⟨⟨hz, i.1.2⟩, l2, i.2.2⟩).2 (tr _ _ _ _ _ _ r2 (ty_mono kd r4))⟩
    refine and_congr_right fun _ => and_congr (go i) ?_
    have flip : ∀ {δ' x y x' y'}, (∀ z', z' ε δ' → ∃ z, z ε δ' ∧ Ty e δ' k.1 x z x' z' ∧ Ty e δ' k.1 z y z' y') ↔
        ∀ z', z' ε δ' → ∃ z, z ε δ' ∧ Ty e δ' k.1 x' z' x z ∧ Ty e δ' k.1 z' y' z y := fun {δ' x y x' y'} =>
      forall_congr' fun z' => imp_congr_right fun _ => exists_congr fun z => and_congr_right fun _ =>
        and_congr ⟨ty_symm _ k.2 _ _ _ _, ty_symm _ k.2 _ _ _ _⟩ ⟨ty_symm _ k.2 _ _ _ _, ty_symm _ k.2 _ _ _ _⟩
    exact flip.trans ((go ⟨i.2, i.1⟩).trans flip.symm)

/-- **Rows for types of any rank of the model.** -/
theorem Fst.exists_rows (d : Om M) : ∃ e : M, (∀ t x, OnPair Uni.mem e t x → t ε κ.1 ∧ x ε t) ∧
    (∀ a s t c : Od M, a < κ → s < κ → t < κ → c < κ → (∀ x : Od M, OnPair Uni.mem e t.1 x.1 ∨ Ty e κ.1 d.1 x.1 a.1 s.1 a.1 → x ≤ c) →
      ∃ t' < κ, c < t' ∧ ∀ x, OnPair Uni.mem e t'.1 x ↔ OnPair Uni.mem e t.1 x ∨ Ty e κ.1 d.1 x a.1 s.1 a.1) ∧
    ∀ c < κ, ∃ t < κ, c < t ∧ ∀ x, ¬OnPair Uni.mem e t.1 x := by
  -- the indices
  obtain ⟨I, hI⟩ : ∃ I, ∀ δ p, δ ε κ.1 → Vx δ p → p ε I := by
    obtain ⟨A, hA⟩ := ex_prod κ.1
    obtain ⟨A', hA'⟩ := ex_un2 A κ.1
    obtain ⟨I, hI⟩ := ex_prod A'
    refine ⟨I, fun δ p hδ ⟨q, s, t, a, ⟨hp, hq⟩, ⟨ht, ha⟩, hs⟩ => hI q s p ((hA' q).2 (.inl (hA t a q (κ.2.tr ht hδ) (κ.2.tr ha hδ) hq))) ((hA' s).2 (.inr ?_)) hp⟩
    exact hs.elim (fun k => κ.2.tr k hδ) fun e => e ▸ hδ
  obtain ⟨r, wr⟩ := h.wo I
  obtain ⟨E, hE, eE⟩ := recursion (M := M) (Φ := fun E t x => IsOrd t ∧ ∃ e, (∀ s y, OnPair Uni.mem e s y ↔ (s ε t ∧ y ε t) ∧ E s y) ∧ Rx d.1 r e t x)
    (fun {E E'} t x l => and_congr_right fun _ => exists_congr fun e => and_congr_left fun _ => forall_congr' fun s => forall_congr' fun y => iff_congr Iff.rfl
      (and_congr_right fun ⟨hs, _⟩ => l ⟨s, t.2.mem hs⟩ hs y)) (by show Cl _; cl) (fun {E t x} ⟨o, e, _, k⟩ => Rx.low (t := ⟨t, o⟩) k)
  have low : ∀ {t x}, t ε κ.1 → E t x → x ε t := fun {t x} ht k => by
    obtain ⟨o, e, _, k⟩ := (eE ⟨t, κ.2.mem ht⟩ x).1 k; exact Rx.low (t := ⟨t, o⟩) k
  obtain ⟨e, he⟩ := ex_rel hE κ.1
  have he' : ∀ {t x}, t ε κ.1 → (OnPair Uni.mem e t x ↔ E t x) := fun {t x} ht =>
    (he t x).trans (and_iff_right_of_imp fun k => ⟨ht, κ.2.tr (low ht k) ht⟩)
  have eq : ∀ t, t ε κ.1 → ∀ x, OnPair Uni.mem e t x ↔ Rx d.1 r e t x := fun t ht x => by
    let t' : Od M := ⟨t, κ.2.mem ht⟩
    have same : ∀ {e1}, (∀ s y, OnPair Uni.mem e1 s y ↔ (s ε t ∧ y ε t) ∧ E s y) → ∀ s, s ε t'.1 → ∀ x, OnPair Uni.mem e1 s x ↔ OnPair Uni.mem e s x := fun {e1} h1 s hs x => by
      have hs' := κ.2.tr hs ht
      rw [h1, he' hs']
      exact and_iff_right_of_imp fun k => ⟨hs, t'.2.tr (low hs' k) hs⟩
    rw [he' ht, eE t' x]
    constructor
    · rintro ⟨_, e1, h1, k⟩; exact (Rx.congr t' (same h1) x).1 k
    · intro k
      obtain ⟨e1, h1⟩ := ex_rel hE t
      exact ⟨t'.2, e1, h1, (Rx.congr t' (same h1) x).2 k⟩
  have mk : ∀ {δ : Od M} {t a s : M}, δ < κ → t ε δ.1 → a ε δ.1 → (s ε δ.1 ∨ s = δ.1) → ∃ t' : Od M, t' < κ ∧ δ ≤ t' ∧ ∀ x,
      OnPair Uni.mem e t'.1 x ↔ x ε δ.1 ∧ (OnPair Uni.mem e t x ∨ Ty e δ.1 d.1 x a s a) := fun {δ t a s} hδ ht ha hs => by
    obtain ⟨q, hq⟩ := axm.exists_pair t a
    obtain ⟨p, hp⟩ := axm.exists_pair q s
    obtain ⟨t', h1, h2, h3⟩ := h.listed hI wr eq hδ (p := p) ⟨q, s, t, a, ⟨hp, hq⟩, ⟨ht, ha⟩, hs⟩
    refine ⟨t', h1, h2, fun x => (h3 x).trans (and_congr_right fun _ => ⟨?_, fun k => ⟨q, s, t, a, ⟨hp, hq⟩, k⟩⟩)⟩
    rintro ⟨q', s', t1, a', ⟨hp', hq'⟩, k⟩
    obtain ⟨rfl, rfl⟩ := axm.pair_inj hp hp'
    obtain ⟨rfl, rfl⟩ := axm.pair_inj hq hq'
    exact k
  refine ⟨e, fun t x k => ?_, fun a s t c ha hs ht hc bd => ?_, fun c hc => ?_⟩
  · obtain ⟨⟨h1, _⟩, k⟩ := (he t x).1 k; exact ⟨h1, low h1 k⟩
  · obtain ⟨δ, hδ, l, rf⟩ := h.reflect e d (max_lt (max_lt ha hs) (max_lt ht hc))
    obtain ⟨⟨la, ls⟩, lt, lc⟩ : (a < δ ∧ s < δ) ∧ t < δ ∧ c < δ := by simpa only [max_lt_iff] using l
    obtain ⟨t', h1, h2, h3⟩ := mk hδ lt la (.inl ls)
    refine ⟨t', h1, lc.trans_le h2, fun x => (h3 x).trans ?_⟩
    constructor
    · rintro ⟨hx, k⟩; exact k.imp id (rf d le_rfl _ _ _ _ ⟨⟨hx, la⟩, ls, la⟩).1
    · intro k
      have ox : IsOrd x := k.elim (fun k => t.2.mem (low ht ((he' ht).1 k))) fun k => κ.2.mem (Ty.dom d.2 k).1.1
      have hx : x ε δ.1 := (bd ⟨x, ox⟩ k).trans_lt lc
      exact ⟨hx, k.imp id (rf d le_rfl _ _ _ _ ⟨⟨hx, la⟩, ls, la⟩).2⟩
  · obtain ⟨δ, l, hδ, _⟩ := h.gt hc
    have z0 : (Om.o (0 : Om M)).1 ε δ.1 := lt_of_le_of_lt (not_lt.1 fun k : c < Om.o 0 => Om.zero_spec c.1 k) l
    obtain ⟨t', h1, h2, h3⟩ := mk hδ z0 z0 (.inr rfl)
    refine ⟨t', h1, l.trans_le h2, fun x k => ?_⟩
    rcases ((h3 x).1 k).2 with k | k
    · have z1 := κ.2.tr z0 hδ
      exact Om.zero_spec x (low z1 ((he' z1).1 k))
    · exact irr _ (Ty.dom d.2 k).2.1
end
end Samples.Uni
