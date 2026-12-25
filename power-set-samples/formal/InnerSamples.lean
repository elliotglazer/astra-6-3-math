import InnerRows
import Samples

/-! Finite samples below the first uncountable ordinal of a model of ZFC, for types
of any rank of the model. As without Power Set, a finite set can be fixed before the
next sample, and the next sample can then be adapted to any finite set. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples.Uni
variable {M : Type u} [Uni M]

/-- The pair of `x` and `a` has the type of the pair `p`. -/
def Kp (e κ d a p x : M) : Prop := ∃ x' y', IsPair Uni.mem p x' y' ∧ Ty e κ d x a x' y'
/-- This holds for unboundedly many `x`. -/
def Up (e κ d a p : M) : Prop := ∀ β, β ε κ → ∃ x, x ε κ ∧ β ε x ∧ Kp e κ d a p x
/-- `z` is a least answer over `t` and a member of `P`, or over `t` alone. -/
def Rz (e κ d P t z : M) : Prop := ∃ u, (u ε P ∨ u = t) ∧ (Lz e κ d u t z ∨ Lz e κ d t u z)
/-- The answers up to `c` are in `C`. -/
def Cw (e κ d D c t C : M) : Prop := ∀ z, Rz e κ d D t z → z ε c ∨ z = c → z ε C
theorem cl_kp : C6 (Kp (M := M)) := by show Cl _; unfold Kp; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of6 (P := Kp) cl_kp ?_ ?_ ?_ ?_ ?_ ?_) <;> vt)
theorem cl_up : C5 (Up (M := M)) := by show Cl _; unfold Up; cl
theorem cl_rz : C6 (Rz (M := M)) := by show Cl _; unfold Rz; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of5 (P := Up) cl_up ?_ ?_ ?_ ?_ ?_) <;> vt)
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of6 (P := Rz) cl_rz ?_ ?_ ?_ ?_ ?_ ?_) <;> vt)
theorem cl_cw : C7 (Cw (M := M)) := by show Cl _; unfold Cw; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of7 (P := Cw) cl_cw ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> vt)

/-- The fixed data: rows below `κ`, representatives `B` of the types, and bounds. -/
structure Sys (κ W : Od M) (d q b w : Om M) (e B S : M) : Prop where
  fst : Fst κ
  om : ∀ x, x ε W.1 ↔ Num Uni.mem x
  low : ∀ t x, OnPair Uni.mem e t x → t ε κ.1 ∧ x ε t
  late : ∀ a s t c : Od M, a < κ → s < κ → t < κ → c < κ → (∀ x : Od M, OnPair Uni.mem e t.1 x.1 ∨ Ty e κ.1 d.1 x.1 a.1 s.1 a.1 → x ≤ c) →
      ∃ t' < κ, c < t' ∧ ∀ x, OnPair Uni.mem e t'.1 x ↔ OnPair Uni.mem e t.1 x ∨ Ty e κ.1 d.1 x a.1 s.1 a.1
  emp : ∀ c < κ, ∃ t < κ, c < t ∧ ∀ x, ¬OnPair Uni.mem e t.1 x
  reps : Sz B b.1 ∧ ∀ x a, x ε κ.1 → a ε κ.1 → ∃ p, p ε B ∧ Kp e κ.1 d.1 a p x
  pow : Sz S w.1 ∧ ∀ s, s ε S ↔ ∀ y, y ε s → y ε B
  lz : ∀ x y, x ε κ.1 → y ε κ.1 → ∃ Q, Sz Q q.1 ∧ ∀ z, z ε Q ↔ Lz e κ.1 d.1 x y z

theorem exists_sys [Power M] (wo : Wo M) (d : Om M) : ∃ κ W q b w e B S, Sys (M := M) κ W d q b w e B S := by
  obtain ⟨κ, hκ⟩ := exists_first (M := M)
  obtain ⟨W, hW⟩ := exists_om M
  have h : Fst κ := ⟨hκ, wo⟩
  obtain ⟨e, h1, h2, h3⟩ := h.exists_rows d
  obtain ⟨B, ⟨b, nb, sB⟩, hB⟩ := ty_reps e κ.1 κ.2 d.1 d.2
  obtain ⟨S, ⟨w, nw, sS⟩, hS⟩ := Fi.pow ⟨b, nb, sB⟩
  obtain ⟨q, hq⟩ := lz_sz e κ d
  exact ⟨κ, W, q, ⟨b, nb⟩, ⟨w, nw⟩, e, B, S, h, hW, h1, h2, h3, ⟨sB, fun x a hx ha => hB x a hx ha⟩, ⟨sS, hS⟩, hq⟩

/-- Finitely many monotone requests with finite answers. -/
theorem Fi.requests {D : M} (hD : Fi D) {P : M → M → Prop} (hP : C2 P) (mono : ∀ a {Q Q'}, (∀ y, y ε Q → y ε Q') → P a Q → P a Q')
    (ans : ∀ a, a ε D → ∃ Q, Fi Q ∧ P a Q) : ∃ Q, Fi Q ∧ ∀ a, a ε D → P a Q := by
  refine hD.ind (P := fun D => ∃ Q, Fi Q ∧ ∀ a, a ε D → P a Q) (by show Cl _; cl) (fun z hz => ⟨z, fi_zero hz, fun a ha => absurd ha (hz a)⟩) ?_
  rintro s t x ⟨Q, fQ, h⟩ hx ht
  obtain ⟨Q', fQ', h'⟩ := ans x hx
  obtain ⟨u, hu⟩ := ex_un2 Q Q'
  refine ⟨u, fQ.un fQ' u hu, fun a ha => ?_⟩
  rcases (ht a).1 ha with ha | rfl
  · exact mono a (fun y hy => (hu y).2 (.inl hy)) (h a ha)
  · exact mono a (fun y hy => (hu y).2 (.inr hy)) h'

/-- `D` is a sample of size `n`: the first `n` numbers and `n` other ordinals below `κ`, among them `W`. -/
def Smp (κ W D n : M) : Prop := (Fi D ∧ W ε D ∧ ∀ x, x ε D → x ε κ) ∧ (∀ k, Num Uni.mem k → (k ε D ↔ k ε n)) ∧
  ∃ U e, (∀ x, x ε U ↔ x ε D ∧ ¬Num Uni.mem x) ∧ En U κ n e
theorem cl_en : C4 (En (M := M)) := by show Cl _; unfold En; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of4 (P := En) cl_en ?_ ?_ ?_ ?_) <;> vt)
theorem cl_smp : C4 (Smp (M := M)) := by show Cl _; unfold Smp; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of4 (P := Smp) cl_smp ?_ ?_ ?_ ?_) <;> vt)

/-- The room that is needed after a sample of size `n`. -/
noncomputable def rm (q b w n : Om M) : Om M := n + n + ((q + q) * (n + n + 1) * (n + n) + (1 * b * (n + n) + 1 * w * (n + n) + 1) + (1 + 1) * b * (n + n))

namespace Sys
variable {κ W : Od M} {d q b w : Om M} {e B S : M} (h : Sys κ W d q b w e B S)
include h

theorem kp_dom {a p x : M} : Kp e κ.1 d.1 a p x → x ε κ.1 ∧ a ε κ.1 := fun ⟨_, _, _, t⟩ => (Ty.dom d.2 t).1
omit h in
theorem kp_ty {a p x y : M} : Kp e κ.1 d.1 a p x → Kp e κ.1 d.1 a p y → Ty e κ.1 d.1 x a y a := fun ⟨_, _, hp, t⟩ ⟨_, _, hp', t'⟩ => by
  obtain ⟨rfl, rfl⟩ := axm.pair_inj hp hp'
  exact ty_trans _ d.2 _ _ _ _ _ _ t (ty_symm _ d.2 _ _ _ _ t')
omit h in
theorem kp_of {a p x y : M} : Kp e κ.1 d.1 a p x → Ty e κ.1 d.1 y a x a → Kp e κ.1 d.1 a p y := fun ⟨x', y', hp, t⟩ t' =>
  ⟨x', y', hp, ty_trans _ d.2 _ _ _ _ _ _ t' t⟩

theorem num_lt {k x : M} (hk : Num Uni.mem k) (hx : x ε κ.1) (nx : ¬Num Uni.mem x) : k ε x := Uni.num_lt hk (κ.2.mem hx) nx

/-- A finite union of classes is a row arbitrarily late, if it is bounded. -/
theorem union {a c : Od M} (ha : a < κ) (hc : c < κ) {T : M} (fT : Fi T) (bd : ∀ p, p ε T → ∀ x, Kp e κ.1 d.1 a.1 p x → x ε c.1 ∨ x = c.1) :
    ∃ t : Od M, t < κ ∧ c < t ∧ ∀ x, OnPair Uni.mem e t.1 x ↔ ∃ p, p ε T ∧ Kp e κ.1 d.1 a.1 p x := by
  have := fT.ind (P := fun T => (∀ p, p ε T → ∀ x, Kp e κ.1 d.1 a.1 p x → x ε c.1 ∨ x = c.1) →
    ∃ t, (t ε κ.1 ∧ c.1 ε t) ∧ ∀ x, OnPair Uni.mem e t x ↔ ∃ p, p ε T ∧ Kp e κ.1 d.1 a.1 p x) (by show Cl _; cl) (fun z hz _ => ?_) ?_ bd
  · obtain ⟨t, ⟨h1, h2⟩, h3⟩ := this; exact ⟨⟨t, κ.2.mem h1⟩, h1, h2, h3⟩
  · obtain ⟨t, h1, h2, h3⟩ := h.emp c hc
    exact ⟨t.1, ⟨h1, h2⟩, fun x => ⟨fun k => absurd k (h3 x), fun ⟨p, hp, _⟩ => absurd hp (hz p)⟩⟩
  · intro s T' p ih _ hT bd
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ih fun p' hp' => bd p' ((hT p').2 (.inl hp'))
    by_cases k : ∃ y, Kp e κ.1 d.1 a.1 p y
    · obtain ⟨y, hy⟩ := k
      have yκ := (h.kp_dom hy).1
      have ek : ∀ x, Kp e κ.1 d.1 a.1 p x ↔ Ty e κ.1 d.1 x a.1 y a.1 := fun x => ⟨fun k => kp_ty k hy, kp_of hy⟩
      obtain ⟨t', h1', h2', h3'⟩ := h.late a ⟨y, κ.2.mem yκ⟩ ⟨t, κ.2.mem h1⟩ c ha yκ h1 hc fun x k => le_def.2 (k.elim (fun k => by
          obtain ⟨p', hp', k⟩ := (h3 x.1).1 k; exact bd p' ((hT p').2 (.inl hp')) _ k) fun k => bd p ((hT p).2 (.inr rfl)) _ ((ek _).2 k))
      refine ⟨t'.1, ⟨h1', h2'⟩, fun x => (h3' x).trans ?_⟩
      rw [h3, ← ek]
      constructor
      · rintro (⟨p', hp', k⟩ | k)
        · exact ⟨p', (hT _).2 (.inl hp'), k⟩
        · exact ⟨p, (hT _).2 (.inr rfl), k⟩
      · rintro ⟨p', hp', k⟩
        rcases (hT _).1 hp' with hp' | rfl
        · exact .inl ⟨p', hp', k⟩
        · exact .inr k
    · refine ⟨t, ⟨h1, h2⟩, fun x => (h3 x).trans ⟨fun ⟨p', hp', k⟩ => ⟨p', (hT _).2 (.inl hp'), k⟩, ?_⟩⟩
      rintro ⟨p', hp', k'⟩
      rcases (hT _).1 hp' with hp' | rfl
      · exact ⟨p', hp', k'⟩
      · exact absurd ⟨x, k'⟩ k

/-- The least answers over one label and a sample are a finite set. -/
theorem rz_sz {P : M} {n : Om M} (sP : Sz P n.1) (hP : ∀ x, x ε P → x ε κ.1) {t : M} (ht : t ε κ.1) :
    ∃ Q, Sz Q ((q + q) * (n + 1)).1 ∧ ∀ z, z ε Q ↔ Rz e κ.1 d.1 P t z := by
  obtain ⟨P', hP'⟩ := ex_ins P t
  have sP' : Sz P' (n+1).1 := by rw [← Om.s_eq]; exact sP.ins n.succ_spec hP'
  obtain ⟨Q, sQ, hQ⟩ := requests_sz (P := fun u Q => ∀ z, Lz e κ.1 d.1 u t z ∨ Lz e κ.1 d.1 t u z → z ε Q) (by show Cl _; cl)
    (fun u _ _ l k z hz => l z (k z hz)) sP' (q := q + q) fun u hu => by
      have hu : u ε κ.1 := ((hP' u).1 hu).elim (hP u) fun e => e ▸ ht
      obtain ⟨Q1, s1, h1⟩ := h.lz u t hu ht
      obtain ⟨Q2, s2, h2⟩ := h.lz t u ht hu
      obtain ⟨Q, hQ⟩ := ex_un2 Q1 Q2
      exact ⟨Q, s1.un s2 hQ, fun z hz => (hQ z).2 (hz.imp (h1 z).2 (h2 z).2)⟩
  obtain ⟨Q', hQ'⟩ := sep (P := fun z => Rz e κ.1 d.1 P t z) (by show Cl _; cl) Q
  exact ⟨Q', sQ.sub fun y hy => ((hQ' y).1 hy).1, fun z => (hQ' z).trans (and_iff_right_of_imp fun ⟨u, hu, k⟩ => hQ u ((hP' u).2 hu) z k)⟩

omit h in
theorem rz_dom {P t z : M} : Rz e κ.1 d.1 P t z → z ε κ.1 := fun ⟨_, _, k⟩ => k.elim (fun k => k.1) fun k => k.1

theorem rz_all {P D : M} {n : Om M} (sD : Sz D n.1) (hD : ∀ x, x ε D → x ε κ.1) (hP : ∀ x, x ε P → x ε D) :
    ∃ Q, Sz Q ((q + q) * (n + 1) * n).1 ∧ ∀ z, z ε Q ↔ ∃ t, t ε D ∧ Rz e κ.1 d.1 P t z := by
  obtain ⟨Q, sQ, hQ⟩ := requests_sz (P := fun t Q => ∀ z, Rz e κ.1 d.1 P t z → z ε Q) (by show Cl _; cl)
    (fun u _ _ l k z hz => l z (k z hz)) sD fun t ht =>
      let ⟨Q, a, b⟩ := h.rz_sz (sD.sub hP) (fun x hx => hD x (hP x hx)) (hD t ht); ⟨Q, a, fun z => (b z).2⟩
  obtain ⟨Q', hQ'⟩ := sep (P := fun z => ∃ t, t ε D ∧ Rz e κ.1 d.1 P t z) (by show Cl _; cl) Q
  exact ⟨Q', sQ.sub fun y hy => ((hQ' y).1 hy).1, fun z => (hQ' z).trans (and_iff_right_of_imp fun ⟨t, ht, k⟩ => hQ t ht z k)⟩

/-- One finite set has the low answers of unboundedly many members of each unbounded class. -/
theorem colors {D c : M} {n : Om M} (sD : Sz D n.1) (hD : ∀ x, x ε D → x ε κ.1) (hc : c ε κ.1) :
    ∃ C, Fi C ∧ ∀ a, a ε D → ∀ p, p ε B → Up e κ.1 d.1 a p → ∀ β, β ε κ.1 → ∃ x, x ε κ.1 ∧ β ε x ∧ Kp e κ.1 d.1 a p x ∧ Cw e κ.1 d.1 D c x C := by
  obtain ⟨c', sc⟩ := axm.exists_succ c
  obtain ⟨F, cF, hF⟩ := (h.fst.ctb (h.fst.succ hc sc)).fpow h.fst.wo
  have cw : ∀ {t C C'}, (∀ y, y ε C → y ε C') → Cw e κ.1 d.1 D c t C → Cw e κ.1 d.1 D c t C' := fun l k z a b => l z (k z a b)
  refine Fi.requests ⟨_, n.2, sD⟩ (P := fun a C => ∀ p, p ε B → Up e κ.1 d.1 a p → ∀ β, β ε κ.1 → ∃ x, x ε κ.1 ∧ β ε x ∧ Kp e κ.1 d.1 a p x ∧ Cw e κ.1 d.1 D c x C)
    (by show Cl _; cl) (fun a _ _ l k p hp up β hβ => let ⟨x, a, b, c, d⟩ := k p hp up β hβ; ⟨x, a, b, c, cw l d⟩) fun a ha => ?_
  refine Fi.requests ⟨_, b.2, h.reps.1⟩ (P := fun p C => Up e κ.1 d.1 a p → ∀ β, β ε κ.1 → ∃ x, x ε κ.1 ∧ β ε x ∧ Kp e κ.1 d.1 a p x ∧ Cw e κ.1 d.1 D c x C)
    (by show Cl _; cl) (fun a _ _ l k up β hβ => let ⟨x, a, b, c, d⟩ := k up β hβ; ⟨x, a, b, c, cw l d⟩) fun p _ => ?_
  by_cases up : Up e κ.1 d.1 a p
  · obtain ⟨y, hy, k⟩ := h.fst.fiber (X := fun x => Kp e κ.1 d.1 a p x) (R := fun x y => Cw e κ.1 d.1 D c x y) (by show Cl _; cl) (by show Cl _; cl) cF
      (fun β hβ => let ⟨x, a, b, c⟩ := up β.1 hβ; ⟨⟨x, κ.2.mem a⟩, a, b, c⟩) fun x hx _ => by
        obtain ⟨Q, sQ, hQ⟩ := h.rz_sz sD hD hx
        obtain ⟨y, hy⟩ := sep (P := fun z => z ε c ∨ z = c) (by show Cl _; cl) Q
        exact ⟨y, (hF y).2 ⟨⟨_, Subtype.prop _, sQ.sub fun z hz => ((hy z).1 hz).1⟩, fun z hz => (sc z).2 ((hy z).1 hz).2⟩,
          fun z hz l => (hy z).2 ⟨(hQ z).2 hz, l⟩⟩
    exact ⟨y, ((hF y).1 hy).1, fun _ β hβ => let ⟨x, a, b, c⟩ := k ⟨β, κ.2.mem hβ⟩ hβ; ⟨x.1, a, b, c⟩⟩
  · obtain ⟨z, hz⟩ := ex_emp (M := M)
    exact ⟨z, fi_zero hz, fun k => absurd k up⟩

/-! ### Samples -/

theorem fi_top {U : M} (fU : Fi U) (hU : ∀ x, x ε U → x ε κ.1) : ∃ α < κ, ∀ x, x ε U → x ε α.1 := by
  obtain ⟨α, l, k⟩ := h.fst.bound (R := fun x y => x = y) (by show Cl _; cl) fU.ctb fun x hx => ⟨x, hU x hx, rfl⟩
  exact ⟨α, l, fun x hx => let ⟨_, a, b⟩ := k x hx; b ▸ a⟩

omit h in
theorem en_up {U m g : M} {α : Od M} (hα : α < κ) (hU : ∀ x, x ε U → x ε α.1) (en : En U α.1 m g) : En U κ.1 m g :=
  ⟨en.1, fun u hu _ => en.2.1 u hu (hU u hu), fun k u r => let ⟨a, b, c⟩ := en.2.2.1 k u r; ⟨a, b, κ.2.tr c hα⟩, en.2.2.2⟩

/-- Add late members of an unbounded class to reach a given size. -/
theorem pad {Y : M → Prop} (hY : C1 Y) (unb : ∀ β, β ε κ.1 → ∃ x, x ε κ.1 ∧ β ε x ∧ Y x) {β : Od M} (hβ : β < κ) {U : M} (fU : Fi U)
    (hU : ∀ x, x ε U → x ε κ.1) {m n : Om M} (sz : Sz U m.1) (l : m ≤ n) : ∃ V g : M, (Fi V ∧ ∀ x, x ε V → x ε κ.1) ∧ (∀ x, x ε U → x ε V) ∧
      (∀ x, x ε V → x ε U ∨ (β.1 ε x ∧ Y x)) ∧ En V κ.1 n.1 g := by
  obtain ⟨α, hα, kα⟩ := h.fi_top fU hU
  obtain ⟨m', g, l', en⟩ := FO.enum ⟨fU, fun x hx => κ.2.mem (hU x hx)⟩ sz α
  have key : ∀ n : M, Num Uni.mem n → (m'.1 ε n ∨ m'.1 = n) → ∃ V g α, (Fi V ∧ α ε κ.1) ∧ (∀ x, x ε U → x ε V) ∧
      (∀ x, x ε V → x ε U ∨ (β.1 ε x ∧ Y x)) ∧ (∀ x, x ε V → x ε α) ∧ En V α n g := by
    have base : ∃ V g α, (Fi V ∧ α ε κ.1) ∧ (∀ x, x ε U → x ε V) ∧
      (∀ x, x ε V → x ε U ∨ (β.1 ε x ∧ Y x)) ∧ (∀ x, x ε V → x ε α) ∧ En V α m'.1 g :=
      ⟨U, g, α.1, ⟨fU, hα⟩, fun _ h => h, fun _ h => .inl h, kα, en⟩
    refine num_ind (by show Cl _; cl) (fun z hz h => ?_) fun n n' _ ih sn h' => ?_
    · rcases h with h | h
      · exact absurd h (hz _)
      · exact h ▸ base
    · by_cases q : m'.1 = n'
      · exact q ▸ base
      · obtain ⟨V, g, α, ⟨fV, lα⟩, h1, h2, h3, h4⟩ := ih ((sn _).1 (h'.resolve_right q))
        have oα := κ.2.mem lα
        obtain ⟨t, tκ, lt, yt⟩ := unb (max ⟨α, oα⟩ β).1 (show max (⟨α, oα⟩ : Od M) β < κ from max_lt lα hβ)
        let t' : Od M := ⟨t, κ.2.mem tκ⟩
        have la : α ε t := lt_of_le_of_lt (le_max_left (⟨α, oα⟩ : Od M) β) (show _ < t' from lt)
        have lb : β.1 ε t := lt_of_le_of_lt (le_max_right (⟨α, oα⟩ : Od M) β) (show _ < t' from lt)
        obtain ⟨V', hV'⟩ := ex_ins V t
        obtain ⟨γ, lγ, γκ, _⟩ := h.fst.gt (x := t') tκ
        obtain ⟨g', en'⟩ := h4.ins (V := V') (β := γ.1) sn (.inl la) t'.2 fun y => by
          rw [hV']
          constructor
          · rintro ⟨h | h, _⟩
            · exact .inl ⟨h, h3 y h⟩
            · exact .inr h
          · rintro (⟨h, k⟩ | rfl)
            · exact ⟨.inl h, γ.2.tr (t'.2.tr k la) lγ⟩
            · exact ⟨.inr rfl, lγ⟩
        refine ⟨V', g', γ.1, ⟨fV.ins hV', γκ⟩,
          fun x hx => (hV' x).2 (.inl (h1 x hx)), fun x hx => ((hV' x).1 hx).elim (h2 x) fun e => .inr (e ▸ ⟨lb, yt⟩), fun x hx => ?_, en'⟩
        rcases (hV' x).1 hx with h | rfl
        · exact γ.2.tr (t'.2.tr (h3 x h) la) lγ
        · exact lγ
  obtain ⟨V, g, α, ⟨fV, lα⟩, h1, h2, h3, h4⟩ := key n.1 n.2 ((l'.trans l).lt_or_eq.imp id fun e => congrArg Subtype.val e)
  exact ⟨V, g, ⟨fV, fun x hx => κ.2.tr (h3 x hx) lα⟩, h1, h2, en_up (α := ⟨α, κ.2.mem lα⟩) lα h3 h4⟩

theorem above {x : M} (l : W.1 ε x) : ¬Num Uni.mem x := Uni.above h.om l

omit h in
theorem smp_sz {D : M} {n : Om M} (s : Smp κ.1 W.1 D n.1) : Sz D (n + n).1 := by
  obtain ⟨⟨_, _, hD⟩, hn, U, g, hU, en⟩ := s
  refine Sz.un (sz_num _ n.2) (en.sz (fun x hx => κ.2.mem (hD x ((hU x).1 hx).1)) fun x hx => hD x ((hU x).1 hx).1) fun x => ?_
  rw [hU]
  constructor
  · intro hx
    by_cases k : Num Uni.mem x
    · exact .inl ((hn x k).1 hx)
    · exact .inr ⟨hx, k⟩
  · exact fun k => k.elim (fun k => (hn x (num_mem _ n.2 x k)).2 k) fun k => k.1

theorem make {Y : M → Prop} (hY : C1 Y) (unb : ∀ β, β ε κ.1 → ∃ x, x ε κ.1 ∧ β ε x ∧ Y x) {β : Od M} (hβ : β < κ) (Wβ : W ≤ β) {V : M} (fV : Fi V)
    (hV : ∀ x, x ε V → x ε κ.1) (WV : W.1 ε V) {m n : Om M} (sz : Sz V m.1) (l : m ≤ n) (num : ∀ k : Om M, k.1 ε V → k < n) :
    ∃ D, Smp κ.1 W.1 D n.1 ∧ (∀ x, x ε V → x ε D) ∧ ∀ x, x ε D → x ε n.1 ∨ x ε V ∨ (β.1 ε x ∧ Y x) := by
  obtain ⟨U, hU⟩ := sep (P := fun x => ¬Num Uni.mem x) (by show Cl _; cl) V
  obtain ⟨V', g, ⟨fV', kV⟩, h1, h2, en⟩ := h.pad hY unb hβ (fV.sub U fun y hy => ((hU y).1 hy).1) (fun x hx => hV x ((hU x).1 hx).1) (sz.sub fun y hy => ((hU y).1 hy).1) l
  obtain ⟨D, hD⟩ := ex_un2 n.1 V'
  have nV : ∀ x, x ε V' → ¬Num Uni.mem x := fun x hx => (h2 x hx).elim (fun k => ((hU x).1 k).2) fun k => h.above
    (lt_of_le_of_lt Wβ (show β < ⟨x, κ.2.mem (kV x hx)⟩ from k.1))
  have Wκ := h.fst.om h.om
  refine ⟨D, ⟨⟨(fi_num _ n.2).un fV' D hD, (hD _).2 (.inr (h1 _ ((hU _).2 ⟨WV, fun k => irr _ ((h.om _).2 k)⟩))), fun x hx => ((hD x).1 hx).elim
    (fun k => κ.2.tr ((h.om x).2 (num_mem _ n.2 x k)) Wκ) (kV x)⟩, fun k hk => (hD k).trans (or_iff_left fun k' => nV k k' hk), V', g, fun x => ?_, en⟩, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hD]
    exact ⟨fun k => ⟨.inr k, nV x k⟩, fun ⟨k, k'⟩ => k.resolve_left fun k => k' (num_mem _ n.2 x k)⟩
  · by_cases k : Num Uni.mem x
    · exact (hD x).2 (.inl (num ⟨x, k⟩ hx))
    · exact (hD x).2 (.inr (h1 x ((hU x).2 ⟨hx, k⟩)))
  · exact ((hD x).1 hx).imp id fun k => (h2 x k).imp (fun k => ((hU x).1 k).1) id
end Sys

/-! ### The step -/

/-- The late labels, rows and bounds that the sample after `D` has. The largest member of `D` is `c`. -/
def Gd (e κ d B D c D' : M) : Prop :=
  (∀ a, a ε D → ∀ x, c ε x → x ε κ → ∃ x', x' ε D' ∧ c ε x' ∧ Ty e κ d x' a x a) ∧
  (∀ a, a ε D → ∀ S, (∀ p, p ε S → p ε B) → (∀ p, p ε S → ∀ x, Kp e κ d a p x → x ε c ∨ x = c) →
    ∃ t, t ε D' ∧ c ε t ∧ ∀ x, OnPair Uni.mem e t x ↔ ∃ p, p ε S ∧ Kp e κ d a p x) ∧
  ∃ g, g ε D' ∧ ∀ a, a ε D → ∀ p, p ε B → Up e κ d a p ∨ ∀ x, Kp e κ d a p x → x ε g ∨ x = g
/-- Each unbounded class has two members in `D'` whose rows agree on `K` up to `c`. -/
def Tw (e κ d B D c D' K : M) : Prop := ∀ a, a ε D → ∀ p, p ε B → Up e κ d a p → ∃ u v, (u ε D' ∧ v ε D') ∧ (Kp e κ d a p u ∧ Kp e κ d a p v) ∧ ¬u = v ∧
  ∀ k, k ε K → k ε c ∨ k = c → (OnPair Uni.mem e u k ↔ OnPair Uni.mem e v k)
theorem cl_gd : C7 (Gd (M := M)) := by show Cl _; unfold Gd; cl
theorem cl_tw (e κ d B : M) : C4 (Tw e κ d B) := by show Cl _; unfold Tw; cl

/-- **Reservation.** A finite set `C` can be fixed before the next sample. For any
finite `K` there is then a next sample in which two members of each unbounded class
agree on `K`, and its low members and their low answers are in `C`. -/
theorem Sys.plan {κ W : Od M} {d q b w : Om M} {e B S : M} (h : Sys κ W d q b w e B S) {P D : M} {n : Om M} (hP : ∀ x, x ε P → x ε D)
    (sm : Smp κ.1 W.1 D n.1) {c : M} (hc : c ε D) (top : ∀ x, x ε D → x ε c ∨ x = c) {n' : Om M} (ln : n < n') (lr : rm q b w n ≤ n')
    (num : ∀ t, t ε D → ∀ k : Om M, Rz e κ.1 d.1 P t k.1 → k < n') : ∃ C, Fi C ∧ ∀ K, Fi K → ∃ D', Smp κ.1 W.1 D' n'.1 ∧ (∀ x, x ε D → x ε D') ∧
      (∀ t, t ε D → ∀ z, Rz e κ.1 d.1 P t z → z ε D') ∧ Gd e κ.1 d.1 B D c D' ∧ Tw e κ.1 d.1 B D c D' K ∧
      (∀ x, x ε D' → x ε n'.1 ∨ x ε D ∨ (∃ t, t ε D ∧ Rz e κ.1 d.1 P t x) ∨ c ε x) ∧
      (∀ x, x ε D' → x ε c ∨ x = c → x ε C) ∧ ∀ t, t ε D' → Cw e κ.1 d.1 D c t C := by
  have hD := sm.1.2.2
  have WD := sm.1.2.1
  have sD := Sys.smp_sz sm
  have cκ := hD c hc
  let c' : Od M := ⟨c, κ.2.mem cκ⟩
  have cκ' : c' < κ := cκ
  have Wc : W ≤ c' := le_def.2 (top _ WD)
  -- the answers that do not depend on `K`
  obtain ⟨Q1, s1, h1⟩ := h.rz_all sD hD hP
  obtain ⟨QA, sA, hA⟩ := requests_sz (P := fun a Q => ∀ p, p ε B → (∃ x, c ε x ∧ Kp e κ.1 d.1 a p x) → ∃ x, (x ε Q ∧ c ε x ∧ x ε κ.1) ∧ Kp e κ.1 d.1 a p x) (by show Cl _; cl)
    (fun a _ _ l k p hp t => let ⟨x, a, b⟩ := k p hp t; ⟨x, ⟨l x a.1, a.2⟩, b⟩) sD (q := 1 * b) fun a _ =>
      requests_sz (P := fun p Q => (∃ x, c ε x ∧ Kp e κ.1 d.1 a p x) → ∃ x, (x ε Q ∧ c ε x ∧ x ε κ.1) ∧ Kp e κ.1 d.1 a p x) (by show Cl _; cl)
        (fun a _ _ l k t => let ⟨x, a, b⟩ := k t; ⟨x, ⟨l x a.1, a.2⟩, b⟩) h.reps.1 fun p _ => by
          by_cases k : ∃ x, c ε x ∧ Kp e κ.1 d.1 a p x
          · obtain ⟨x, l, k⟩ := k
            obtain ⟨Q, sQ, hQ⟩ := sz_one x
            exact ⟨Q, sQ, fun _ => ⟨x, ⟨(hQ x).2 rfl, l, (h.kp_dom k).1⟩, k⟩⟩
          · obtain ⟨Q, sQ, _⟩ := sz_one c
            exact ⟨Q, sQ, fun k' => absurd k' k⟩
  obtain ⟨QB, sB, hB⟩ := requests_sz (P := fun a Q => ∀ T, T ε S → (∀ p, p ε T → ∀ x, Kp e κ.1 d.1 a p x → x ε c ∨ x = c) →
      ∃ t, (t ε Q ∧ c ε t ∧ t ε κ.1) ∧ ∀ x, OnPair Uni.mem e t x ↔ ∃ p, p ε T ∧ Kp e κ.1 d.1 a p x) (by show Cl _; cl)
    (fun a _ _ l k p hp t => let ⟨x, a, b⟩ := k p hp t; ⟨x, ⟨l x a.1, a.2⟩, b⟩) sD (q := 1 * w) fun a ha =>
      requests_sz (P := fun T Q => (∀ p, p ε T → ∀ x, Kp e κ.1 d.1 a p x → x ε c ∨ x = c) →
      ∃ t, (t ε Q ∧ c ε t ∧ t ε κ.1) ∧ ∀ x, OnPair Uni.mem e t x ↔ ∃ p, p ε T ∧ Kp e κ.1 d.1 a p x) (by show Cl _; cl)
        (fun a _ _ l k t => let ⟨x, a, b⟩ := k t; ⟨x, ⟨l x a.1, a.2⟩, b⟩) h.pow.1 fun T hT => by
          by_cases k : ∀ p, p ε T → ∀ x, Kp e κ.1 d.1 a p x → x ε c ∨ x = c
          · obtain ⟨t, a1, a2, a3⟩ := h.union (a := ⟨a, κ.2.mem (hD a ha)⟩) (c := c') (hD a ha) cκ (Fi.sub ⟨_, b.2, h.reps.1⟩ T ((h.pow.2 T).1 hT)) k
            obtain ⟨Q, sQ, hQ⟩ := sz_one t.1
            exact ⟨Q, sQ, fun _ => ⟨t.1, ⟨(hQ _).2 rfl, a2, a1⟩, a3⟩⟩
          · obtain ⟨Q, sQ, _⟩ := sz_one c
            exact ⟨Q, sQ, fun k' => absurd k' k⟩
  obtain ⟨g, gκ, hg⟩ : ∃ g : Od M, g < κ ∧ ∀ a, a ε D → ∀ p, p ε B → Up e κ.1 d.1 a p ∨ ∀ x, Kp e κ.1 d.1 a p x → x ε g.1 ∨ x = g.1 := by
    have up : ∀ {a p} {β γ : Od M}, β ≤ γ → (Up e κ.1 d.1 a p ∨ ∀ x, Kp e κ.1 d.1 a p x → x ε β.1 ∨ x = β.1) →
        Up e κ.1 d.1 a p ∨ ∀ x, Kp e κ.1 d.1 a p x → x ε γ.1 ∨ x = γ.1 := fun {a p β γ} l => Or.imp id fun k x hx =>
      le_def.1 (le_trans (a := (⟨x, κ.2.mem (h.kp_dom hx).1⟩ : Od M)) (le_def.2 (k x hx)) l)
    refine h.fst.common (R := fun a g => ∀ p, p ε B → Up e κ.1 d.1 a p ∨ ∀ x, Kp e κ.1 d.1 a p x → x ε g ∨ x = g) (by show Cl _; cl)
      (fun a _ _ l k p hp => up l (k p hp)) sm.1.1.ctb fun a _ => ?_
    refine h.fst.common (R := fun p g => Up e κ.1 d.1 a p ∨ ∀ x, Kp e κ.1 d.1 a p x → x ε g ∨ x = g) (by show Cl _; cl)
      (fun p _ _ l k => up l k) (Fi.ctb ⟨_, b.2, h.reps.1⟩) fun p _ => ?_
    by_cases u : Up e κ.1 d.1 a p
    · exact ⟨c', cκ, .inl u⟩
    · unfold Up at u
      push Not at u
      obtain ⟨β, hβ, k⟩ := u
      refine ⟨⟨β, κ.2.mem hβ⟩, hβ, .inr fun x hx => ?_⟩
      have xκ := (h.kp_dom hx).1
      exact (tri (κ.2.mem xκ) (κ.2.mem hβ)).elim .inl fun r => r.elim .inr fun r => absurd hx (k x xκ r)
  obtain ⟨g', gg, gκ', _⟩ := h.fst.gt (max_lt gκ cκ')
  have hg' : ∀ {x}, x ε g.1 ∨ x = g.1 → x ε g'.1 ∨ x = g'.1 := fun {x} k => .inl (k.elim (fun k => g'.2.tr k ((le_max_left g c').trans_lt gg)) fun k => k ▸ (le_max_left g c').trans_lt gg)
  have cg : c ε g'.1 := (le_max_right g c').trans_lt gg
  obtain ⟨QC, sC, hC⟩ := sz_one g'.1
  obtain ⟨Q2', hQ2'⟩ := ex_un2 QA QB
  obtain ⟨Q2'', hQ2''⟩ := ex_un2 Q2' QC
  have s2'' := (sA.un sB hQ2').un sC hQ2''
  obtain ⟨Q2, hQ2⟩ := sep (P := fun x => c ε x ∧ x ε κ.1) (by show Cl _; cl) Q2''
  have s2 := s2''.sub (t := Q2) fun y hy => ((hQ2 y).1 hy).1
  obtain ⟨V, hV⟩ := ex_un2 Q1 Q2
  obtain ⟨Z', hZ'⟩ := ex_un2 n'.1 D
  obtain ⟨Z, hZ⟩ := ex_un2 Z' V
  have fZ : Fi Z := ((fi_num _ n'.2).un sm.1.1 Z' hZ').un (Fi.un ⟨_, Subtype.prop _, s1⟩ ⟨_, Subtype.prop _, s2⟩ V hV) Z hZ
  have Wκ := h.fst.om h.om
  have Zκ : ∀ x, x ε Z → x ε κ.1 := fun x hx => by
    rcases (hZ x).1 hx with k | k
    · exact ((hZ' x).1 k).elim (fun k => κ.2.tr ((h.om x).2 (num_mem _ n'.2 x k)) Wκ) (hD x)
    · exact ((hV x).1 k).elim (fun k => let ⟨_, _, r⟩ := (h1 x).1 k; Sys.rz_dom r) fun k => ((hQ2 x).1 k).2.2
  obtain ⟨C1, f1, k1⟩ := Fi.requests fZ (P := fun t C => Cw e κ.1 d.1 D c t C) (by show Cl _; cl) (fun t _ _ l k z a b => l z (k z a b)) fun t ht =>
    let ⟨Q, sQ, hQ⟩ := h.rz_sz sD hD (Zκ t ht); ⟨Q, ⟨_, Subtype.prop _, sQ⟩, fun z hz _ => (hQ z).2 hz⟩
  obtain ⟨C2, f2, k2⟩ := h.colors sD hD cκ
  obtain ⟨C', hC'⟩ := ex_un2 C1 C2
  obtain ⟨C, hCC⟩ := ex_un2 C' Z
  have cw1 : ∀ {t}, Cw e κ.1 d.1 D c t C1 → Cw e κ.1 d.1 D c t C := fun k z a b => (hCC z).2 (.inl ((hC' z).2 (.inl (k z a b))))
  have cw2 : ∀ {t}, Cw e κ.1 d.1 D c t C2 → Cw e κ.1 d.1 D c t C := fun k z a b => (hCC z).2 (.inl ((hC' z).2 (.inr (k z a b))))
  refine ⟨C, (f1.un f2 C' hC').un fZ C hCC, fun K fK => ?_⟩
  -- some class is unbounded, and its members with low answers in `C` fill up the sample
  obtain ⟨p0, hp0, up0⟩ := h.fst.fiber (X := fun _ => True) (R := fun x p => Kp e κ.1 d.1 c p x) (.const _) (by show Cl _; cl) (Fi.ctb ⟨_, b.2, h.reps.1⟩)
    (fun β hβ => let ⟨x, a, b, _⟩ := h.fst.gt hβ; ⟨x, b, a, trivial⟩) fun x hx _ => h.reps.2 x.1 c hx cκ
  have hY : Uni.C1 fun x => Cw e κ.1 d.1 D c x C := by show Cl _; cl
  have unb : ∀ β, β ε κ.1 → ∃ x, x ε κ.1 ∧ β ε x ∧ Cw e κ.1 d.1 D c x C := fun β hβ => by
    obtain ⟨x, a, b, _, k⟩ := k2 c hc p0 hp0 (fun β hβ => let ⟨x, a, b, c⟩ := up0 ⟨β, κ.2.mem hβ⟩ hβ; ⟨x.1, a, b, c.2⟩) β hβ
    exact ⟨x, a, b, cw2 k⟩
  -- twins that agree on `K`
  obtain ⟨F, fF, hF⟩ := fK.pow
  obtain ⟨Q3', s3', h3'⟩ := requests_sz (P := fun a Q => ∀ p, p ε B → Up e κ.1 d.1 a p → ∃ u v, ((u ε Q ∧ v ε Q) ∧ (c ε u ∧ Cw e κ.1 d.1 D c u C) ∧ c ε v ∧ Cw e κ.1 d.1 D c v C) ∧
      (Kp e κ.1 d.1 a p u ∧ Kp e κ.1 d.1 a p v) ∧ ¬u = v ∧ ∀ k, k ε K → (OnPair Uni.mem e u k ↔ OnPair Uni.mem e v k)) (by show Cl _; cl)
    (fun a _ _ l k p hp t => let ⟨u, v, a, b⟩ := k p hp t; ⟨u, v, ⟨⟨l u a.1.1, l v a.1.2⟩, a.2⟩, b⟩) sD (q := (1 + 1) * b) fun a ha =>
      requests_sz (P := fun p Q => Up e κ.1 d.1 a p → ∃ u v, ((u ε Q ∧ v ε Q) ∧ (c ε u ∧ Cw e κ.1 d.1 D c u C) ∧ c ε v ∧ Cw e κ.1 d.1 D c v C) ∧
          (Kp e κ.1 d.1 a p u ∧ Kp e κ.1 d.1 a p v) ∧ ¬u = v ∧ ∀ k, k ε K → (OnPair Uni.mem e u k ↔ OnPair Uni.mem e v k)) (by show Cl _; cl)
        (fun a _ _ l k t => let ⟨u, v, a, b⟩ := k t; ⟨u, v, ⟨⟨l u a.1.1, l v a.1.2⟩, a.2⟩, b⟩) h.reps.1 fun p hp => by
          by_cases up : Up e κ.1 d.1 a p
          · obtain ⟨y, _, ky⟩ := h.fst.fiber (X := fun x => Kp e κ.1 d.1 a p x ∧ Cw e κ.1 d.1 D c x C) (R := fun x y => ∀ k, k ε y ↔ k ε K ∧ OnPair Uni.mem e x k)
              (by show Cl _; cl) (by show Cl _; cl) fF.ctb (fun β hβ => let ⟨x, l1, l2, l3, l4⟩ := k2 a ha p hp up β.1 hβ; ⟨⟨x, κ.2.mem l1⟩, l1, l2, l3, cw2 l4⟩) fun x _ _ => by
                obtain ⟨y, hy⟩ := sep (P := fun k => OnPair Uni.mem e x.1 k) (by show Cl _; cl) K
                exact ⟨y, (hF y).2 fun k hk => ((hy k).1 hk).1, hy⟩
            obtain ⟨u, uκ, lu, ⟨ku, cu⟩, ru⟩ := ky c' cκ
            obtain ⟨v, vκ, lv, ⟨kv, cv⟩, rv⟩ := ky u uκ
            obtain ⟨Qu, su, hu⟩ := sz_one u.1
            obtain ⟨Qv, sv, hv⟩ := sz_one v.1
            obtain ⟨Q, hQ⟩ := ex_un2 Qu Qv
            refine ⟨Q, su.un sv hQ, fun _ => ⟨u.1, v.1, ⟨⟨(hQ _).2 (.inl ((hu _).2 rfl)), (hQ _).2 (.inr ((hv _).2 rfl))⟩, ⟨lu, cu⟩, lu.trans lv, cv⟩, ⟨ku, kv⟩,
              fun e => absurd lv (by rw [Subtype.ext e]; exact lt_irrefl _), fun k hk => ?_⟩⟩
            have := (ru k).symm.trans (rv k)
            tauto
          · obtain ⟨Q, sQ, _⟩ := sz_one c
            exact ⟨Q, sQ.mono le_self_add, fun k' => absurd k' up⟩
  obtain ⟨Q3, hQ3⟩ := sep (P := fun x => (c ε x ∧ x ε κ.1) ∧ Cw e κ.1 d.1 D c x C) (by show Cl _; cl) Q3'
  have s3 := s3'.sub (t := Q3) fun y hy => ((hQ3 y).1 hy).1
  obtain ⟨Q, hQ⟩ := ex_un2 V Q3
  have sQ := (s1.un s2 hV).un s3 hQ
  obtain ⟨X, hX⟩ := ex_un2 D Q
  have Q1c : ∀ x, x ε Q1 → x ε κ.1 := fun x k => let ⟨_, _, r⟩ := (h1 x).1 k; Sys.rz_dom r
  have big : ∀ {x}, c ε x → ¬Num Uni.mem x := fun {x} l k => absurd (show c' < W from (h.om _).2 (num_mem x k _ l)) (not_lt.2 Wc)
  obtain ⟨D', sm', sub, cs⟩ := h.make hY unb cκ' Wc (V := X) (sm.1.1.un ⟨_, Subtype.prop _, sQ⟩ X hX) (fun x hx => by
      rcases (hX x).1 hx with k | k
      · exact hD x k
      · rcases (hQ x).1 k with k | k
        · exact ((hV x).1 k).elim (Q1c x) fun k => ((hQ2 x).1 k).2.2
        · exact ((hQ3 x).1 k).2.1.2) ((hX _).2 (.inl WD)) (sD.un sQ hX) lr fun k hk => by
    rcases (hX _).1 hk with hk | hk
    · exact lt_trans (b := n) ((sm.2.1 k.1 k.2).1 hk) ln
    · rcases (hQ _).1 hk with hk | hk
      · rcases (hV _).1 hk with hk | hk
        · obtain ⟨t, ht, r⟩ := (h1 _).1 hk; exact num t ht k r
        · exact absurd k.2 (big ((hQ2 _).1 hk).2.1)
      · exact absurd k.2 (big ((hQ3 _).1 hk).2.1.1)
  have a0 : ∀ x, x ε D → x ε D' := fun x k => sub x ((hX x).2 (.inl k))
  have a1 : ∀ x, x ε Q1 → x ε D' := fun x k => sub x ((hX x).2 (.inr ((hQ x).2 (.inl ((hV x).2 (.inl k))))))
  have a2 : ∀ x, x ε Q2'' → c ε x → x ε κ.1 → x ε D' := fun x k l k' => sub x ((hX x).2 (.inr ((hQ x).2 (.inl ((hV x).2 (.inr ((hQ2 x).2 ⟨k, l, k'⟩)))))))
  have a3 : ∀ x, x ε Q3' → (c ε x ∧ x ε κ.1) ∧ Cw e κ.1 d.1 D c x C → x ε D' := fun x k l => sub x ((hX x).2 (.inr ((hQ x).2 (.inr ((hQ3 x).2 ⟨k, l⟩)))))
  have cases : ∀ x, x ε D' → x ε Z ∨ ((c ε x ∧ x ε κ.1) ∧ Cw e κ.1 d.1 D c x C) := fun x hx => by
    rcases cs x hx with k | k | k
    · exact .inl ((hZ x).2 (.inl ((hZ' x).2 (.inl k))))
    · rcases (hX x).1 k with k | k
      · exact .inl ((hZ x).2 (.inl ((hZ' x).2 (.inr k))))
      · exact ((hQ x).1 k).imp (fun k => (hZ x).2 (.inr k)) fun k => ((hQ3 x).1 k).2
    · exact .inr ⟨⟨k.1, sm'.1.2.2 x hx⟩, k.2⟩
  refine ⟨D', sm', a0, fun t ht z r => a1 z ((h1 z).2 ⟨t, ht, r⟩), ⟨fun a ha x l xκ => ?_, fun a ha T hT bd => ?_, g'.1, ?_, fun a ha p hp => ?_⟩,
    fun a ha p hp up => ?_, fun x hx => ?_, fun x hx l => ?_, fun t ht => ?_⟩
  · obtain ⟨p, hp, k⟩ := h.reps.2 x a xκ (hD a ha)
    obtain ⟨x', ⟨k1, k2, k3⟩, k4⟩ := hA a ha p hp ⟨x, l, k⟩
    exact ⟨x', a2 x' ((hQ2'' _).2 (.inl ((hQ2' _).2 (.inl k1)))) k2 k3, k2, Sys.kp_ty k4 k⟩
  · obtain ⟨t, ⟨k1, k2, k3⟩, k4⟩ := hB a ha T ((h.pow.2 T).2 hT) bd
    exact ⟨t, a2 t ((hQ2'' _).2 (.inl ((hQ2' _).2 (.inr k1)))) k2 k3, k2, k4⟩
  · exact a2 _ ((hQ2'' _).2 (.inr ((hC _).2 rfl))) cg gκ'
  · exact (hg a ha p hp).imp id fun k x hx => hg' (k x hx)
  · obtain ⟨u, v, ⟨⟨k1, k2⟩, ⟨k3, k4⟩, k5, k6⟩, k7, k8, k9⟩ := h3' a ha p hp up
    exact ⟨u, v, ⟨a3 u k1 ⟨⟨k3, (h.kp_dom k7.1).1⟩, k4⟩, a3 v k2 ⟨⟨k5, (h.kp_dom k7.2).1⟩, k6⟩⟩, k7, k8, fun k hk _ => k9 k hk⟩
  · refine (cs x hx).imp id fun k => ?_
    rcases k with k | k
    · refine ((hX x).1 k).imp id fun k => ?_
      rcases (hQ x).1 k with k | k
      · exact ((hV x).1 k).imp (h1 x).1 fun k => ((hQ2 x).1 k).2.1
      · exact .inr ((hQ3 x).1 k).2.1.1
    · exact .inr (.inr k.1)
  · rcases cases x hx with k | k
    · exact (hCC _).2 (.inr k)
    · exact absurd k.1.1 fun k => l.elim (axm.asymm k) fun e => irr _ (e ▸ k)
  · rcases cases t ht with k | k
    · exact cw1 (k1 t k)
    · exact k.2

end Samples.Uni
