import Mathlib.Basic.Finite.Sum
import Mathlib.Basic.Finite.Prod
import Mathlib.SetTheory.Cardinal.Finite
import FiniteSets

/-! Answers to the requests of a finite sample inside a model of ZF without Power
Set, with bounds on their number. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples.Uni
open Existence (T)
variable {M : Type u} [Uni M]

/-- One request for each member of a set of size `d`. -/
theorem requests_one {P : M → M → Prop} (hP : C2 P) (mono : ∀ a {Q Q'}, (∀ y, y ε Q → y ε Q') → P a Q → P a Q')
    {D : M} {q d : Om M} (hD : Sz D d.1) (ans : ∀ a, a ε D → ∃ Q, FO Q ∧ Sz Q q.1 ∧ P a Q) :
    ∃ Q, FO Q ∧ Sz Q (q * d).1 ∧ ∀ a, a ε D → P a Q := by
  have := Sz.ind (P := fun s n => (∀ y, y ε s → y ε D) → ∃ Q c, (FO Q ∧ IsMul Uni.mem q.1 n c ∧ Sz Q c) ∧ ∀ a, a ε s → P a Q)
    (by show Cl _; cl) (fun z n hz hn _ => ⟨z, z, ⟨⟨fi_zero hz, fun x hx => absurd hx (hz x)⟩, (axm.mul_zero hn).2 hz, .emp hz z⟩,
      fun a ha => absurd ha (hz a)⟩) (fun s n t n' hn ih sn k sub => ?_) d.1 d.2 D hD fun _ h => h
  · obtain ⟨Q, c, ⟨fQ, m, sz⟩, h⟩ := this
    exact ⟨Q, fQ, Om.mul_spec.1 m ▸ sz, h⟩
  · have st : ∀ y, y ε s → y ε t := fun y hy => k.elim (fun e => e ▸ hy) fun ⟨x, _, ht⟩ => (ht y).2 (.inl hy)
    obtain ⟨Q, c, ⟨fQ, m, sz⟩, h⟩ := ih fun y hy => sub y (st y hy)
    let l : Om M := ⟨n, hn⟩
    have e : c = (q * l).1 := Om.mul_spec.1 m
    have m' : IsMul Uni.mem q.1 n' (q * l + q).1 := (axm.mul_succ sn).2 ⟨c, m, e ▸ Om.add_spec.2 rfl⟩
    rcases k with rfl | ⟨x, hx, ht⟩
    · exact ⟨Q, _, ⟨fQ, m', Sz.mono (m := q * l) (e ▸ sz) le_self_add⟩, h⟩
    · obtain ⟨Q', fQ', sz', h'⟩ := ans x (sub x hx)
      obtain ⟨u, hu⟩ := ex_un2 Q Q'
      refine ⟨u, _, ⟨fQ.un fQ' hu, m', Sz.un (m := q * l) (e ▸ sz) sz' hu⟩, fun a ha => ?_⟩
      rcases (ht a).1 ha with ha | rfl
      · exact mono a (fun y hy => (hu y).2 (.inl hy)) (h a ha)
      · exact mono a (fun y hy => (hu y).2 (.inr hy)) h'

theorem requests_fin : ∀ {k : ℕ} {P : Fin k → M → Prop} (_ : ∀ i {Q Q'}, (∀ y, y ε Q → y ε Q') → P i Q → P i Q') {N : Om M}
    (_ : ∀ i, ∃ Q, FO Q ∧ Sz Q N.1 ∧ P i Q), ∃ Q, FO Q ∧ Sz Q ((k : Om M) * N).1 ∧ ∀ i, P i Q
  | 0, _, _, _, _ => by
    obtain ⟨z, hz⟩ := ex_emp (M := M)
    exact ⟨z, ⟨fi_zero hz, fun x hx => absurd hx (hz x)⟩, .emp hz _, fun i => i.elim0⟩
  | k+1, P, mono, N, ans => by
    obtain ⟨Q, fQ, sz, h⟩ := requests_fin (P := fun i => P i.succ) (fun i => mono i.succ) fun i => ans i.succ
    obtain ⟨Q', fQ', sz', h'⟩ := ans 0
    obtain ⟨u, hu⟩ := ex_un2 Q Q'
    refine ⟨u, fQ.un fQ' hu, ?_, Fin.cases (mono 0 (fun y hy => (hu y).2 (.inr hy)) h')
      fun i => mono i.succ (fun y hy => (hu y).2 (.inl hy)) (h i)⟩
    have := Sz.un sz sz' hu
    rwa [show ((k+1 : ℕ) : Om M) * N = (k : Om M) * N + N by push_cast; ring]

/-- **Finitely many kinds of requests** for pairs from two finite sets have an
answer of bounded size. -/
theorem requests {ι : Type*} [Finite ι] {P : ι → M → M → M → Prop} (hP : ∀ i, C3 (P i))
    (mono : ∀ i a c {Q Q'}, (∀ y, y ε Q → y ε Q') → P i a c Q → P i a c Q') {D D' : M} {q d d' : Om M} (hD : Sz D d.1) (hD' : Sz D' d'.1)
    (ans : ∀ i, ∀ a, a ε D → ∀ c, c ε D' → ∃ Q, FO Q ∧ Sz Q q.1 ∧ P i a c Q) :
    ∃ Q, FO Q ∧ Sz Q ((Nat.card ι : Om M) * (q * d' * d)).1 ∧ ∀ i, ∀ a, a ε D → ∀ c, c ε D' → P i a c Q := by
  obtain ⟨n, ⟨g⟩⟩ := Finite.exists_equiv_fin ι
  rw [show Nat.card ι = n by rw [Nat.card_congr g, Nat.card_fin]]
  obtain ⟨Q, fQ, sz, h⟩ := requests_fin (P := fun j Q => ∀ a, a ε D → ∀ c, c ε D' → P (g.symm j) a c Q)
    (fun j _ _ l h a ha c hc => mono _ a c l (h a ha c hc)) (N := q * d' * d) fun j => by
      have hi := hP (g.symm j)
      exact requests_one (P := fun a Q => ∀ c, c ε D' → P (g.symm j) a c Q) (by show Cl _; cl)
        (fun a _ _ l h c hc => mono _ a c l (h c hc)) hD fun a ha =>
          requests_one (P := fun c Q => P (g.symm j) a c Q) (by show Cl _; cl) (fun c _ _ l h => mono _ a c l h) hD' fun c hc =>
            ans _ a ha c hc
  exact ⟨Q, fQ, sz, fun i => by simpa using h (g i)⟩

/-- The same without sizes. -/
theorem requests_any {ι : Type*} [Finite ι] {P : ι → M → M → Prop} (hP : ∀ i, C2 (P i))
    (mono : ∀ i a {Q Q'}, (∀ y, y ε Q → y ε Q') → P i a Q → P i a Q') {D : M} (hD : FO D)
    (ans : ∀ i, ∀ a, a ε D → ∃ Q, FO Q ∧ P i a Q) : ∃ Q, FO Q ∧ ∀ i, ∀ a, a ε D → P i a Q := by
  have each : ∀ i, ∃ Q : {Q : M // FO Q}, ∀ a, a ε D → P i a Q.1 := fun i => by
    have hi := hP i
    have : ∃ Q, FO Q ∧ ∀ a, a ε D → P i a Q := by
      refine hD.1.ind (P := fun s => ∃ Q, FO Q ∧ ∀ a, a ε s → P i a Q) (by show Cl _; cl)
        (fun z hz => ⟨z, ⟨fi_zero hz, fun x hx => absurd hx (hz x)⟩, fun a ha => absurd ha (hz a)⟩) ?_
      rintro s t x ⟨Q, hQ, k⟩ hx ht
      obtain ⟨Q', hQ', k'⟩ := ans i x hx
      obtain ⟨u, hu⟩ := ex_un2 Q Q'
      refine ⟨u, hQ.un hQ' hu, fun a ha => ?_⟩
      rcases (ht a).1 ha with ha | rfl
      · exact mono i a (fun y hy => (hu y).2 (.inl hy)) (k a ha)
      · exact mono i a (fun y hy => (hu y).2 (.inr hy)) k'
    obtain ⟨Q, hQ, k⟩ := this
    exact ⟨⟨Q, hQ⟩, k⟩
  have : Nonempty {Q : M // FO Q} := ⟨⟨D, hD⟩⟩
  obtain ⟨Q, k⟩ := fin_dir (le := fun Q Q' : {Q : M // FO Q} => ∀ y, y ε Q.1 → y ε Q'.1) (fun a b => by
    obtain ⟨u, hu⟩ := ex_un2 a.1 b.1
    exact ⟨⟨u, a.2.un b.2 hu⟩, fun y hy => (hu y).2 (.inl hy), fun y hy => (hu y).2 (.inr hy)⟩)
    (P := fun i Q => ∀ a, a ε D → P i a Q.1) (fun i _ _ l h a ha => mono i a l (h a ha)) each
  exact ⟨Q.1, Q.2, k⟩

/-! ### Least witnesses -/

/-- The kinds of ordinary requests: middle labels on either side, and first members
of classes. -/
abbrev Kind (R : ℕ) := (T R × T R) ⊕ (T R × T R) ⊕ Set (T R)

variable (E : M → M → Prop) {R : ℕ}
def Meets : Kind R → M → M → M → Prop
  | .inl p, t, a, z => ty Uni.mem E IsOrd R t z = p.1 ∧ ty Uni.mem E IsOrd R z a = p.2
  | .inr (.inl p), t, a, z => ty Uni.mem E IsOrd R a z = p.1 ∧ ty Uni.mem E IsOrd R z t = p.2
  | .inr (.inr Θ), t, _, z => ty Uni.mem E IsOrd R z t ∈ Θ
/-- `z` is the least answer. -/
def Lst (i : Kind R) (t a z : M) : Prop := IsOrd z ∧ Meets E i t a z ∧ ∀ y, IsOrd y → Meets E i t a y → z ε y ∨ z = y
/-- `z` is an ordinary request of `t`, with the other label of a pair in `P`. -/
def Rq (R : ℕ) (P t z : M) : Prop := ∃ i : Kind R, ∃ a, a ε P ∧ Lst E i t a z

variable {E}
section
variable (hE : C2 E)
include hE
theorem cl_meets (i : Kind R) : C3 (Meets E i) := by
  have h : ∀ τ : T R, C2 fun x y => ty Uni.mem E IsOrd R x y = τ := fun τ => cl_tyO hE R {τ}
  rcases i with p | p | Θ
  · have a := h p.1; have b := h p.2
    show Cl fun e : Fin 3 → M => ty Uni.mem E IsOrd R (e 0) (e 2) = p.1 ∧ ty Uni.mem E IsOrd R (e 2) (e 1) = p.2
    exact .and (.of2 a (.var 0) (.var 2)) (.of2 b (.var 2) (.var 1))
  · have a := h p.1; have b := h p.2
    show Cl fun e : Fin 3 → M => ty Uni.mem E IsOrd R (e 1) (e 2) = p.1 ∧ ty Uni.mem E IsOrd R (e 2) (e 0) = p.2
    exact .and (.of2 a (.var 1) (.var 2)) (.of2 b (.var 2) (.var 0))
  · exact .of2 (cl_tyO hE R Θ) (.var 2) (.var 0)
theorem cl_lst (i : Kind R) : C3 (Lst E i) := by
  have := cl_meets hE i
  show Cl _; unfold Lst; cl
theorem cl_rq : C3 (Rq E R) := by
  have := Existence.T.finite R
  refine .fin_ex fun i => ?_
  have := cl_lst hE i
  cl
theorem exists_lst (i : Kind R) (t a : M) {z : M} (oz : IsOrd z) (h : Meets E i t a z) : ∃ m, Lst E i t a m := by
  have := cl_meets hE i
  obtain ⟨m, hm, l⟩ := least (P := fun z => Meets E i t a z) (by show Cl _; cl) ⟨⟨z, oz⟩, h⟩
  exact ⟨m.1, m.2, hm, fun y oy hy => le_def.1 (l ⟨y, oy⟩ hy)⟩
omit hE in
theorem Lst.unique {i : Kind R} {t a z z' : M} (h : Lst E i t a z) (h' : Lst E i t a z') : z = z' :=
  congrArg Subtype.val (le_antisymm (a := (⟨z, h.1⟩ : Od M)) (b := ⟨z', h'.1⟩) (le_def.2 (h.2.2 z' h'.1 h'.2.1))
    (le_def.2 (h'.2.2 z h.1 h.2.1)))

/-- The set of ordinary requests, and its size. -/
theorem ordinary {P D : M} {p d : Om M} (hP : Sz P p.1) (hD : Sz D d.1) :
    ∃ Q, FO Q ∧ Sz Q ((Nat.card (Kind R) : Om M) * (1 * p * d)).1 ∧ ∀ z, z ε Q ↔ ∃ t, t ε D ∧ Rq E R P t z := by
  have := Existence.T.finite R
  obtain ⟨Q, fQ, sz, h⟩ := requests (ι := Kind R) (q := 1) (P := fun i t a Q => ∀ z, Lst E i t a z → z ε Q) (fun i => by
      have := cl_lst hE i; show Cl _; cl) (fun _ _ _ _ _ l h z hz => l z (h z hz)) hD hP fun i t _ a _ => by
    by_cases q : ∃ z, Lst E i t a z
    · obtain ⟨z, hz⟩ := q
      obtain ⟨s, sz, k⟩ := sz_one z
      exact ⟨s, ⟨⟨_, Subtype.prop _, sz⟩, fun y hy => (k y).1 hy ▸ hz.1⟩, sz, fun y hy => (k y).2 (hy.unique hz)⟩
    · obtain ⟨z0, hz0⟩ := ex_emp (M := M)
      exact ⟨z0, ⟨fi_zero hz0, fun x hx => absurd hx (hz0 x)⟩, .emp hz0 _, fun z hz => absurd ⟨z, hz⟩ q⟩
  have := cl_rq (R := R) hE
  obtain ⟨Q', hQ'⟩ := sep (P := fun z => ∃ t, t ε D ∧ Rq E R P t z) (by show Cl _; cl) Q
  refine ⟨Q', fQ.sub fun y hy => ((hQ' y).1 hy).1, sz.sub fun y hy => ((hQ' y).1 hy).1, fun z => (hQ' z).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨t, ht, i, a, ha, hz⟩
  exact h i t ht a ha z hz
end

/-- An unbounded class of ordinals. -/
def Unb (X : M → Prop) : Prop := ∀ β, IsOrd β → ∃ x, IsOrd x ∧ β ε x ∧ X x
theorem Unb.iff {X : M → Prop} : Unb X ↔ ∀ β : Od M, ∃ x, β < x ∧ X x.1 :=
  ⟨fun h β => let ⟨x, o, l, k⟩ := h β.1 β.2; ⟨⟨x, o⟩, l, k⟩, fun h β o => let ⟨x, l, k⟩ := h ⟨β, o⟩; ⟨x.1, x.2, l, k⟩⟩

/-- Rows for the bounded classes of `D`, above `c`. -/
theorem rows (hE : C2 E) (late : ∀ (Θ : Set (T R)) (a c : Od M), (∀ x : Od M, tyO E R x a ∈ Θ → x ≤ c) →
      ∃ t : Od M, c < t ∧ ∀ x : Od M, E t.1 x.1 ↔ tyO E R x a ∈ Θ) {D : M} (fD : FO D) {d : Om M} (hD : Sz D d.1) (c : Od M) :
    ∃ Q, FO Q ∧ Sz Q ((Nat.card (Set (T R)) : Om M) * (1 * 1 * d)).1 ∧ (∀ x, x ε Q → c.1 ε x) ∧
      ∀ Θ : Set (T R), ∀ a, a ε D → ¬Unb (fun x => ty Uni.mem E IsOrd R x a ∈ Θ) →
        ∃ s, s ε Q ∧ ∀ x, IsOrd x → (E s x ↔ ty Uni.mem E IsOrd R x a ∈ Θ) := by
  have := Existence.T.finite R
  have ht : ∀ Θ : Set (T R), C2 fun x y => ty Uni.mem E IsOrd R x y ∈ Θ := cl_tyO hE R
  obtain ⟨C, szC, hC⟩ := sz_one c.1
  obtain ⟨Q, fQ, sz, h⟩ := requests (ι := Set (T R)) (q := 1) (P := fun Θ a c Q => ¬Unb (fun x => ty Uni.mem E IsOrd R x a ∈ Θ) →
      ∃ s, s ε Q ∧ c ε s ∧ ∀ x, IsOrd x → (E s x ↔ ty Uni.mem E IsOrd R x a ∈ Θ)) (fun Θ => by have := ht Θ; show Cl _; unfold Unb; cl)
    (fun _ _ _ _ _ l h k => let ⟨s, a, b⟩ := h k; ⟨s, l s a, b⟩) hD szC fun Θ a ha b hb => by
      by_cases q : Unb fun x => ty Uni.mem E IsOrd R x a ∈ Θ
      · obtain ⟨z0, hz0⟩ := ex_emp (M := M)
        exact ⟨z0, ⟨fi_zero hz0, fun x hx => absurd hx (hz0 x)⟩, .emp hz0 _, fun k => absurd q k⟩
      · obtain rfl := (hC b).1 hb
        have q' := q
        rw [Unb.iff] at q'
        push Not at q'
        obtain ⟨g, l⟩ := q'
        obtain ⟨s, ls, r⟩ := late Θ ⟨a, fD.2 a ha⟩ (max g c) fun x hx => (not_lt.1 fun k => l x k hx).trans (le_max_left _ _)
        obtain ⟨S, sz, k⟩ := sz_one s.1
        exact ⟨S, ⟨⟨_, Subtype.prop _, sz⟩, fun y hy => (k y).1 hy ▸ s.2⟩, sz, fun _ => ⟨s.1, (k _).2 rfl,
          (le_max_right _ _).trans_lt ls, fun x o => r ⟨x, o⟩⟩⟩
  obtain ⟨Q', hQ'⟩ := sep (P := fun x => c.1 ε x) (by show Cl _; cl) Q
  refine ⟨Q', fQ.sub fun y hy => ((hQ' y).1 hy).1, sz.sub fun y hy => ((hQ' y).1 hy).1, fun x hx => ((hQ' x).1 hx).2, fun Θ a ha n => ?_⟩
  obtain ⟨s, h1, h2, h3⟩ := h Θ a ha c.1 ((hC _).2 rfl) n
  exact ⟨s, (hQ' s).2 ⟨h1, h2⟩, h3⟩

/-- Two members of each unbounded class of `D`, above `c`, in `Y` and with the
same row on `K`. -/
theorem pairs (hE : C2 E) {Y : M → Prop} (hY : C1 Y) {K p : M} (cov : ∀ t : Od M, ∃ y, y ε p ∧ ∀ k, k ε y ↔ k ε K ∧ E t.1 k)
    {D : M} {d : Om M} (hD : Sz D d.1) (c : Od M)
    (unb : ∀ Θ : Set (T R), ∀ a, a ε D → Unb (fun x => ty Uni.mem E IsOrd R x a ∈ Θ) → Unb fun x => ty Uni.mem E IsOrd R x a ∈ Θ ∧ Y x) :
    ∃ Q, FO Q ∧ Sz Q ((Nat.card (Set (T R)) : Om M) * ((1 + 1) * 1 * d)).1 ∧ (∀ x, x ε Q → c.1 ε x ∧ Y x) ∧
      ∀ Θ : Set (T R), ∀ a, a ε D → Unb (fun x => ty Uni.mem E IsOrd R x a ∈ Θ) →
        ∃ u v, (u ε Q ∧ v ε Q) ∧ (ty Uni.mem E IsOrd R u a ∈ Θ ∧ ty Uni.mem E IsOrd R v a ∈ Θ) ∧ ¬u = v ∧ ∀ k, k ε K → (E u k ↔ E v k) := by
  have := Existence.T.finite R
  have ht : ∀ Θ : Set (T R), C2 fun x y => ty Uni.mem E IsOrd R x y ∈ Θ := cl_tyO hE R
  obtain ⟨C, szC, hC⟩ := sz_one c.1
  obtain ⟨Q, fQ, sz, h⟩ := requests (ι := Set (T R)) (q := 1 + 1) (P := fun Θ a c Q => Unb (fun x => ty Uni.mem E IsOrd R x a ∈ Θ) →
      ∃ u v, ((u ε Q ∧ c ε u ∧ Y u) ∧ (v ε Q ∧ c ε v ∧ Y v)) ∧ (ty Uni.mem E IsOrd R u a ∈ Θ ∧ ty Uni.mem E IsOrd R v a ∈ Θ) ∧ ¬u = v ∧
        ∀ k, k ε K → (E u k ↔ E v k)) (fun Θ => by have := ht Θ; show Cl _; unfold Unb; cl)
    (fun _ _ _ _ _ l h k => let ⟨u, v, ⟨a, b⟩, r⟩ := h k; ⟨u, v, ⟨⟨l u a.1, a.2⟩, l v b.1, b.2⟩, r⟩) hD szC fun Θ a ha b hb => by
      by_cases q : Unb fun x => ty Uni.mem E IsOrd R x a ∈ Θ
      · obtain rfl := (hC b).1 hb
        have := ht Θ
        obtain ⟨u, v, ⟨hu, hv⟩, ne, e, lu, lv⟩ := twins hE (X := fun x => ty Uni.mem E IsOrd R x a ∈ Θ ∧ Y x) (by show Cl _; cl) cov c
          (Unb.iff.1 (unb Θ a ha q))
        obtain ⟨S, szS, k⟩ := sz_one u.1
        obtain ⟨S', szS', k'⟩ := sz_one v.1
        obtain ⟨V, hV⟩ := ex_un2 S S'
        have sz := Sz.un szS szS' hV
        refine ⟨V, ⟨⟨_, Subtype.prop _, sz⟩, fun y hy => ((hV y).1 hy).elim (fun h => (k y).1 h ▸ u.2) fun h => (k' y).1 h ▸ v.2⟩, sz,
          fun _ => ⟨u.1, v.1, ⟨⟨(hV _).2 (.inl ((k _).2 rfl)), lu, hu.2⟩, (hV _).2 (.inr ((k' _).2 rfl)), lv, hv.2⟩, ⟨hu.1, hv.1⟩,
            fun e => ne (Subtype.ext e), e⟩⟩
      · obtain ⟨z0, hz0⟩ := ex_emp (M := M)
        exact ⟨z0, ⟨fi_zero hz0, fun x hx => absurd hx (hz0 x)⟩, .emp hz0 _, fun k => absurd k q⟩
  obtain ⟨Q', hQ'⟩ := sep (P := fun x => c.1 ε x ∧ Y x) (by show Cl _; cl) Q
  refine ⟨Q', fQ.sub fun y hy => ((hQ' y).1 hy).1, sz.sub fun y hy => ((hQ' y).1 hy).1, fun x hx => ((hQ' x).1 hx).2, fun Θ a ha n => ?_⟩
  obtain ⟨u, v, ⟨h1, h2⟩, h3⟩ := h Θ a ha c.1 ((hC _).2 rfl) n
  exact ⟨u, v, ⟨(hQ' u).2 h1, (hQ' v).2 h2⟩, h3⟩

/-! ### Answers as conditions on the order with rows -/

/-- Membership in a set, for ordinals. -/
abbrev In (D : M) (x : Od M) : Prop := x.1 ε D

theorem base_of (hE : C2 E) {P D D' : M} (ne : ∃ a, a ε P) {c : Od M} (top : ∀ x : Od M, In D x → x ≤ c)
    (h1 : ∀ t, t ε D → ∀ z, Rq E R P t z → z ε D') {Q : M} (hQ : ∀ x, x ε Q → x ε D' ∧ c.1 ε x ∧ IsOrd x)
    (h2 : ∀ Θ : Set (T R), ∀ a, a ε D → ¬Unb (fun x => ty Uni.mem E IsOrd R x a ∈ Θ) →
      ∃ s, s ε Q ∧ ∀ x, IsOrd x → (E s x ↔ ty Uni.mem E IsOrd R x a ∈ Θ)) :
    Base (fun x y : Od M => E x.1 y.1) R (In P) (In D) (In D') := by
  refine ⟨fun x y hx hy h z => ?_, fun a ha Θ ⟨x, hx⟩ => ?_, fun a c' ha hc Θ ⟨b, hb⟩ => ?_⟩ <;> simp only [typ_eq] at *
  · rcases h with h | h
    · obtain ⟨m, hm⟩ := exists_lst (R := R) hE (.inr (.inl (_, _))) y.1 x.1 z.2 ⟨rfl, rfl⟩
      exact ⟨⟨m, hm.1⟩, h1 y.1 hy m ⟨_, x.1, h, hm⟩, hm.2.1⟩
    · obtain ⟨m, hm⟩ := exists_lst (R := R) hE (.inl (_, _)) x.1 y.1 z.2 ⟨rfl, rfl⟩
      exact ⟨⟨m, hm.1⟩, h1 x.1 hx m ⟨_, y.1, h, hm⟩, hm.2.1⟩
  · obtain ⟨p, hp⟩ := ne
    obtain ⟨m, hm⟩ := exists_lst (R := R) hE (.inr (.inr Θ)) a.1 p x.2 hx
    exact ⟨⟨m, hm.1⟩, h1 a.1 ha m ⟨_, p, hp, hm⟩, hm.2.1, fun y hy => le_def.2 (hm.2.2 y.1 y.2 hy)⟩
  · obtain ⟨s, hs, r⟩ := h2 Θ a.1 ha fun u => by
      obtain ⟨x, l, k⟩ := Unb.iff.1 u b
      exact absurd (hb x k) (not_le.2 l)
    obtain ⟨k1, k2, k3⟩ := hQ s hs
    exact ⟨⟨s, k3⟩, k1, (top c' hc).trans_lt k2, fun x => r x.1 x.2⟩

theorem twin_of {D D' K : M} {c : Od M} (top : ∀ x : Od M, In D x → x ≤ c) {Q : M} (hQ : ∀ x, x ε Q → x ε D' ∧ c.1 ε x ∧ IsOrd x)
    (h : ∀ Θ : Set (T R), ∀ a, a ε D → Unb (fun x => ty Uni.mem E IsOrd R x a ∈ Θ) →
        ∃ u v, (u ε Q ∧ v ε Q) ∧ (ty Uni.mem E IsOrd R u a ∈ Θ ∧ ty Uni.mem E IsOrd R v a ∈ Θ) ∧ ¬u = v ∧ ∀ k, k ε K → (E u k ↔ E v k)) :
    Twin (fun x y : Od M => E x.1 y.1) R (In D) (In D') (In K) := by
  intro a c' ha hc Θ hb
  simp only [typ_eq] at *
  obtain ⟨u, v, ⟨hu, hv⟩, m, ne, r⟩ := h Θ a.1 ha (Unb.iff.2 hb)
  exact ⟨⟨u, (hQ u hu).2.2⟩, ⟨v, (hQ v hv).2.2⟩, ⟨(hQ u hu).1, (hQ v hv).1⟩, m, fun e => ne (congrArg Subtype.val e),
    ⟨(top c' hc).trans_lt (hQ u hu).2.1, (top c' hc).trans_lt (hQ v hv).2.1⟩, fun k hk _ => r k.1 hk⟩

end Samples.Uni
