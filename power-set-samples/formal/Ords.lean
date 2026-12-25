import Mathlib.Order.Lattice
import Universe

/-! Ordinals in a model of ZF without Power Set, for definable classes: least members, bounds,
the pigeonhole principle, closure points and recursion. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples.Uni
variable {M : Type u} [Uni M]

/-- Finitely many monotone requests in a directed family have one answer. -/
theorem fin_dir {ι : Type*} [Finite ι] {A : Type*} [Nonempty A] {le : A → A → Prop}
    (dir : ∀ a b, ∃ c, le a c ∧ le b c) {P : ι → A → Prop} (mono : ∀ i {a b}, le a b → P i a → P i b)
    (h : ∀ i, ∃ a, P i a) : ∃ a, ∀ i, P i a := by
  have fin : ∀ {m} {P : Fin m → A → Prop}, (∀ i {a b}, le a b → P i a → P i b) → (∀ i, ∃ a, P i a) →
      ∃ a, ∀ i, P i a := by
    intro m
    induction m with
    | zero => exact fun _ _ => ⟨Classical.arbitrary A, fun i => i.elim0⟩
    | succ m ih =>
      intro P mono h
      obtain ⟨a, ha⟩ := ih (P := fun i => P i.succ) (fun i => mono i.succ) fun i => h i.succ
      obtain ⟨b, hb⟩ := h 0
      obtain ⟨c, l, l'⟩ := dir a b
      exact ⟨c, Fin.cases (mono 0 l' hb) fun i => mono i.succ l (ha i)⟩
  obtain ⟨m, ⟨g⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨a, ha⟩ := fin (P := fun j => P (g.symm j)) (fun i => mono _) fun j => h _
  exact ⟨a, fun i => by simpa using ha (g i)⟩

/-- Transitive sets of transitive sets. -/
def IsOrd (x : M) : Prop := (∀ y, y ε x → ∀ z, z ε y → z ε x) ∧ ∀ y, y ε x → ∀ z, z ε y → ∀ w, w ε z → w ε y

theorem cl_ord : C1 (IsOrd (M := M)) := by show Cl _; unfold IsOrd; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of1 (P := IsOrd) cl_ord ?_) <;> vt)
macro_rules | `(tactic| cl_atom) => `(tactic|
  (with_reducible refine Cl.of3 (P := fun f x y => OnPair Uni.mem f x y) cl_pair ?_ ?_ ?_) <;> vt)

theorem IsOrd.mem {x y : M} (h : IsOrd x) (k : y ε x) : IsOrd y :=
  ⟨h.2 y k, fun z hz => h.2 z (h.1 y k z hz)⟩
theorem IsOrd.tr {x y z : M} (h : IsOrd x) (k : z ε y) (l : y ε x) : z ε x := h.1 y l z k

theorem tri {x y : M} (hx : IsOrd x) (hy : IsOrd y) : x ε y ∨ x = y ∨ y ε x := by
  suffices ∀ x : M, IsOrd x → ∀ y, IsOrd y → x ε y ∨ x = y ∨ y ε x from this x hx y hy
  refine mem_ind (by show Cl _; cl) fun x ih hx => ?_
  refine mem_ind (by show Cl _; cl) fun y ih' hy => ?_
  by_contra n
  push Not at n
  refine n.2.1 (ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
  · rcases ih z hz (hx.mem hz) y hy with h | rfl | h
    · exact h
    · exact absurd hz n.2.2
    · exact absurd (hx.tr h hz) n.2.2
  · rcases ih' z hz (hy.mem hz) with h | rfl | h
    · exact absurd (hy.tr h hz) n.1
    · exact absurd hz n.1
    · exact h

/-- The ordinals, ordered by membership. -/
abbrev Od (M : Type u) [Uni M] : Type u := {x : M // IsOrd x}

noncomputable instance : LinearOrder (Od M) where
  le x y := x.1 ε y.1 ∨ x = y
  lt x y := x.1 ε y.1
  le_refl _ := .inr rfl
  le_trans x y z := by
    rintro (h | rfl) (k | rfl)
    · exact .inl (z.2.tr h k)
    · exact .inl h
    · exact .inl k
    · exact .inr rfl
  lt_iff_le_not_ge x y := ⟨fun h => ⟨.inl h, fun k => k.elim (axm.asymm h) fun e => irr x.1 (by rw [e] at h; exact h)⟩,
    fun ⟨h, k⟩ => h.resolve_right fun e => k (.inr e.symm)⟩
  le_antisymm x y := by
    rintro (h | h) (k | k)
    · exact absurd k (axm.asymm h)
    · exact k.symm
    · exact h
    · exact h
  le_total x y := by
    rcases tri x.2 y.2 with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (Subtype.ext h))
    · exact .inr (.inl h)
  toDecidableLE := Classical.decRel _

theorem lt_def {x y : Od M} : x < y ↔ x.1 ε y.1 := Iff.rfl
theorem le_def {x y : Od M} : x ≤ y ↔ x.1 ε y.1 ∨ x.1 = y.1 := or_congr_right Subtype.ext_iff

theorem least {P : M → Prop} (h : C1 P) (e : ∃ x : Od M, P x.1) : ∃ m : Od M, P m.1 ∧ ∀ x : Od M, P x.1 → m ≤ x := by
  by_contra n
  push Not at n
  obtain ⟨x, hx⟩ := e
  refine mem_ind (P := fun x => IsOrd x → ¬P x) (by show Cl _; cl) (fun x ih hx p => ?_) x.1 x.2 hx
  obtain ⟨y, py, l⟩ := n ⟨x, hx⟩ p
  exact ih y.1 l y.2 py

theorem ord_succ {x y : M} (h : IsOrd x) (s : IsSucc Uni.mem x y) : IsOrd y := by
  refine ⟨fun z hz w hw => ?_, fun z hz => ?_⟩
  · rcases (s z).1 hz with k | rfl
    · exact (s w).2 (.inl (h.tr hw k))
    · exact (s w).2 (.inl hw)
  · rcases (s z).1 hz with k | rfl
    · exact h.2 z k
    · exact h.1
theorem exists_gt (x : Od M) : ∃ y : Od M, x < y ∧ ∀ z, z < y ↔ z ≤ x := by
  obtain ⟨y, s⟩ := axm.exists_succ x.1
  exact ⟨⟨y, ord_succ x.2 s⟩, (s x.1).2 (.inr rfl), fun z => (s z.1).trans le_def.symm⟩

theorem ord_union {a u : M} (h : ∀ x, x ε a → IsOrd x) (hu : ∀ x, x ε u ↔ ∃ y, y ε a ∧ x ε y) : IsOrd u := by
  refine ⟨fun y hy z hz => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, k⟩ := (hu y).1 hy
    exact (hu z).2 ⟨x, hx, (h x hx).tr hz k⟩
  · obtain ⟨x, hx, k⟩ := (hu y).1 hy
    exact (h x hx).2 y k

/-- Every set of ordinals is bounded. -/
theorem sup (a : M) : ∃ β : Od M, ∀ x : Od M, x.1 ε a → x < β := by
  obtain ⟨b, hb⟩ := sep cl_ord a
  obtain ⟨u, hu⟩ := ex_un b
  obtain ⟨β, _, h⟩ := exists_gt ⟨u, ord_union (fun x hx => ((hb x).1 hx).2) hu⟩
  refine ⟨β, fun x hx => (h x).2 ?_⟩
  by_contra n
  exact irr _ ((hu _).2 ⟨x.1, (hb _).2 ⟨hx, x.2⟩, not_le.1 n⟩)

theorem ord_bound {R : M → M → Prop} (h : C2 R) (a : M) (t : ∀ x, x ε a → ∃ y : Od M, R x y.1) :
    ∃ β : Od M, ∀ x, x ε a → ∃ y < β, R x y.1 := by
  obtain ⟨b, hb⟩ := coll (R := fun x y => IsOrd y ∧ R x y) (by show Cl _; cl) a
    fun x hx => let ⟨y, k⟩ := t x hx; ⟨y.1, y.2, k⟩
  obtain ⟨β, hβ⟩ := sup b
  exact ⟨β, fun x hx => let ⟨y, k, o, r⟩ := hb x hx; ⟨⟨y, o⟩, hβ ⟨y, o⟩ k, r⟩⟩

/-- Monotone requests indexed by a set have a common answer. -/
theorem ord_common {R : M → M → Prop} (h : C2 R) (mono : ∀ x {β γ : Od M}, β ≤ γ → R x β.1 → R x γ.1) (a : M)
    (t : ∀ x, x ε a → ∃ y : Od M, R x y.1) : ∃ β : Od M, ∀ x, x ε a → R x β.1 := by
  obtain ⟨β, hβ⟩ := ord_bound h a t
  exact ⟨β, fun x hx => let ⟨_, l, r⟩ := hβ x hx; mono x l.le r⟩

theorem ord_fin {ι : Type*} [Finite ι] {P : ι → Od M → Prop} (mono : ∀ i {β γ}, β ≤ γ → P i β → P i γ)
    (h : ∀ i, ∃ β, P i β) : ∃ β, ∀ i, P i β := by
  have : Nonempty (Od M) := let ⟨β, _⟩ := sup (Classical.choice (let ⟨z, _⟩ := ex_emp (M := M); ⟨z⟩)); ⟨β⟩
  exact fin_dir (le := (· ≤ ·)) (fun a b => ⟨max a b, le_max_left _ _, le_max_right _ _⟩) mono h

/-- An unbounded class of ordinals does not inject into a set. -/
theorem pigeon {X : M → Prop} {R : M → M → Prop} (hX : C1 X) (h : C2 R) (a : M) (unb : ∀ β : Od M, ∃ x, β < x ∧ X x.1)
    (t : ∀ x : Od M, X x.1 → ∃ y, y ε a ∧ R x.1 y) : ∃ x x' : Od M, ∃ y, x ≠ x' ∧ X x.1 ∧ X x'.1 ∧ R x.1 y ∧ R x'.1 y := by
  by_contra n
  push Not at n
  obtain ⟨z, _⟩ := unb (sup a).choose
  obtain ⟨β, hβ⟩ := ord_bound (R := fun y x => (∃ x, IsOrd x ∧ X x ∧ R x y) → X x ∧ R x y) (by show Cl _; cl) a fun y _ => by
    by_cases q : ∃ x, IsOrd x ∧ X x ∧ R x y
    · obtain ⟨x, o, k⟩ := q; exact ⟨⟨x, o⟩, fun _ => k⟩
    · exact ⟨z, fun k => absurd k q⟩
  obtain ⟨x, l, hx⟩ := unb β
  obtain ⟨y, hy, r⟩ := t x hx
  obtain ⟨x', l', k⟩ := hβ y hy
  obtain ⟨hx', r'⟩ := k ⟨x.1, x.2, hx, r⟩
  exact n x x' y (l'.trans l).ne' hx hx' r r'

/-- An unbounded class of ordinals divided by the members of a set has an
unbounded part. -/
theorem fiber {X : M → Prop} {R : M → M → Prop} (hX : C1 X) (h : C2 R) (a : M) (unb : ∀ β : Od M, ∃ x, β < x ∧ X x.1)
    (t : ∀ x : Od M, X x.1 → ∃ y, y ε a ∧ R x.1 y) : ∃ y, y ε a ∧ ∀ β : Od M, ∃ x, β < x ∧ X x.1 ∧ R x.1 y := by
  by_contra n
  push Not at n
  obtain ⟨β, hβ⟩ := ord_common (R := fun y β => ∀ x, IsOrd x → β ε x → X x → ¬R x y) (by show Cl _; cl)
    (fun y β γ l k x o hx => k x o (lt_of_le_of_lt l (show γ < ⟨x, o⟩ from hx))) a fun y hy =>
      let ⟨β, k⟩ := n y hy; ⟨β, fun x o => k ⟨x, o⟩⟩
  obtain ⟨x, l, hx⟩ := unb β
  obtain ⟨y, hy, r⟩ := t x hx
  exact hβ y hy x.1 x.2 l hx r

/-! ### Closure points -/

theorem cl_rec {G : M → M → Prop} (hG : C2 G) : C3 fun a n c : M => Rec Uni.mem G a n c := by
  show Cl fun e : Fin 3 → M => ∃ f, (∀ x y, OnPair Uni.mem f x y → (∀ y, ¬y ε x) → y = e 0) ∧
    (∀ x x' y', (∀ z, z ε x' ↔ z ε x ∨ z = x) → OnPair Uni.mem f x' y' → ∃ y, OnPair Uni.mem f x y ∧ G y y') ∧
    OnPair Uni.mem f (e 1) (e 2)
  cl

/-- A set containing `a` and closed under a definable function. -/
theorem iterate {G : M → M → Prop} (hG : C2 G) (t : ∀ x, ∃ y, G x y) (u : ∀ {x y z}, G x y → G x z → y = z) (a : M) :
    ∃ s, a ε s ∧ ∀ x, x ε s → ∃ y, y ε s ∧ G x y := by
  have dR := cl_rec hG
  obtain ⟨w, ⟨z, zw, hz⟩, hw⟩ := (axm (M := M)).infinity
  obtain ⟨b, hb⟩ := coll (R := fun n c => (∃ c, Rec Uni.mem G a n c) → Rec Uni.mem G a n c) (by show Cl _; cl) w
    fun n _ => by
      by_cases q : ∃ c, Rec Uni.mem G a n c
      · exact q.imp fun _ h _ => h
      · exact ⟨a, fun h => absurd h q⟩
  obtain ⟨w', hw'⟩ := sep (P := fun n => ∃ c, Rec Uni.mem G a n c ∧ ∀ c', Rec Uni.mem G a n c' → c' = c)
    (by show Cl _; cl) w
  have zero : z ε w' := (hw' z).2 ⟨zw, a, (axm.rec_zero hz).2 rfl, fun c' h => (axm.rec_zero hz).1 h⟩
  have succ : ∀ n n', n ε w' → IsSucc Uni.mem n n' → n' ε w' := fun n n' hn sn => by
    obtain ⟨nw, c, hc, uc⟩ := (hw' n).1 hn
    obtain ⟨m, mw, hm⟩ := hw n nw
    obtain rfl : m = n' := axm.succ_unique hm sn
    obtain ⟨c', hc'⟩ := t c
    refine (hw' m).2 ⟨mw, c', (axm.rec_succ sn).2 ⟨c, hc, hc'⟩, fun c'' h => ?_⟩
    obtain ⟨y, hy, g⟩ := (axm.rec_succ sn).1 h
    exact u (uc y hy ▸ g) hc'
  obtain ⟨s, hs⟩ := sep (P := fun c => ∃ n, n ε w' ∧ Rec Uni.mem G a n c) (by show Cl _; cl) b
  have inb : ∀ n, n ε w' → ∀ c, Rec Uni.mem G a n c → c ε s := fun n hn c hc => by
    obtain ⟨nw, c0, hc0, uc⟩ := (hw' n).1 hn
    obtain ⟨y, yb, hy⟩ := hb n nw
    have hy := hy ⟨c, hc⟩
    rw [uc c hc, ← uc y hy]; exact (hs y).2 ⟨yb, n, hn, hy⟩
  refine ⟨s, inb z zero a ((axm.rec_zero hz).2 rfl), fun x hx => ?_⟩
  obtain ⟨_, n, hn, hc⟩ := (hs x).1 hx
  obtain ⟨n', sn⟩ := axm.exists_succ n
  obtain ⟨y, g⟩ := t x
  exact ⟨y, inb n' (succ n n' hn sn) y ((axm.rec_succ sn).2 ⟨x, hc, g⟩), g⟩

/-- Closure points of a definable relation occur arbitrarily late. -/
theorem closure {B : M → M → Prop} (h : C2 B) (t : ∀ β : Od M, ∃ γ, β < γ ∧ B β.1 γ.1) (c : Od M) :
    ∃ δ, c < δ ∧ ∀ x < δ, ∃ β < δ, ∃ γ < δ, x < β ∧ B β.1 γ.1 := by
  let G β γ := (IsOrd β ∧ (IsOrd γ ∧ β ε γ ∧ B β γ) ∧ ∀ γ', IsOrd γ' → β ε γ' ∧ B β γ' → γ ε γ' ∨ γ = γ') ∨ (¬IsOrd β ∧ γ = β)
  have least' : ∀ β : Od M, ∃ γ : Od M, G β.1 γ.1 := fun β => by
    obtain ⟨γ, k, l⟩ := least (P := fun γ => β.1 ε γ ∧ B β.1 γ) (by show Cl _; cl) (t β)
    exact ⟨γ, .inl ⟨β.2, ⟨γ.2, k⟩, fun γ' o k' => le_def.1 (l ⟨γ', o⟩ k')⟩⟩
  obtain ⟨s, cs, hs⟩ := iterate (G := G) (by show Cl _; cl) (fun x => by
      by_cases o : IsOrd x
      · obtain ⟨γ, k⟩ := least' ⟨x, o⟩; exact ⟨γ.1, k⟩
      · exact ⟨x, .inr ⟨o, rfl⟩⟩) (by
    rintro x y z (⟨o, ⟨oy, hy⟩, ly⟩ | ⟨o, rfl⟩) (⟨o', ⟨oz, hz⟩, lz⟩ | ⟨o', rfl⟩)
    · exact congrArg Subtype.val (le_antisymm (a := (⟨y, oy⟩ : Od M)) (b := ⟨z, oz⟩)
        (le_def.2 (ly z oz hz)) (le_def.2 (lz y oy hy)))
    · exact absurd o o'
    · exact absurd o' o
    · rfl) c.1
  obtain ⟨s', hs'⟩ := sep cl_ord s
  obtain ⟨d, hd⟩ := ex_un s'
  have od : IsOrd d := ord_union (fun x hx => ((hs' x).1 hx).2) hd
  have up : ∀ β : Od M, β.1 ε s → ∃ γ : Od M, γ.1 ε s ∧ β < γ ∧ B β.1 γ.1 ∧ β.1 ε d := fun β hβ => by
    obtain ⟨γ, k, g⟩ := hs β.1 hβ
    rcases g with ⟨_, ⟨oγ, l, b⟩, _⟩ | ⟨o, _⟩
    · exact ⟨⟨γ, oγ⟩, k, l, b, (hd _).2 ⟨γ, (hs' _).2 ⟨k, oγ⟩, l⟩⟩
    · exact absurd β.2 o
  refine ⟨⟨d, od⟩, (up c cs).choose_spec.2.2.2, fun x hx => ?_⟩
  obtain ⟨y, hy, l⟩ := (hd x.1).1 hx
  obtain ⟨hy, oy⟩ := (hs' y).1 hy
  obtain ⟨γ, k, l', b, m⟩ := up ⟨y, oy⟩ hy
  exact ⟨⟨y, oy⟩, m, γ, (up γ k).choose_spec.2.2.2, l, b⟩

/-! ### Recursion -/

/-- **Recursion on ordinals.** A rule computing the row at `t` from the earlier
rows has a definable solution. -/
theorem recursion {Φ : (M → M → Prop) → M → M → Prop}
    (loc : ∀ {E E'} (t : Od M) x, (∀ s < t, ∀ x, E s.1 x ↔ E' s.1 x) → (Φ E t.1 x ↔ Φ E' t.1 x))
    (df : C3 fun e t x => Φ (OnPair Uni.mem e) t x) (low : ∀ {E t x}, Φ E t x → x ε t) :
    ∃ E : M → M → Prop, C2 E ∧ ∀ (t : Od M) x, E t.1 x ↔ Φ E t.1 x := by
  let Good e δ := ∀ t x, OnPair Uni.mem e t x ↔ t ε δ ∧ Φ (OnPair Uni.mem e) t x
  have dG : C2 Good := by show Cl _; cl
  -- approximations agree
  have uniq : ∀ {e e' : M} {δ δ' : Od M}, Good e δ.1 → Good e' δ'.1 → ∀ t : Od M, t < δ → t < δ' →
      ∀ x, OnPair Uni.mem e t.1 x ↔ OnPair Uni.mem e' t.1 x := by
    intro e e' δ δ' g g' t
    refine mem_ind (P := fun t => t ε δ.1 → t ε δ'.1 → ∀ x, OnPair Uni.mem e t x ↔ OnPair Uni.mem e' t x)
      (by show Cl _; cl) (fun t ih h h' x => ?_) t.1
    rw [g t x, g' t x, and_iff_right h, and_iff_right h']
    exact loc ⟨t, δ.2.mem h⟩ x fun s hs => ih s.1 hs (δ.2.tr hs h) (δ'.2.tr hs h')
  have same : ∀ {e e' : M} (δ : Od M), Good e δ.1 → Good e' δ.1 → ∀ x, Φ (OnPair Uni.mem e) δ.1 x ↔ Φ (OnPair Uni.mem e') δ.1 x :=
    fun δ g g' x => loc δ x fun s hs => uniq g g' s hs hs
  have step : ∀ {e e' : M} {s t : Od M}, s < t → Good e t.1 → Good e' s.1 → ∀ x, OnPair Uni.mem e s.1 x ↔ Φ (OnPair Uni.mem e') s.1 x := by
    intro e e' s t l g g' x
    refine (g s.1 x).trans ((and_iff_right (show s.1 ε t.1 from l)).trans ?_)
    exact loc s x fun r hr => uniq g g' r (hr.trans l) hr
  have all : ∀ δ : M, IsOrd δ → ∃ e, Good e δ := by
    refine mem_ind (by show Cl _; cl) fun δ ih hδ => ?_
    obtain ⟨e, he⟩ := ex_rel (R := fun t x => ∃ e, Good e t ∧ Φ (OnPair Uni.mem e) t x) (by show Cl _; cl) δ
    refine ⟨e, fun t x => (he t x).trans ?_⟩
    by_cases ht : t ε δ
    · obtain ⟨et, gt⟩ := ih t ht (hδ.mem ht)
      let t' : Od M := ⟨t, hδ.mem ht⟩
      have : Φ (OnPair Uni.mem e) t x ↔ Φ (OnPair Uni.mem et) t x := loc t' x fun s hs y => by
        obtain ⟨es, gs⟩ := ih s.1 (hδ.tr hs ht) s.2
        rw [step (t := t') hs gt gs, he]
        constructor
        · rintro ⟨_, e', g', k⟩; exact (same s g' gs y).1 k
        · exact fun k => ⟨⟨hδ.tr hs ht, hδ.tr (low k) (hδ.tr hs ht)⟩, es, gs, k⟩
      rw [this]
      constructor
      · rintro ⟨_, e', g', k⟩; exact ⟨ht, (same t' g' gt x).1 k⟩
      · rintro ⟨_, k⟩; exact ⟨⟨ht, hδ.tr (low k) ht⟩, et, gt, k⟩
    · exact ⟨fun k => absurd k.1.1 ht, fun k => absurd k.1 ht⟩
  refine ⟨fun t x => ∃ e, Good e t ∧ Φ (OnPair Uni.mem e) t x, by show Cl _; cl, fun t x => ?_⟩
  have val : ∀ (s : Od M) {e}, Good e s.1 → ∀ x, (∃ e, Good e s.1 ∧ Φ (OnPair Uni.mem e) s.1 x) ↔ Φ (OnPair Uni.mem e) s.1 x :=
    fun s e g x => ⟨fun ⟨e', g', k⟩ => (same s g' g x).1 k, fun k => ⟨e, g, k⟩⟩
  obtain ⟨e, g⟩ := all t.1 t.2
  refine (val t g x).trans ?_
  exact loc t x fun s hs y => by
    obtain ⟨es, gs⟩ := all s.1 s.2
    exact (step hs g gs y).trans (val s gs y).symm

end Samples.Uni
