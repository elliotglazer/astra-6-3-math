import OmegaModel
import Shadow

/-! Finite sets of ordinals inside a model of ZFC. They have increasing
enumerations by natural numbers of the model, and the requests of a finite
sample have a finite set of answers. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples.Uni
open Existence (T)
variable {M : Type u} [Uni M]

/-- `s` has at most `n` members, by a set of pairs numbering them. -/
def Sz (s n : M) : Prop := ∃ e, (∀ k x, OnPair Uni.mem e k x → k ε n) ∧
  ∀ x, x ε s → ∃ k, OnPair Uni.mem e k x ∧ ∀ y, OnPair Uni.mem e k y → y = x
theorem cl_sz : C2 (Sz (M := M)) := by show Cl _; unfold Sz; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of2 (P := Sz) cl_sz ?_ ?_) <;> vt)

theorem Sz.sub {s t n : M} : Sz s n → (∀ y, y ε t → y ε s) → Sz t n := fun ⟨e, a, b⟩ h => ⟨e, a, fun x hx => b x (h x hx)⟩
theorem Sz.mono {s : M} {m n : Om M} (h : Sz s m.1) (l : m ≤ n) : Sz s n.1 :=
  let ⟨e, a, b⟩ := h
  ⟨e, fun k x hk => let k' : Om M := ⟨k, num_mem _ m.2 k (a k x hk)⟩; lt_of_lt_of_le (a := k') (a k x hk) l, b⟩
theorem Sz.emp {z : M} (hz : IsZero Uni.mem z) (n : M) : Sz z n := by
  exact ⟨z, fun k x ⟨p, _, h⟩ => absurd h (hz p), fun x hx => absurd hx (hz x)⟩
theorem Sz.zero {s z : M} (hz : IsZero Uni.mem z) : Sz s z → ∀ x, ¬x ε s := fun ⟨_, a, b⟩ x hx =>
  let ⟨k, h, _⟩ := b x hx; hz k (a k x h)
theorem Sz.ins {s t x n n' : M} (h : Sz s n) (sn : IsSucc Uni.mem n n') (ht : ∀ y, y ε t ↔ y ε s ∨ y = x) : Sz t n' := by
  obtain ⟨e, a, b⟩ := h
  obtain ⟨f, hf⟩ := axm.insert_pair e n x
  refine ⟨f, fun k y hk => (sn k).2 (((hf k y).1 hk).imp (a k y) fun h => h.1), fun y hy => ?_⟩
  rcases (ht y).1 hy with hy | rfl
  · obtain ⟨k, hk, u⟩ := b y hy
    refine ⟨k, (hf _ _).2 (.inl hk), fun z hz => ((hf _ _).1 hz).elim (u z) fun h => ?_⟩
    exact absurd (h.1 ▸ a k y hk) (irr n)
  · refine ⟨n, (hf _ _).2 (.inr ⟨rfl, rfl⟩), fun z hz => ((hf _ _).1 hz).elim (fun h => absurd (a n z h) (irr n)) fun h => h.2⟩
/-- One member can be removed from the numbering. -/
theorem Sz.dec {t n n' : M} (h : Sz t n') (sn : IsSucc Uni.mem n n') :
    ∃ s, Sz s n ∧ (s = t ∨ ∃ x, x ε t ∧ ∀ y, y ε t ↔ y ε s ∨ y = x) := by
  obtain ⟨e, a, b⟩ := h
  obtain ⟨f, hf⟩ := sep (P := fun p => ∃ k y, (∀ u, u ε p ↔ (∀ v, v ε u ↔ v = k) ∨ ∀ v, v ε u ↔ v = k ∨ v = y) ∧ k ε n) (by show Cl _; cl) e
  have hf : ∀ k y, OnPair Uni.mem f k y ↔ OnPair Uni.mem e k y ∧ k ε n := fun k y => by
    constructor
    · rintro ⟨p, hp, h⟩
      obtain ⟨h1, k', y', hp', h2⟩ := (hf p).1 h
      obtain ⟨rfl, rfl⟩ := axm.pair_inj hp hp'
      exact ⟨⟨p, hp, h1⟩, h2⟩
    · rintro ⟨⟨p, hp, h1⟩, h2⟩; exact ⟨p, hp, (hf p).2 ⟨h1, k, y, hp, h2⟩⟩
  have low : ∀ {k y}, OnPair Uni.mem e k y → k ≠ n → k ε n := fun h ne => ((sn _).1 (a _ _ h)).resolve_right ne
  by_cases q : ∃ x, x ε t ∧ OnPair Uni.mem e n x
  · obtain ⟨x, hx, hn⟩ := q
    obtain ⟨s, hs⟩ := sep (P := fun y => ¬y = x) (by show Cl _; cl) t
    refine ⟨s, ⟨f, fun k y h => ((hf k y).1 h).2, fun y hy => ?_⟩, .inr ⟨x, hx, fun y => ?_⟩⟩
    · obtain ⟨ty, ne⟩ := (hs y).1 hy
      obtain ⟨k, hk, u⟩ := b y ty
      exact ⟨k, (hf _ _).2 ⟨hk, low hk fun e => ne (u x (e ▸ hn)).symm⟩, fun z hz => u z ((hf _ _).1 hz).1⟩
    · rw [hs]
      exact ⟨fun h => (Classical.em (y = x)).elim .inr fun n => .inl ⟨h, n⟩, fun h => h.elim (fun h => h.1) fun h => h ▸ hx⟩
  · refine ⟨t, ⟨f, fun k y h => ((hf k y).1 h).2, fun y hy => ?_⟩, .inl rfl⟩
    obtain ⟨k, hk, u⟩ := b y hy
    exact ⟨k, (hf _ _).2 ⟨hk, low hk fun e => q ⟨y, hy, e ▸ hk⟩⟩, fun z hz => u z ((hf _ _).1 hz).1⟩

/-- Without one of its members a set is smaller. -/
theorem Sz.erase {n : M} (hn : Num Uni.mem n) {n' V x T : M} (h : Sz V n') (sn : IsSucc Uni.mem n n') (hx : x ε V)
    (hT : ∀ y, y ε T → y ε V ∧ ¬y = x) : Sz T n := by
  refine num_ind (P := fun n => ∀ n', IsSucc Uni.mem n n' → ∀ V, Sz V n' → ∀ x, x ε V → ∀ T, (∀ y, y ε T → y ε V ∧ ¬y = x) → Sz T n)
    (by show Cl _; cl) (fun z hz n' sn V h x hx T hT => ?_) (fun k n _ ih sk n' sn V h x hx T hT => ?_) n hn n' sn V h x hx T hT
  · obtain ⟨s, h1, rfl | ⟨y, _, hy⟩⟩ := h.dec sn
    · exact h1.sub fun y hy => (hT y hy).1
    · rcases (hy x).1 hx with k | rfl
      · exact absurd k (Sz.zero hz h1 x)
      · exact h1.sub fun u hu => ((hy u).1 (hT u hu).1).resolve_right (hT u hu).2
  · obtain ⟨s, h1, rfl | ⟨y, _, hy⟩⟩ := h.dec sn
    · exact h1.sub fun y hy => (hT y hy).1
    · rcases (hy x).1 hx with hs | rfl
      · obtain ⟨S, hS⟩ := sep (P := fun u => ¬u = x) (by show Cl _; cl) s
        obtain ⟨S', hS'⟩ := ex_ins S y
        refine ((ih n sk s h1 x hs S fun u hu => (hS u).1 hu).ins sk hS').sub fun u hu => (hS' u).2 ?_
        exact ((hy u).1 (hT u hu).1).imp (fun h => (hS u).2 ⟨h, (hT u hu).2⟩) id
      · exact h1.sub fun u hu => ((hy u).1 (hT u hu).1).resolve_right (hT u hu).2

/-- Induction on the number of members. -/
theorem Sz.ind {P : M → M → Prop} (hP : C2 P) (h0 : ∀ z n, IsZero Uni.mem z → IsZero Uni.mem n → P z n)
    (hs : ∀ s n t n', Num Uni.mem n → P s n → IsSucc Uni.mem n n' → (s = t ∨ ∃ x, x ε t ∧ ∀ y, y ε t ↔ y ε s ∨ y = x) → P t n') :
    ∀ n, Num Uni.mem n → ∀ s, Sz s n → P s n := by
  refine num_ind (by show Cl _; cl) (fun z hz s h => ?_) fun n n' hn ih sn t h => ?_
  · exact h0 s z (Sz.zero hz h) hz
  · obtain ⟨s, h, k⟩ := h.dec sn; exact hs s n t n' hn (ih s h) sn k

/-- Finite sets. -/
def Fi (U : M) : Prop := ∃ n, Num Uni.mem n ∧ Sz U n
theorem cl_fi : C1 (Fi (M := M)) := by show Cl _; unfold Fi; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of1 (P := Fi) cl_fi ?_) <;> vt)

theorem Fi.ind {U : M} (h : Fi U) {P : M → Prop} (hP : C1 P) (h0 : ∀ z, IsZero Uni.mem z → P z)
    (hs : ∀ s t x, P s → x ε U → (∀ y, y ε t ↔ y ε s ∨ y = x) → P t) : P U := by
  obtain ⟨n, hn, h⟩ := h
  refine Sz.ind (P := fun s _ => (∀ y, y ε s → y ε U) → P s) (by show Cl _; cl) (fun z _ hz _ _ => h0 z hz) ?_ n hn U h fun _ h => h
  rintro s _ t _ _ ih _ (rfl | ⟨x, hx, ht⟩) sub
  · exact ih sub
  · exact hs s t x (ih fun y hy => sub y ((ht y).2 (.inl hy))) (sub x hx) ht
theorem fi_zero {z : M} (h : IsZero Uni.mem z) : Fi z := ⟨z, num_zero h, .emp h z⟩
theorem Fi.ins {s t x : M} (h : Fi s) (ht : ∀ y, y ε t ↔ y ε s ∨ y = x) : Fi t :=
  let ⟨n, hn, h⟩ := h
  let ⟨n', sn⟩ := axm.exists_succ n
  ⟨n', num_succ hn sn, h.ins sn ht⟩
theorem Fi.sub {s : M} (h : Fi s) (t : M) (k : ∀ y, y ε t → y ε s) : Fi t := let ⟨n, hn, h⟩ := h; ⟨n, hn, h.sub k⟩

/-- The size of a union. -/
theorem Sz.un {a b u : M} {m n : Om M} (ha : Sz a m.1) (hb : Sz b n.1) (hu : ∀ y, y ε u ↔ y ε a ∨ y ε b) : Sz u (m + n).1 := by
  refine Sz.ind (P := fun b n => ∃ c, IsAdd Uni.mem m.1 n c ∧ ∀ u, (∀ y, y ε u ↔ y ε a ∨ y ε b) → Sz u c) (by show Cl _; cl)
    (fun z n hz hn => ⟨m.1, (axm.add_zero hn).2 rfl, fun u hu => ha.sub fun y hy => ((hu y).1 hy).resolve_right (hz y)⟩) ?_
    n.1 n.2 b hb |>.elim fun c h => Om.add_spec.1 h.1 ▸ h.2 u hu
  rintro s n t n' _ ⟨c, hc, h⟩ sn k
  obtain ⟨c', sc⟩ := axm.exists_succ c
  refine ⟨c', (axm.add_succ sn).2 ⟨c, hc, sc⟩, fun u hu => ?_⟩
  obtain ⟨v, hv⟩ := ex_un2 a s
  rcases k with rfl | ⟨x, _, ht⟩
  · have := (h v hv).ins (x := u) (t := (ex_ins v u).choose) sc (ex_ins v u).choose_spec
    exact this.sub fun y hy => ((ex_ins v u).choose_spec y).2 (.inl ((hv y).2 ((hu y).1 hy)))
  · exact (h v hv).ins (x := x) sc fun y => by rw [hu, ht, hv]; tauto
theorem Fi.un {a b : M} : Fi a → Fi b → ∀ u, (∀ y, y ε u ↔ y ε a ∨ y ε b) → Fi u := fun ⟨m, hm, ha⟩ ⟨n, hn, hb⟩ _ hu =>
  ⟨_, (_ : Om M).2, Sz.un (m := ⟨m, hm⟩) (n := ⟨n, hn⟩) ha hb hu⟩
theorem sz_num : ∀ x : M, Num Uni.mem x → Sz x x := num_ind (P := fun x => Sz x x) (by show Cl _; cl) (fun z h => .emp h z) fun _ _ _ h s => h.ins s s
theorem fi_num (x : M) (h : Num Uni.mem x) : Fi x := ⟨x, h, sz_num x h⟩
theorem sz_one (x : M) : ∃ s, Sz s (1 : Om M).1 ∧ ∀ y, y ε s ↔ y = x := by
  obtain ⟨z, hz⟩ := ex_emp (M := M)
  obtain ⟨s, hs⟩ := ex_ins z x
  exact ⟨s, (Sz.emp hz (0 : Om M).1).ins (Om.succ_spec 0) hs, fun y => (hs y).trans (or_iff_right (hz y))⟩
theorem fi_one (x : M) : ∃ s, Fi s ∧ ∀ y, y ε s ↔ y = x := let ⟨s, h, k⟩ := sz_one x; ⟨s, ⟨_, Subtype.prop _, h⟩, k⟩

/-- The finite subsets of a set are members of one set. -/
theorem ex_fpow {W : M} (hW : ∀ x, x ε W ↔ Num Uni.mem x) (a : M) : ∃ p, ∀ s, Fi s → (∀ y, y ε s → y ε a) → s ε p := by
  have each : ∀ n : M, Num Uni.mem n → ∃ p, ∀ s, Sz s n → (∀ y, y ε s → y ε a) → s ε p := by
    refine num_ind (by show Cl _; cl) (fun z hz => ?_) fun n n' _ ⟨p, hp⟩ sn => ?_
    · obtain ⟨q, _, hq⟩ := fi_one z
      exact ⟨q, fun s h _ => (hq s).2 (axm.zero_unique (Sz.zero hz h) hz)⟩
    · obtain ⟨q, hq⟩ := coll (R := fun s q => ∀ x, x ε a → ∀ t, (∀ y, y ε t ↔ y ε s ∨ y = x) → t ε q) (by show Cl _; cl) p fun s _ => by
        obtain ⟨q, hq⟩ := coll (R := fun x t => ∀ y, y ε t ↔ y ε s ∨ y = x) (by show Cl _; cl) a fun x _ => ex_ins s x
        exact ⟨q, fun x hx t ht => by
          obtain ⟨t', h, k⟩ := hq x hx
          obtain rfl : t = t' := ext fun y => (ht y).trans (k y).symm
          exact h⟩
      obtain ⟨u, hu⟩ := ex_un q
      obtain ⟨v, hv⟩ := ex_un2 u p
      refine ⟨v, fun t h k => (hv t).2 ?_⟩
      obtain ⟨s, h', rfl | ⟨x, hx, ht⟩⟩ := h.dec sn
      · exact .inr (hp _ h' k)
      · obtain ⟨r, h1, h2⟩ := hq s (hp s h' fun y hy => k y ((ht y).2 (.inl hy)))
        exact .inl ((hu t).2 ⟨r, h1, h2 x (k x hx) t ht⟩)
  obtain ⟨q, hq⟩ := coll (R := fun n p => ∀ s, Sz s n → (∀ y, y ε s → y ε a) → s ε p) (by show Cl _; cl) W fun n hn => each n ((hW n).1 hn)
  obtain ⟨u, hu⟩ := ex_un q
  exact ⟨u, fun s ⟨n, hn, h⟩ k => let ⟨p, h1, h2⟩ := hq n ((hW n).2 hn); (hu s).2 ⟨p, h1, h2 s h k⟩⟩

/-- Finite sets of numbers are bounded. -/
theorem Fi.bound {s : M} (h : Fi s) : ∃ b : Om M, ∀ k : Om M, k.1 ε s → k < b := by
  have : ∃ b, Num Uni.mem b ∧ ∀ k, Num Uni.mem k → k ε s → k ε b := by
    refine h.ind (P := fun s => ∃ b, Num Uni.mem b ∧ ∀ k, Num Uni.mem k → k ε s → k ε b) (by show Cl _; cl)
      (fun z hz => ⟨z, num_zero hz, fun k _ hk => absurd hk (hz k)⟩) ?_
    rintro s t x ⟨b, hb, k⟩ _ ht
    by_cases hx : Num Uni.mem x
    · let b' : Om M := ⟨b, hb⟩
      let x' : Om M := ⟨x, hx⟩
      refine ⟨(max b' x'.succ).1, (max b' x'.succ).2, fun y ny hy => ?_⟩
      let y' : Om M := ⟨y, ny⟩
      show y' < max b' x'.succ
      rcases (ht y).1 hy with hy | rfl
      · exact lt_of_lt_of_le (show y' < b' from k y ny hy) (le_max_left _ _)
      · exact lt_of_lt_of_le (show y' < x'.succ from (Om.succ_spec x' y).2 (.inr rfl)) (le_max_right _ _)
    · exact ⟨b, hb, fun y ny hy => ((ht y).1 hy).elim (k y ny) fun e => absurd (e ▸ ny) hx⟩
  obtain ⟨b, hb, k⟩ := this
  exact ⟨⟨b, hb⟩, fun y hy => k y.1 y.2 hy⟩

/-- Finite sets of ordinals. -/
def FO (Q : M) : Prop := Fi Q ∧ ∀ x, x ε Q → IsOrd x
theorem cl_FO : C1 (FO (M := M)) := by show Cl _; unfold FO; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of1 (P := FO) cl_FO ?_) <;> vt)

theorem FO.max {s : M} (h : FO s) (ne : ∃ x, x ε s) : ∃ m : Od M, m.1 ε s ∧ ∀ x : Od M, x.1 ε s → x ≤ m := by
  have := h.1.ind (P := fun s => (∀ x, x ε s → IsOrd x) → (∃ x, x ε s) → ∃ m, (IsOrd m ∧ m ε s) ∧ ∀ x, IsOrd x → x ε s → x ε m ∨ x = m)
    (by show Cl _; cl) (fun z hz _ ⟨x, hx⟩ => absurd hx (hz x)) (by
      rintro s t x ih _ ht ot _
      have ox := ot x ((ht x).2 (.inr rfl))
      by_cases ne : ∃ y, y ε s
      · obtain ⟨m, ⟨om, hm⟩, l⟩ := ih (fun y hy => ot y ((ht y).2 (.inl hy))) ne
        rcases le_total (⟨x, ox⟩ : Od M) ⟨m, om⟩ with k | k
        · exact ⟨m, ⟨om, (ht m).2 (.inl hm)⟩, fun y oy hy => ((ht y).1 hy).elim (l y oy) fun e => e ▸ le_def.1 k⟩
        · refine ⟨x, ⟨ox, (ht x).2 (.inr rfl)⟩, fun y oy hy => ((ht y).1 hy).elim (fun hy => ?_) .inr⟩
          exact le_def.1 (le_trans (le_def.2 (l y oy hy) : (⟨y, oy⟩ : Od M) ≤ ⟨m, om⟩) k)
      · exact ⟨x, ⟨ox, (ht x).2 (.inr rfl)⟩, fun y _ hy => ((ht y).1 hy).elim (fun hy => absurd ⟨y, hy⟩ ne) .inr⟩) h.2 ne
  obtain ⟨m, ⟨om, hm⟩, l⟩ := this
  exact ⟨⟨m, om⟩, hm, fun x hx => le_def.2 (l x.1 x.2 hx)⟩
theorem FO.un {a b u : M} (ha : FO a) (hb : FO b) (hu : ∀ y, y ε u ↔ y ε a ∨ y ε b) : FO u :=
  ⟨ha.1.un hb.1 u hu, fun x hx => ((hu x).1 hx).elim (ha.2 x) (hb.2 x)⟩
theorem FO.sub {s t : M} (h : FO s) (k : ∀ y, y ε t → y ε s) : FO t := ⟨h.1.sub t k, fun x hx => h.2 x (k x hx)⟩
theorem FO.one (x : Od M) : ∃ s, FO s ∧ ∀ y, y ε s ↔ y = x.1 := by
  obtain ⟨s, h, k⟩ := fi_one x.1
  exact ⟨s, ⟨h, fun y hy => (k y).1 hy ▸ x.2⟩, k⟩
theorem FO.two (x y : Od M) : ∃ s, FO s ∧ x.1 ε s ∧ y.1 ε s := by
  obtain ⟨a, ha, ka⟩ := FO.one x
  obtain ⟨b, hb, kb⟩ := FO.one y
  obtain ⟨u, hu⟩ := ex_un2 a b
  exact ⟨u, ha.un hb hu, (hu _).2 (.inl ((ka _).2 rfl)), (hu _).2 (.inr ((kb _).2 rfl))⟩

/-- `e` enumerates the members of `U` below `α` in increasing order, by the
numbers less than `m`. -/
def En (U α m e : M) : Prop := (∀ k, k ε m → ∃ u, OnPair Uni.mem e k u) ∧ (∀ u, u ε U → u ε α → ∃ k, OnPair Uni.mem e k u) ∧
  (∀ k u, OnPair Uni.mem e k u → k ε m ∧ u ε U ∧ u ε α) ∧
  ∀ k u k' u', OnPair Uni.mem e k u → OnPair Uni.mem e k' u' → (k ε k' ↔ u ε u')

/-- Add one member above the others. -/
theorem En.ins {U V α β m m' e x : M} (h : En U α m e) (sm : IsSucc Uni.mem m m') (hx : α ε x ∨ α = x) (ox : IsOrd x)
    (hV : ∀ y, y ε V ∧ y ε β ↔ (y ε U ∧ y ε α) ∨ y = x) : ∃ e', En V β m' e' := by
  obtain ⟨a, b, c, o⟩ := h
  obtain ⟨e', he'⟩ := axm.insert_pair e m x
  have low : ∀ {u}, u ε α → u ε x := fun hu => hx.elim (ox.tr hu) fun e => e ▸ hu
  refine ⟨e', fun k hk => ?_, fun u hu hu' => ?_, fun k u k' => ?_, fun k u k' u' p q => ?_⟩
  · rcases (sm k).1 hk with hk | rfl
    · exact (a k hk).imp fun u r => (he' _ _).2 (.inl r)
    · exact ⟨_, (he' _ _).2 (.inr ⟨rfl, rfl⟩)⟩
  · rcases (hV u).1 ⟨hu, hu'⟩ with r | r
    · exact (b u r.1 r.2).imp fun k r => (he' _ _).2 (.inl r)
    · exact ⟨m, (he' _ _).2 (.inr ⟨rfl, r⟩)⟩
  · rcases (he' _ _).1 k' with r | ⟨rfl, rfl⟩
    · obtain ⟨r1, r2⟩ := c k u r
      exact ⟨(sm k).2 (.inl r1), (hV u).2 (.inl r2)⟩
    · exact ⟨(sm _).2 (.inr rfl), (hV _).2 (.inr rfl)⟩
  · rcases (he' _ _).1 p with p | ⟨rfl, rfl⟩ <;> rcases (he' _ _).1 q with q | ⟨rfl, rfl⟩
    · exact o k u k' u' p q
    · exact iff_of_true (c k u p).1 (low (c k u p).2.2)
    · exact iff_of_false (axm.asymm (c k' u' q).1) (axm.asymm (low (c k' u' q).2.2))
    · exact iff_of_false (irr _) (irr _)

/-- A set of at most `n` ordinals has an increasing enumeration by at most `n`
numbers. -/
theorem FO.enum {U : M} (h : FO U) {n : Om M} (hn : Sz U n.1) (α : Od M) : ∃ (m : Om M) (e : M), m ≤ n ∧ En U α.1 m.1 e := by
  have key : ∀ n : M, Num Uni.mem n → ∀ V, Sz V n → (∀ x, x ε V → IsOrd x) → ∀ α, IsOrd α →
      ∃ m, (Num Uni.mem m ∧ (m ε n ∨ m = n)) ∧ ∃ e, En V α m e := by
    refine num_ind (by show Cl _; unfold En; cl) (fun z hz V hV _ α _ => ?_) fun n n' nn ih sn V hV oV α oα => ?_
    · have no : ∀ k u, ¬OnPair Uni.mem z k u := fun k u ⟨p, _, hp⟩ => hz p hp
      exact ⟨z, ⟨num_zero hz, .inr rfl⟩, z, fun k hk => absurd hk (hz k), fun u hu => absurd hu (Sz.zero hz hV u),
        fun k u r => absurd r (no k u), fun k u _ _ r => absurd r (no k u)⟩
    · obtain ⟨V', hV'⟩ := sep (P := fun u => u ε α) (by show Cl _; cl) V
      by_cases ne : ∃ x, x ε V'
      · have fV' : FO V' := ⟨⟨n', num_succ nn sn, hV.sub fun y hy => ((hV' y).1 hy).1⟩, fun x hx => oV x ((hV' x).1 hx).1⟩
        obtain ⟨u0, hu0, top⟩ := fV'.max ne
        obtain ⟨hU, hl⟩ := (hV' _).1 hu0
        obtain ⟨T, hT⟩ := sep (P := fun u => u ε u0.1) (by show Cl _; cl) V
        -- removing the last member lowers the size
        have szT : Sz T n := hV.erase nn sn hU fun y hy =>
          ⟨((hT y).1 hy).1, fun e => irr _ (e ▸ ((hT y).1 hy).2)⟩
        obtain ⟨m, ⟨nm, lm⟩, e, he⟩ := ih T szT (fun x hx => oV x ((hT x).1 hx).1) u0.1 u0.2
        obtain ⟨m', sm⟩ := axm.exists_succ m
        obtain ⟨e', h'⟩ := he.ins (V := V) (β := α) sm (.inr rfl) u0.2 fun y => by
          rw [hT]
          constructor
          · rintro ⟨h1, h2⟩
            exact (le_def.1 (top ⟨y, oV y h1⟩ ((hV' y).2 ⟨h1, h2⟩))).imp (fun h => ⟨⟨h1, h⟩, h⟩) id
          · rintro (⟨⟨h1, h2⟩, _⟩ | rfl)
            · exact ⟨h1, oα.tr h2 hl⟩
            · exact ⟨hU, hl⟩
        refine ⟨m', ⟨num_succ nm sm, ?_⟩, e', h'⟩
        rcases lm with lm | rfl
        · let k : Om M := ⟨m, nm⟩
          let l : Om M := ⟨n, nn⟩
          have : k.succ < l.succ := by rw [Om.s_eq, Om.s_eq]; exact Om.s_lt lm
          rw [show m' = k.succ.1 from axm.succ_unique sm k.succ_spec, show n' = l.succ.1 from axm.succ_unique sn l.succ_spec]
          exact .inl this
        · exact .inr (axm.succ_unique sm sn)
      · obtain ⟨z, hz⟩ := ex_emp (M := M)
        have no : ∀ k u, ¬OnPair Uni.mem z k u := fun k u ⟨p, _, hp⟩ => hz p hp
        refine ⟨z, ⟨num_zero hz, ?_⟩, z, fun k hk => absurd hk (hz k), fun u hu hu' => absurd ⟨u, (hV' u).2 ⟨hu, hu'⟩⟩ ne,
          fun k u r => absurd r (no k u), fun k u _ _ r => absurd r (no k u)⟩
        let k : Om M := ⟨n', num_succ nn sn⟩
        rcases (Om.z_le k).lt_or_eq with h | h
        · exact .inl (axm.zero_unique hz Om.zero_spec ▸ h)
        · exact .inr ((axm.zero_unique hz Om.zero_spec).trans (congrArg Subtype.val h))
  obtain ⟨m, ⟨nm, l⟩, e, h⟩ := key n.1 n.2 U hn h.2 α.1 α.2
  let m' : Om M := ⟨m, nm⟩
  exact ⟨m', e, l.elim (fun l => le_of_lt (a := m') l) fun e => le_of_eq (a := m') (Subtype.ext e), h⟩

/-- Types over the ordinals as an order with rows. -/
theorem typ_eq (E : M → M → Prop) : ∀ r (x y : Od M), typ (fun x y : Od M => E x.1 y.1) r x y = tyO E r x y
  | 0, _, _ => rfl
  | r+1, x, y => by
    refine Prod.ext (typ_eq E r x y) (Set.ext fun p => ⟨?_, ?_⟩)
    · rintro ⟨z, _, rfl⟩; exact ⟨z.1, z.2, Prod.ext (typ_eq E r x z) (typ_eq E r z y)⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, trivial, Prod.ext (typ_eq E r x ⟨z, hz⟩).symm (typ_eq E r ⟨z, hz⟩ y).symm⟩

end Samples.Uni
