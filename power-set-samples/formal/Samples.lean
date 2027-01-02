import Answers

/-! Finite samples of ordinals inside a model of ZF without Power Set, and the
lists that number them. A sample has the first `n` numbers and `n` other ordinals. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples
open Existence (T)

namespace Uni
variable {M : Type u} [Uni M]

/-- The least ordinal that is not a number. -/
theorem exists_om (M : Type u) [Uni M] : ∃ W : Od M, ∀ x, x ε W.1 ↔ Num Uni.mem x := by
  obtain ⟨w, ⟨z, zw, hz⟩, hw⟩ := (axm (M := M)).infinity
  obtain ⟨W, hW⟩ := sep (cl_num (M := M)) w
  have h : ∀ x, x ε W ↔ Num Uni.mem x := fun x => (hW x).trans (and_iff_right_of_imp (num_ind (P := fun x => x ε w) (by show Cl _; cl)
    (fun z' h => axm.zero_unique hz h ▸ zw) (fun x y _ hx s => by
      obtain ⟨y', h, s'⟩ := hw x hx
      exact axm.succ_unique (mem := Uni.mem) s' s ▸ h) x))
  exact ⟨⟨W, fun y hy z hz => (h z).2 (num_mem y ((h y).1 hy) z hz), fun y hy => (num_ord y ((h y).1 hy)).1⟩, h⟩

/-- Numbers precede the other ordinals. -/
theorem num_lt {x y : M} (hx : Num Uni.mem x) (oy : IsOrd y) (hy : ¬Num Uni.mem y) : x ε y := by
  rcases tri (num_ord x hx) oy with h | h | h
  · exact h
  · exact absurd (h ▸ hx) hy
  · exact absurd (num_mem x hx y h) hy

/-- A finite sample of ordinals. It has the first `n` numbers and `n` other members,
among them the least one. -/
structure St (W : Od M) where
  D : M
  n : Om M
  U : M
  e : M
  α : Od M
  fo : FO D
  mem : ∀ x, x ε D ↔ x ε n.1 ∨ x ε U
  non : ∀ x, x ε U → ¬Num Uni.mem x
  om : W.1 ε U
  lt : ∀ x, x ε U → x ε α.1
  en : En U α.1 n.1 e

theorem St.low {W : Od M} (s : St W) (k : Om M) : k.1 ε s.D ↔ k < s.n :=
  (s.mem k.1).trans (or_iff_left fun h => s.non _ h k.2)

theorem En.sz {U α m e : M} (h : En U α m e) (o : ∀ x, x ε U → IsOrd x) (l : ∀ x, x ε U → x ε α) : Sz U m :=
  ⟨e, fun k x r => (h.2.2.1 k x r).1, fun x hx => let ⟨k, hk⟩ := h.2.1 x hx (l x hx); ⟨k, hk, fun y hy => by
    rcases tri (o x hx) (o y (h.2.2.1 _ _ hy).2.1) with r | r | r
    · exact absurd ((h.2.2.2 _ _ _ _ hk hy).2 r) (irr k)
    · exact r.symm
    · exact absurd ((h.2.2.2 _ _ _ _ hy hk).2 r) (irr k)⟩⟩
theorem St.sz {W : Od M} (s : St W) : Sz s.D (s.n + s.n).1 := Sz.un (sz_num _ s.n.2) (s.en.sz (fun x hx => s.fo.2 x ((s.mem x).2 (.inr hx))) s.lt) s.mem

/-- Add late members of an unbounded class to reach a given size. -/
theorem pad {Y : M → Prop} (hY : C1 Y) (unb : ∀ β : Od M, ∃ x, β < x ∧ Y x.1) (β : Od M) {U : M} (fU : FO U) {m : Om M}
    (sz : Sz U m.1) {n : Om M} (l : m ≤ n) : ∃ (V : M) (e : M) (α : Od M), FO V ∧ (∀ x, x ε U → x ε V) ∧
      (∀ x, x ε V → x ε U ∨ (β.1 ε x ∧ Y x)) ∧ (∀ x, x ε V → x ε α.1) ∧ En V α.1 n.1 e := by
  obtain ⟨α, hα⟩ := sup U
  obtain ⟨m', e, l', en⟩ := fU.enum sz α
  have key : ∀ n : M, Num Uni.mem n → (m'.1 ε n ∨ m'.1 = n) → ∃ V e α, (FO V ∧ IsOrd α) ∧ (∀ x, x ε U → x ε V) ∧
      (∀ x, x ε V → x ε U ∨ (β.1 ε x ∧ Y x)) ∧ (∀ x, x ε V → x ε α) ∧ En V α n e := by
    have base : ∃ V e α, (FO V ∧ IsOrd α) ∧ (∀ x, x ε U → x ε V) ∧
      (∀ x, x ε V → x ε U ∨ (β.1 ε x ∧ Y x)) ∧ (∀ x, x ε V → x ε α) ∧ En V α m'.1 e :=
      ⟨U, e, α.1, ⟨fU, α.2⟩, fun _ h => h, fun _ h => .inl h, fun x hx => hα ⟨x, fU.2 x hx⟩ hx, en⟩
    refine num_ind (by show Cl _; unfold En; cl) (fun z hz h => ?_) fun n n' _ ih sn h => ?_
    · rcases h with h | h
      · exact absurd h (hz _)
      · exact h ▸ base
    · by_cases q : m'.1 = n'
      · exact q ▸ base
      · obtain ⟨V, e, α, ⟨fV, oα⟩, h1, h2, h3, h4⟩ := ih ((sn _).1 (h.resolve_right q))
        obtain ⟨t, lt, yt⟩ := unb (max ⟨α, oα⟩ β)
        have la : α ε t.1 := (le_max_left _ _).trans_lt lt
        have lb : β.1 ε t.1 := (le_max_right _ _).trans_lt lt
        obtain ⟨V', hV'⟩ := ex_ins V t.1
        obtain ⟨γ, lγ, _⟩ := exists_gt t
        obtain ⟨e', en'⟩ := h4.ins (V := V') (β := γ.1) sn (.inl la) t.2 fun y => by
          rw [hV']
          constructor
          · rintro ⟨h | h, _⟩
            · exact .inl ⟨h, h3 y h⟩
            · exact .inr h
          · rintro (⟨h, k⟩ | rfl)
            · exact ⟨.inl h, γ.2.tr (t.2.tr k la) lγ⟩
            · exact ⟨.inr rfl, lγ⟩
        refine ⟨V', e', γ.1, ⟨⟨fV.1.ins hV', fun x hx => ((hV' x).1 hx).elim (fV.2 x) fun e => e ▸ t.2⟩, γ.2⟩,
          fun x hx => (hV' x).2 (.inl (h1 x hx)), fun x hx => ((hV' x).1 hx).elim (h2 x) fun e => .inr (e ▸ ⟨lb, yt⟩), fun x hx => ?_, en'⟩
        rcases (hV' x).1 hx with h | rfl
        · exact γ.2.tr (t.2.tr (h3 x h) la) lγ
        · exact lγ
  obtain ⟨V, e, α, ⟨fV, oα⟩, h⟩ := key n.1 n.2 ((l'.trans l).lt_or_eq.imp id fun e => congrArg Subtype.val e)
  exact ⟨V, e, ⟨α, oα⟩, fV, h⟩

section
variable {W : Od M} (hW : ∀ x, x ε W.1 ↔ Num Uni.mem x)
include hW

theorem above {x : M} (h : W.1 ε x) : ¬Num Uni.mem x := fun k => irr W.1 ((hW _).2 (num_mem x k _ h))

theorem St.nake {Y : M → Prop} (hY : C1 Y) (unb : ∀ β : Od M, ∃ x, β < x ∧ Y x.1) {β : Od M} (hβ : W ≤ β) {U : M} (fU : FO U)
    (non : ∀ x, x ε U → ¬Num Uni.mem x) (om : W.1 ε U) {m n : Om M} (sz : Sz U m.1) (l : m ≤ n) :
    ∃ s : St W, s.n = n ∧ (∀ x, x ε U → x ε s.U) ∧ ∀ x, x ε s.U → x ε U ∨ (β.1 ε x ∧ Y x) := by
  obtain ⟨V, e, α, fV, h1, h2, h3, en⟩ := pad hY unb β fU sz l
  obtain ⟨D, hD⟩ := ex_un2 n.1 V
  have fn : FO n.1 := ⟨fi_num _ n.2, fun x hx => num_ord x (num_mem _ n.2 x hx)⟩
  exact ⟨⟨D, n, V, e, α, fn.un fV hD, hD, fun x hx => (h2 x hx).elim (non x) fun k => above hW
    (hβ.trans_lt (show β < ⟨x, fV.2 x hx⟩ from k.1)), h1 _ om, h3, en⟩, rfl, h1, h2⟩

theorem St.start (n : Om M) (hn : 0 < n) : ∃ s : St W, s.n = n := by
  obtain ⟨U, sz, hU⟩ := sz_one W.1
  obtain ⟨s, k, _⟩ := St.nake hW (Y := fun _ => True) (.const _) (fun β => let ⟨x, l, _⟩ := exists_gt β; ⟨x, l, trivial⟩) (le_refl W)
    (U := U) ⟨⟨_, Subtype.prop _, sz⟩, fun y hy => (hU y).1 hy ▸ W.2⟩ (fun x hx k => irr W.1 (by
    rw [(hU x).1 hx] at k; exact (hW _).2 k)) ((hU _).2 rfl) sz (Peano.one_le.2 hn.ne')
  exact ⟨s, k⟩

/-- **The next sample** contains given answers, has any large enough size, and is
filled up with late members of a given class. -/
theorem St.next (s : St W) {Q : M} (fQ : FO Q) {q : Om M} (sQ : Sz Q q.1) {Y : M → Prop} (hY : C1 Y)
    (unb : ∀ β : Od M, ∃ x, β < x ∧ Y x.1) {β : Od M} (hβ : W ≤ β) {n : Om M} (ln : s.n < n) (lq : s.n + s.n + q ≤ n)
    (num : ∀ k : Om M, k.1 ε Q → k < n) :
    ∃ s' : St W, s'.n = n ∧ (∀ x, x ε s.D → x ε s'.D) ∧ (∀ x, x ε Q → x ε s'.D) ∧
      ∀ x, x ε s'.D → x ε n.1 ∨ x ε s.D ∨ x ε Q ∨ (β.1 ε x ∧ Y x) := by
  obtain ⟨V, hV⟩ := ex_un2 s.D Q
  obtain ⟨U, hU⟩ := sep (P := fun x => ¬Num Uni.mem x) (by show Cl _; cl) V
  obtain ⟨s', rfl, h1, h2⟩ := St.nake hW hY unb hβ (U := U) ((s.fo.un fQ hV).sub fun y hy => ((hU y).1 hy).1) (fun x hx => ((hU x).1 hx).2)
    ((hU _).2 ⟨(hV _).2 (.inl ((s.mem _).2 (.inr s.om))), s.non _ s.om⟩) ((Sz.un s.sz sQ hV).sub fun y hy => ((hU y).1 hy).1) lq
  have sub : ∀ x, x ε V → x ε s'.D := fun x hx => by
    by_cases k : Num Uni.mem x
    · let k' : Om M := ⟨x, k⟩
      exact (s'.low k').2 (((hV x).1 hx).elim (fun h => ((s.low k').1 h).trans ln) (num k'))
    · exact (s'.mem x).2 (.inr (h1 x ((hU x).2 ⟨hx, k⟩)))
  refine ⟨s', rfl, fun x hx => sub x ((hV x).2 (.inl hx)), fun x hx => sub x ((hV x).2 (.inr hx)), fun x hx => ?_⟩
  refine ((s'.mem x).1 hx).imp id fun h => ?_
  rcases h2 x h with h | h
  · exact ((hV x).1 ((hU x).1 h).1).imp id .inl
  · exact .inr (.inr h)
end

/-- The number of an ordinal in the last sample. -/
def Rl {W : Od M} (t : St W) (x y : M) : Prop := (∃ k, (Num Uni.mem k ∧ k ε t.n.1) ∧ IsSucc Uni.mem k x ∧ y = k) ∨
  ∃ k, Num Uni.mem k ∧ IsAdd Uni.mem (t.n + 1).1 k x ∧ OnPair Uni.mem t.e k y

section
variable {W : Od M} (hW : ∀ x, x ε W.1 ↔ Num Uni.mem x) (t : St W)

theorem cl_rl : C2 (Rl t) := by show Cl _; unfold Rl; cl

theorem rl_iff (x : Om M) (y : M) : Rl t x.1 y ↔ (∃ k : Om M, k < t.n ∧ x = k + 1 ∧ y = k.1) ∨ ∃ k : Om M, x = t.n + 1 + k ∧ OnPair Uni.mem t.e k.1 y := by
  have a : ∀ {k : Om M}, IsAdd Uni.mem (t.n+1).1 k.1 x.1 ↔ x = t.n + 1 + k := Om.add_spec.trans Subtype.ext_iff.symm
  have b : ∀ {k : Om M}, IsSucc Uni.mem k.1 x.1 ↔ x = k + 1 := fun {k} => by
    rw [← Om.s_eq]; exact ⟨Om.eq_succ, fun h => h ▸ k.succ_spec⟩
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨k, ⟨hk, l⟩, s, e⟩; exact ⟨⟨k, hk⟩, l, b.1 s, e⟩
  · rintro ⟨k, l, s, e⟩; exact ⟨k.1, ⟨k.2, l⟩, b.2 s, e⟩
  · rintro ⟨k, hk, s, e⟩; exact ⟨⟨k, hk⟩, a.1 s, e⟩
  · rintro ⟨k, s, e⟩; exact ⟨k.1, k.2, a.2 s, e⟩

theorem en_mem {k : Om M} {y : M} (h : OnPair Uni.mem t.e k.1 y) : k < t.n ∧ y ε t.U :=
  let h := t.en.2.2.1 _ _ h; ⟨h.1, h.2.1⟩
theorem rl_mem {x : Om M} {y : M} (h : Rl t x.1 y) : (y ε t.D ∧ IsOrd y) ∧ 1 ≤ x ∧ x ≤ 2 * t.n := by
  have o : y ε t.D → y ε t.D ∧ IsOrd y := fun h => ⟨h, t.fo.2 y h⟩
  rcases (rl_iff t x y).1 h with ⟨k, l, rfl, rfl⟩ | ⟨k, rfl, p⟩
  · exact ⟨o ((t.low k).2 l), le_add_self, (Peano.succ_le l).trans (by rw [two_mul]; exact le_self_add)⟩
  · obtain ⟨h1, h2⟩ := en_mem t p
    refine ⟨o ((t.mem y).2 (.inr h2)), le_add_self.trans le_self_add, ?_⟩
    rw [two_mul, add_assoc]
    exact add_le_add_right (by rw [add_comm]; exact Peano.succ_le (h1.trans_le le_rfl)) _

theorem rl_mono {x x' : Om M} {y y' : M} (h : Rl t x.1 y) (h' : Rl t x'.1 y') : x < x' ↔ y ε y' := by
  have o := (rl_mem t h).1.2
  have o' := (rl_mem t h').1.2
  rcases (rl_iff t x y).1 h with ⟨k, l, rfl, rfl⟩ | ⟨k, rfl, p⟩ <;> rcases (rl_iff t x' y').1 h' with ⟨k', l', rfl, rfl⟩ | ⟨k', rfl, p'⟩
  · rw [add_lt_add_iff_right]; exact Iff.rfl
  · refine iff_of_true (lt_of_lt_of_le ?_ le_self_add) (num_lt k.2 o' (t.non _ (en_mem t p').2))
    exact (add_lt_add_iff_right 1).2 l
  · refine iff_of_false (not_lt.2 (le_trans ?_ le_self_add)) fun r => t.non _ (en_mem t p).2 (num_mem _ k'.2 _ r)
    exact (add_le_add_iff_right 1).2 l'.le
  · rw [add_lt_add_iff_left]; exact t.en.2.2.2 _ _ _ _ p p'
theorem rl_fun {x : Om M} {y y' : M} (h : Rl t x.1 y) (h' : Rl t x.1 y') : y = y' := by
  rcases tri (rl_mem t h).1.2 (rl_mem t h').1.2 with r | r | r
  · exact absurd ((rl_mono t h h').2 r) (lt_irrefl _)
  · exact r
  · exact absurd ((rl_mono t h' h).2 r) (lt_irrefl _)
theorem rl_surj {y : M} (h : y ε t.D) : ∃ x : Om M, Rl t x.1 y := by
  rcases (t.mem y).1 h with h | h
  · exact ⟨⟨y, num_mem _ t.n.2 y h⟩ + 1, (rl_iff t _ y).2 (.inl ⟨⟨y, num_mem _ t.n.2 y h⟩, h, rfl, rfl⟩)⟩
  · obtain ⟨k, hk⟩ := t.en.2.1 y h (t.lt y h)
    let k' : Om M := ⟨k, num_mem _ t.n.2 k (t.en.2.2.1 _ _ hk).1⟩
    exact ⟨t.n + 1 + k', (rl_iff t _ y).2 (.inr ⟨k', rfl, hk⟩)⟩
include hW in
theorem rl_first : OnPair Uni.mem t.e (0 : Om M).1 W.1 := by
  obtain ⟨k, hk⟩ := t.en.2.1 W.1 t.om (t.lt _ t.om)
  have nk : Num Uni.mem k := num_mem _ t.n.2 k (t.en.2.2.1 _ _ hk).1
  let k' : Om M := ⟨k, nk⟩
  have hk : OnPair Uni.mem t.e k'.1 W.1 := hk
  rcases eq_or_lt_of_le (zero_le : 0 ≤ k') with h | p
  · rw [h]; exact hk
  · obtain ⟨u, hu⟩ := t.en.1 (0 : Om M).1 (p.trans (en_mem t hk).1 : (0 : Om M) < t.n)
    have := (t.en.2.2.2 _ _ _ _ hu hk).1 p
    exact absurd ((hW u).1 this) (t.non _ (en_mem t hu).2)
end

/-! ### The list -/

/-- Samples up to `j`, each answering the requests of the one before. -/
structure Ch {W : Od M} (E : M → M → Prop) (d j : ℕ) (s : ℕ → St W) : Prop where
  lt : ∀ i < j, (s i).n < (s (i+1)).n
  sub : ∀ i < j, ∀ x, x ε (s i).D → x ε (s (i+1)).D
  base : ∀ i < j, Base (fun x y : Od M => E x.1 y.1) d (In (s (i-1)).D) (In (s i).D) (In (s (i+1)).D)

theorem exists_ilist {W : Od M} (hW : ∀ x, x ε W.1 ↔ Num Uni.mem x) {E : M → M → Prop} (hE : C2 E)
    (low : ∀ (t : Od M) (x : M), E t.1 x → x ε t.1) {d : ℕ} {s : ℕ → St W} (pos : 0 < (s 0).n) (h : Ch E d d s) {m : ℕ}
    (tw : ∀ i, i + 2 ≤ d → Twin (fun x y : Od M => E x.1 y.1) d (In (s i).D) (In (s (i+1)).D) (In (s (min (i+2+m) d)).D)) :
    ∃ C : IList (Om M) d, Nonempty (Shadow C m (Od M)) ∧ ∀ i, C.n i = (s i).n := by
  let t := s d
  have sub : ∀ {i}, i ≤ d → ∀ x, x ε (s i).D → x ε t.D := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact fun _ hx => hx
    | of_succ i hi ih => exact fun x hx => ih x (h.sub i hi x hx)
  have le : ∀ {i}, i ≤ d → (s i).n ≤ t.n := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact (h.lt i hi).le.trans ih
  have hR := cl_rl t
  let C : IList (Om M) d :=
    { n := fun i => (s i).n
      pos := pos
      grow := fun hi => h.lt _ hi
      Up := fun i x => ∃ k : Om M, ∃ u, x = t.n + 1 + k ∧ OnPair Uni.mem t.e k.1 u ∧ u ε (s i).D
      up := fun {i x} ⟨k, u, e, p, _⟩ => ⟨by rw [e, add_assoc]; exact lt_add_of_pos_right _ (one_pos.trans_le le_self_add),
        (rl_mem t ((rl_iff t x u).2 (.inr ⟨k, e, p⟩))).2.2⟩
      up_mono := fun {i x} hi ⟨k, u, e, p, q⟩ => ⟨k, u, e, p, h.sub i hi u q⟩
      up_first := ⟨0, W.1, (add_zero _).symm, rl_first hW t, ((s 0).mem _).2 (.inr (s 0).om)⟩
      def_up := fun i => by
        have e : ∀ x : Om M, (∃ k u, Num Uni.mem k ∧ IsAdd Uni.mem (t.n+1).1 k x.1 ∧ OnPair Uni.mem t.e k u ∧ u ε (s i).D) ↔
            ∃ k : Om M, ∃ u, x = t.n + 1 + k ∧ OnPair Uni.mem t.e k.1 u ∧ u ε (s i).D := fun x =>
          ⟨fun ⟨k, u, hk, a, r⟩ => ⟨⟨k, hk⟩, u, Subtype.ext (Om.add_spec (y := ⟨k, hk⟩).1 a), r⟩,
            fun ⟨k, u, a, r⟩ => ⟨k.1, u, k.2, Om.add_spec.2 (congrArg Subtype.val a), r⟩⟩
        have := Om.d1_of_cl (P := fun x => ∃ k u, Num Uni.mem k ∧ IsAdd Uni.mem (t.n+1).1 k x ∧ OnPair Uni.mem t.e k u ∧ u ε (s i).D)
          (by show Cl _; cl) (2 * t.n) fun x hx => by
            obtain ⟨k, u, a, p, _⟩ := (e x).1 hx
            exact (rl_mem t ((rl_iff t x u).2 (.inr ⟨k, a, p⟩))).2.2
        exact Dfn.iff this fun v => e (v 0)
      size := fun i hi => by
        have hr := cl_rl t
        have e : ∀ k x : Om M, (∃ j u, (Num Uni.mem j ∧ IsSucc Uni.mem j k.1) ∧ OnPair Uni.mem (s i).e j u ∧ Rl t x.1 u) →
            ∃ j : Om M, ∃ u, k = j + 1 ∧ OnPair Uni.mem (s i).e j.1 u ∧ Rl t x.1 u := fun k x ⟨j, u, ⟨hj, sj⟩, r⟩ =>
          let j' : Om M := ⟨j, hj⟩
          ⟨j', u, by rw [← Om.s_eq]; exact Om.eq_succ (x := j') sj, r⟩
        have up : ∀ {x : Om M} {u}, u ε (s i).U → Rl t x.1 u → ∃ k : Om M, ∃ u, x = t.n + 1 + k ∧ OnPair Uni.mem t.e k.1 u ∧ u ε (s i).D :=
          fun {x u} hu r => by
            rcases (rl_iff t _ _).1 r with ⟨k, _, _, rfl⟩ | ⟨k, a, p⟩
            · exact absurd k.2 ((s i).non _ hu)
            · exact ⟨k, u, a, p, ((s i).mem u).2 (.inr hu)⟩
        have en := (s i).en
        refine ⟨fun k x => ∃ j u, (Num Uni.mem j ∧ IsSucc Uni.mem j k.1) ∧ OnPair Uni.mem (s i).e j u ∧ Rl t x.1 u,
          Om.d2_of_cl (P := fun k x => ∃ j u, (Num Uni.mem j ∧ IsSucc Uni.mem j k) ∧ OnPair Uni.mem (s i).e j u ∧ Rl t x u)
            (by show Cl _; cl) (2 * t.n) ?_, ?_, ?_, ?_, ?_⟩
        · intro k x h
          obtain ⟨j, u, rfl, p, r⟩ := e k x h
          refine ⟨(Peano.succ_le ((en.2.2.1 _ _ p).1 : j < (s i).n)).trans ((le hi).trans (by rw [two_mul]; exact le_self_add)), (rl_mem t r).2.2⟩
        · intro k x h
          obtain ⟨j, u, rfl, p, r⟩ := e k x h
          exact ⟨⟨le_add_self, Peano.succ_le ((en.2.2.1 _ _ p).1 : j < (s i).n)⟩, up (en.2.2.1 _ _ p).2.1 r⟩
        · intro k h1 h2
          obtain ⟨j, rfl⟩ := (Peano.zero_or_succ k).resolve_left (Peano.one_le.1 h1)
          obtain ⟨u, hu⟩ := en.1 j.1 (Peano.succ_le_iff.1 h2 : j < (s i).n)
          obtain ⟨x, r⟩ := rl_surj t (sub hi u (((s i).mem u).2 (.inr (en.2.2.1 _ _ hu).2.1)))
          exact ⟨x, j.1, u, ⟨j.2, by rw [← Om.s_eq]; exact j.succ_spec⟩, hu, r⟩
        · rintro x ⟨k, u, a, p, hu⟩
          have r : Rl t x.1 u := (rl_iff t _ _).2 (.inr ⟨k, a, p⟩)
          have hU : u ε (s i).U := (((s i).mem u).1 hu).resolve_left fun h =>
            t.non _ (en_mem t p).2 (num_mem _ (s i).n.2 u h)
          obtain ⟨j, hj⟩ := en.2.1 u hU ((s i).lt u hU)
          let j' : Om M := ⟨j, num_mem _ (s i).n.2 j (en.2.2.1 _ _ hj).1⟩
          exact ⟨j'.succ, j, u, ⟨j'.2, j'.succ_spec⟩, hj, r⟩
        · intro k x k' x' h h'
          obtain ⟨j, u, rfl, p, r⟩ := e k x h
          obtain ⟨j', u', rfl, p', r'⟩ := e k' x' h'
          have o1 := en.2.2.2 _ _ _ _ p p'
          have o2 := en.2.2.2 _ _ _ _ p' p
          have l1 := rl_mono t r r'
          have l2 := rl_mono t r' r
          have a1 : j < j' ↔ x < x' := o1.trans l1.symm
          have a2 : j' < j ↔ x' < x := o2.trans l2.symm
          rw [add_left_inj]
          simp only [le_antisymm_iff, ← not_lt, a1, a2]
      E := fun x y => ∃ x' y', Rl t x.1 x' ∧ Rl t y.1 y' ∧ E x' y'
      E_lt := fun {x y} ⟨x', y', hx, hy, r⟩ => ⟨(rl_mem t hy).2.1, (rl_mono t hy hx).2 (low ⟨x', (rl_mem t hx).1.2⟩ y' r)⟩
      def_E := Om.d2_of_cl (P := fun x y => ∃ x' y', Rl t x x' ∧ Rl t y y' ∧ E x' y') (by show Cl _; cl) (2 * t.n)
        fun x y ⟨x', y', hx, hy, _⟩ => ⟨(rl_mem t hx).2.2, (rl_mem t hy).2.2⟩ }
  have D_iff : ∀ {i}, i ≤ d → ∀ x, C.D i x ↔ ∃ y, Rl t x.1 y ∧ y ε (s i).D := by
    intro i hi x
    unfold IList.D
    rw [min_eq_left hi]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨k, u, a, p, q⟩)
      · obtain ⟨k, rfl⟩ := (Peano.zero_or_succ x).resolve_left (Peano.one_le.1 h1)
        have l : k < (s i).n := Peano.succ_le_iff.1 h2
        exact ⟨k.1, (rl_iff t _ _).2 (.inl ⟨k, l.trans_le (le hi), rfl, rfl⟩), ((s i).low k).2 l⟩
      · exact ⟨u, (rl_iff t _ _).2 (.inr ⟨k, a, p⟩), q⟩
    · rintro ⟨y, r, hy⟩
      rcases (rl_iff t _ _).1 r with ⟨k, l, rfl, rfl⟩ | ⟨k, a, p⟩
      · exact .inl ⟨le_add_self, Peano.succ_le (((s i).low k).1 hy)⟩
      · exact .inr ⟨k, y, a, p, hy⟩
  let φ (x : Om M) : Od M := if h : ∃ y : Od M, Rl t x.1 y.1 then h.choose else W
  have φ_spec : ∀ {x : Om M} {y}, Rl t x.1 y → (φ x).1 = y := fun {x y} r => by
    have q : ∃ y : Od M, Rl t x.1 y.1 := ⟨⟨y, (rl_mem t r).1.2⟩, r⟩
    have e : φ x = q.choose := dite_eq_left q
    rw [e]; exact rl_fun t q.choose_spec r
  have φ_rl : ∀ {x : Om M}, C.D d x → Rl t x.1 (φ x).1 := fun {x} hx => by
    obtain ⟨y, r, _⟩ := (D_iff le_rfl x).1 hx
    rw [φ_spec r]; exact r
  let sh : Shadow C m (Od M) :=
    { E := fun x y => E x.1 y.1
      S := fun i x => x.1 ε (s i).D
      φ := φ
      mem := fun {i x} hi hx => by
        obtain ⟨y, r, k⟩ := (D_iff hi x).1 hx
        rw [φ_spec r]; exact k
      label := fun {i y} hi hy => by
        obtain ⟨x, r⟩ := rl_surj t (sub hi _ hy)
        exact ⟨x, (D_iff hi x).2 ⟨y.1, r, hy⟩, Subtype.ext (φ_spec r)⟩
      lt_iff := fun hx hy => (rl_mono t (φ_rl hx) (φ_rl hy)).symm
      E_iff := fun {x y} hx hy => ⟨fun ⟨x', y', r, r', k⟩ => by rw [φ_spec r, φ_spec r']; exact k,
        fun k => ⟨_, _, φ_rl hx, φ_rl hy, k⟩⟩
      irr := fun x h => irr x.1 (low x x.1 h)
      all := fun {x} h1 h2 => by
        by_cases l : x ≤ (s d).n
        · exact .inl ⟨h1, by rw [min_self]; exact l⟩
        · obtain ⟨k, rfl⟩ := le_iff_exists_add.1 (Peano.succ_le (not_le.1 l))
          have hk : k < t.n := by
            have h2 : t.n + 1 + k ≤ 2 * t.n := h2
            rw [two_mul, add_assoc, add_le_add_iff_left, add_comm] at h2
            exact Peano.succ_le_iff.1 h2
          obtain ⟨u, hu⟩ := t.en.1 k.1 hk
          exact (D_iff le_rfl _).2 ⟨u, (rl_iff t _ u).2 (.inr ⟨k, rfl, hu⟩), (t.mem u).2 (.inr (en_mem t hu).2)⟩
      base := fun hi => h.base _ hi
      twin := fun hi => tw _ hi }
  exact ⟨C, ⟨sh⟩, fun _ => rfl⟩

end Uni
end Samples
