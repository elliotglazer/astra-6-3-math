import FiniteSets

/-! Countable sets inside a model of ZFC, and the first uncountable ordinal. A
definable relation on a countable set with values below it has bounded values. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples.Uni
variable {M : Type u} [Uni M]

theorem cl_ispair : C3 fun p x y : M => IsPair Uni.mem p x y := by show Cl _; unfold IsPair; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of3 (P := IsPair Uni.mem) cl_ispair ?_ ?_ ?_) <;> vt)

/-- A definable relation between two sets is a set of pairs. -/
theorem ex_rel2 {R : M → M → Prop} (h : C2 R) (a b : M) :
    ∃ f, ∀ x y, OnPair Uni.mem f x y ↔ (x ε a ∧ y ε b) ∧ R x y := by
  obtain ⟨c, hc⟩ := ex_un2 a b
  obtain ⟨f, hf⟩ := ex_rel (R := fun x y => (x ε a ∧ y ε b) ∧ R x y) (by show Cl _; cl) c
  exact ⟨f, fun x y => (hf x y).trans ⟨fun h => h.2, fun h => ⟨⟨(hc x).2 (.inl h.1.1), (hc y).2 (.inr h.1.2)⟩, h⟩⟩⟩

/-- An injective image of a finite set under a definable relation is finite. -/
theorem Fi.image {a : M} (h : Fi a) {R : M → M → Prop} (hR : C2 R) (t : ∀ x, x ε a → ∃ y, ∀ z, R x z ↔ z = y) :
    ∃ b, Fi b ∧ ∀ y, y ε b ↔ ∃ x, x ε a ∧ R x y := by
  refine h.ind (P := fun a => (∀ x, x ε a → ∃ y, ∀ z, R x z ↔ z = y) → ∃ b, Fi b ∧ ∀ y, y ε b ↔ ∃ x, x ε a ∧ R x y)
    (by show Cl _; cl) (fun z hz _ => ⟨z, fi_zero hz, fun y => ⟨fun h => absurd h (hz y), fun ⟨x, h, _⟩ => absurd h (hz x)⟩⟩) ?_ t
  intro s u x ih _ hu t
  obtain ⟨b, fb, hb⟩ := ih fun y hy => t y ((hu y).2 (.inl hy))
  obtain ⟨y, hy⟩ := t x ((hu x).2 (.inr rfl))
  obtain ⟨b', hb'⟩ := ex_ins b y
  refine ⟨b', fb.ins hb', fun z => ?_⟩
  rw [hb', hb]
  constructor
  · rintro (⟨w, hw, r⟩ | rfl)
    · exact ⟨w, (hu w).2 (.inl hw), r⟩
    · exact ⟨x, (hu x).2 (.inr rfl), (hy _).2 rfl⟩
  · rintro ⟨w, hw, r⟩
    rcases (hu w).1 hw with hw | rfl
    · exact .inl ⟨w, hw, r⟩
    · exact .inr ((hy z).1 r)

/-- A finite set has a finite set of subsets. -/
theorem Fi.pow {a : M} (h : Fi a) : ∃ p, Fi p ∧ ∀ s, s ε p ↔ ∀ y, y ε s → y ε a := by
  refine h.ind (P := fun a => ∃ p, Fi p ∧ ∀ s, s ε p ↔ ∀ y, y ε s → y ε a) (by show Cl _; cl) (fun z hz => ?_) fun s t x ⟨p, fp, hp⟩ _ ht => ?_
  · obtain ⟨p, fp, hp⟩ := fi_one z
    refine ⟨p, fp, fun s => (hp s).trans ⟨fun e => e ▸ fun _ h => h, fun k => ext fun y => ⟨k y, fun h => absurd h (hz y)⟩⟩⟩
  · obtain ⟨q, fq, hq⟩ := fp.image (R := fun s t => ∀ y, y ε t ↔ y ε s ∨ y = x) (by show Cl _; cl) fun u _ => by
      obtain ⟨t, ht⟩ := ex_ins u x
      exact ⟨t, fun z => ⟨fun h => ext fun y => (h y).trans (ht y).symm, fun e => e ▸ ht⟩⟩
    obtain ⟨r, hr⟩ := ex_un2 p q
    refine ⟨r, fp.un fq r hr, fun u => ?_⟩
    rw [hr, hp, hq]
    constructor
    · rintro (h | ⟨w, hw, h⟩) y hy
      · exact (ht y).2 (.inl (h y hy))
      · exact (ht y).2 (((h y).1 hy).imp ((hp w).1 hw y) id)
    · intro h
      by_cases k : x ε u
      · obtain ⟨w, hw⟩ := sep (P := fun y => ¬y = x) (by show Cl _; cl) u
        refine .inr ⟨w, (hp w).2 fun y hy => ?_, fun y => ?_⟩
        · obtain ⟨h1, h2⟩ := (hw y).1 hy; exact ((ht y).1 (h y h1)).resolve_right h2
        · rw [hw]
          exact ⟨fun h => (Classical.em (y = x)).elim .inr fun n => .inl ⟨h, n⟩, fun h => h.elim (fun h => h.1) fun e => e ▸ k⟩
      · exact .inl fun y hy => ((ht y).1 (h y hy)).resolve_right fun e => k (e ▸ hy)

/-- `f` relates each member of `a` to a number, and different members to different numbers. -/
def Inj (f a : M) : Prop := (∀ x, x ε a → ∃ n, Num Uni.mem n ∧ OnPair Uni.mem f x n) ∧
  ∀ x y n, x ε a → y ε a → OnPair Uni.mem f x n → OnPair Uni.mem f y n → x = y
theorem cl_inj : C2 (Inj (M := M)) := by show Cl _; unfold Inj; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of2 (P := Inj) cl_inj ?_ ?_) <;> vt)

/-- Countable sets. -/
def Ctb (a : M) : Prop := ∃ f, Inj f a
theorem cl_ctb : C1 (Ctb (M := M)) := by show Cl _; unfold Ctb; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of1 (P := Ctb) cl_ctb ?_) <;> vt)

theorem Ctb.sub {a b : M} : Ctb a → (∀ x, x ε b → x ε a) → Ctb b := fun ⟨f, h, k⟩ s =>
  ⟨f, fun x hx => h x (s x hx), fun x y n hx hy => k x y n (s x hx) (s y hy)⟩

/-- A definable injective relation to numbers makes a set countable. -/
theorem ctb_of {a : M} {R : M → M → Prop} (hR : C2 R) (t : ∀ x, x ε a → ∃ n, Num Uni.mem n ∧ R x n)
    (u : ∀ x y n, x ε a → y ε a → Num Uni.mem n → R x n → R y n → x = y) : Ctb a := by
  obtain ⟨W, hW⟩ := (axm (M := M)).infinity
  obtain ⟨W, hW⟩ : ∃ W : M, ∀ x, x ε W ↔ Num Uni.mem x := by
    obtain ⟨⟨z, zw, hz⟩, hw⟩ := hW
    obtain ⟨V, hV⟩ := sep (cl_num (M := M)) W
    exact ⟨V, fun x => (hV x).trans (and_iff_right_of_imp (num_ind (P := fun x => x ε W) (by show Cl _; cl)
      (fun z' h => axm.zero_unique hz h ▸ zw) (fun x y _ hx s => by
        obtain ⟨y', h, s'⟩ := hw x hx
        exact axm.succ_unique (mem := Uni.mem) s' s ▸ h) x))⟩
  obtain ⟨f, hf⟩ := ex_rel2 hR a W
  exact ⟨f, fun x hx => (t x hx).imp fun n h => ⟨h.1, (hf _ _).2 ⟨⟨hx, (hW n).2 h.1⟩, h.2⟩⟩, fun x y n hx hy r r' =>
    u x y n hx hy ((hW n).1 ((hf _ _).1 r).1.2) ((hf _ _).1 r).2 ((hf _ _).1 r').2⟩

theorem ctb_num {W : M} (hW : ∀ x, x ε W ↔ Num Uni.mem x) : Ctb W :=
  ctb_of (R := fun x n => x = n) (by show Cl _; cl) (fun x hx => ⟨x, (hW x).1 hx, rfl⟩) fun _ _ _ _ _ _ h k => h.trans k.symm

theorem Fi.ctb {a : M} : Fi a → Ctb a := fun ⟨n, hn, e, h, k⟩ =>
  ctb_of (R := fun x k => OnPair Uni.mem e k x ∧ ∀ y, OnPair Uni.mem e k y → y = x) (by show Cl _; cl)
    (fun x hx => (k x hx).imp fun m r => ⟨num_mem n hn m (h m x r.1), r⟩) fun _ _ _ _ _ _ r r' => r'.2 _ r.1

theorem Ctb.ins {a b x : M} (h : Ctb a) (hb : ∀ y, y ε b ↔ y ε a ∨ y = x) : Ctb b := by
  obtain ⟨f, t, u⟩ := h
  refine ctb_of (R := fun y n => (y ε a ∧ ∃ k, OnPair Uni.mem f y k ∧ IsSucc Uni.mem k n) ∨ (y = x ∧ IsZero Uni.mem n)) (by show Cl _; cl)
    (fun y hy => ?_) fun y y' n _ _ _ r r' => ?_
  · rcases (hb y).1 hy with hy | rfl
    · obtain ⟨k, hk, r⟩ := t y hy
      obtain ⟨n, sn⟩ := axm.exists_succ k
      exact ⟨n, num_succ hk sn, .inl ⟨hy, k, r, sn⟩⟩
    · obtain ⟨z, hz⟩ := (axm (M := M)).exists_zero
      exact ⟨z, num_zero hz, .inr ⟨rfl, hz⟩⟩
  · rcases r with ⟨hy, k, r, s⟩ | ⟨rfl, z⟩ <;> rcases r' with ⟨hy', k', r', s'⟩ | ⟨rfl, z'⟩
    · exact u y y' k hy hy' r (axm.succ_inj s s' ▸ r')
    · exact absurd z' (ZFminus.succ_ne_zero s)
    · exact absurd z (ZFminus.succ_ne_zero s')
    · rfl

/-! ### With choice -/

/-- The well-ordering principle, assumed only where it is named. -/
def Wo (M : Type u) [Uni M] : Prop := ∀ a : M, ∃ r, WellOrders Uni.mem r a

/-- A definable relation has a definable choice function on a set. -/
theorem Wo.choose (wo : Wo M) {G : M → M → Prop} (hG : C2 G) (a : M) (t : ∀ x, x ε a → ∃ y, G x y) :
    ∃ H : M → M → Prop, C2 H ∧ (∀ x y, H x y → G x y) ∧ (∀ x, x ε a → ∃ y, H x y) ∧ ∀ x y y', H x y → H x y' → y = y' := by
  obtain ⟨b, hb⟩ := coll hG a t
  obtain ⟨r, _, _, tr, mn⟩ := wo b
  refine ⟨fun x y => (y ε b ∧ G x y) ∧ ∀ y', y' ε b → G x y' → ¬OnPair Uni.mem r y' y, by show Cl _; cl, fun _ _ h => h.1.2, fun x hx => ?_,
    fun x y y' h h' => ?_⟩
  · obtain ⟨c, hc⟩ := sep (P := fun y => G x y) (by show Cl _; cl) b
    obtain ⟨y, hy, l⟩ := mn c (fun y hy => ((hc y).1 hy).1) (let ⟨y, h, k⟩ := hb x hx; ⟨y, (hc y).2 ⟨h, k⟩⟩)
    exact ⟨y, (hc y).1 hy, fun y' h1 h2 => l y' ((hc y').2 ⟨h1, h2⟩)⟩
  · rcases tr y y' h.1.1 h'.1.1 with k | k | k
    · exact absurd k (h'.2 y h.1.1 h.1.2)
    · exact k
    · exact absurd k (h.2 y' h'.1.1 h'.1.2)

/-- **A countable union of countable sets is countable.** -/
theorem Ctb.union (wo : Wo M) {a : M} (ha : Ctb a) {U : M → M → Prop} (hU : C2 U)
    (h : ∀ x, x ε a → ∃ s, Ctb s ∧ ∀ z, z ε s ↔ U x z) : ∃ u, Ctb u ∧ ∀ z, z ε u ↔ ∃ x, x ε a ∧ U x z := by
  obtain ⟨b, hb⟩ := coll (R := fun x s => ∀ z, z ε s ↔ U x z) (by show Cl _; cl) a fun x hx => (h x hx).imp fun _ h => h.2
  obtain ⟨v, hv⟩ := ex_un b
  obtain ⟨u, hu⟩ := sep (P := fun z => ∃ x, x ε a ∧ U x z) (by show Cl _; cl) v
  have hu : ∀ z, z ε u ↔ ∃ x, x ε a ∧ U x z := fun z => (hu z).trans (and_iff_right_of_imp fun ⟨x, hx, k⟩ =>
    let ⟨s, h1, h2⟩ := hb x hx; (hv z).2 ⟨s, h1, (h2 z).2 k⟩)
  refine ⟨u, ?_, hu⟩
  obtain ⟨g, tg, ug⟩ := ha
  obtain ⟨H, hH, gH, tH, uH⟩ := wo.choose (G := fun x f => ∀ s, (∀ z, z ε s ↔ U x z) → Inj f s) (by show Cl _; cl) a fun x hx => by
    obtain ⟨s, ⟨f, hf⟩, hs⟩ := h x hx
    exact ⟨f, fun s' h' => (ext fun z => (hs z).trans (h' z).symm : s = s') ▸ hf⟩
  obtain ⟨J, hJ, eJ⟩ := Om.cl_dfn3 (P := fun m n k : Om M => m = (n+k)*(n+k)+n) (by show Dfn _; ar)
  refine ctb_of (R := fun z m => ∃ x, (x ε a ∧ U x z) ∧ ∃ n, (Num Uni.mem n ∧ OnPair Uni.mem g x n) ∧ ∃ f, H x f ∧
    ∃ k, (Num Uni.mem k ∧ OnPair Uni.mem f z k) ∧ J m n k) (by show Cl _; cl) (fun z hz => ?_) ?_
  · obtain ⟨x, hx, uz⟩ := (hu z).1 hz
    obtain ⟨n, hn, r⟩ := tg x hx
    obtain ⟨f, hf⟩ := tH x hx
    obtain ⟨s, _, hs⟩ := h x hx
    obtain ⟨k, hk, r'⟩ := (gH x f hf s hs).1 z ((hs z).2 uz)
    let n' : Om M := ⟨n, hn⟩
    let k' : Om M := ⟨k, hk⟩
    exact ⟨((n'+k')*(n'+k')+n').1, Subtype.prop _, x, ⟨hx, uz⟩, n, ⟨hn, r⟩, f, hf, k, ⟨hk, r'⟩, (eJ _ n' k').2 rfl⟩
  · rintro z z' m _ _ hm ⟨x, ⟨hx, uz⟩, n, ⟨hn, r⟩, f, hf, k, ⟨hk, q⟩, j⟩ ⟨x', ⟨hx', uz'⟩, n', ⟨hn', r'⟩, f', hf', k', ⟨hk', q'⟩, j'⟩
    have e1 := (eJ ⟨m, hm⟩ ⟨n, hn⟩ ⟨k, hk⟩).1 j
    have e2 := (eJ ⟨m, hm⟩ ⟨n', hn'⟩ ⟨k', hk'⟩).1 j'
    obtain ⟨e3, e4⟩ := jj_inj (e1.symm.trans e2)
    obtain rfl : n = n' := congrArg Subtype.val e3
    obtain rfl : k = k' := congrArg Subtype.val e4
    obtain rfl : x = x' := ug x x' n hx hx' r r'
    obtain rfl : f = f' := uH x f f' hf hf'
    obtain ⟨s, _, hs⟩ := h x hx
    exact (gH x f hf s hs).2 z z' k ((hs z).2 uz) ((hs z').2 uz') q q'

/-- A countable set has a countable set of finite subsets. -/
theorem Ctb.fpow (wo : Wo M) {c : M} (hc : Ctb c) : ∃ p, Ctb p ∧ ∀ s, s ε p ↔ Fi s ∧ ∀ y, y ε s → y ε c := by
  obtain ⟨f, t, u⟩ := hc
  obtain ⟨w, ⟨z, zw, hz⟩, hw⟩ := (axm (M := M)).infinity
  obtain ⟨W, hW⟩ := sep (cl_num (M := M)) w
  have hW : ∀ x, x ε W ↔ Num Uni.mem x := fun x => (hW x).trans (and_iff_right_of_imp (num_ind (P := fun x => x ε w) (by show Cl _; cl)
    (fun z' h => axm.zero_unique hz h ▸ zw) (fun x y _ hx s => by
      obtain ⟨y', h, s'⟩ := hw x hx
      exact axm.succ_unique (mem := Uni.mem) s' s ▸ h) x))
  obtain ⟨p, cp, hp⟩ := (ctb_num hW).union wo (U := fun n s => ∀ y, y ε s → y ε c ∧ ∃ k, k ε n ∧ OnPair Uni.mem f y k) (by show Cl _; cl) fun n hn => by
    obtain ⟨t, ht⟩ := sep (P := fun y => ∃ k, k ε n ∧ OnPair Uni.mem f y k) (by show Cl _; cl) c
    obtain ⟨e, he⟩ := ex_rel2 (R := fun k y => OnPair Uni.mem f y k) (by show Cl _; cl) n c
    have ft : Fi t := ⟨n, (hW n).1 hn, e, fun k x r => ((he _ _).1 r).1.1, fun x hx => by
      obtain ⟨hx, k, hk, r⟩ := (ht x).1 hx
      exact ⟨k, (he _ _).2 ⟨⟨hk, hx⟩, r⟩, fun y r' => u y x k ((he _ _).1 r').1.2 hx ((he _ _).1 r').2 r⟩⟩
    obtain ⟨p, fp, hp⟩ := ft.pow
    exact ⟨p, fp.ctb, fun s => (hp s).trans (forall_congr' fun y => imp_congr_right fun _ => ht y)⟩
  obtain ⟨q, hq⟩ := sep (P := fun s => Fi s) (by show Cl _; cl) p
  refine ⟨q, cp.sub fun s hs => ((hq s).1 hs).1, fun s => ((hq s).trans and_comm).trans (and_congr_right fun fs => (hp s).trans ⟨?_, fun h => ?_⟩)⟩
  · rintro ⟨n, _, h⟩ y hy; exact (h y hy).1
  · have : ∃ n, Num Uni.mem n ∧ ∀ y, y ε s → ∃ k, k ε n ∧ OnPair Uni.mem f y k := by
      refine fs.ind (P := fun s => ∃ n, Num Uni.mem n ∧ ∀ y, y ε s → ∃ k, k ε n ∧ OnPair Uni.mem f y k) (by show Cl _; cl)
        (fun z hz => ⟨z, num_zero hz, fun y hy => absurd hy (hz y)⟩) ?_
      rintro s t' x ⟨n, hn, h1⟩ hx ht
      obtain ⟨k, hk, r⟩ := t x (h x hx)
      let n' : Om M := ⟨n, hn⟩
      let k' : Om M := ⟨k, hk⟩
      refine ⟨(max n' (k'+1)).1, Subtype.prop _, fun y hy => ?_⟩
      rcases (ht y).1 hy with hy | rfl
      · obtain ⟨j, hj, q⟩ := h1 y hy
        let j' : Om M := ⟨j, num_mem n hn j hj⟩
        exact ⟨j, lt_of_lt_of_le (show j' < n' from hj) (le_max_left _ _), q⟩
      · exact ⟨k, lt_of_lt_of_le (Om.lt_s.2 le_rfl : k' < k' + 1) (le_max_right _ _), r⟩
    obtain ⟨n, hn, k⟩ := this
    exact ⟨n, (hW n).2 hn, fun y hy => ⟨h y hy, k y hy⟩⟩

/-! ### The first uncountable ordinal -/

/-- The order that `f` transports from `α` to numbers. -/
def Tran (r α f : M) : Prop := (IsOrd α ∧ Inj f α) ∧ ∀ n m, OnPair Uni.mem r n m ↔
  ∃ x y, ((x ε α ∧ y ε α) ∧ (x ε y ∨ x = y)) ∧ OnPair Uni.mem f x n ∧ OnPair Uni.mem f y m

theorem Tran.sub {r α f α' f' : M} (h : Tran r α f) (h' : Tran r α' f') : ∀ x, x ε α → x ε α' := by
  -- related members are equal
  have step : ∀ {α f α' f' : M}, Tran r α f → Tran r α' f' → ∀ {x x' n y}, x ε α → x' ε α' → OnPair Uni.mem f x n → OnPair Uni.mem f' x' n →
      y ε x → ∃ y' m, y' ε x' ∧ OnPair Uni.mem f y m ∧ OnPair Uni.mem f' y' m := by
    rintro α f α' f' ⟨⟨oα, t, u⟩, e⟩ ⟨⟨_, _, u'⟩, e'⟩ x x' n y hx hx' p p' hy
    have hy' := oα.tr hy hx
    obtain ⟨m, _, q⟩ := t y hy'
    obtain ⟨y1, x1, ⟨⟨h1, h2⟩, l⟩, q1, p1⟩ := (e' m n).1 ((e m n).2 ⟨y, x, ⟨⟨hy', hx⟩, .inl hy⟩, q, p⟩)
    obtain rfl := u' x1 x' n h2 hx' p1 p'
    refine ⟨y1, m, l.resolve_right ?_, q, q1⟩
    rintro rfl
    obtain ⟨x2, y2, ⟨⟨h3, h4⟩, l'⟩, p2, q2⟩ := (e n m).1 ((e' n m).2 ⟨y1, y1, ⟨⟨h1, h1⟩, .inr rfl⟩, p1, q1⟩)
    obtain rfl := u x2 x n h3 hx p2 p
    obtain rfl := u y2 y m h4 hy' q2 q
    exact l'.elim (axm.asymm hy) fun e => irr y2 (e ▸ hy)
  have eq : ∀ x, x ε α → ∀ x', x' ε α' → ∀ n, OnPair Uni.mem f x n → OnPair Uni.mem f' x' n → x = x' := by
    refine mem_ind (by show Cl _; cl) fun x ih hx x' hx' n p p' => ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨y', m, hy', q, q'⟩ := step h h' hx hx' p p' hy
      rw [ih y hy (h.1.1.tr hy hx) y' (h'.1.1.tr hy' hx') m q q']; exact hy'
    · obtain ⟨y', m, hy', q, q'⟩ := step h' h hx' hx p' p hy
      rw [← ih y' hy' (h.1.1.tr hy' hx) y (h'.1.1.tr hy hx') m q' q]; exact hy'
  intro x hx
  obtain ⟨n, _, p⟩ := h.1.2.1 x hx
  obtain ⟨x', _, ⟨⟨hx', _⟩, _⟩, p', _⟩ := (h'.2 n n).1 ((h.2 n n).2 ⟨x, x, ⟨⟨hx, hx⟩, .inr rfl⟩, p, p⟩)
  exact eq x hx x' hx' n p p' ▸ hx'

/-- With Power Set the countable ordinals are a set. -/
theorem exists_first [Power M] : ∃ κ : Od M, ∀ x, x ε κ.1 ↔ IsOrd x ∧ Ctb x := by
  obtain ⟨w, ⟨z, zw, hz⟩, hw⟩ := (axm (M := M)).infinity
  have wn := num_ind (P := fun x => x ε w) (by show Cl _; cl)
    (fun z' h => axm.zero_unique hz h ▸ zw) (fun x y _ hx s => by
      obtain ⟨y', h, s'⟩ := hw x hx
      exact axm.succ_unique (mem := Uni.mem) s' s ▸ h)
  obtain ⟨q, hq⟩ := ex_prod w
  obtain ⟨P, hP⟩ := Power.pow q
  obtain ⟨z0, _⟩ := ex_emp (M := M)
  obtain ⟨b, hb⟩ := coll (R := fun r α => (∃ α f, Tran r α f) → ∃ f, Tran r α f) (by show Cl _; unfold Tran; cl) P fun r _ => by
    by_cases k : ∃ α f, Tran r α f
    · exact k.imp fun _ h _ => h
    · exact ⟨z0, fun h => absurd h k⟩
  obtain ⟨κ, hκ⟩ := sep (P := fun x => IsOrd x ∧ Ctb x) (by show Cl _; cl) b
  have hκ : ∀ x, x ε κ ↔ IsOrd x ∧ Ctb x := fun α => (hκ α).trans (and_iff_right_of_imp fun ⟨oα, f, hf⟩ => by
    obtain ⟨f', hf'⟩ := ex_rel2 (R := fun x n => OnPair Uni.mem f x n) (by show Cl _; cl) α w
    have hF : Inj f' α := ⟨fun x hx => (hf.1 x hx).imp fun n h => ⟨h.1, (hf' _ _).2 ⟨⟨hx, wn n h.1⟩, h.2⟩⟩,
      fun x y n hx hy r r' => hf.2 x y n hx hy ((hf' _ _).1 r).2 ((hf' _ _).1 r').2⟩
    obtain ⟨r, hr⟩ := sep (P := fun p => ∃ n m, IsPair Uni.mem p n m ∧ ∃ x y, ((x ε α ∧ y ε α) ∧ (x ε y ∨ x = y)) ∧ OnPair Uni.mem f' x n ∧ OnPair Uni.mem f' y m)
      (by show Cl _; cl) q
    have t : Tran r α f' := ⟨⟨oα, hF⟩, fun n m => by
      constructor
      · rintro ⟨p, hp, h⟩
        obtain ⟨_, n', m', hp', h⟩ := (hr p).1 h
        obtain ⟨rfl, rfl⟩ := axm.pair_inj hp hp'
        exact h
      · rintro ⟨x, y, h, h1, h2⟩
        obtain ⟨p, hp⟩ := axm.exists_pair n m
        exact ⟨p, hp, (hr p).2 ⟨hq n m p ((hf' _ _).1 h1).1.2 ((hf' _ _).1 h2).1.2 hp, n, m, hp, x, y, h, h1, h2⟩⟩⟩
    obtain ⟨α', h1, h2⟩ := hb r ((hP r).2 fun p hp => ((hr p).1 hp).1)
    obtain ⟨g, t'⟩ := h2 ⟨α, f', t⟩
    exact (ext fun x => ⟨t.sub t' x, t'.sub t x⟩ : α = α') ▸ h1)
  refine ⟨⟨κ, fun y hy z hz => ?_, fun y hy => ((hκ y).1 hy).1.1⟩, hκ⟩
  obtain ⟨o, c⟩ := (hκ y).1 hy
  exact (hκ z).2 ⟨o.mem hz, c.sub (o.1 z hz)⟩

/-- `κ` is the first uncountable ordinal, and choice holds. -/
structure Fst (κ : Od M) : Prop where
  iff : ∀ x, x ε κ.1 ↔ IsOrd x ∧ Ctb x
  wo : Wo M

namespace Fst
variable {κ : Od M} (h : Fst κ)
include h

theorem ctb {x : M} (hx : x ε κ.1) : Ctb x := ((h.iff x).1 hx).2
theorem succ {x y : M} (hx : x ε κ.1) (s : IsSucc Uni.mem x y) : y ε κ.1 :=
  (h.iff y).2 ⟨ord_succ (κ.2.mem hx) s, (h.ctb hx).ins s⟩
theorem gt {x : Od M} (hx : x < κ) : ∃ y : Od M, x < y ∧ y < κ ∧ ∀ z, z < y ↔ z ≤ x := by
  obtain ⟨y, l, k⟩ := exists_gt x
  exact ⟨y, l, h.succ hx fun z => ⟨fun hz => le_def.1 ((k ⟨z, y.2.mem hz⟩).1 hz), fun hz =>
    (k ⟨z, hz.elim x.2.mem fun e => e ▸ x.2⟩).2 (le_def.2 hz)⟩, k⟩
theorem om {W : Od M} (hW : ∀ x, x ε W.1 ↔ Num Uni.mem x) : W < κ := (h.iff _).2 ⟨W.2, ctb_num hW⟩

/-- **Bounds.** A countable family of requests with answers below `κ` has bounded answers. -/
theorem bound {R : M → M → Prop} (hR : C2 R) {a : M} (ha : Ctb a) (t : ∀ x, x ε a → ∃ y, y ε κ.1 ∧ R x y) :
    ∃ γ < κ, ∀ x, x ε a → ∃ y, y ε γ.1 ∧ R x y := by
  let L x y := (IsOrd y ∧ y ε κ.1 ∧ R x y) ∧ ∀ y', y' ε κ.1 → R x y' → y ε y' ∨ y = y'
  have hL : C2 L := by show Cl _; cl
  have tL : ∀ x, x ε a → ∃ y, L x y := fun x hx => by
    obtain ⟨y, hy, r⟩ := t x hx
    obtain ⟨m, k, l⟩ := least (P := fun y => y ε κ.1 ∧ R x y) (by show Cl _; cl) ⟨⟨y, κ.2.mem hy⟩, hy, r⟩
    exact ⟨m.1, ⟨m.2, k⟩, fun y' h1 h2 => le_def.1 (l ⟨y', κ.2.mem h1⟩ ⟨h1, h2⟩)⟩
  have uL : ∀ {x y y'}, L x y → L x y' → y = y' := fun {x y y'} k k' => by
    have a := k.2 y' k'.1.2.1 k'.1.2.2
    have b := k'.2 y k.1.2.1 k.1.2.2
    exact a.elim (fun a => b.elim (fun b => absurd a (axm.asymm b)) Eq.symm) id
  obtain ⟨u, cu, hu⟩ := ha.union h.wo (U := fun x z => ∃ y, L x y ∧ (z ε y ∨ z = y)) (by show Cl _; cl) fun x hx => by
    obtain ⟨y, hy⟩ := tL x hx
    obtain ⟨s, hs⟩ := axm.exists_succ y
    exact ⟨s, h.ctb (h.succ hy.1.2.1 hs), fun z => (hs z).trans ⟨fun k => ⟨y, hy, k⟩, fun ⟨y', hy', k⟩ => uL hy hy' ▸ k⟩⟩
  have ou : IsOrd u := by
    refine ⟨fun y hy z hz => ?_, fun y hy => ?_⟩
    · obtain ⟨x, hx, v, hv, k⟩ := (hu y).1 hy
      exact (hu z).2 ⟨x, hx, v, hv, .inl (k.elim (hv.1.1.tr hz) fun e => e ▸ hz)⟩
    · obtain ⟨x, hx, v, hv, k⟩ := (hu y).1 hy
      exact (k.elim hv.1.1.mem fun e => e ▸ hv.1.1).1
  refine ⟨⟨u, ou⟩, (h.iff u).2 ⟨ou, cu⟩, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := tL x hx
  exact ⟨y, (hu y).2 ⟨x, hx, y, hy, .inr rfl⟩, hy.1.2.2⟩

/-- Monotone requests have a common answer. -/
theorem common {R : M → M → Prop} (hR : C2 R) (mono : ∀ x {β γ : Od M}, β ≤ γ → R x β.1 → R x γ.1) {a : M} (ha : Ctb a)
    (t : ∀ x, x ε a → ∃ y : Od M, y < κ ∧ R x y.1) : ∃ γ < κ, ∀ x, x ε a → R x γ.1 := by
  obtain ⟨γ, l, k⟩ := h.bound hR ha fun x hx => let ⟨y, a, b⟩ := t x hx; ⟨y.1, a, b⟩
  exact ⟨γ, l, fun x hx => let ⟨y, hy, r⟩ := k x hx; mono x (β := ⟨y, γ.2.mem hy⟩) (le_of_lt (show (⟨y, _⟩ : Od M) < γ from hy)) r⟩

/-- An unbounded subclass divided by a countable set has an unbounded part. -/
theorem fiber {X : M → Prop} {R : M → M → Prop} (hX : C1 X) (hR : C2 R) {a : M} (ha : Ctb a)
    (unb : ∀ β < κ, ∃ x < κ, β < x ∧ X x.1) (t : ∀ x < κ, X x.1 → ∃ y, y ε a ∧ R x.1 y) :
    ∃ y, y ε a ∧ ∀ β < κ, ∃ x < κ, β < x ∧ X x.1 ∧ R x.1 y := by
  by_contra n
  push Not at n
  obtain ⟨β, lβ, hβ⟩ := h.common (R := fun y β => ∀ x, x ε κ.1 → β ε x → X x → ¬R x y) (by show Cl _; cl)
    (fun y β γ l k x hx r => k x hx (lt_of_le_of_lt l (show γ < ⟨x, κ.2.mem hx⟩ from r))) ha fun y hy =>
      let ⟨β, l, k⟩ := n y hy; ⟨β, l, fun x hx => k ⟨x, κ.2.mem hx⟩ hx⟩
  obtain ⟨x, lx, l, hx⟩ := unb β lβ
  obtain ⟨y, hy, r⟩ := t x lx hx
  exact hβ y hy x.1 lx l hx r

/-- Closure points of a definable relation occur arbitrarily late. -/
theorem closure {B : M → M → Prop} (hB : C2 B) (t : ∀ β < κ, ∃ γ < κ, β < γ ∧ B β.1 γ.1) (c : Od M) (hc : c < κ) :
    ∃ δ < κ, c < δ ∧ ∀ x < δ, ∃ β < δ, ∃ γ < δ, x < β ∧ B β.1 γ.1 := by
  let G β γ := (β ε κ.1 ∧ (γ ε κ.1 ∧ β ε γ ∧ B β γ) ∧ ∀ γ', γ' ε κ.1 → β ε γ' ∧ B β γ' → γ ε γ' ∨ γ = γ') ∨ (¬β ε κ.1 ∧ γ = β)
  have hG : C2 G := by show Cl _; cl
  have least' : ∀ β : Od M, β < κ → ∃ γ : Od M, G β.1 γ.1 := fun β hβ => by
    obtain ⟨γ0, h0, k0⟩ := t β hβ
    obtain ⟨γ, k, l⟩ := least (P := fun γ => γ ε κ.1 ∧ β.1 ε γ ∧ B β.1 γ) (by show Cl _; cl) ⟨γ0, h0, k0⟩
    exact ⟨γ, .inl ⟨hβ, k, fun γ' o k' => le_def.1 (l ⟨γ', κ.2.mem o⟩ ⟨o, k'⟩)⟩⟩
  have tG : ∀ x, ∃ y, G x y := fun x => by
    by_cases o : x ε κ.1
    · obtain ⟨γ, k⟩ := least' ⟨x, κ.2.mem o⟩ o; exact ⟨γ.1, k⟩
    · exact ⟨x, .inr ⟨o, rfl⟩⟩
  have uG : ∀ {x y z}, G x y → G x z → y = z := by
    rintro x y z (⟨o, ⟨oy, hy⟩, ly⟩ | ⟨o, rfl⟩) (⟨o', ⟨oz, hz⟩, lz⟩ | ⟨o', rfl⟩)
    · exact (ly z oz hz).elim (fun a => (lz y oy hy).elim (fun b => absurd a (axm.asymm b)) Eq.symm) id
    · exact absurd o o'
    · exact absurd o' o
    · rfl
  -- the iterates
  have dR := cl_rec hG
  have val : ∀ n : M, Num Uni.mem n → ∃ x, (x ε κ.1 ∧ Rec Uni.mem G c.1 n x) ∧ ∀ x', Rec Uni.mem G c.1 n x' → x' = x := by
    refine num_ind (by show Cl _; cl) (fun z hz => ⟨c.1, ⟨hc, (axm.rec_zero hz).2 rfl⟩, fun x' h => (axm.rec_zero hz).1 h⟩) ?_
    rintro n n' _ ⟨x, ⟨hx, r⟩, u⟩ sn
    obtain ⟨y, g⟩ := tG x
    have hy : y ε κ.1 := g.elim (fun g => g.2.1.1) fun g => absurd hx g.1
    refine ⟨y, ⟨hy, (axm.rec_succ sn).2 ⟨x, r, g⟩⟩, fun y' h' => ?_⟩
    obtain ⟨x', r', g'⟩ := (axm.rec_succ sn).1 h'
    exact uG (u x' r' ▸ g') g
  obtain ⟨w, ⟨z, zw, hz⟩, hw⟩ := (axm (M := M)).infinity
  obtain ⟨W, hW⟩ := sep (cl_num (M := M)) w
  have cW : Ctb W := ctb_of (R := fun x n => x = n) (by show Cl _; cl) (fun x hx => ⟨x, ((hW x).1 hx).2, rfl⟩) fun _ _ _ _ _ _ h k => h.trans k.symm
  have wn : ∀ x, Num Uni.mem x → x ε W := fun x hx => (hW x).2 ⟨num_ind (P := fun x => x ε w) (by show Cl _; cl)
    (fun z' h => axm.zero_unique hz h ▸ zw) (fun x y _ hx s => by
      obtain ⟨y', h, s'⟩ := hw x hx
      exact axm.succ_unique (mem := Uni.mem) s' s ▸ h) x hx, hx⟩
  obtain ⟨γ, lγ, hγ⟩ := h.bound (R := fun n x => Rec Uni.mem G c.1 n x) (by show Cl _; cl) cW fun n hn =>
    let ⟨x, k, _⟩ := val n ((hW n).1 hn).2; ⟨x, k⟩
  -- their least upper bound
  obtain ⟨δ, ⟨hδ, kδ⟩, mδ⟩ := least (P := fun δ => δ ε κ.1 ∧ ∀ n, Num Uni.mem n → ∃ x, x ε δ ∧ Rec Uni.mem G c.1 n x) (by show Cl _; cl)
    ⟨γ, lγ, fun n hn => hγ n (wn n hn)⟩
  have up : ∀ n, Num Uni.mem n → ∀ x : Od M, x < δ → Rec Uni.mem G c.1 n x.1 → ∃ y : Od M, y < δ ∧ x < y ∧ B x.1 y.1 := fun n hn x lx r => by
    obtain ⟨n', sn⟩ := axm.exists_succ n
    obtain ⟨y, hy, r'⟩ := kδ n' (num_succ hn sn)
    obtain ⟨x', r1, g⟩ := (axm.rec_succ sn).1 r'
    obtain ⟨x0, _, u⟩ := val n hn
    rw [u x' r1, ← u x.1 r] at g
    rcases g with ⟨_, ⟨_, k⟩, _⟩ | ⟨o, _⟩
    · exact ⟨⟨y, δ.2.mem hy⟩, hy, k⟩
    · exact absurd (lx.trans hδ) o
  refine ⟨δ, hδ, ?_, fun x hx => ?_⟩
  · obtain ⟨x, hx, r⟩ := kδ z (num_zero hz)
    rw [(axm.rec_zero hz).1 r] at hx; exact hx
  · by_contra q
    push Not at q
    refine absurd (mδ x ⟨hx.trans hδ, fun n hn => ?_⟩) (not_le.2 hx)
    obtain ⟨y, hy, r⟩ := kδ n hn
    let y' : Od M := ⟨y, δ.2.mem hy⟩
    obtain ⟨v, lv, l, b⟩ := up n hn y' hy r
    refine ⟨y, ?_, r⟩
    rcases lt_trichotomy y' x with k | k | k
    · exact k
    · obtain ⟨n', sn⟩ := axm.exists_succ n
      obtain ⟨y1, hy1, r1⟩ := kδ n' (num_succ hn sn)
      obtain ⟨x1, r2, g⟩ := (axm.rec_succ sn).1 r1
      obtain ⟨_, _, u⟩ := val n hn
      rw [u x1 r2, ← u y r] at g
      obtain ⟨v1, l1, l2, b2⟩ := up n' (num_succ hn sn) ⟨y1, δ.2.mem hy1⟩ hy1 r1
      refine absurd b2 (q ⟨y1, δ.2.mem hy1⟩ hy1 v1 l1 ?_)
      rcases g with ⟨_, ⟨_, k', _⟩, _⟩ | ⟨o, _⟩
      · exact k ▸ k'
      · exact absurd (κ.2.tr hy hδ) o
    · exact absurd b (q y' hy v lv k)
end Fst
end Samples.Uni
