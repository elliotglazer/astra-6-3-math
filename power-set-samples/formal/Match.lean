import Axioms
import Stages
import Omega

/-! The natural numbers of the interpreted universe are the numbers of the
ultrapower below the standard sizes, with their arithmetic. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples
open Chain SetChain

variable {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
  [CanonicallyOrderedAdd N] [Peano N]

/-- Lists of unbounded length in one model. -/
structure ILists0 (N : Type u) [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
    [CanonicallyOrderedAdd N] [Peano N] where
  d : ℕ → ℕ
  long : ∀ k, k ≤ d k
  C : ∀ k, IList N (d k)

/-- The samples of the lists. -/
def ILists0.levels (L : ILists0 N) : Levels N := ⟨fun k => (L.C k).level, L.long⟩

/-- Chains on the ultraproducts of the lists, as each of the rules gives them.
The samples of the chain may skip some of the samples of the lists. -/
structure ILists0.Chains (L : ILists0 N) (s : ℕ) where
  K : ∀ F, SetChain (L.levels.Point F) s
  e : ℕ → ℕ
  le_e : ∀ i, i ≤ e i
  lt_eq : ∀ F, (K F).lt = L.levels.lt F
  D_eq : ∀ F i, (K F).D i = L.levels.D F (e i)
  /-- Available relations are definable in the model on each standard sample. -/
  def_vis : ∀ F {R : L.levels.Point F → L.levels.Point F → Prop}, (K F).Avail R → ∀ j,
    ∃ T : ℕ → N → N → Prop, (∀ k, D2 (T k)) ∧ ∀ x y, L.levels.D F (e j) x → L.levels.D F (e j) y →
      (R x y ↔ F.big fun k => T k (x.at_ k) (y.at_ k))

/-- Such lists with their chains. Products of numbers below a standard size are
below a standard size. -/
structure ILists (N : Type u) [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
    [CanonicallyOrderedAdd N] [Peano N] (s : ℕ) extends ILists0 N, toILists0.Chains s where
  sq : ∀ (F : Ultra) (i : ℕ), ∃ j, i ≤ j ∧ F.big fun k => ((C k).n i + 1) * ((C k).n i + 1) ≤ (C k).n j

/-- Visible relations are definable on the lists, if the level sets of their
tables are. -/
theorem ILists0.internal_vis (L : ILists0 N) {F : Ultra} (T : ∀ k, LevelTables (L.levels.S k)) {j : ℕ}
    (df : ∀ k B, (T k).Vis j B → D2 fun x y => ((L.C k).D j x ∧ (L.C k).D j y) ∧ B x y = 1)
    {R : L.levels.Point F → L.levels.Point F → Prop} (h : Levels.Vis T F j fun x y => bit (R x y)) :
    ∃ T : ℕ → N → N → Prop, (∀ k, D2 (T k)) ∧ ∀ x y, L.levels.D F j x → L.levels.D F j y →
      (R x y ↔ F.big fun k => T k (x.at_ k) (y.at_ k)) := by
  obtain ⟨B, hB, e⟩ := h
  refine ⟨fun k x y => (T k).Vis j (B k) ∧ (((L.C k).D j x ∧ (L.C k).D j y) ∧ B k x y = 1), fun k => ?_,
    fun x y hx hy => ⟨fun r => ?_, fun r => ?_⟩⟩
  · by_cases q : (T k).Vis j (B k)
    · exact (df k _ q).iff fun _ => (and_iff_right q).symm
    · exact (Dfn.const False).iff fun _ => ⟨False.elim, fun h => q h.1⟩
  · refine F.mono (fun k h => ⟨h.1, ⟨h.2.1, h.2.2.1⟩, ?_⟩) (F.and hB (F.and hx (F.and hy (e x y hx hy))))
    exact h.2.2.2.trans (bit_true r)
  · by_contra n
    refine F.proper (F.mono (fun k h => ?_) (F.and r (e x y hx hy)))
    have a := h.1.2.2; have b := h.2
    have b := (a.symm.trans b).trans (bit_false n)
    omega

namespace ILists
variable {s : ℕ} (L : ILists N s) (F : Ultra)

abbrev levels : Levels N := L.toILists0.levels
abbrev Pt := L.levels.Point F
abbrev V := (L.K F).Sets

variable {L F}

/-- The label `x` stands for the number `g`. -/
def Rep (x : L.Pt F) (g : ℕ → N) : Prop := F.big fun k => x.at_ k = g k + 1
/-- Numbers below a standard size. -/
def Bdd (L : ILists N s) (F : Ultra) (g : ℕ → N) : Prop := ∃ i, F.big fun k => g k + 1 ≤ (L.C k).n i

theorem deep (i : ℕ) : F.big fun k => i ≤ L.d k := Levels.deep (L := L.levels) i

theorem K_lt {x y : L.Pt F} : (L.K F).lt x y ↔ F.big fun k => x.at_ k < y.at_ k := by rw [L.lt_eq]; rfl
theorem K_D {i} {x : L.Pt F} : (L.K F).D i x ↔ F.big fun k => (L.C k).D (L.e i) (x.at_ k) := by rw [L.D_eq]; rfl

theorem Rep.congr {x : L.Pt F} {g h : ℕ → N} (a : Rep x g) (e : F.big fun k => g k = h k) : Rep x h :=
  F.mono (fun k h => h.1.trans (by rw [h.2])) (F.and a e)
theorem Rep.unique {x y : L.Pt F} {g : ℕ → N} (a : Rep x g) (b : Rep y g) : x = y :=
  Levels.big_eq.1 (F.mono (fun _ h => h.1.trans h.2.symm) (F.and a b))
theorem Rep.eq {x : L.Pt F} {g h : ℕ → N} (a : Rep x g) (b : Rep x h) : F.big fun k => g k = h k :=
  F.mono (fun _ h => add_right_cancel (h.1.symm.trans h.2)) (F.and a b)
theorem Rep.lt {x y : L.Pt F} {g h : ℕ → N} (a : Rep x g) (b : Rep y h) :
    (L.K F).lt x y ↔ F.big fun k => g k < h k := by
  rw [K_lt]
  constructor
  · intro l
    exact F.mono (fun k h => by
      obtain ⟨l, a, b⟩ := h
      have l : x.at_ k < y.at_ k := l
      rw [a, b] at l; exact lt_of_add_lt_add_right l) (F.and l (F.and a b))
  · intro l
    exact F.mono (fun k h => by
      show x.at_ k < y.at_ k
      rw [h.2.1, h.2.2]; exact add_lt_add_left h.1 1) (F.and l (F.and a b))
theorem Rep.mem {x : L.Pt F} {g : ℕ → N} (a : Rep x g) {i} (h : F.big fun k => g k + 1 ≤ (L.C k).n i) :
    (L.K F).D i x :=
  K_D.2 <| F.mono (fun k h => by
    rw [h.1]; exact IList.low h.2.2 le_add_self (h.2.1.trans (IList.n_mono (L.le_e i) h.2.2)))
      (F.and a (F.and h (deep (L := L) (L.e i))))

theorem Bdd.common {g h : ℕ → N} (a : Bdd L F g) (b : Bdd L F h) :
    ∃ i, F.big fun k => g k + 1 ≤ (L.C k).n i ∧ h k + 1 ≤ (L.C k).n i := by
  obtain ⟨i, a⟩ := a
  obtain ⟨j, b⟩ := b
  exact ⟨i+j, F.mono (fun k h => ⟨h.1.trans (IList.n_mono (by omega) h.2.2),
    h.2.1.trans (IList.n_mono (by omega) h.2.2)⟩) (F.and a (F.and b (deep (L := L) (i+j))))⟩
theorem Bdd.mono {g h : ℕ → N} (a : Bdd L F h) (l : F.big fun k => g k ≤ h k) : Bdd L F g :=
  a.imp fun _ a => F.mono (fun _ h => (add_le_add_left h.2 1).trans h.1) (F.and a l)
theorem Bdd.fst {g h : ℕ → N} (a : Bdd L F g) (b : Bdd L F h) : Bdd L F fun k => (g k + 1) * (h k + 1) := by
  obtain ⟨i, ab⟩ := a.common b
  obtain ⟨j, _, e⟩ := L.sq F i
  obtain ⟨j', _, e'⟩ := L.sq F j
  refine ⟨j', F.mono (fun k q => ?_) (F.and ab (F.and e e'))⟩
  obtain ⟨⟨a, b⟩, e, e'⟩ := q
  have : (g k + 1) * (h k + 1) ≤ (L.C k).n j := (mul_le_mul' (a.trans le_self_add) (b.trans le_self_add)).trans e
  refine le_trans (add_le_add_left this 1) (le_trans ?_ e')
  exact le_mul_of_one_le_right zero_le le_add_self
theorem Bdd.add {g h : ℕ → N} (a : Bdd L F g) (b : Bdd L F h) : Bdd L F fun k => g k + h k :=
  (a.fst b).mono (F.all fun k => by
    calc g k + h k ≤ g k * h k + (g k + h k) + 1 := le_self_add.trans' le_add_self
      _ = _ := by ring)
theorem Bdd.mul {g h : ℕ → N} (a : Bdd L F g) (b : Bdd L F h) : Bdd L F fun k => g k * h k :=
  (a.fst b).mono (F.all fun _ => mul_le_mul' le_self_add le_self_add)
theorem Bdd.const0 : Bdd L F fun _ => 0 :=
  ⟨0, F.all fun k => by rw [zero_add]; exact Peano.one_le.2 (L.C k).pos.ne'⟩
theorem Bdd.succ {g : ℕ → N} (a : Bdd L F g) : Bdd L F fun k => g k + 1 :=
  (a.fst .const0).mono (F.all fun k => by simp)

theorem exists_rep {g : ℕ → N} (h : Bdd L F g) : ∃ x : L.Pt F, Rep x g := by
  obtain ⟨i, h⟩ := h
  exact Levels.point (L := L.levels) (fun k => g k + 1) (i := i) (F.mono (fun k h => by
    show (L.C k).D i (g k + 1)
    exact IList.low h.2 le_add_self h.1) (F.and h (deep (L := L) i)))

theorem q_at : F.big fun k => (L.levels.q F).at_ k = (L.C k).n (L.d k) + 1 := Levels.q_spec
theorem Rep.lt_q {x : L.Pt F} {g : ℕ → N} (a : Rep x g) (h : Bdd L F g) : (L.K F).lt x (L.levels.q F) := by
  obtain ⟨i, h⟩ := h
  exact K_lt.2 <| F.mono (fun k h => by
    obtain ⟨a, b, c, d⟩ := h
    show x.at_ k < _
    rw [a, b]; exact Peano.lt_succ.2 (c.trans (IList.n_mono d le_rfl))) (F.and a (F.and q_at (F.and h (deep (L := L) i))))
theorem rep_of_lt {x : L.Pt F} (h : (L.K F).lt x (L.levels.q F)) : ∃ g, Rep x g ∧ Bdd L F g := by
  have h := K_lt.1 h
  obtain ⟨i, hi⟩ := x.2
  have hi : F.big fun k => (L.C k).D i (x.at_ k) := hi
  have c : ∀ k, ∃ g, x.at_ k ≠ 0 → x.at_ k = g + 1 := fun k => by
    rcases Peano.zero_or_succ (x.at_ k) with e | ⟨g, e⟩
    · exact ⟨0, fun n => absurd e n⟩
    · exact ⟨g, fun _ => e⟩
  choose g hg using c
  have k1 : F.big fun k => 1 ≤ x.at_ k ∧ x.at_ k ≤ (L.C k).n i := F.mono (fun k h => by
    obtain ⟨a, l, b, d⟩ := h
    have l : x.at_ k < _ := l
    rw [b] at l
    exact (IList.low_iff d).1 ⟨a, Peano.lt_succ.1 l⟩) (F.and hi (F.and h (F.and q_at (deep (L := L) i))))
  exact ⟨g, F.mono (fun k h => hg k (Peano.one_le.1 h.1)) k1,
    i, F.mono (fun k h => by rw [← hg k (Peano.one_le.1 h.1)]; exact h.2) k1⟩

/-- The first limit label is the first upper label. -/
theorem omega_eq : (L.K F).omega = L.levels.q F := by
  have lim : (L.K F).Lim (L.levels.q F) := by
    unfold SetChain.Lim; rw [L.lt_eq]
    exact ⟨⟨_, Levels.p_lt_q⟩, Levels.q_lim⟩
  rcases (L.K F).tri (L.K F).omega (L.levels.q F) with h | h | h
  · exfalso
    obtain ⟨g, r, b⟩ := rep_of_lt h
    obtain ⟨⟨z, hz⟩, l⟩ := omega_lim (C := L.K F)
    obtain ⟨g', r', b'⟩ := rep_of_lt ((L.K F).trans hz h)
    have ne := (r'.lt r).1 hz
    choose p hp using fun k => Peano.zero_or_succ (g k)|>.elim (fun e => (⟨0, .inl e⟩ : ∃ p, g k = 0 ∨ g k = p + 1))
      (fun ⟨p, e⟩ => ⟨p, .inr e⟩)
    have e : F.big fun k => g k = p k + 1 := F.mono (fun k h => (hp k).resolve_left (fun e => by
      rw [e] at h; exact absurd h (not_lt.2 zero_le))) ne
    obtain ⟨v, rv⟩ := exists_rep (b.mono (g := p) (F.mono (fun k h => by rw [h]; exact le_self_add) e))
    obtain ⟨y, l1, l2⟩ := l v ((rv.lt r).2 (F.mono (fun k h => by rw [h]; exact lt_add_one _) e))
    obtain ⟨u, ru, _⟩ := rep_of_lt ((L.K F).trans l2 h)
    refine F.proper (F.mono (fun k h => ?_) (F.and e (F.and ((rv.lt ru).1 l1) ((ru.lt r).1 l2))))
    obtain ⟨e, a, b⟩ := h
    rw [e] at b; exact absurd (Peano.lt_succ.1 b) (not_le.2 a)
  · exact h
  · exact absurd h (omega_least lim)

/-- Numbers of the ultrapower as sets of the interpreted universe. -/
theorem exists_set_rep {g : ℕ → N} (h : Bdd L F g) : ∃ x : L.V F, Rep x.1 g := by
  obtain ⟨x, hx⟩ := exists_rep h
  exact ⟨⟨x, inV_omega (lt_le (omega_eq (L := L) (F := F) ▸ hx.lt_q h))⟩, hx⟩
theorem set_unique {x y : L.V F} {g : ℕ → N} (a : Rep x.1 g) (b : Rep y.1 g) : x = y := Subtype.ext (a.unique b)
theorem mem_nat_iff {x : L.V F} : (L.K F).Mem x (L.K F).nat ↔ ∃ g, Rep x.1 g ∧ Bdd L F g := by
  rw [mem_nat, omega_eq]; exact ⟨rep_of_lt, fun ⟨_, a, b⟩ => a.lt_q b⟩
theorem Rep.mem_iff {x y : L.V F} {g h : ℕ → N} (a : Rep x.1 g) (b : Rep y.1 h) (hb : Bdd L F h) :
    (L.K F).Mem x y ↔ F.big fun k => g k < h k := (nat_mem (mem_nat_iff.2 ⟨h, b, hb⟩) x).trans (a.lt b)

theorem zfc_minus : ZFCminus (L.K F).Mem := zfcMinus _

theorem Rep.isZero {x : L.V F} (a : Rep x.1 fun _ => 0) : IsZero (L.K F).Mem x := fun y h => by
  have l := Q_lt h
  obtain ⟨g, r, _⟩ := rep_of_lt ((L.K F).trans l (a.lt_q .const0))
  exact F.proper (F.mono (fun _ h => absurd h (not_lt.2 zero_le)) ((r.lt a).1 l))
theorem isZero_iff {x : L.V F} : IsZero (L.K F).Mem x ↔ Rep x.1 fun _ => 0 := by
  obtain ⟨z, hz⟩ := exists_set_rep (L := L) (F := F) .const0
  exact ⟨fun h => zfc_minus.zero_unique hz.isZero h ▸ hz, Rep.isZero⟩
theorem Rep.isSucc {x y : L.V F} {g : ℕ → N} (a : Rep x.1 g) (h : Bdd L F g) (b : Rep y.1 fun k => g k + 1) :
    IsSucc (L.K F).Mem x y := fun z => by
  rw [nat_mem (mem_nat_iff.2 ⟨_, b, h.succ⟩), nat_mem (mem_nat_iff.2 ⟨_, a, h⟩)]
  constructor
  · intro l
    obtain ⟨u, r, _⟩ := rep_of_lt ((L.K F).trans l (b.lt_q h.succ))
    rcases F.big_or.1 (F.mono (fun _ h => lt_or_eq_of_le (Peano.lt_succ.1 h)) ((r.lt b).1 l)) with k | k
    · exact .inl ((r.lt a).2 k)
    · exact .inr (set_unique (r.congr k) a)
  · have l : (L.K F).lt x.1 y.1 := (a.lt b).2 (F.all fun _ => lt_add_one _)
    rintro (k | rfl)
    · exact (L.K F).trans k l
    · exact l
theorem isSucc_iff {x y : L.V F} {g : ℕ → N} (a : Rep x.1 g) (h : Bdd L F g) :
    IsSucc (L.K F).Mem x y ↔ Rep y.1 fun k => g k + 1 := by
  obtain ⟨z, hz⟩ := exists_set_rep h.succ
  exact ⟨fun k => zfc_minus.succ_unique (a.isSucc h hz) k ▸ hz, a.isSucc h⟩

theorem num_iff {x : L.V F} : Num (L.K F).Mem x ↔ ∃ g, Rep x.1 g ∧ Bdd L F g := by
  constructor
  · intro h
    refine mem_nat_iff.1 (h _ (fun z hz => mem_nat_iff.2 ⟨_, isZero_iff.1 hz, .const0⟩) fun y z hy hz => ?_)
    obtain ⟨g, r, b⟩ := mem_nat_iff.1 hy
    exact mem_nat_iff.2 ⟨_, (isSucc_iff r b).1 hz, b.succ⟩
  · intro h a h0 hs
    by_contra n
    have hQ := avail_Q (C := L.K F)
    have aa := any a.1
    have ao := any (L.K F).omega
    obtain ⟨m, ⟨m1, m2⟩, l⟩ := Def.least (C := (L.K F).toChain)
      (A := fun x => (L.K F).lt x (L.K F).omega ∧ ¬(L.K F).Q a.1 x) (by dfn)
      ⟨x.1, (mem_nat x).1 (mem_nat_iff.2 h), n⟩
    obtain ⟨g, r, b⟩ := rep_of_lt (omega_eq (L := L) (F := F) ▸ m1)
    choose p hp using fun k => Peano.zero_or_succ (g k)|>.elim (fun e => (⟨0, .inl e⟩ : ∃ p, g k = 0 ∨ g k = p + 1))
      (fun ⟨p, e⟩ => ⟨p, .inr e⟩)
    obtain ⟨m', hm'⟩ := exists_set_rep b
    have em : m'.1 = m := hm'.unique r
    rcases F.big_or.1 (F.all hp) with e | e
    · exact m2 (em ▸ h0 m' (hm'.congr e).isZero)
    · have bp : Bdd L F p := b.mono (F.mono (fun k h => by rw [h]; exact le_self_add) e)
      obtain ⟨v, rv⟩ := exists_set_rep bp
      have lv : (L.K F).lt v.1 m := (rv.lt r).2 (F.mono (fun k h => by rw [h]; exact lt_add_one _) e)
      have : (L.K F).Q a.1 v.1 := by
        by_contra q; exact l v.1 ⟨(L.K F).trans lv m1, q⟩ lv
      exact m2 (em ▸ hs v m' this (rv.isSucc bp (hm'.congr e)))

/-! ### Internal induction -/

/-- Available relations are definable in the model on each standard sample. -/
theorem internal {R : L.Pt F → L.Pt F → Prop} (h : (L.K F).Avail R) (j : ℕ) :
    ∃ T : ℕ → N → N → Prop, (∀ k, D2 (T k)) ∧ ∀ x y, (L.K F).D j x → (L.K F).D j y →
      (R x y ↔ F.big fun k => T k (x.at_ k) (y.at_ k)) := by
  rw [L.D_eq]; exact L.def_vis F h j

theorem internal_def {R : L.Pt F → L.Pt F → Prop}
    (h : (L.K F).Def Any fun e : Fin 2 → L.Pt F => R (e 0) (e 1)) {j} (hj : 3 ≤ j) :
    ∃ T : ℕ → N → N → Prop, (∀ k, D2 (T k)) ∧ ∀ x y, (L.K F).D j x → (L.K F).D j y →
      (R x y ↔ F.big fun k => T k (x.at_ k) (y.at_ k)) := by
  obtain ⟨T, d, hT, h⟩ := h.param
  obtain ⟨i, hi⟩ := (L.K F).cover d
  obtain ⟨T0, d0, h0⟩ := internal (avail_Entry (C := (L.K F).toChain) 0) (j+2)
  obtain ⟨T1, d1, h1⟩ := internal (avail_Entry (C := (L.K F).toChain) 1) (j+2)
  obtain ⟨T2, d2, h2⟩ := internal hT (j+2+i)
  refine ⟨fun k x y => ∃ c, (L.C k).D (L.e (j+2)) c ∧ (T0 k x c ∧ T1 k y c) ∧ T2 k c (d.at_ k), fun k => ?_, fun x y hx hy => ?_⟩
  · have a0 := d0 k; have a1 := d1 k; have a2 := d2 k
    have aD := IList.def_D (C := L.C k) (L.e (j+2))
    show Dfn _; ar
  have up : ∀ {x}, (L.K F).D j x → (L.K F).D (j+2) x := mono (by omega)
  have code : ∀ c, (L.K F).Entry 0 x c → (L.K F).Entry 1 y c → (T c d ↔ R x y) := fun c a b =>
    h (cons x (cons y Fin.elim0)) c fun i => Fin.cases a (fun i => Fin.cases b (fun i => i.elim0) i) i
  refine Iff.trans ?_ (Levels.big_ex (L := L.levels) (i := L.e (j+2))
    (P := fun k c => (T0 k (x.at_ k) c ∧ T1 k (y.at_ k) c) ∧ T2 k c (d.at_ k))).symm
  constructor
  · intro r
    obtain ⟨c0, hc0⟩ := (L.K F).exists_code (cons x (cons y Fin.elim0))
    obtain ⟨c, hc, a, b⟩ := (avail_Entry (C := (L.K F).toChain) 0).flip.two_steps (avail_Entry 1).flip hj hx hy
      ⟨c0, hc0 0, hc0 1⟩
    exact ⟨c, K_D.1 hc, F.and (F.and ((h0 _ _ (up hx) hc).1 a) ((h1 _ _ (up hy) hc).1 b))
      ((h2 _ _ (mono (by omega) hc) (mono (by omega) hi)).1 ((code c a b).2 r))⟩
  · rintro ⟨c, hc, r⟩
    have hc : (L.K F).D (j+2) c := K_D.2 hc
    obtain ⟨r1, r2⟩ := F.big_and.1 r
    obtain ⟨r0, r1⟩ := F.big_and.1 r1
    exact (code c ((h0 _ _ (up hx) hc).2 r0) ((h1 _ _ (up hy) hc).2 r1)).1
      ((h2 _ _ (mono (by omega) hc) (mono (by omega) hi)).2 r2)

/-- **Induction along a definable function**, for relations of the interpreted
universe. -/
theorem num_induct {R : L.Pt F → L.Pt F → Prop}
    (hR : (L.K F).Def Any fun e : Fin 2 → L.Pt F => R (e 0) (e 1)) {f : ℕ → N → N} (hf : ∀ k, DF (f k))
    {h : ℕ → N} (hb : Bdd L F h) (fb : ∃ i, F.big fun k => ∀ b ≤ h k, f k b + 1 ≤ (L.C k).n i)
    (h0 : ∀ b y, Rep b (fun _ => 0) → Rep y (fun k => f k 0) → R b y)
    (hs : ∀ g, (F.big fun k => g k + 1 ≤ h k) → ∀ b y b' y', Rep b g → Rep y (fun k => f k (g k)) →
      Rep b' (fun k => g k + 1) → Rep y' (fun k => f k (g k + 1)) → R b y → R b' y')
    {b y : L.Pt F} (rb : Rep b h) (ry : Rep y fun k => f k (h k)) : R b y := by
  by_contra n
  obtain ⟨i1, hb⟩ := hb
  obtain ⟨i2, fb⟩ := fb
  obtain ⟨T, dT, e⟩ := internal_def hR (j := i1+i2+3) (by omega)
  have small : F.big fun k => ∀ g ≤ h k, g + 1 ≤ (L.C k).n (i1+i2+3) ∧ f k g + 1 ≤ (L.C k).n (i1+i2+3) :=
    F.mono (fun k q g l => ⟨(add_le_add_left l 1).trans (q.1.trans (IList.n_mono (by omega) q.2.2)),
      (q.2.1 g l).trans (IList.n_mono (by omega) q.2.2)⟩) (F.and hb (F.and fb (deep (L := L) (i1+i2+3))))
  -- the relation at a number at most `h`
  have key : ∀ (g : ℕ → N), (F.big fun k => g k ≤ h k) → ∀ {b y}, Rep b g → Rep y (fun k => f k (g k)) →
      (R b y ↔ F.big fun k => T k (g k + 1) (f k (g k) + 1)) := by
    intro g l b y rb ry
    have s : F.big fun k => g k + 1 ≤ (L.C k).n (i1+i2+3) ∧ f k (g k) + 1 ≤ (L.C k).n (i1+i2+3) :=
      F.mp (F.and small l) fun k h => h.1 _ h.2
    refine (e b y (rb.mem (F.big_and.1 s).1) (ry.mem (F.big_and.1 s).2)).trans ?_
    refine F.big_iff.1 (F.mono (fun k h => ?_) (F.and rb ry))
    rw [h.1, h.2]
  have reps : ∀ (g : ℕ → N), (F.big fun k => g k ≤ h k) →
      ∃ b y : L.Pt F, Rep b g ∧ Rep y fun k => f k (g k) := fun g l => by
    have s : F.big fun k => g k + 1 ≤ (L.C k).n (i1+i2+3) ∧ f k (g k) + 1 ≤ (L.C k).n (i1+i2+3) :=
      F.mp (F.and small l) fun k h => h.1 _ h.2
    obtain ⟨b, hb⟩ := exists_rep ⟨_, (F.big_and.1 s).1⟩
    obtain ⟨y, hy⟩ := exists_rep ⟨_, (F.big_and.1 s).2⟩
    exact ⟨b, y, hb, hy⟩
  let P k g := g ≤ h k ∧ ¬T k (g+1) (f k g + 1)
  have dP : ∀ k, D1 (P k) := fun k => by
    have a := dT k
    have b : D2 fun x y => f k x = y := hf k
    have : Dfn fun e : Fin 1 → N => e 0 ≤ h k ∧ ¬∃ v, f k (e 0) = v ∧ T k (e 0 + 1) (v + 1) := by
      refine .and (by ar) (.not (.ex (.and (.of2 b (.var 1) (.var 0)) (by ar))))
    exact this.iff fun e => by simp [P]
  have least : ∀ k, ∃ m, (∃ g, P k g) → P k m ∧ ∀ g, P k g → m ≤ g := fun k => by
    by_cases q : ∃ g, P k g
    · obtain ⟨m, a, b⟩ := Peano.least (dP k) q; exact ⟨m, fun _ => ⟨a, b⟩⟩
    · exact ⟨0, fun h => absurd h q⟩
  choose m hm using least
  have top : F.big fun k => P k (h k) := F.mono (fun k h => ⟨le_rfl, h⟩)
    (F.big_not.2 fun q => n ((key h (F.all fun _ => le_rfl) rb ry).2 q))
  have hm : F.big fun k => P k (m k) ∧ ∀ g, P k g → m k ≤ g := F.mono (fun k h => hm k ⟨_, h⟩) top
  have ml : F.big fun k => m k ≤ h k := F.mono (fun _ h => h.1.1) hm
  obtain ⟨b, y, rb, ry⟩ := reps m ml
  have bad : ¬R b y := fun r => F.proper (F.mono (fun k h => h.1.1.2 h.2) (F.and hm ((key m ml rb ry).1 r)))
  choose p hp using fun k => Peano.zero_or_succ (m k)|>.elim (fun e => (⟨0, .inl e⟩ : ∃ p, m k = 0 ∨ m k = p + 1))
    (fun ⟨p, e⟩ => ⟨p, .inr e⟩)
  rcases F.big_or.1 (F.all hp) with q | q
  · exact bad (h0 b y (rb.congr q) (ry.congr (F.mono (fun k h => by rw [h]) q)))
  · have pl : F.big fun k => p k + 1 ≤ h k := F.mp (F.and q ml) fun k q => by rw [← q.1]; exact q.2
    have pl' : F.big fun k => p k ≤ h k := F.mono (fun _ h => le_self_add.trans h) pl
    obtain ⟨b', y', rb', ry'⟩ := reps p pl'
    refine bad (hs p pl b' y' b y rb' ry' (rb.congr q) (ry.congr (F.mono (fun k h => by rw [h]) q))
      ((key p pl' rb' ry').2 (F.mono (fun k h => ?_) (F.and hm (F.and q pl')))))
    by_contra t
    have := h.1.2 (p k) ⟨h.2.2, t⟩
    rw [h.2.1] at this
    exact absurd this (not_le.2 (lt_add_one _))

/-- A relation of the universe satisfying the recursion of a definable function
is its graph. -/
theorem graph {A : ∀ M : Type u, (M → M → Prop) → M → M → M → Prop}
    (hA : ∀ {n} (i j l : Fin n), FO.{u} fun M mem e => A M mem (e i) (e j) (e l)) (a : L.V F)
    {f : ℕ → N → N} (hf : ∀ k, DF (f k)) {h : ℕ → N} (hb : Bdd L F h)
    (fb : ∃ i, F.big fun k => ∀ b ≤ h k, f k b + 1 ≤ (L.C k).n i)
    (h0 : ∀ z, IsZero (L.K F).Mem z → ∀ c, A _ (L.K F).Mem a z c ↔ Rep c.1 fun k => f k 0)
    (hs : ∀ g, (F.big fun k => g k + 1 ≤ h k) → ∀ b b' : L.V F, Rep b.1 g → IsSucc (L.K F).Mem b b' →
      (∀ c, A _ (L.K F).Mem a b c ↔ Rep c.1 fun k => f k (g k)) →
      ∀ c, A _ (L.K F).Mem a b' c ↔ Rep c.1 fun k => f k (g k + 1))
    {b : L.V F} (rb : Rep b.1 h) (c : L.V F) : A _ (L.K F).Mem a b c ↔ Rep c.1 fun k => f k (h k) := by
  obtain ⟨φ, hφ⟩ : FO.{u} (n := 3) fun M mem e => ∀ c, A M mem (e 2) (e 0) c ↔ c = e 1 :=
    .all (.bi (hA 3 1 0) (.eq 0 2))
  obtain ⟨P, hP, key⟩ := def_holds (C := L.K F) (m := 2) φ
    (fun i => Fin.cases (fun e => e 0) (fun i => Fin.cases (fun e => e 1) (fun _ _ => a.1) i) i)
    (fun i => Fin.cases (.var 0) (fun i => Fin.cases (.var 1) (fun _ => .con (any _)) i) i)
  have key : ∀ b y : L.V F, P (push b.1 (push y.1 Fin.elim0)) ↔ ∀ c, A _ (L.K F).Mem a b c ↔ c = y := fun b y =>
    (key _ (push b (push y (push a Fin.elim0))) fun i =>
      Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i) i).trans (hφ _ _ _)
  have bdf : ∀ g : ℕ → N, (F.big fun k => g k ≤ h k) → Bdd L F fun k => f k (g k) := fun g l =>
    fb.imp fun i h => F.mono (fun k h => h.1 _ h.2) (F.and h l)
  have sets : ∀ {x : L.Pt F} {g}, Rep x g → Bdd L F g → ∃ v : L.V F, v.1 = x := fun r b =>
    let ⟨v, hv⟩ := exists_set_rep b; ⟨v, hv.unique r⟩
  have eqv : ∀ {y : L.V F} {g}, Rep y.1 g → ∀ c : L.V F, c = y ↔ Rep c.1 g := fun r c =>
    ⟨fun e => e ▸ r, fun k => set_unique k r⟩
  obtain ⟨y, ry⟩ := exists_set_rep (bdf h (F.all fun _ => le_rfl))
  have := num_induct (R := fun b y => P (push b (push y Fin.elim0))) (hP.iff fun e => by
      rw [show push (e 0) (push (e 1) Fin.elim0) = e from
        funext fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i]) hf hb fb
    (fun b y rb ry => by
      obtain ⟨b, rfl⟩ := sets rb .const0
      obtain ⟨y, rfl⟩ := sets ry (bdf _ (F.all fun _ => zero_le))
      exact (key b y).2 fun c => (h0 b rb.isZero c).trans (eqv ry c).symm)
    (fun g l b y b' y' rb ry rb' ry' r => by
      have l' : F.big fun k => g k ≤ h k := F.mono (fun _ h => le_self_add.trans h) l
      have bg := hb.mono l'
      obtain ⟨b, rfl⟩ := sets rb bg
      obtain ⟨y, rfl⟩ := sets ry (bdf _ l')
      obtain ⟨b', rfl⟩ := sets rb' (hb.mono l)
      obtain ⟨y', rfl⟩ := sets ry' (bdf _ l)
      exact (key b' y').2 fun c => (hs g l b b' rb (rb.isSucc bg rb')
        (fun c => ((key b y).1 r c).trans (eqv ry c)) c).trans (eqv ry' c).symm)
    rb ry
  exact ((key b y).1 this c).trans (eqv ry c)

theorem add_iff {a b : L.V F} {u v : ℕ → N} (ra : Rep a.1 u) (rb : Rep b.1 v) (hu : Bdd L F u) (hv : Bdd L F v)
    (c : L.V F) : IsAdd (L.K F).Mem a b c ↔ Rep c.1 fun k => u k + v k := by
  have z := zfc_minus (L := L) (F := F)
  refine graph (A := fun _ mem => IsAdd mem) fo_add a (f := fun k b => u k + b)
    (fun k => by show Dfn _; ar) hv ?_ (fun w hw c => ?_) (fun g l b b' rb hb ih c => ?_) rb c
  · exact (hu.add hv).imp fun i h => F.mono (fun k h b l => le_trans (add_le_add_left (add_le_add_right l _) 1) h) h
  · rw [z.add_zero hw]
    exact ⟨fun e => e ▸ ra.congr (F.all fun _ => (add_zero _).symm),
      fun r => set_unique (r.congr (F.all fun _ => add_zero _)) ra⟩
  · have bg : Bdd L F fun k => u k + g k := hu.add (hv.mono (F.mono (fun _ h => le_self_add.trans h) l))
    rw [z.add_succ hb]
    refine ⟨fun ⟨y, hy, s⟩ => ?_, fun r => ?_⟩
    · exact ((isSucc_iff ((ih y).1 hy) bg).1 s).congr (F.all fun _ => add_assoc _ _ _)
    · obtain ⟨y, ry⟩ := exists_set_rep bg
      exact ⟨y, (ih y).2 ry, ry.isSucc bg (r.congr (F.all fun _ => (add_assoc _ _ _).symm))⟩

theorem mul_iff {a b : L.V F} {u v : ℕ → N} (ra : Rep a.1 u) (rb : Rep b.1 v) (hu : Bdd L F u) (hv : Bdd L F v)
    (c : L.V F) : IsMul (L.K F).Mem a b c ↔ Rep c.1 fun k => u k * v k := by
  have z := zfc_minus (L := L) (F := F)
  refine graph (A := fun _ mem => IsMul mem) fo_mul a (f := fun k b => u k * b)
    (fun k => by show Dfn _; ar) hv ?_ (fun w hw c => ?_) (fun g l b b' rb hb ih c => ?_) rb c
  · exact (hu.mul hv).imp fun i h => F.mono (fun k h b l => le_trans (add_le_add_left (mul_le_mul_right l _) 1) h) h
  · rw [z.mul_zero hw, isZero_iff]
    exact ⟨fun r => r.congr (F.all fun _ => (mul_zero _).symm), fun r => r.congr (F.all fun _ => mul_zero _)⟩
  · have bg : Bdd L F fun k => u k * g k := hu.mul (hv.mono (F.mono (fun _ h => le_self_add.trans h) l))
    rw [z.mul_succ hb]
    refine ⟨fun ⟨y, hy, s⟩ => ?_, fun r => ?_⟩
    · exact ((add_iff ((ih y).1 hy) ra bg hu c).1 s).congr (F.all fun _ => (mul_add_one _ _).symm)
    · obtain ⟨y, ry⟩ := exists_set_rep bg
      exact ⟨y, (ih y).2 ry, (add_iff ry ra bg hu c).2 (r.congr (F.all fun _ => mul_add_one _ _))⟩

/-! ### Truth of sentences -/

/-- Values of terms agree. -/
theorem term_iff {n} (t : ArTerm Empty n) {e : Fin n → L.V F} {g : Fin n → ℕ → N}
    (r : ∀ i, Rep (e i).1 (g i)) (b : ∀ i, Bdd L F (g i)) :
    Bdd L F (fun k => t.val (fun c : Empty => (c.elim : N)) fun i => g i k) ∧
      ∀ x, t.In (L.K F).Mem e x ↔ Rep x.1 fun k => t.val (fun c : Empty => (c.elim : N)) fun i => g i k := by
  induction t with
  | var i => exact ⟨b i, fun x => ⟨fun h => (show x = e i from h) ▸ r i, fun h => set_unique h (r i)⟩⟩
  | con c => exact c.elim
  | zero => exact ⟨.const0, fun x => isZero_iff⟩
  | one =>
    refine ⟨Bdd.const0.succ.mono (F.all fun _ => by simp [ArTerm.val]), fun x => ⟨?_, fun h => ?_⟩⟩
    · rintro ⟨z, hz, s⟩
      exact ((isSucc_iff (isZero_iff.1 hz) .const0).1 s).congr (F.all fun _ => zero_add _)
    · obtain ⟨z, hz⟩ := exists_set_rep (L := L) (F := F) .const0
      exact ⟨z, hz.isZero, hz.isSucc .const0 (h.congr (F.all fun _ => (zero_add _).symm))⟩
  | add s t ih jh =>
    refine ⟨ih.1.add jh.1, fun x => ⟨?_, fun h => ?_⟩⟩
    · rintro ⟨y, z, hy, hz, a⟩
      exact (add_iff ((ih.2 y).1 hy) ((jh.2 z).1 hz) ih.1 jh.1 x).1 a
    · obtain ⟨y, hy⟩ := exists_set_rep ih.1
      obtain ⟨z, hz⟩ := exists_set_rep jh.1
      exact ⟨y, z, (ih.2 y).2 hy, (jh.2 z).2 hz, (add_iff hy hz ih.1 jh.1 x).2 h⟩
  | mul s t ih jh =>
    refine ⟨ih.1.mul jh.1, fun x => ⟨?_, fun h => ?_⟩⟩
    · rintro ⟨y, z, hy, hz, a⟩
      exact (mul_iff ((ih.2 y).1 hy) ((jh.2 z).1 hz) ih.1 jh.1 x).1 a
    · obtain ⟨y, hy⟩ := exists_set_rep ih.1
      obtain ⟨z, hz⟩ := exists_set_rep jh.1
      exact ⟨y, z, (ih.2 y).2 hy, (jh.2 z).2 hz, (mul_iff hy hz ih.1 jh.1 x).2 h⟩

end ILists

/-- Existential subformulas with parameters up to `a` have witnesses up to `b`. -/
def Grow (N : Type u) [CommSemiring N] [LinearOrder N] : {n : ℕ} → ArFml Empty n → N → N → Prop
  | _, .eq _ _, _, _ => True
  | _, .lt _ _, _, _ => True
  | _, .and φ ψ, a, b => Grow N φ a b ∧ Grow N ψ a b
  | _, .not φ, a, b => Grow N φ a b
  | _, .ex φ, a, b => (∀ e, (∀ i, e i ≤ a) → (∃ x, φ.Sat (fun c : Empty => (c.elim : N)) (push x e)) →
      ∃ x ≤ b, φ.Sat (fun c : Empty => (c.elim : N)) (push x e)) ∧ Grow N φ a b

namespace ILists
variable {s : ℕ} {L : ILists N s} {F : Ultra}

/-- **The witness criterion.** Truth in the model is truth in the universe. -/
theorem sat_iff {n} (φ : ArFml Empty n) (w : ∀ k i, i < L.d k → Grow N φ ((L.C k).n i) ((L.C k).n (i+1)))
    {e : Fin n → L.V F} {g : Fin n → ℕ → N} (r : ∀ i, Rep (e i).1 (g i)) (b : ∀ i, Bdd L F (g i)) :
    (F.big fun k => φ.Sat (fun c : Empty => (c.elim : N)) fun i => g i k) ↔ φ.In (L.K F).Mem e := by
  induction φ with
  | eq s t =>
    obtain ⟨bs, hs⟩ := term_iff s r b
    obtain ⟨_, ht⟩ := term_iff t r b
    refine ⟨fun h => ?_, fun ⟨x, h, k⟩ => ((hs x).1 h).eq ((ht x).1 k)⟩
    obtain ⟨x, hx⟩ := exists_set_rep bs
    exact ⟨x, (hs x).2 hx, (ht x).2 (hx.congr h)⟩
  | lt s t =>
    obtain ⟨bs, hs⟩ := term_iff s r b
    obtain ⟨bt, ht⟩ := term_iff t r b
    refine ⟨fun h => ?_, fun ⟨x, y, h, k, l⟩ => (((hs x).1 h).mem_iff ((ht y).1 k) bt).1 l⟩
    obtain ⟨x, hx⟩ := exists_set_rep bs
    obtain ⟨y, hy⟩ := exists_set_rep bt
    exact ⟨x, y, (hs x).2 hx, (ht y).2 hy, (hx.mem_iff hy bt).2 h⟩
  | and φ ψ ih jh =>
    exact F.big_and.trans (and_congr (ih (fun k i h => (w k i h).1) r b) (jh (fun k i h => (w k i h).2) r b))
  | not φ ih => exact F.big_not.trans (not_congr (ih w r b))
  | @ex n φ ih =>
    have cons : ∀ {x : L.V F} {u : ℕ → N}, Rep x.1 u → Bdd L F u →
        ((F.big fun k => φ.Sat (fun c : Empty => (c.elim : N)) (push (u k) fun i => g i k)) ↔
          φ.In (L.K F).Mem (push x e)) := fun {x u} rx bx => by
      have := ih (fun k i h => (w k i h).2) (e := push x e) (g := push u g)
        (fun i => Fin.cases rx r i) (fun i => Fin.cases bx b i)
      rw [← this]
      refine iff_of_eq (congrArg F.big (funext fun k => congrArg _ (funext fun i => ?_)))
      exact Fin.cases rfl (fun _ => rfl) i
    constructor
    · intro h
      -- one standard size bounds all the parameters
      have bound : ∀ {n} {g : Fin n → ℕ → N}, (∀ i, Bdd L F (g i)) → ∃ j, F.big fun k => ∀ i, g i k ≤ (L.C k).n j := by
        intro n
        induction n with
        | zero => exact fun _ => ⟨0, F.all fun _ i => i.elim0⟩
        | succ n ih =>
          intro g b
          obtain ⟨j, hj⟩ := ih fun i => b i.succ
          obtain ⟨j', hj'⟩ := b 0
          refine ⟨j+j', F.mono (fun k h i => ?_) (F.and hj (F.and hj' (deep (L := L) (j+j'))))⟩
          exact Fin.cases ((le_self_add.trans h.2.1).trans (IList.n_mono (by omega) h.2.2))
            (fun i => (h.1 i).trans (IList.n_mono (by omega) h.2.2)) i
      obtain ⟨j, hj⟩ := bound b
      have c : ∀ k, ∃ u, (∃ x ≤ (L.C k).n (j+1), φ.Sat (fun c : Empty => (c.elim : N)) (push x fun i => g i k)) →
          u ≤ (L.C k).n (j+1) ∧ φ.Sat (fun c : Empty => (c.elim : N)) (push u fun i => g i k) := fun k => by
        by_cases q : ∃ x ≤ (L.C k).n (j+1), φ.Sat (fun c : Empty => (c.elim : N)) (push x fun i => g i k)
        · obtain ⟨u, h⟩ := q; exact ⟨u, fun _ => h⟩
        · exact ⟨0, fun h => absurd h q⟩
      choose u hu using c
      have hu : F.big fun k => u k ≤ (L.C k).n (j+1) ∧ φ.Sat (fun c : Empty => (c.elim : N)) (push (u k) fun i => g i k) :=
        F.mono (fun k h => hu k ((w k j (by omega)).1 _ h.1 h.2.1)) (F.and hj (F.and h (deep (L := L) (j+1))))
      obtain ⟨j', _, sq⟩ := L.sq F (j+1)
      have bu : Bdd L F u := ⟨j', F.mono (fun k h => (add_le_add_left h.1.1 1).trans
        ((le_mul_of_one_le_right zero_le le_add_self).trans h.2)) (F.and hu sq)⟩
      obtain ⟨x, hx⟩ := exists_set_rep bu
      exact ⟨x, num_iff.2 ⟨u, hx, bu⟩, (cons hx bu).1 (F.big_and.1 hu).2⟩
    · rintro ⟨x, hx, h⟩
      obtain ⟨u, ru, bu⟩ := num_iff.1 hx
      exact F.mono (fun k h => ⟨_, h⟩) ((cons ru bu).2 h)

/-- The interpreted universe has the truth value of `σ` in the model. -/
theorem omega_iff (σ : ArFml Empty 0) (w : ∀ k i, i < L.d k → Grow N σ ((L.C k).n i) ((L.C k).n (i+1))) :
    σ.Omega (L.K F).Mem ↔ σ.True N := by
  refine (sat_iff σ w (e := Fin.elim0) (g := Fin.elim0) (fun i => i.elim0) (fun i => i.elim0)).symm.trans ?_
  have : (fun i : Fin 0 => (Fin.elim0 i : ℕ → N) 0) = Fin.elim0 := funext fun i => i.elim0
  constructor
  · intro h
    refine F.const (F.mono (fun k h => ?_) h)
    exact (congrArg (σ.Sat _) (funext fun i => i.elim0)).mp h
  · intro h
    exact F.all fun k => (congrArg (σ.Sat _) (funext fun i => i.elim0)).mp h

end ILists
end Samples
