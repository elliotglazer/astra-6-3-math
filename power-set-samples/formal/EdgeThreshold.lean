import EdgeArithmetic
import Reserve

/-! **The schemes for diameter edges prove exactly the arithmetic of ZFC**, or of
ZFC without Power Set if the projection stops one sample after the tested part.
The lists are those of the six-vertex rule. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples
open Existence (T)

/-- A first member of a class of types is determined by its type of the next rank. -/
theorem typ_first {O : Type v} [LinearOrder O] {E : O → O → Prop} {q R : ℕ} (h : q + 1 ≤ R) {x y a : O}
    (e : typ E R x a = typ E R y a) (l : ∀ z, typ E q z a = typ E q y a → y ≤ z) : x = y := by
  refine le_antisymm (not_lt.1 fun k => ?_) (l x (ty_down (by omega) e))
  have e : typ E (q+1) x a = typ E (q+1) y a := ty_down h e
  have : (typ E q x y, typ E q y a) ∈ (typ E (q+1) y a).2 := by rw [← e]; exact ⟨y, trivial, rfl⟩
  obtain ⟨w, _, ew⟩ := this
  have b := iff_of_eq (Prod.ext_iff.1 (Prod.ext_iff.1 (ty_down (Nat.zero_le _) (Prod.ext_iff.1 ew).1)).2).1
  exact absurd (b.1 k) (not_lt.2 (l w (Prod.ext_iff.1 ew).2.symm))

namespace IList
variable {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
  [CanonicallyOrderedAdd N] {d : ℕ} {C : IList N d}

/-- Samples past the last one are equal to it. -/
theorem D_past {i j x} (hj : d ≤ j) (h : C.D i x) : C.D j x := by
  have : C.D (i+j) x := by
    induction j with
    | zero => exact h
    | succ j ih =>
      by_cases k : d ≤ j
      · exact D_mono (ih k)
      · have up : ∀ m, C.D (i+m) x := fun m => by
          induction m with
          | zero => exact h
          | succ m ih => exact D_mono ih
        exact up _
  unfold D at this ⊢
  rw [min_eq_right (by omega : d ≤ i+j)] at this
  rw [min_eq_right hj]; exact this
end IList

namespace Shadow
variable {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
  [CanonicallyOrderedAdd N] [Peano N] {d : ℕ} {C : IList N d} {m : ℕ} {O : Type v} [LinearOrder O] (s : Shadow C m O)
include s

/-- Each label has the type of a first member in the next sample. -/
theorem exists_first {i a z q} (hi : i < d) (hq : q ≤ d) (ha : C.D i a) (hz : C.D (i+2) z) (hi2 : i + 2 ≤ d) :
    ∃ x, C.D (i+1) x ∧ x ≤ z ∧ typ s.E q (s.φ x) (s.φ a) = typ s.E q (s.φ z) (s.φ a) ∧
      ∀ y, typ s.E q y (s.φ a) = typ s.E q (s.φ z) (s.φ a) → s.φ x ≤ y := by
  let Θ : Set (T d) := {t | ∃ y, t = typ s.E d y (s.φ a) ∧ typ s.E q y (s.φ a) = typ s.E q (s.φ z) (s.φ a)}
  have mem : ∀ y, typ s.E d y (s.φ a) ∈ Θ ↔ typ s.E q y (s.φ a) = typ s.E q (s.φ z) (s.φ a) := fun y =>
    ⟨fun ⟨w, e, h⟩ => (ty_down hq e).trans h, fun h => ⟨y, rfl, h⟩⟩
  obtain ⟨x, hx, mx, l⟩ := (s.base hi).first _ (s.mem hi.le ha) Θ ⟨s.φ z, (mem _).2 rfl⟩
  obtain ⟨x, dx, rfl⟩ := s.label (by omega) hx
  exact ⟨x, dx, (s.le_iff (up (by omega) dx) (up hi2 hz)).1 (l _ ((mem _).2 rfl)), (mem _).1 mx, fun y h => l y ((mem y).2 h)⟩

/-- A face has a member in the middle sample. -/
theorem exists_lface {i A b l} (hi : i + 2 ≤ d) (hb : C.D i b) (hA : C.Tab (i+2) A) :
    ∃ x, C.D (i+1) x ∧ C.LFace (i+2) A b l x := by
  have hb2 : C.D (i+2) b := up (by omega) hb
  let q := d - (i+2)
  -- the first members of the classes of types are finitely many
  let W : Set N := {x | C.D (i+1) x ∧ ∀ y, typ s.E q y (s.φ b) = typ s.E q (s.φ x) (s.φ b) → s.φ x ≤ y}
  have fW : W.Finite := by
    have := T.finite q
    refine Set.Finite.of_finite_image (Set.toFinite ((fun x => typ s.E q (s.φ x) (s.φ b)) '' W)) fun x hx y hy e => ?_
    have hx' : C.D d x := up (by omega) hx.1
    have hy' : C.D d y := up (by omega) hy.1
    exact le_antisymm ((s.le_iff hx' hy').1 (hx.2 _ e.symm)) ((s.le_iff hy' hx').1 (hy.2 _ e))
  have get : ∀ z, C.D (i+2) z → ∃ x ∈ W, x ≤ z ∧ A x b = A z b := fun z hz => by
    obtain ⟨x, hx, l, e, f⟩ := s.exists_first (q := q) (by omega) (by omega) hb hz hi
    exact ⟨x, ⟨hx, fun y h => f y (h.trans e)⟩, l,
      s.tab_typ hA hi x b z b (C.D_mono hx) hb2 hz hb2 (.inr (C.D_mono hb)) (.inr (C.D_mono hb)) e⟩
  let R (x y : N) := A x b + l * y ≤ A y b + l * x
  have tr : ∀ x y z, R x y → R y z → R x z := fun x y z h k => by
    refine le_of_add_le_add_right (a := A y b + l * y) ?_
    calc A x b + l * z + (A y b + l * y) = (A x b + l * y) + (A y b + l * z) := by ring
      _ ≤ (A y b + l * x) + (A z b + l * y) := add_le_add h k
      _ = _ := by ring
  obtain ⟨w, hw, _⟩ := get 1 (C.one_mem _)
  obtain ⟨x, hx, h⟩ := Cycle.exists_max tr fW.toFinset.toList
    (by simpa using Set.nonempty_iff_ne_empty.1 ⟨w, hw⟩) fun x _ y _ => le_total _ _
  have hx : x ∈ W := by simpa using hx
  refine ⟨x, hx.1, C.D_mono hx.1, fun z hz => ?_⟩
  obtain ⟨y, hy, l', e⟩ := get z hz
  have := h y (by simpa using hy)
  calc A z b + l * x = A y b + l * x := by rw [e]
    _ ≤ A x b + l * y := this
    _ ≤ A x b + l * z := add_le_add_right (mul_le_mul_right l' l) _

/-- Tilted faces are traces of classes given by types. -/
theorem lface {i A b l} (hi : i + 2 ≤ d) (hb : C.D i b) (hA : C.Tab (i+2) A) :
    ∃ Θ : Set (T d), ∀ x, C.LFace (i+2) A b l x ↔ C.D (i+2) x ∧ typ s.E d (s.φ x) (s.φ b) ∈ Θ := by
  have hb2 : C.D (i+2) b := up (by omega) hb
  have old : C.D (i+2-1) b := C.D_mono hb
  refine ⟨{t | ∃ x, C.LFace (i+2) A b l x ∧ t = typ s.E d (s.φ x) (s.φ b)}, fun x =>
    ⟨fun h => ⟨h.1, x, h, rfl⟩, fun ⟨hx, y, hy, e⟩ => ⟨hx, fun z hz => ?_⟩⟩⟩
  have eA := s.tab_typ hA hi x b y b hx hb2 hy.1 hb2 (.inr old) (.inr old) (ty_down (by omega) e)
  have le : l * x ≤ l * y := by
    rcases (zero_le : 0 ≤ l).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    -- with a positive tilt the members of the face are first in their classes
    obtain ⟨w, hw, lw, ew, f⟩ := s.exists_first (q := d - (i+2)) (by omega) (by omega) hb hy.1 hi
    have k := hy.2 w (C.D_mono hw)
    rw [s.tab_typ hA hi w b y b (C.D_mono hw) hb2 hy.1 hb2 (.inr old) (.inr old) ew] at k
    have : y ≤ w := le_of_mul_le_mul_left (le_of_add_le_add_left k) h
    obtain rfl := le_antisymm this lw
    have := typ_first (q := d - (i+2)) (by omega) e f
    exact mul_le_mul_right ((s.le_iff (up hi hx) (up hi hy.1)).1 this.le) l
  rw [eA]
  exact (add_le_add_right le _).trans (hy.2 z hz)

/-- **Such lists satisfy the diameter-edge rule**, if the target stays within the
samples on which late members agree. -/
theorem edge {r : ℕ} (hr : 1 ≤ r) (hr2 : r ≤ 2) {K : ℕ → N → N → Prop}
    (hK : ∀ i b k, C.D i b → K i b k → C.D (i+r+1+m) k ∧ k ≤ b) : C.EdgeTests r K := by
  intro i A b l hi hb hA pres
  obtain ⟨Θ, f⟩ := s.lface (l := l) hi hb hA
  obtain ⟨y, hy, fy⟩ := s.exists_lface (l := l) hi hb hA
  let j := min (i+r-1) (d-2)
  have hj : i ≤ j := by omega
  rcases s.dich (i := j) Θ (by omega) (up hj hb) (up hj hb) with h | ⟨u, v, ⟨du, dv⟩, ⟨mu, mv⟩, ne, ⟨lu, lv⟩, e⟩
  · obtain ⟨t, ht, _, k⟩ := s.row hi hb h
    have k : ∀ x, C.D (i+2) x → (C.E t x ↔ C.LFace (i+2) A b l x) := fun x hx =>
      (k x hx).trans ((f x).trans (and_iff_right hx)).symm
    exact ⟨t, y, ⟨ht, hy⟩, (k y (C.D_mono hy)).2 fy, k⟩
  · -- two members with the same projection
    have bd : ∀ {x}, C.D (j+1) x → x < 2 * C.n d + 1 := fun h => Peano.lt_succ.2 (C.D_le h)
    refine (pres.no_twins (u := u) (v := v) ⟨up (by omega) du, (f u).2 ⟨up (by omega) du, mu⟩⟩
      ⟨up (by omega) dv, (f v).2 ⟨up (by omega) dv, mv⟩⟩ (bd du) (bd dv) ne fun k hk => ?_).elim
    obtain ⟨dk, lk⟩ := hK i b k hb hk
    have dk : C.D (j+2+m) k := by
      by_cases q : i + r - 1 ≤ d - 2
      · rwa [show j+2+m = i+r+1+m by omega]
      · exact C.D_past (by omega) dk
    rw [C.gram_lt (lk.trans_lt lu), C.gram_lt (lk.trans_lt lv)]
    simp only [e k dk lk]
end Shadow

/-! ### The comparison -/
universe u

/-- `σ` holds in every model of Peano arithmetic with the selection scheme for
lists with the property `P`. -/
def RuleProves (P : ∀ {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
    [CanonicallyOrderedAdd N] {d : ℕ}, IList N d → Prop) (σ : ArFml Empty 0) : Prop :=
  ∀ (N : Type u) [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N] [CanonicallyOrderedAdd N] [Peano N],
    SelectionOf N P → σ.True N
/-- The same for the eventual scheme. -/
def RuleEventually (P : ∀ {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
    [CanonicallyOrderedAdd N] {d : ℕ}, IList N d → Prop) (σ : ArFml Empty 0) : Prop :=
  ∀ (N : Type u) [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N] [CanonicallyOrderedAdd N] [Peano N],
    EventualOf N P → σ.True N

/-- **The eventual scheme for diameter edges holds at the natural numbers of every
model of ZF**, for one test on three samples with the full target. -/
theorem edgePasses_eventual (M : Type u) [Uni M] [Uni.Power M] : EventualOf (Om M) fun C => C.EdgePasses := fun d x hx =>
  (eventual_shadow M d d x hx).mono fun C ⟨s⟩ => by
    refine s.edge (r := 2) (K := fun _ b k => 1 ≤ k ∧ k ≤ b) (by omega) le_rfl fun i b k hb h => ?_
    exact ⟨C.D_past (by omega) (s.all h.1 (h.2.trans (C.D_le hb))), h.2⟩

/-- The same for sampled targets of any depth. -/
theorem edgeTests_eventual (M : Type u) [Uni M] [Uni.Power M] {r m : ℕ} (hr : 1 ≤ r) (hr2 : r ≤ 2) :
    EventualOf (Om M) fun C => C.EdgeTests r (C.sampled r m) := fun d x hx =>
  (eventual_shadow M m d x hx).mono fun C ⟨s⟩ => s.edge hr hr2 fun i _ k _ h =>
    ⟨by have := C.D_mono h.1; rwa [show i+r+1+m = i+r+m+1 by omega], h.2⟩

/-- **Without Power Set** this holds for targets one sample past the tested part. -/
theorem edgeTests_eventual_minus (M : Type u) [Uni M] {r : ℕ} (hr : 1 ≤ r) (hr2 : r ≤ 2) :
    EventualOf (Om M) fun C => C.EdgeTests r (C.sampled r 1) := fun d x hx =>
  (eventual_shadow_minus M d x hx).mono fun _ ⟨s⟩ => s.edge hr hr2 fun _ _ _ _ h => h

theorem RuleEventually.of_proves {P : ∀ {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
    [CanonicallyOrderedAdd N] {d : ℕ}, IList N d → Prop} {σ : ArFml Empty 0} (h : RuleProves.{u} P σ) :
    RuleEventually.{u} P σ := fun N _ _ _ _ _ k => h N k.selection

/-- **One diameter-edge test on three samples has exactly the arithmetic
consequences of ZFC.** -/
theorem edge_iff_zfc (σ : ArFml Empty 0) : RuleProves.{u} (fun C => C.EdgePasses) σ ↔ ZFCProves.{u} σ :=
  ⟨fun h M mem ax =>
    letI : Uni M := ⟨mem, ax.toZFminus⟩
    haveI : Uni.Power M := ⟨ax.powerSet⟩
    (Om.omega_iff (M := M) σ).2 (h (Om M) (edgePasses_eventual M).selection),
    fun h _ _ _ _ _ _ k => edgePasses_zfc_arithmetic k h⟩

theorem edge_eventual_iff_zfc (σ : ArFml Empty 0) : RuleEventually.{u} (fun C => C.EdgePasses) σ ↔ ZFCProves.{u} σ :=
  ⟨fun h M mem ax =>
    letI : Uni M := ⟨mem, ax.toZFminus⟩
    haveI : Uni.Power M := ⟨ax.powerSet⟩
    (Om.omega_iff (M := M) σ).2 (h (Om M) (edgePasses_eventual M)),
    fun h => .of_proves ((edge_iff_zfc σ).2 h)⟩

/-- **The threshold for sampled targets.** With dimension tested on sample `i+r`,
for `r` one or two, a target in sample `i+r+m` gives exactly the arithmetic of
ZFC when `m` is at least two. -/
theorem edge_sampled_iff_zfc {r m : ℕ} (hr : 1 ≤ r) (hr2 : r ≤ 2) (hm : 2 ≤ m) (σ : ArFml Empty 0) :
    RuleProves.{u} (fun C => C.EdgeTests r (C.sampled r m)) σ ↔ ZFCProves.{u} σ :=
  ⟨fun h M mem ax =>
    letI : Uni M := ⟨mem, ax.toZFminus⟩
    haveI : Uni.Power M := ⟨ax.powerSet⟩
    (Om.omega_iff (M := M) σ).2 (h (Om M) (edgeTests_eventual M hr hr2).selection),
    fun h _ _ _ _ _ _ k => edge_zfc_arithmetic hr hm k h⟩

theorem edge_sampled_eventual_iff_zfc {r m : ℕ} (hr : 1 ≤ r) (hr2 : r ≤ 2) (hm : 2 ≤ m) (σ : ArFml Empty 0) :
    RuleEventually.{u} (fun C => C.EdgeTests r (C.sampled r m)) σ ↔ ZFCProves.{u} σ :=
  ⟨fun h M mem ax =>
    letI : Uni M := ⟨mem, ax.toZFminus⟩
    haveI : Uni.Power M := ⟨ax.powerSet⟩
    (Om.omega_iff (M := M) σ).2 (h (Om M) (edgeTests_eventual M hr hr2)),
    fun h => .of_proves ((edge_sampled_iff_zfc hr hr2 hm σ).2 h)⟩

/-- For `m = 1` it gives exactly the arithmetic of ZFC without Power Set. -/
theorem edge_sampled_iff_zfcMinus {r : ℕ} (hr : 1 ≤ r) (hr2 : r ≤ 2) (σ : ArFml Empty 0) :
    RuleProves.{u} (fun C => C.EdgeTests r (C.sampled r 1)) σ ↔ ZFCminusProves.{u} σ :=
  ⟨fun h M mem ax =>
    letI : Uni M := ⟨mem, ax.toZFminus⟩
    (Om.omega_iff (M := M) σ).2 (h (Om M) (edgeTests_eventual_minus M hr hr2).selection),
    fun h _ _ _ _ _ _ k => edge_zfcMinus_arithmetic hr le_rfl k h⟩

theorem edge_sampled_eventual_iff_zfcMinus {r : ℕ} (hr : 1 ≤ r) (hr2 : r ≤ 2) (σ : ArFml Empty 0) :
    RuleEventually.{u} (fun C => C.EdgeTests r (C.sampled r 1)) σ ↔ ZFCminusProves.{u} σ :=
  ⟨fun h M mem ax =>
    letI : Uni M := ⟨mem, ax.toZFminus⟩
    (Om.omega_iff (M := M) σ).2 (h (Om M) (edgeTests_eventual_minus M hr hr2)),
    fun h => .of_proves ((edge_sampled_iff_zfcMinus hr hr2 σ).2 h)⟩

end Samples
