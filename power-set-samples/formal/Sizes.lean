import OneMotion
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! **Sizes of passing lists.** The rows demanded by clause (a) are different, so
sizes grow by a factor of more than five while two samples follow. For three
sizes this is the only condition. -/

open Classical

namespace Samples
open Rule (bit_range)

namespace Choice
variable {d : ℕ} {C : Choice d}

theorem D_iff {i x : ℕ} (hi : i ≤ d) : C.D i x ↔ (1 ≤ x ∧ x ≤ C.n i) ∨ C.Up i x := by
  unfold D; rw [Nat.min_eq_left hi]

/-- **Sizes grow.** If two samples follow sample `i` then the next one has more
than `5 * n i` labels in each half. This needs only both orders and a table with
a large diagonal. -/
theorem Tests.grow {W : ℕ → (ℕ → ℕ → ℤ) → Prop} {s i : ℕ} (h : C.Tests W s) (hi : i + 2 ≤ d)
    (lt : W (i+2) fun x y => bit (x < y)) (gt : W (i+2) fun x y => -1 * bit (y < x)) {T : ℕ → ℕ → ℤ} (hT : W (i+2) T)
    (eT : ∀ x y, C.D (i+2) x → C.D (i+2) y → T x y = if x = y then ((4 * C.n d : ℕ) : ℤ) else bit (¬(C.E y x ∨ C.E x y)))
    (e0 : {x | C.Up i x}.ncard = C.n i)
    (e1 : {x | C.Up (i+1) x}.ncard = C.n (i+1)) : 5 * C.n i + 1 ≤ C.n (i+1) := by
  have fin : ∀ i, {x | C.Up i x}.Finite := fun i => (Finset.finite_toSet (Finset.range (2 * C.n d + 1))).subset fun x h =>
    Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (C.up h).2))
  let U (i : ℕ) : Finset ℕ := (fin i).toFinset
  have mU : ∀ {i x}, x ∈ U i ↔ C.Up i x := fun {i x} => (fin i).mem_toFinset
  have cU : ∀ i, (U i).card = {x | C.Up i x}.ncard := fun i => (Set.ncard_eq_toFinset_card _ (fin i)).symm
  have g0 := C.grow (i := i) (by omega)
  have g1 : C.n (i+1) < C.n (i+2) := C.grow (i := i+1) (by omega)
  have gd := C.n_mono (i := i+2) (j := d) hi le_rfl
  have p0 : 0 < C.n i := Nat.lt_of_lt_of_le C.pos (C.n_mono (Nat.zero_le i) (by omega))
  let q := C.n d + 1
  have hq : C.D i q := by
    have : ∀ j, j ≤ d → C.Up j q := fun j => by
      induction j with
      | zero => exact fun _ => C.up_first
      | succ j ih => exact fun h => C.up_mono h (ih (by omega))
    exact (D_iff (by omega)).2 (.inr (this i (by omega)))
  have up2 : ∀ {x}, C.D i x → C.D (i+2) x := fun h => C.D_mono (C.D_mono h)
  have m1 : ∀ {x}, 1 ≤ x → x ≤ C.n (i+2) → C.D (i+2) x := fun a b => (D_iff hi).2 (.inl ⟨a, b⟩)
  -- a demanded row is met by an upper label new in the next sample
  let G := U (i+1) \ U i
  have new : ∀ {t}, C.D (i+1) t → (∀ c, C.D i c → c < t) → t ∈ G := fun {t} ht l => by
    refine Finset.mem_sdiff.2 ⟨mU.2 (((D_iff (by omega)).1 ht).resolve_left fun k => ?_), fun k => ?_⟩
    · have := l q hq; omega
    · exact absurd (l t ((D_iff (by omega)).2 (.inr (mU.1 k)))) (lt_irrefl _)
  let F := Finset.Icc 1 (C.n i) ∪ U i
  have mF : ∀ {x}, x ∈ F ↔ C.D i x := fun {x} => by
    rw [D_iff (by omega), Finset.mem_union, Finset.mem_Icc, mU]
  have cF : F.card = 2 * C.n i := by
    rw [Finset.card_union_of_disjoint, Nat.card_Icc, cU, e0]; · omega
    exact Finset.disjoint_left.2 fun x hx hy => by
      have := (Finset.mem_Icc.1 hx).2; have := (C.up (mU.1 hy)).1; omega
  let M := C.n (i+2)
  have M0 : M ∉ F := fun h => by
    rcases (D_iff (by omega)).1 (mF.1 h) with h | h
    · have := h.2; omega
    · have := (C.up h).1; omega
  have F0 : 0 ∉ insert M F := fun h => by
    rcases Finset.mem_insert.1 h with h | h
    · omega
    · have := C.D_pos (mF.1 h); omega
  let P := insert 0 (insert M F)
  have cP : P.card = 2 * C.n i + 2 := by rw [Finset.card_insert_of_notMem F0, Finset.card_insert_of_notMem M0, cF]
  have mP : ∀ {v}, v ∈ P → 0 < v → C.D (i+2) v := fun {v} h v0 => by
    rcases Finset.mem_insert.1 h with h | h
    · omega
    rcases Finset.mem_insert.1 h with rfl | h
    · exact m1 v0 le_rfl
    · exact up2 (mF.1 h)
  -- initial segments
  have pre : ∀ v ∈ P, ∃ t ∈ G, ∀ x, C.D (i+2) x → (C.E t x ↔ x ≤ v) := by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · obtain ⟨t, ht, l, r⟩ := h.empty hi
      exact ⟨t, new ht l, fun x hx => iff_of_false (r x hx) (by have := C.D_pos hx; omega)⟩
    rcases Finset.mem_insert.1 hv with rfl | hv
    · have f : ∀ x, C.D (i+2) x → (C.tables.Face (i+2) (fun x y => bit (x < y)) q x ↔ x ≤ M) := fun x hx => by
        constructor
        · intro f
          have := f.2 1 (m1 le_rfl (by omega))
          dsimp only at this
          have k := bit_true (p := 1 < q) (by omega)
          rcases bit_cases (x < q) with ⟨l, _⟩ | ⟨_, l⟩
          · rcases (D_iff hi).1 hx with h | h
            · exact h.2
            · have := (C.up h).1; omega
          · omega
        · refine fun l => ⟨hx, fun z _ => ?_⟩
          have := bit_true (p := x < q) (by omega)
          have := (bit_range (z < q)).2
          dsimp only; omega
      obtain ⟨t, ht, l, r⟩ := h.row hi hq lt fun x hx => ⟨q, hq, by have := (f x hx.1).1 hx; omega⟩
      exact ⟨t, new ht l, fun x hx => (r x hx).trans (f x hx)⟩
    · have hv := mF.1 hv
      have f : ∀ x, C.D (i+2) x → (C.tables.Face (i+2) (fun x y => -1 * bit (y < x)) v x ↔ x ≤ v) := fun x hx => by
        constructor
        · intro f
          have := f.2 v (up2 hv)
          dsimp only at this
          have k := bit_false (p := v < v) (lt_irrefl _)
          rcases bit_cases (v < x) with ⟨_, l⟩ | ⟨l, _⟩
          · omega
          · omega
        · refine fun l => ⟨hx, fun z _ => ?_⟩
          have := bit_false (p := v < x) (by omega)
          have := (bit_range (v < z)).1
          dsimp only; omega
      obtain ⟨t, ht, l, r⟩ := h.row hi hv gt fun x hx => ⟨v, hv, (f x hx.1).1 hx⟩
      exact ⟨t, new ht l, fun x hx => (r x hx).trans (f x hx)⟩
  -- singletons
  have one : ∀ v ∈ F.erase 1, ∃ t ∈ G, ∀ x, C.D (i+2) x → (C.E t x ↔ x = v) := by
    intro v hv
    have hv := mF.1 (Finset.mem_of_mem_erase hv)
    have f : ∀ x, C.D (i+2) x → (C.tables.Face (i+2) T v x ↔ x = v) := fun x hx => by
      constructor
      · intro f
        have := f.2 v (up2 hv)
        by_contra n
        rw [eT _ _ (up2 hv) (up2 hv), eT _ _ hx (up2 hv), ite_eq_left rfl, ite_eq_right n] at this
        have := (bit_range (¬(C.E v x ∨ C.E x v))).2
        omega
      · rintro rfl
        refine ⟨hx, fun z hz => ?_⟩
        rw [eT _ _ hx hx, eT _ _ hz hx, ite_eq_left rfl]
        split
        · exact le_rfl
        · have := (bit_range (¬(C.E x z ∨ C.E z x))).2; omega
    obtain ⟨t, ht, l, r⟩ := h.row hi hv hT fun x hx => ⟨v, hv, ((f x hx.1).1 hx).le⟩
    exact ⟨t, new ht l, fun x hx => (r x hx).trans (f x hx)⟩
  choose! f fG fr using pre
  choose! g gG gr using one
  have fi : Set.InjOn f P := by
    have key : ∀ v ∈ P, ∀ w ∈ P, f v = f w → v ≤ w := fun v hv w hw e => by
      by_contra n
      have k := mP hv (by omega)
      exact n ((fr w hw v k).1 (e ▸ (fr v hv v k).2 le_rfl))
    exact fun v hv w hw e => le_antisymm (key v hv w hw e) (key w hw v hv e.symm)
  have gi : Set.InjOn g (F.erase 1) := fun v hv w hw e => by
    have k := up2 (mF.1 (Finset.mem_of_mem_erase hv))
    exact (gr w hw v k).1 (e ▸ (gr v hv v k).2 rfl)
  have dis : Disjoint (P.image f) ((F.erase 1).image g) := Finset.disjoint_left.2 fun t h1 h2 => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨w, hw, e⟩ := Finset.mem_image.1 h2
    have k := up2 (mF.1 (Finset.mem_of_mem_erase hw))
    have l := (fr v hv w k).1 (e ▸ (gr w hw w k).2 rfl)
    have w1 := C.D_pos k
    have o : C.D (i+2) 1 := m1 le_rfl (by omega)
    exact Finset.ne_of_mem_erase hw ((gr w hw 1 o).1 (e ▸ (fr v hv 1 o).2 (by omega))).symm
  have sub : P.image f ∪ (F.erase 1).image g ⊆ G := Finset.union_subset
    (Finset.image_subset_iff.2 fG) (Finset.image_subset_iff.2 gG)
  have c := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn fi, Finset.card_image_of_injOn gi, cP,
    Finset.card_erase_of_mem (mF.2 (C.one_mem i)), cF, Finset.card_sdiff_of_subset fun x hx =>
      mU.2 (C.up_mono (by omega) (mU.1 hx)), cU, cU, e0, e1] at c
  omega

theorem Passes.grow {s i : ℕ} (h : C.Passes s) (hi : i + 2 ≤ d) (e0 : {x | C.Up i x}.ncard = C.n i)
    (e1 : {x | C.Up (i+1) x}.ncard = C.n (i+1)) : 5 * C.n i + 1 ≤ C.n (i+1) :=
  Tests.grow h hi (.lt hi) (.smul (-1) (.gt hi)) (.matrix hi) (fun _ _ _ _ => rfl) e0 e1

/-- The same for the rule with one motion. -/
theorem OneMotion.grow {s i : ℕ} (h : C.OneMotion s) (hi : i + 2 ≤ d) (e0 : {x | C.Up i x}.ncard = C.n i)
    (e1 : {x | C.Up (i+1) x}.ncard = C.n (i+1)) : 5 * C.n i + 1 ≤ C.n (i+1) :=
  Tests.grow h hi (.lt hi) (.smul (-1) (.gt hi)) (.gram hi) (fun x y hx hy => by
    have := C.D_pos hx; have := C.D_pos hy
    unfold Choice.gram; rw [ite_eq_right (by omega)]) e0 e1
end Choice

/-! ### Relations with few terms -/
namespace Cycle
variable {E : ℕ → ℕ → Prop} {K Y : List ℕ}

theorem sum_delta (nd : Y.Nodup) {y : ℕ} (hy : y ∈ Y) (f : ℕ → ℤ) : sum Y (fun t => bit (t = y) * f t) = f y := by
  rw [sum_one nd hy fun t _ n => by rw [bit_false n, zero_mul], bit_true rfl, one_mul]

/-- Every relation with a positive term has three of them. -/
theorem SixVertex.three (h : SixVertex E K Y) {μ : ℕ → ℤ} (r : Relation E K Y μ) {y} (hy : y ∈ Y) (p : 0 < μ y) :
    sum Y (fun t => bit (0 < μ t)) = 3 := by
  obtain ⟨v, _, v1, v2, gen⟩ := h
  obtain ⟨c, hc⟩ := gen μ r
  rcases lt_trichotomy c 0 with c0 | rfl | c0
  · rw [← v2]
    exact sum_congr fun t ht => congrArg bit (propext (by rw [hc t ht]; exact ⟨fun h => by by_contra n; nlinarith, fun h => mul_pos_of_neg_of_neg c0 h⟩))
  · have := hc y hy; omega
  · rw [← v1]
    exact sum_congr fun t ht => congrArg bit (propext (by rw [hc t ht]; exact mul_pos_iff_of_pos_left c0))

theorem SixVertex.no_four (h : SixVertex E K Y) (nd : Y.Nodup) {p q r s : ℕ} (hp : p ∈ Y) (hq : q ∈ Y) (hr : r ∈ Y)
    (hs : s ∈ Y) (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) (pq : p ≠ q)
    (e : ∀ k, bit (E p k) + bit (E q k) = bit (E r k) + bit (E s k)) : False := by
  let μ t := bit (t = p) + bit (t = q) + (-1) * bit (t = r) + (-1) * bit (t = s)
  have val : ∀ f : ℕ → ℤ, sum Y (fun t => μ t * f t) = f p + f q - f r - f s := fun f => by
    have := sum_congr (Y := Y) (f := fun t => μ t * f t) (g := fun t => (((bit (t = p) * f t + bit (t = q) * f t) +
      (-1) * (bit (t = r) * f t)) + (-1) * (bit (t = s) * f t))) fun t _ => by simp only [μ]; ring
    rw [this, sum_add, sum_add, sum_add, sum_mul, sum_mul, sum_delta nd hp, sum_delta nd hq, sum_delta nd hr, sum_delta nd hs]
    ring
  have rel : Relation E K Y μ := ⟨by have := val fun _ => 1; simpa using this, fun k _ => by rw [val]; have := e k; omega⟩
  have three := h.three rel hp (by simp [μ, bit, pq, pr, ps])
  have two : sum Y (fun t => bit (0 < μ t)) = 2 := by
    rw [sum_congr (g := fun t => bit (t = p) * 1 + bit (t = q) * 1) fun t _ => ?_, sum_add, sum_delta nd hp fun _ => 1,
      sum_delta nd hq fun _ => 1]; · rfl
    by_cases a : t = p
    · subst a; simp [μ, bit, pq, pr, ps]
    by_cases b : t = q
    · subst b; simp [μ, bit, a, qr, qs]
    have := bit_range (t = r); have := bit_range (t = s)
    rw [bit_false (p := t = p) a, bit_false (p := t = q) b, bit_false]; · rfl
    simp only [μ, bit_false (p := t = p) a, bit_false (p := t = q) b]; omega
  omega

theorem SixVertex.no_twins (h : SixVertex E K Y) (nd : Y.Nodup) {p q : ℕ} (hp : p ∈ Y) (hq : q ∈ Y)
    (pq : p ≠ q) (e : ∀ k, E p k ↔ E q k) : False := by
  let μ t := bit (t = p) + (-1) * bit (t = q)
  have val : ∀ f : ℕ → ℤ, sum Y (fun t => μ t * f t) = f p - f q := fun f => by
    have := sum_congr (Y := Y) (f := fun t => μ t * f t) (g := fun t => bit (t = p) * f t + (-1) * (bit (t = q) * f t))
      fun t _ => by simp only [μ]; ring
    rw [this, sum_add, sum_mul, sum_delta nd hp, sum_delta nd hq]; ring
  have rel : Relation E K Y μ := ⟨by have := val fun _ => 1; simpa using this, fun k _ => by rw [val, propext (e k)]; ring⟩
  have three := h.three rel hp (by simp [μ, bit, pq])
  have one : sum Y (fun t => bit (0 < μ t)) = 1 := by
    rw [sum_congr (g := fun t => bit (t = p) * 1) fun t _ => ?_, sum_delta nd hp fun _ => 1]
    by_cases a : t = p
    · subst a; simp [μ, bit, pq]
    have := bit_range (t = q)
    rw [bit_false (p := t = p) a, bit_false]; · rfl
    simp only [μ, bit_false (p := t = p) a]; omega
  omega

theorem SixVertex.no_three (h : SixVertex E K Y) (nd : Y.Nodup) {p q r : ℕ} (m : ∀ t ∈ Y, t = p ∨ t = q ∨ t = r) : False := by
  obtain ⟨v, _, v1, v2, _⟩ := h
  have ub : ∀ (Z : List ℕ) (f : ℕ → ℤ), (∀ t ∈ Z, f t ≤ 1) → sum Z f ≤ Z.length := fun Z f => by
    induction Z with
    | nil => exact fun _ => le_rfl
    | cons a Z ih =>
      intro h
      have := h a (List.mem_cons_self ..)
      have := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
      rw [sum_cons, List.length_cons]; push_cast; omega
  have len : Y.length ≤ 3 := by
    rw [← List.toFinset_card_of_nodup nd]
    refine (Finset.card_le_card (t := {p, q, r}) fun t ht => ?_).trans Finset.card_le_three
    simpa using m t (List.mem_toFinset.1 ht)
  have := ub Y (fun t => bit (0 < v t) + bit (v t < 0)) fun t _ => by
    rcases lt_trichotomy (v t) 0 with h | h | h
    · rw [bit_true h, bit_false (by omega)]; rfl
    · rw [bit_false (by omega), bit_false (by omega)]; decide
    · rw [bit_true h, bit_false (by omega)]; rfl
  rw [sum_add] at this
  omega
end Cycle

/-! ### Three sizes -/
section
variable (a b e : ℕ)

/-- The rows used for three sizes, with `c = e + a`: the initial segments and the
singletons demanded by labels of the first sample, at the upper labels after `c`. -/
def Row3 (t x : ℕ) : Prop := 1 ≤ x ∧ x < t ∧
  ((e+a+1 ≤ t ∧ t ≤ e+a+1+a ∧ x + (e+a+1) ≤ t) ∨
   (e+a+a+2 ≤ t ∧ t ≤ e+a+2*a+2 ∧ x + (e+a+a+2) ≤ t + e) ∨
   (e+a+2*a+3 ≤ t ∧ t ≤ e+a+3*a+1 ∧ x + (e+a+2*a+1) = t) ∨
   (e+a+3*a+2 ≤ t ∧ t ≤ e+a+4*a+1 ∧ x + (e+a+3*a+2) = t + e + 1))

def list3 (ha : 0 < a) (hb : a < b) (he : b < e) : Choice 2 where
  n i := if i = 0 then a else if i = 1 then b else e
  pos := ha
  grow {i} h := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact hb
    · exact he
  Up i x := e < x ∧ x ≤ e + if i = 0 then a else if i = 1 then b else e
  up {i x} h := by
    show e < x ∧ x ≤ 2 * e
    split at h <;> [skip; split at h] <;> omega
  up_mono {i x} h k := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨k.1, k.2.trans (Nat.add_le_add_left hb.le e)⟩
    · exact ⟨k.1, k.2.trans (Nat.add_le_add_left he.le e)⟩
  up_first := ⟨Nat.lt_succ_self e, Nat.add_le_add_left ha e⟩
  E := Row3 a e
  E_lt h := ⟨h.1, h.2.1⟩

variable {a b e} (ha : 0 < a) (hb : a < b) (he : b < e)

theorem list3_D0 {x} : (list3 a b e ha hb he).D 0 x ↔ (1 ≤ x ∧ x ≤ a) ∨ (e < x ∧ x ≤ e + a) := Iff.rfl
theorem list3_D1 {x} : (list3 a b e ha hb he).D 1 x ↔ (1 ≤ x ∧ x ≤ b) ∨ (e < x ∧ x ≤ e + b) := Iff.rfl
theorem list3_D2 {x} : (list3 a b e ha hb he).D 2 x ↔ 1 ≤ x ∧ x ≤ 2 * e := by
  show (1 ≤ x ∧ x ≤ e) ∨ (e < x ∧ x ≤ e + e) ↔ _
  omega

/-- Entries with an old label depend only on its order and row. -/
def Few (W : ℕ → (ℕ → ℕ → ℤ) → Prop) : Prop := ∀ {A}, W 2 A → ∀ {u}, (list3 a b e ha hb he).D 0 u →
  ∀ x y, (1 ≤ x ∧ x ≤ 2 * e) → (1 ≤ y ∧ y ≤ 2 * e) → (x < u ↔ y < u) → (x = u ↔ y = u) →
    (Row3 a e x u ↔ Row3 a e y u) → A x u = A y u

theorem few_table {x y u : ℕ} (hu : (list3 a b e ha hb he).D 0 u) (h1 : x = u ↔ y = u)
    (h2 : Row3 a e x u ↔ Row3 a e y u) :
    (if x = u then ((4 * e : ℕ) : ℤ) else bit (¬(Row3 a e u x ∨ Row3 a e x u))) =
      if y = u then ((4 * e : ℕ) : ℤ) else bit (¬(Row3 a e u y ∨ Row3 a e y u)) := by
  have hu := (list3_D0 ha hb he).1 hu
  have n : ∀ x, ¬Row3 a e u x := fun x => by unfold Row3; omega
  simp only [n, h1, h2]

theorem few_vis : Few ha hb he (list3 a b e ha hb he).Vis := by
  have key : ∀ {i A}, (list3 a b e ha hb he).Vis i A → i = 2 → ∀ {u}, (list3 a b e ha hb he).D 0 u →
      ∀ x y, (1 ≤ x ∧ x ≤ 2 * e) → (1 ≤ y ∧ y ≤ 2 * e) → (x < u ↔ y < u) → (x = u ↔ y = u) →
        (Row3 a e x u ↔ Row3 a e y u) → A x u = A y u := by
    intro i A h
    induction h with
    | ext k _ ih =>
      rintro rfl u hu x y hx hy h1 h2 h3
      have hu2 := Choice.D_mono _ (Choice.D_mono _ hu)
      rw [← k x u ((list3_D2 ha hb he).2 hx) hu2, ← k y u ((list3_D2 ha hb he).2 hy) hu2]
      exact ih rfl hu x y hx hy h1 h2 h3
    | const c _ => intros; rfl
    | lt _ => exact fun _ _ _ x y _ _ h1 _ _ => congrArg bit (propext h1)
    | gt _ => exact fun _ _ _ x y _ _ h1 h2 _ => congrArg bit (propext (by omega))
    | matrix _ => exact fun _ _ hu x y _ _ _ h2 h3 => few_table ha hb he hu h2 h3
    | add _ _ ih ih' =>
      exact fun hi _ hu x y hx hy h1 h2 h3 =>
        congrArg₂ (· + ·) (ih hi hu x y hx hy h1 h2 h3) (ih' hi hu x y hx hy h1 h2 h3)
    | smul c _ ih => exact fun hi _ hu x y hx hy h1 h2 h3 => congrArg (c * ·) (ih hi hu x y hx hy h1 h2 h3)
    | prod hi hA _ _ => rintro rfl; omega
  exact fun {_} h => key h rfl

theorem few_sq : Few ha hb he (list3 a b e ha hb he).Sq := by
  have key : ∀ {i A}, (list3 a b e ha hb he).Sq i A → i = 2 → ∀ {u}, (list3 a b e ha hb he).D 0 u →
      ∀ x y, (1 ≤ x ∧ x ≤ 2 * e) → (1 ≤ y ∧ y ≤ 2 * e) → (x < u ↔ y < u) → (x = u ↔ y = u) →
        (Row3 a e x u ↔ Row3 a e y u) → A x u = A y u := by
    intro i A h
    induction h with
    | ext k _ ih =>
      rintro rfl u hu x y hx hy h1 h2 h3
      have hu2 := Choice.D_mono _ (Choice.D_mono _ hu)
      rw [← k x u (.inr ((list3_D2 ha hb he).2 hx)) (.inr hu2), ← k y u (.inr ((list3_D2 ha hb he).2 hy)) (.inr hu2)]
      exact ih rfl hu x y hx hy h1 h2 h3
    | const c _ => intros; rfl
    | lt _ => exact fun _ _ _ x y _ _ h1 _ _ => congrArg bit (propext h1)
    | gt _ => exact fun _ _ _ x y _ _ h1 h2 _ => congrArg bit (propext (by omega))
    | gram _ =>
      intro _ u hu x y hx hy _ h2 h3
      have := Choice.D_pos _ hu
      unfold Choice.gram
      rw [ite_eq_right (show ¬(x = 0 ∨ u = 0) by omega), ite_eq_right (show ¬(y = 0 ∨ u = 0) by omega)]
      exact few_table ha hb he hu h2 h3
    | add _ _ ih ih' =>
      exact fun hi _ hu x y hx hy h1 h2 h3 =>
        congrArg₂ (· + ·) (ih hi hu x y hx hy h1 h2 h3) (ih' hi hu x y hx hy h1 h2 h3)
    | smul c _ ih => exact fun hi _ hu x y hx hy h1 h2 h3 => congrArg (c * ·) (ih hi hu x y hx hy h1 h2 h3)
    | div c0 _ ih => exact fun hi _ hu x y hx hy h1 h2 h3 => mul_left_cancel₀ c0 (ih hi hu x y hx hy h1 h2 h3)
    | sq hi hA _ _ => rintro rfl; omega
  exact fun {_} h => key h rfl

/-- A column of such a table on the last sample has at most four values. -/
theorem Few.values {W} (w : Few ha hb he W) {A : ℕ → ℕ → ℤ} (h : W 2 A) {u : ℕ}
    (hu : (list3 a b e ha hb he).D 0 u) : ∃ v1 v2 v3 v4 : ℤ, ∀ x, 1 ≤ x → x ≤ 2 * e →
      (x < u → A x u = v1) ∧ (x = u → A x u = v2) ∧ (u < x → ¬Row3 a e x u → A x u = v3) ∧
        (Row3 a e x u → A x u = v4) := by
  have one : ∀ P : ℕ → Prop, (∀ x y, P x → P y → A x u = A y u) → ∃ v, ∀ x, P x → A x u = v := fun P h => by
    by_cases n : ∃ x, P x
    · obtain ⟨x, hx⟩ := n
      exact ⟨_, fun y hy => h y x hy hx⟩
    · exact ⟨0, fun x hx => (n ⟨x, hx⟩).elim⟩
  have f := w h hu
  have l : ∀ {x}, Row3 a e x u → u < x := fun h => h.2.1
  obtain ⟨v1, h1⟩ := one (fun x => (1 ≤ x ∧ x ≤ 2 * e) ∧ x < u) fun x y hx hy => f x y hx.1 hy.1 (iff_of_true hx.2 hy.2)
    (iff_of_false hx.2.ne hy.2.ne) (iff_of_false (fun k => (l k).not_gt hx.2) fun k => (l k).not_gt hy.2)
  obtain ⟨v3, h3⟩ := one (fun x => (1 ≤ x ∧ x ≤ 2 * e) ∧ u < x ∧ ¬Row3 a e x u) fun x y hx hy => f x y hx.1 hy.1
    (iff_of_false hx.2.1.not_gt hy.2.1.not_gt) (iff_of_false hx.2.1.ne' hy.2.1.ne') (iff_of_false hx.2.2 hy.2.2)
  obtain ⟨v4, h4⟩ := one (fun x => (1 ≤ x ∧ x ≤ 2 * e) ∧ Row3 a e x u) fun x y hx hy => f x y hx.1 hy.1
    (iff_of_false (l hx.2).not_gt (l hy.2).not_gt) (iff_of_false (l hx.2).ne' (l hy.2).ne') (iff_of_true hx.2 hy.2)
  exact ⟨v1, A u u, v3, v4, fun x x1 x2 => ⟨fun k => h1 x ⟨⟨x1, x2⟩, k⟩, fun k => by rw [k],
    fun k n => h3 x ⟨⟨x1, x2⟩, k, n⟩, fun k => h4 x ⟨⟨x1, x2⟩, k⟩⟩⟩

theorem Few.tests {W} (w : Few ha hb he W) (h : 5 * a + 1 ≤ b) (s : ℕ) : (list3 a b e ha hb he).Tests W s where
  first {i A u} hi hu hA ne := by
    obtain rfl : i = 0 := by omega
    obtain ⟨v1, v2, v3, v4, v⟩ := w.values ha hb he hA hu
    let P x := (list3 a b e ha hb he).tables.Face (0+2) A u x
    have ne : ∃ x, P x := ne
    refine ⟨Nat.find ne, ?_, Nat.find_spec ne, fun x hx => Nat.find_min' ne hx⟩
    have fm := Nat.find_spec ne
    have least : ∀ x, 1 ≤ x → x ≤ 2 * e → A x u = A (Nat.find ne) u → Nat.find ne ≤ x := fun x h1 h2 k =>
      Nat.find_min' ne ⟨(list3_D2 ha hb he).2 ⟨h1, h2⟩, fun z hz => by rw [k]; exact fm.2 z hz⟩
    generalize Nat.find ne = m at fm least
    obtain ⟨m1, m2⟩ := (list3_D2 ha hb he).1 fm.1
    have hu := (list3_D0 ha hb he).1 hu
    rw [list3_D1]
    by_contra n
    rcases lt_trichotomy m u with l | l | l
    · have := least 1 le_rfl (by omega) (by rw [(v 1 le_rfl (by omega)).1 (by omega), (v m m1 m2).1 l])
      omega
    · omega
    · have r : ¬Row3 a e m u := by unfold Row3; omega
      have copy : ∀ y, u < y → y ≤ 2 * e → ¬Row3 a e y u → m ≤ y := fun y h1 h2 k =>
        least y (by omega) h2 (by rw [(v y (by omega) h2).2.2.1 h1 k, (v m m1 m2).2.2.1 l r])
      by_cases k : m ≤ e
      · have := copy (u+1) (by omega) (by omega) (by unfold Row3; omega); omega
      · have := copy (e+a+1) (by omega) (by omega) (by unfold Row3; omega); omega
  row {i A u} hi hu hA low := by
    obtain rfl : i = 0 := by omega
    obtain ⟨v1, v2, v3, v4, v⟩ := w.values ha hb he hA hu
    let P x := (list3 a b e ha hb he).tables.Face (0+2) A u x
    have low : ∀ x, P x → x ≤ e + a := fun x hx => by
      obtain ⟨c, hc, l⟩ := low x hx
      have := (list3_D0 ha hb he).1 hc; omega
    obtain ⟨x0, f0⟩ : ∃ x, P x := (list3 a b e ha hb he).exists_face _ _ _
    have hu := (list3_D0 ha hb he).1 hu
    have mem : ∀ {x}, P x → 1 ≤ x ∧ x ≤ 2 * e := fun h => (list3_D2 ha hb he).1 h.1
    have copy : ∀ {x y}, P x → 1 ≤ y → y ≤ 2 * e → A y u = A x u → P y := fun hx h1 h2 k =>
      ⟨(list3_D2 ha hb he).2 ⟨h1, h2⟩, fun z hz => by rw [k]; exact hx.2 z hz⟩
    have le : ∀ {x}, P x → x ≤ u := fun {x} hx => by
      by_contra l
      have l : u < x := by omega
      have := low x hx
      obtain ⟨h1, h2⟩ := mem hx
      have r : ¬Row3 a e x u := by unfold Row3; omega
      have := low (e+a+1) (copy hx (by omega) (by omega) (by
        rw [(v x h1 h2).2.2.1 l r, (v (e+a+1) (by omega) (by omega)).2.2.1 (by omega) (by unfold Row3; omega)]))
      omega
    have seg : ∀ {x y}, P x → x < u → 1 ≤ y → y < u → P y := fun {x y} hx l h1 l' =>
      copy hx h1 (by omega) (by rw [(v y h1 (by omega)).1 l', (v x (mem hx).1 (mem hx).2).1 l])
    suffices ∃ t, e + a < t ∧ t ≤ e + b ∧ ∀ x, 1 ≤ x → x ≤ 2 * e → (Row3 a e t x ↔ P x) by
      obtain ⟨t, t1, t2, r⟩ := this
      exact ⟨t, .inr ⟨by omega, t2⟩, fun c hc => by have := (list3_D0 ha hb he).1 hc; omega, fun x hx =>
        r x ((list3_D2 ha hb he).1 hx).1 ((list3_D2 ha hb he).1 hx).2⟩
    by_cases pu : P u
    · by_cases p1 : P 1
      · have r : ∀ x, 1 ≤ x → (P x ↔ x ≤ u) := fun x h1 => ⟨le, fun l => by
          rcases l.lt_or_eq with l | rfl
          · exact seg p1 (by omega) h1 l
          · exact pu⟩
        rcases hu with hu | hu
        · exact ⟨e+a+1+u, by omega, by omega, fun x h1 h2 => by rw [r x h1]; unfold Row3; omega⟩
        · exact ⟨a+a+2+u, by omega, by omega, fun x h1 h2 => by rw [r x h1]; unfold Row3; omega⟩
      · have r : ∀ x, 1 ≤ x → (P x ↔ x = u) := fun x h1 => ⟨fun h => (le h).eq_of_not_lt fun l =>
          p1 (seg h l le_rfl (by omega)), fun l => l ▸ pu⟩
        have u1 : u ≠ 1 := fun h => p1 (h ▸ pu)
        rcases hu with hu | hu
        · exact ⟨e+a+2*a+1+u, by omega, by omega, fun x h1 h2 => by rw [r x h1]; unfold Row3; omega⟩
        · exact ⟨a+3*a+1+u, by omega, by omega, fun x h1 h2 => by rw [r x h1]; unfold Row3; omega⟩
    · have l0 : x0 < u := (le f0).lt_of_ne fun h => pu (h ▸ f0)
      have r : ∀ x, 1 ≤ x → (P x ↔ x < u) := fun x h1 => ⟨fun h => (le h).lt_of_ne fun k => pu (k ▸ h),
        fun l => seg f0 l0 h1 l⟩
      rcases hu with hu | hu
      · exact ⟨e+a+u, by omega, by omega, fun x h1 h2 => by rw [r x h1]; unfold Row3; omega⟩
      · exact ⟨a+a+1+u, by omega, by omega, fun x h1 h2 => by rw [r x h1]; unfold Row3; omega⟩
  empty {i} hi := by
    obtain rfl : i = 0 := by omega
    exact ⟨e+a+1, .inr ⟨by omega, by show _ ≤ e + b; omega⟩, fun c hc => by have := (list3_D0 ha hb he).1 hc; omega,
      fun x _ => by show ¬Row3 a e _ x; unfold Row3; omega⟩
  six {i A u} hi hu hA above K Y nd _ hY six x hx := by
    obtain rfl : i = 0 := by omega
    obtain ⟨v1, v2, v3, v4, v⟩ := w.values ha hb he hA hu
    let P x := (list3 a b e ha hb he).tables.Face (0+2) A u x
    have hx : P x := hx
    by_contra far
    have far : e + b < x := by
      by_contra n
      exact far ⟨e+b, .inr ⟨by omega, le_rfl⟩, by omega⟩
    obtain ⟨x1, x2⟩ := (list3_D2 ha hb he).1 hx.1
    have hu' := (list3_D0 ha hb he).1 hu
    have copy : ∀ {y}, 1 ≤ y → y ≤ 2 * e → A y u = v3 → P y := fun h1 h2 k =>
      ⟨(list3_D2 ha hb he).2 ⟨h1, h2⟩, fun z hz => by
        rw [k, ← (v x x1 x2).2.2.1 (by omega) (by unfold Row3; omega)]; exact hx.2 z hz⟩
    have free : ∀ {y}, u < y → y ≤ 2 * e → ¬Row3 a e y u → P y := fun h1 h2 r =>
      copy (by omega) h2 ((v _ (by omega) h2).2.2.1 h1 r)
    -- the anchor is the greatest label of the first sample
    have eu : u = e + a := by
      by_contra n
      have := above _ (free (y := e+a) (by omega) (by omega) (by unfold Row3; omega)) (e+a) (.inr ⟨by omega, le_rfl⟩)
      omega
    subst eu
    have inY : ∀ {y}, e + a < y → y ≤ e + b → P y → y ∈ Y := fun h1 h2 h => (hY _).2 ⟨.inr ⟨by omega, h2⟩, h⟩
    have fY : ∀ {y}, e + a < y → y ≤ e + b → ¬Row3 a e y (e+a) → y ∈ Y := fun h1 h2 h =>
      inY h1 h2 (free h1 (by omega) h)
    have bits : ∀ {p q r s : Prop}, (p ↔ r ∨ s) → ¬(r ∧ s) → bit False + bit p = bit r + bit s := fun {p q r s} h n => by
      by_cases r <;> by_cases s <;> simp_all [bit]
    have E0 : ∀ k, Row3 a e (e+a+1) k ↔ False := fun k => iff_of_false (by unfold Row3; omega) id
    by_cases a2 : 2 ≤ a
    · refine six.no_four nd (p := e+a+1) (q := e+a+3) (r := e+a+2) (s := e+a+2*a+3)
        (fY (by omega) (by omega) (by unfold Row3; omega)) (fY (by omega) (by omega) (by unfold Row3; omega))
        (fY (by omega) (by omega) (by unfold Row3; omega)) (fY (by omega) (by omega) (by unfold Row3; omega))
        (by omega) (by omega) (by omega) (by omega) (by omega) fun k => ?_
      show bit (Row3 a e _ k) + bit (Row3 a e _ k) = bit (Row3 a e _ k) + bit (Row3 a e _ k)
      rw [propext (E0 k)]
      exact bits (q := True) (by unfold Row3; omega) (by unfold Row3; omega)
    obtain rfl : a = 1 := by omega
    by_cases p4 : P (e+1+4)
    · have v34 : v4 = v3 := by
        have h1 := p4.2 x hx.1
        have h2 := hx.2 _ p4.1
        rw [(v x x1 x2).2.2.1 (by omega) (by unfold Row3; omega), (v (e+1+4) (by omega) (by omega)).2.2.2 (by unfold Row3; omega)] at h1 h2
        exact le_antisymm h2 h1
      have p5 : P (e+1+5) := copy (by omega) (by omega) (v34 ▸ (v _ (by omega) (by omega)).2.2.2 (by unfold Row3; omega))
      refine six.no_four nd (p := e+1+1) (q := e+1+4) (r := e+1+3) (s := e+1+5)
        (fY (by omega) (by omega) (by unfold Row3; omega)) (inY (by omega) (by omega) p4)
        (fY (by omega) (by omega) (by unfold Row3; omega)) (inY (by omega) (by omega) p5)
        (by omega) (by omega) (by omega) (by omega) (by omega) fun k => ?_
      show bit (Row3 1 e _ k) + bit (Row3 1 e _ k) = bit (Row3 1 e _ k) + bit (Row3 1 e _ k)
      rw [propext (E0 k)]
      exact bits (q := True) (by unfold Row3; omega) (by unfold Row3; omega)
    by_cases b7 : 7 ≤ b
    · refine six.no_twins nd (p := e+1+1) (q := e+1+6) (fY (by omega) (by omega) (by unfold Row3; omega))
        (fY (by omega) (by omega) (by unfold Row3; omega)) (by omega) fun k => ?_
      show Row3 1 e _ k ↔ Row3 1 e _ k
      unfold Row3; omega
    · refine six.no_three nd (p := e+1+1) (q := e+1+2) (r := e+1+3) fun t ht => ?_
      obtain ⟨t1, tP⟩ := (hY t).1 ht
      have t0 := above t tP (e+1) (.inr ⟨by omega, le_rfl⟩)
      have t1 := (list3_D1 ha hb he).1 t1
      by_contra n
      have r : ∀ y, y = e+1+4 ∨ y = e+1+5 → Row3 1 e y (e+1) := fun y h => by unfold Row3; omega
      have tP : P t := tP
      refine p4 ⟨(list3_D2 ha hb he).2 ⟨by omega, by omega⟩, fun z hz => ?_⟩
      rw [(v (e+1+4) (by omega) (by omega)).2.2.2 (r _ (.inl rfl)), ← (v t (by omega) (by omega)).2.2.2 (r t (by omega))]
      exact tP.2 z hz

theorem list3_card (i : ℕ) : {x | (list3 a b e ha hb he).Up i x}.ncard = (list3 a b e ha hb he).n i := by
  show {x | e < x ∧ x ≤ e + (list3 a b e ha hb he).n i}.ncard = _
  have : {x | e < x ∧ x ≤ e + (list3 a b e ha hb he).n i} = ↑(Finset.Ioc e (e + (list3 a b e ha hb he).n i)) := by
    ext x; simp
  rw [this, Set.ncard_coe_finset, Nat.card_Ioc]; omega

/-- **The exact criterion for three sizes**, for every delay. -/
theorem three_sizes {a b e : ℕ} (ha : 0 < a) (hb : a < b) (he : b < e) (s : ℕ) :
    (∃ C : Choice 2, (C.n 0 = a ∧ C.n 1 = b ∧ C.n 2 = e) ∧ (∀ i ≤ 2, {x | C.Up i x}.ncard = C.n i) ∧ C.Passes s) ↔
      4 * a + 1 ≤ b - a := by
  constructor
  · rintro ⟨C, ⟨rfl, rfl, rfl⟩, c, h⟩
    have := Choice.Passes.grow h (i := 0) le_rfl (c 0 (by omega)) (c 1 (by omega))
    simp only [Nat.zero_add] at this
    omega
  · exact fun h => ⟨list3 a b e ha hb he, ⟨rfl, rfl, rfl⟩, fun i _ => list3_card ha hb he i,
      Few.tests ha hb he (few_vis ha hb he) (by omega) s⟩

/-- **The rule with one motion has the same criterion.** -/
theorem three_sizes_motion {a b e : ℕ} (ha : 0 < a) (hb : a < b) (he : b < e) (s : ℕ) :
    (∃ C : Choice 2, (C.n 0 = a ∧ C.n 1 = b ∧ C.n 2 = e) ∧ (∀ i ≤ 2, {x | C.Up i x}.ncard = C.n i) ∧ C.OneMotion s) ↔
      4 * a + 1 ≤ b - a := by
  constructor
  · rintro ⟨C, ⟨rfl, rfl, rfl⟩, c, h⟩
    have := Choice.OneMotion.grow h (i := 0) le_rfl (c 0 (by omega)) (c 1 (by omega))
    simp only [Nat.zero_add] at this
    omega
  · exact fun h => ⟨list3 a b e ha hb he, ⟨rfl, rfl, rfl⟩, fun i _ => list3_card ha hb he i,
      Few.tests ha hb he (few_sq ha hb he) (by omega) s⟩

/-- Sizes of a passing list grow at least like powers of five, up to the sample
before the last. -/
theorem five_pow {d : ℕ} {C : Choice d} {s : ℕ} (h : C.Passes s) (c : ∀ i ≤ d, {x | C.Up i x}.ncard = C.n i) :
    ∀ i, i + 1 ≤ d → 5 ^ i ≤ C.n i
  | 0, _ => C.pos
  | i+1, hi => by
    have := five_pow h c i (by omega)
    have := Choice.Passes.grow h hi (c i (by omega)) (c (i+1) (by omega))
    rw [pow_succ]; omega
end
end Samples
