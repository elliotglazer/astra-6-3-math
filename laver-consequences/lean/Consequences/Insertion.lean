import Consequences.InsertionData

/-! # Lemma 8. Insertion and thinning to even positions -/

namespace Consequences.Rows.Insertion

variable {T : Rows} {C : Cutoff T} {L : Config C} {l x y : Nat}

/-- Insert one value between position zero and the images of positive positions. -/
def splice (F : Nat → Nat) (X : Col) (v : Nat) : Col
  | 0 => F (X 0)
  | 1 => v
  | i + 2 => F (X (i + 1))

theorem splice_pos (F : Nat → Nat) (X : Col) (v : Nat) {i : Nat} (hi : 0 < i) :
    splice F X v (i + 1) = F (X i) := by
  cases i with
  | zero => omega
  | succ => rfl

theorem splice_column {X : Col} (A : T.Column l X) (r : T.Row) (v : Nat)
    (hl : 1 ≤ l) (lo : T.act r (X 0) < v) (hi : v < T.act r (X 1))
    (top : T.act r (X l) < T.cap) : T.Column (l + 1) (splice (T.act r) X v) := by
  refine ⟨?_, by rwa [splice_pos _ _ _ hl]⟩
  intro i j ij jl
  by_cases e : j = 1
  · have : i = 0 := by omega
    subst i j
    exact lo
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [splice_pos _ _ _ (show 0 < k by omega)]
  have vk := Nat.lt_of_lt_of_le hi (T.mono r _ _ (A.le (by omega) (by omega : k ≤ l)))
  match i with
  | 0 => exact Nat.lt_trans lo vk
  | 1 => exact vk
  | i + 2 =>
    exact T.strict r _ _ (A.inc _ _ (by omega : i + 1 < k) (by omega))
      (below r (A.le (by omega) (Nat.le_refl _)) top)

structure Stage (L : Config C) (l x : Nat) where
  U : Col
  V : Col
  K : Nat → T.Row
  D : T.Row
  w : Nat
  length : 1 ≤ l
  left : T.Column l U
  right : T.Column (l + 1) V
  sep : U l < V 0
  top : V (l + 1) ≤ x
  zero : U 0 = 0
  one : U 1 = 1
  align : ∀ i, 1 ≤ i → i ≤ l → ∀ j, j ≤ i → T.act (K i) (U j) = V j
  jump : ∀ i, 1 ≤ i → i ≤ l → T.act (K i) (V 0) = V (i + 1)
  bound : ∀ i, 1 ≤ i → i < l → T.act (K i) (V i) < V (i + 2)
  low : V 0 < w
  high : w < V 1
  base : T.act D 0 = V 0
  mid : T.act D 1 = w
  hop : T.act D (V 0) = V 1
  limit : T.act D w < V 2
  agree : ∀ i, 1 ≤ i → i ≤ l → C.eqv w (K i) D
  rep : ∃ B F, 1 < T.crit B ∧ L.a ≤ T.crit F ∧ D = T.app B (T.app F L.z)

theorem Stage.extract (s : Stage L l x) :
    ∃ U V, T.Edge (l / 2) U V ∧ V (l / 2) ≤ x := by
  have hl := s.length
  refine ⟨fun i ↦ s.U (2 * i), fun i ↦ s.V (2 * i), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩,
    Nat.le_trans (s.right.le (by omega) (Nat.le_refl _)) s.top⟩
  · intro i j h hj
    exact s.left.inc _ _ (by omega) (by omega)
  · exact Nat.lt_of_le_of_lt (s.left.le (by omega) (Nat.le_refl _)) s.left.top
  · intro i j h hj
    exact s.right.inc _ _ (by omega) (by omega)
  · exact Nat.lt_of_le_of_lt (s.right.le (by omega) (Nat.le_refl _)) s.right.top
  · exact Nat.lt_of_le_of_lt (s.left.le (by omega) (Nat.le_refl _)) s.sep
  · intro i hi
    change ∃ P, s.U 0 ≤ T.crit P ∧ _
    rw [s.zero]
    by_cases h : i = 0
    · subst i
      exact ⟨s.K 1, Nat.zero_le _, fun j hj ↦ s.align 1 (by decide) hl _ (by omega),
        Nat.le_of_eq (s.jump 1 (by decide) hl)⟩
    refine ⟨s.K (2 * i), Nat.zero_le _, fun j hj ↦
      s.align _ (by omega) (by omega) _ (by omega), ?_⟩
    rw [Nat.mul_succ]
    exact Nat.le_of_lt (s.bound _ (by omega) (by omega))

/-- Store the two replacement factors for the next insertion. -/
theorem rebuild (H : Headroom L x y) (hx : 1 < x) (D : T.Row)
    (rep : ∃ B F, 1 < T.crit B ∧ L.a ≤ T.crit F ∧ D = T.app B (T.app F L.z))
    {a b c : Nat} (base : T.act D 0 = a)
    (first : T.act (T.app H.A D) 1 = b)
    (jump : T.act (T.app H.A D) (T.act H.A a) = c)
    (ok : T.act H.A a < T.cap) (top : c < T.cap) :
    ∃ E w, T.act H.A a < w ∧ w < b ∧ T.act E 0 = T.act H.A a ∧
      T.act E 1 = w ∧ T.act E (T.act H.A a) = b ∧ T.act E w < c ∧
      C.eqv w (T.app H.A D) E ∧
      ∃ B F, 1 < T.crit B ∧ L.a ≤ T.crit F ∧ E = T.app B (T.app F L.z) := by
  obtain ⟨B, F, cb, cf, rfl⟩ := rep
  have one := L.one
  let P := T.app H.A B
  let M := T.comp P (T.comp H.A F)
  let Y := T.app M L.g
  let Z := T.app P (T.app H.R L.z)
  let W := T.app M L.h
  let t := T.act P x
  let d := T.act P (T.act H.R L.δ)
  let e := T.act P (T.act H.R L.b)
  have cp : 1 < T.crit P := by
    unfold P
    rw [T.critical]
    exact Nat.lt_of_lt_of_le cb (C.inflation _ _)
  have f0 := T.fix F 0 (by omega)
  have f1 := T.fix F 1 (by omega)
  have p0 := T.fix P 0 (by omega)
  have p1 := T.fix P 1 cp
  have m1 : T.act M 1 = t := by simp only [M, T.compose, f1, H.a1, t]
  have key : T.app H.A (T.app B (T.app F L.z)) = T.app W Y := by
    unfold W Y
    rw [← C.ld, ← L.z_eq]
    unfold M
    rw [C.comp_app, C.comp_app, C.ld H.A]
  have ma : T.act M L.a = T.act H.A a := by
    rw [← T.fix B 0 (by omega), T.transport, ← f0, T.transport, L.z0] at base
    unfold M P
    rw [T.compose, T.compose, T.transport, base]
  have upper : T.act P (T.act H.A L.a) ≤ T.act H.A a := by
    rw [← ma]
    unfold M
    rw [T.compose, T.compose]
    exact T.mono P _ _ (T.mono H.A _ _ (C.inflation F _))
  have pa := Nat.lt_of_le_of_lt upper ok
  let N := T.comp P H.R
  have nz : T.act N (T.act L.z L.δ) < T.act P (T.act H.A L.a) := by
    unfold N
    rw [T.compose]
    exact T.strict P _ _ H.bound pa
  have bz : L.b < T.act L.z L.δ := by
    rw [← L.za]
    exact T.strict L.z _ _ L.ad (Nat.lt_of_le_of_lt (C.inflation N _) (Nat.lt_trans nz pa))
  have nb : T.act N L.b = e := T.compose _ _ _
  have nd : T.act N L.δ = d := T.compose _ _ _
  have na : T.act N L.a = t := by unfold N; rw [T.compose, H.ra]
  have ne : e < T.act P (T.act H.A L.a) := by
    rw [← nb]
    exact Nat.lt_trans (T.strict N _ _ bz (Nat.lt_trans nz pa)) nz
  have de : d < e := by
    have h := Nat.lt_trans ne pa
    rw [← nb] at h
    rw [← nb, ← nd]
    exact T.strict N _ _ L.db h
  have td : t < d := by
    have h := Nat.lt_trans de (Nat.lt_trans ne pa)
    rw [← nd] at h
    rw [← na, ← nd]
    exact T.strict N _ _ L.ad h
  have tt : 1 < t := Nat.lt_of_lt_of_le hx (C.inflation P _)
  have strong : C.eqv (T.act P (T.act H.A L.a)) Y (T.app P (T.app H.A L.g)) := by
    unfold Y M
    rw [C.comp_app, C.comp_app]
    exact C.lift _ (C.lift _ (C.weaken cf (C.agree F L.g)))
  have yz : C.eqv d Y Z := C.trans (C.weaken (Nat.le_of_lt (Nat.lt_trans de ne)) strong)
    (C.lift P H.eqv)
  have y1 : T.act Y 1 = e := by
    have eq : T.act (T.app P (T.app H.A L.g)) 1 = e := by
      rw [← p1, T.transport, H.ag]
    exact (C.read (x := 1) (C.symm strong) (by rw [eq]; exact ne)).symm.trans eq
  have cw : T.crit W = t := by unfold W; rw [T.critical, L.ch, m1]
  have wt : T.act W t = T.act H.A a := by
    unfold W
    rw [← m1, T.transport, L.h1, ma]
  have w1 := T.fix W 1 (by omega)
  have w0 := T.fix W 0 (by omega)
  rw [key, ← w1, T.transport, y1] at first
  have wa : T.act W (T.act H.A a) = c := by
    rw [key, ← wt, T.transport] at jump
    have yt : T.act Y t = T.act H.A a := by unfold Y; rw [← m1, T.transport, L.g1, ma]
    rwa [yt] at jump
  have waTop := Nat.lt_of_le_of_lt (Nat.le_of_eq wa) top
  have we := below W (Nat.le_trans (Nat.le_of_lt ne) upper) waTop
  have n0 : T.act N 0 = 0 := by
    unfold N
    rw [T.compose, T.fix H.R 0 (by rw [H.cr]; omega), p0]
  have n1 : T.act N 1 = 1 := by
    unfold N
    rw [T.compose, T.fix H.R 1 (by rw [H.cr]; omega), p1]
  have zn : Z = T.app N L.z := (C.comp_app _ _ _).symm
  refine ⟨T.app W Z, T.act W d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, T.comp W P, H.R,
    ?_, Nat.le_of_eq H.cr.symm, (C.comp_app _ _ _).symm⟩
  · rw [← wt]
    exact T.strict W _ _ td (below W (Nat.le_of_lt de) we)
  · rw [← first]
    exact T.strict W _ _ de we
  · rw [← w0, T.transport, zn, ← n0, T.transport, L.z0, na, wt]
  · rw [← w1, T.transport, zn, ← n1, T.transport, L.z1, nd]
  · rw [← wt, T.transport, zn, ← na, T.transport, L.za, nb, first]
  · rw [T.transport, zn, ← nd, T.transport, ← wa]
    exact T.strict W _ _ (Nat.lt_of_lt_of_le nz upper) waTop
  · rw [key]
    exact C.lift W yz
  · rw [C.crit_comp, cw]
    omega

def push (T : Rows) (A D : T.Row) (K : Nat → T.Row) : Nat → T.Row
  | 0 | 1 => T.app A D
  | i + 2 => T.app A (K (i + 1))

theorem push_pos (A D : T.Row) (K : Nat → T.Row) {i : Nat} (hi : 0 < i) :
    push T A D K (i + 1) = T.app A (K i) := by
  cases i with
  | zero => omega
  | succ => rfl

theorem Stage.update (s : Stage L l x) (H : Headroom L x y) (hx : 1 < x)
    (hy : y < T.cap) : Nonempty (Stage L (l + 1) y) := by
  have hl := s.length
  let v := T.act (T.app H.A s.D) 1
  let K := push T H.A s.D s.K
  let U := splice (T.act H.A) s.U 1
  let V := splice (T.act H.A) s.V v
  have top := Nat.le_trans (T.mono H.A _ _ s.top) H.ax
  have active (i : Nat) (hi : i ≤ l + 1) : T.act H.A (s.V i) < T.cap :=
    below _ (s.right.le hi (Nat.le_refl _)) (Nat.lt_of_le_of_lt top hy)
  have mid : T.act (T.app H.A s.D) (T.act H.A 1) = T.act H.A s.w := by
    rw [T.transport, s.mid]
  have small := below H.A (Nat.le_of_lt s.high) (active 1 (by omega))
  have vw : v < T.act H.A s.w := by
    rw [← mid]
    exact T.strict _ _ _ (by rw [H.a1]; exact hx) (by rwa [mid])
  have av : T.act (T.app H.A s.D) 0 = T.act H.A (s.V 0) := by
    conv => lhs; arg 3; rw [← H.a0]
    rw [T.transport, s.base]
  have lo : T.act H.A (s.V 0) < v := by
    rw [← av]
    exact T.strict _ _ _ (by decide : 0 < 1) (Nat.lt_trans vw small)
  have hi := Nat.lt_trans vw (T.strict _ _ _ s.high (active 1 (by omega)))
  have hop : T.act (T.app H.A s.D) (T.act H.A (s.V 0)) = T.act H.A (s.V 1) := by
    rw [T.transport, s.hop]
  obtain ⟨E, w, low, high, base, m, e, lim, eq, rep⟩ :=
    rebuild H hx s.D s.rep s.base (rfl : T.act (T.app H.A s.D) 1 = v) hop
      (active 0 (by omega)) (active 1 (by omega))
  have cut (i : Nat) (ip : 1 ≤ i) (il : i ≤ l + 1) :
      C.eqv (T.act H.A s.w) (K i) (T.app H.A s.D) := by
    match i with
    | 0 => omega
    | 1 => exact C.refl
    | i + 2 => exact C.lift H.A (s.agree (i + 1) (by omega) (by omega))
  have sep := T.strict H.A _ _ s.sep (active 0 (by omega))
  have z : U 0 = 0 := by unfold U; rw [splice, s.zero, H.a0]
  refine ⟨U, V, K, E, w, by omega, ?_, ?_, ?_, ?_, z, rfl, ?_, ?_, ?_,
    low, high, base, m, e, lim, ?_, rep⟩
  · exact splice_column s.left _ _ hl (by rw [s.zero, H.a0]; decide)
      (by rw [s.one, H.a1]; exact hx) (Nat.lt_trans sep (active 0 (by omega)))
  · exact splice_column s.right _ _ (by omega) lo hi (active _ (Nat.le_refl _))
  · unfold U
    rw [splice_pos _ _ _ hl]
    exact sep
  · exact top
  · intro i ip il j ji
    match j with
    | 0 =>
      rw [z]
      exact (C.read (C.symm (cut i ip il)) (Nat.lt_of_le_of_lt (Nat.le_of_eq av)
        (Nat.lt_trans lo vw))).symm.trans av
    | 1 => exact (C.read (x := 1) (C.symm (cut i ip il)) vw).symm
    | j + 2 =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      unfold K U V
      rw [push_pos _ _ _ (by omega : 0 < k), splice, splice, T.transport,
        s.align k (by omega) (by omega) _ (by omega)]
  · intro i ip il
    match i with
    | 0 => omega
    | 1 => exact hop
    | i + 2 =>
      change T.act (T.app H.A (s.K (i + 1))) (T.act H.A (s.V 0)) =
        T.act H.A (s.V (i + 1 + 1))
      rw [T.transport, s.jump _ (by omega) (by omega)]
  · intro i ip il
    match i with
    | 0 => omega
    | 1 =>
      have q := T.strict H.A _ _ s.limit (active 2 (by omega))
      rw [← T.transport] at q
      exact Nat.lt_trans (T.strict _ _ _ vw (Nat.lt_trans q (active 2 (by omega)))) q
    | i + 2 =>
      change T.act (T.app H.A (s.K (i + 1))) (T.act H.A (s.V (i + 1))) <
        T.act H.A (s.V (i + 1 + 2))
      rw [T.transport]
      exact T.strict _ _ _ (s.bound _ (by omega) (by omega)) (active _ (by omega))
  · intro i ip il
    exact C.trans (C.weaken (Nat.le_of_lt (Nat.lt_trans high vw)) (cut i ip il)) eq

theorem initial (ok : L.u < T.cap) : Nonempty (Stage L 1 L.u) := by
  let V : Col := fun i ↦ if i = 0 then L.a else if i = 1 then L.b else L.u
  have a := L.one
  have b := Nat.lt_trans L.ad L.db
  have u := L.bu
  let D := T.app T.unit (T.app T.unit L.z)
  have unit (R : T.Row) (x : Nat) : T.act (T.app T.unit R) x = T.act R x := by
    simpa only [T.identity] using T.transport T.unit R x
  have dz (x : Nat) : T.act D x = T.act L.z x := by unfold D; rw [unit, unit]
  have d := L.db
  have eq (R : T.Row) : C.eqv L.δ R (T.app T.unit R) :=
    C.symm (C.weaken (by rw [C.crit_unit]; omega) (C.agree T.unit R))
  refine ⟨id, V, fun _ ↦ L.K, D, L.δ, by decide, ⟨fun i j h _ ↦ h, ?_⟩,
    ⟨?_, ok⟩, a, Nat.le_refl _, rfl, rfl, ?_, ?_, ?_, L.ad, L.db,
    (dz _).trans L.z0, (dz _).trans L.z1, (dz _).trans L.za, by rw [dz]; exact L.zd,
    fun _ _ _ ↦ C.trans L.kz (C.trans (eq _) (eq _)), T.unit, T.unit, ?_, ?_, rfl⟩
  · change 1 < T.cap
    omega
  · intro i j ij hj
    unfold V
    repeat first | omega | split
  · intro i ip il j ji
    rcases (show j = 0 ∨ j = 1 by omega) with h|h
    · subst j
      exact L.k0
    · subst j
      exact L.k1
  · intro i ip il
    have : i = 1 := by omega
    subst i
    exact L.ka
  · intro i ip il
    omega
  · rw [C.crit_unit]
    omega
  · rw [C.crit_unit]
    omega

open Consequences.Lines

theorem iterate (room : Room L) (ok : L.u < T.cap) (line : Path (T.Step L.a) L.u x l) :
    L.u ≤ x ∧ Nonempty (Stage L (l + 1) x) := by
  induction line with
  | nil => exact ⟨Nat.le_refl _, initial ok⟩
  | snoc _ step ih =>
    obtain ⟨ux, ⟨s⟩⟩ := ih
    obtain ⟨H⟩ := room ux step
    exact ⟨Nat.le_trans ux (Nat.le_of_lt step.2.1),
      s.update H (Nat.lt_trans L.one step.1) step.2.2.1⟩

/-- Lemma 8, including the zero-length case. -/
theorem insertion (room : Room L) (line : Path (T.Step L.a) L.u x l) (top : x < T.cap) :
    ∃ U V, T.Edge ((l + 1) / 2) U V ∧ V ((l + 1) / 2) ≤ x := by
  have ok : L.u < T.cap := by
    induction line with
    | nil => exact top
    | snoc _ step ih => exact ih (Nat.lt_trans step.2.1 top)
  obtain ⟨s⟩ := (iterate room ok line).2
  exact s.extract

end Consequences.Rows.Insertion
