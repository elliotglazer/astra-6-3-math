import DiagonalDigits
import RankDescent
import WideScale

/-! F19. Recover the old prefix in a single aligned block, including width one. -/
namespace Laver.Dynamics.Diagonal

variable {p k t s w A D i b a u : Nat}

/-- F18 at the final cap, restricted to rows of rank at most u.
The small table gives the repeated digits in the prefix. -/
def OneLevel (p t u : Nat) : Prop :=
  ∀ s D : Nat, s < p → p * p^s ≤ t → D < 2^t → 2^(p * p^s) ∣ D →
    (rowPeriod t (D+(2^(p^s)-2)) ∣ 2^u) →
    (∀ i, 1 ≤ i → i ≤ 2^p-2 →
      table t (D+(2^(p^s)-2)) i = D + table (p*p^s) (2^(p^s)-2) i) →
    ∀ i, 1 ≤ i → i ≤ 2^p-2 →
      table (t+1) (D+(2^(p^s)-2)) i = D + table (p*p^s) (2^(p^s)-2) i

/-- The period extends past the endpoint. Each preceding entry lies in the
same aligned block, so its projection determines it uniquely. -/
theorem aligned_prefix (room : b ≤ t) (fit : D+a < 2^t) (align : 2^b ∣ D)
    (survives : table b a (2^k) ≠ 0) (small : table t (D+a) (2^(k+1)-2) < D+2^b)
    (lo : 1 ≤ i) (hi : i ≤ 2^(k+1)-2) :
    table t (D+a) i = D + table b a i := by
  have proj (x) : table t (D+a) x % 2^b = table b a x := by
    rw [project room, ← table_mod_left b (D+a), Nat.add_mod, Nat.mod_eq_zero_of_dvd align,
      Nat.zero_add, Nat.mod_mod, table_mod_left]
  obtain ⟨j,_,period⟩ := rowPeriod_power t (D+a)
  have large : k < j := by
    apply Nat.lt_of_not_ge
    intro le
    have z : table t (D+a) (2^k) = 0 := by
      rw [zero_iff,period]
      exact Nat.pow_dvd_pow 2 le
    exact survives (by rw [← proj, z, Nat.zero_mod])
  have endpt : 2^(k+1)-2 < rowPeriod t (D+a) := by
    have cmp := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ j from large)
    have pos := Nat.two_pow_pos (k+1)
    omega
  have up := Nat.lt_of_le_of_lt (before hi endpt) small
  have down : D+a < table t (D+a) i := by
    apply (table_rise fit _).resolve_left
    intro z
    have := Nat.le_of_dvd lo ((zero_iff ..).mp z)
    omega
  have eq := proj i
  have split : table t (D+a) i = D + (table t (D+a) i-D) := by omega
  rw [split, Nat.add_mod, Nat.mod_eq_zero_of_dvd align, Nat.zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt (by omega : table t (D+a) i-D < 2^b)] at eq
  omega

/-- The old half-period entry determines the old period and bounds the rank
of each nonzero point in the image. -/
theorem old_rank (lt : u < t) (early : k+1 ≤ t)
    (old : table t A (2^k) = 2^t-2^u) :
    rowPeriod t A = 2^(k+1) ∧
      ∀ r, 0 < r → r < 2^(k+1) → rowPeriod t (table t A r) ∣ 2^u := by
  have full := midpoint_action lt (Nat.le_refl _) early old
  have up : rowPeriod t A ∣ 2^(k+1) :=
    (v_table (Nat.le_refl _) _ _).mp (Nat.le_of_eq full.symm)
  have pos := Nat.pow_lt_pow_right (by decide : 1 < 2) lt
  have per : rowPeriod t A = 2^(k+1) := by
    obtain ⟨j,_,h⟩ := rowPeriod_power t A
    rw [h,Nat.pow_dvd_pow_iff_le_right (by decide)] at up
    have ne : ¬rowPeriod t A ∣ 2^k := by rw [← zero_iff, old]; omega
    rw [h,Nat.pow_dvd_pow_iff_le_right (by decide)] at ne
    rw [h,show j = k+1 by omega]
  refine ⟨per,fun r hr fit ↦ ?_⟩
  have short := rowPeriod_lt (show r % 2^(k+1) ≠ 0 by rw [Nat.mod_eq_of_lt fit]; omega)
  obtain ⟨j,_,h⟩ := rowPeriod_power (k+1) r
  rw [h,Nat.pow_lt_pow_iff_right (by decide)] at short
  have reach : k+1 ≤ act t r k :=
    (v_table early r _).mpr (by rw [h]; exact Nat.pow_dvd_pow 2 (by omega))
  have mono := act_mono (s := t) (a := A) reach
  have prev : act t A k ≤ u := by
    rw [act,old]
    apply Nat.le_of_not_gt
    intro high
    have dvd := (le_v lt _).mp high
    have d := Nat.dvd_sub (Nat.pow_dvd_pow 2 lt) dvd
    rw [Nat.sub_sub_self (Nat.le_of_lt pos),Nat.pow_dvd_pow_iff_le_right (by decide)] at d
    omega
  rw [full,← act_intertwine] at mono
  exact (v_table (Nat.le_refl t) _ _).mp (Nat.le_trans mono (act_mono prev))

theorem small_survives (s : Nat) :
    table (256*256^s) (2^(256^s)-2) (2^255) ≠ 0 := by
  intro z
  have large := (v_table (Nat.le_succ _) _ _).mpr ((zero_iff ..).mp z)
  change 256*256^s ≤ act (256*256^s+1) (2^(256^s)-2) 255 at large
  rw [wide_scale s 255 (by decide), Nat.mul_comm _ 255] at large
  have pos : 0 < 256^s := Nat.pow_pos (by decide)
  omega

/-- Propagate just the first k complete digits. The current cap may be
strictly inside the next block. -/
theorem preserve_block (hp : 2 ≤ p) (width : k ≤ p) (early : p ≤ t) (sizeCap : p^k ≤ t)
    (survives : ∀ s, table (p*p^s) (2^(p^s)-2) (2^(p-1)) ≠ 0)
    (old : ∀ j, j < 2^k → table t (2^p-3) j = pi p k j)
    (ranks : ∀ r, 0 < r → r < 2^k → rowPeriod t (table t (2^p-3) r) ∣ 2^u)
    (lift : OneLevel p t u) :
    ∀ j, j < 2^k → table (t+1) (2^p-3) j = pi p k j := by
  have four : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have one : 2^p-3+1 = 2^p-2 := by omega
  intro j fit
  induction j with
  | zero => rw [table_col_zero,zero]
  | succ r ih =>
    by_cases pos : r = 0
    · subst r
      have big := Nat.pow_le_pow_right (by decide : 0 < 2) early
      have bigger := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ t)
      rw [← old _ fit,table_one,table_one, Nat.mod_eq_of_lt (by omega : 2^p-3+1 < 2^(t+1)),
        Nat.mod_eq_of_lt (by omega)]
    have lr : r < 2^k := by omega
    obtain ⟨s,d,hs,div,first,last⟩ := step hp fit
    rw [Nat.pow_succ'] at div
    rw [digit,Nat.pow_succ' (m := p) (n := s)] at last
    have room : p*p^s ≤ t := by
      rw [← Nat.pow_succ']
      exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hs) sizeCap
    have at_r := (old _ lr).trans first
    have size := table_lt t (2^p-3) r
    rw [at_r] at size
    have rank := ranks r (by omega) lr
    rw [at_r] at rank
    have endpt := old (r+1) fit
    rw [table_step, at_r, one] at endpt
    have small : table t (d+(2^(p^s)-2)) (2^p-2) < d+2^(p*p^s) := by
      rw [endpt,last]
      have := Nat.two_pow_pos (p*p^s)
      have := Nat.two_pow_pos (p^s)
      omega
    have pre : ∀ i, 1 ≤ i → i ≤ 2^p-2 →
        table t (d+(2^(p^s)-2)) i = d+table (p*p^s) (2^(p^s)-2) i :=
      fun i lo hi ↦ aligned_prefix room size div (survives s)
        (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)]) lo
        (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)])
    have new := lift s d (Nat.lt_of_lt_of_le hs width) room (by omega) div rank pre
    rw [table_step, ih lr, first, one, new _ (by omega) (Nat.le_refl _),
      ← pre _ (by omega) (Nat.le_refl _), endpt]

/-- At the last cap every carry ends in a complete digit. This lets us use the
same prefix argument at every position, including those with no trailing ones. -/
theorem preserved (hp : 2 ≤ k+1) (cap : (k+1)^(k+1) = t) (prev : (k+1)^k = u)
    (survives : ∀ s, table ((k+1)*(k+1)^s) (2^((k+1)^s)-2) (2^k) ≠ 0)
    (old : ∀ j, j < 2^(k+1) → table t (2^(k+1)-3) j = pi (k+1) (k+1) j)
    (lift : OneLevel (k+1) t u) :
    ∀ j, j < 2^(k+1) → table (t+1) (2^(k+1)-3) j = pi (k+1) (k+1) j := by
  have lt : u < t := by
    rw [← prev, ← cap]
    exact Nat.pow_lt_pow_right hp (Nat.lt_succ_self _)
  have early : k+1 ≤ t := by
    rw [← cap]
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0 < k+1)
      (show 1 ≤ k+1 by omega)
  have half := old (2^k) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  rw [single (Nat.lt_succ_self _), digit, cap, prev] at half
  have ranks := (old_rank lt early half).2
  exact preserve_block hp (Nat.le_refl _) early (Nat.le_of_eq cap) survives old ranks lift

end Laver.Dynamics.Diagonal
