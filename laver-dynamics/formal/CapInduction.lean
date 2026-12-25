import BlockEnd

/-! The old diagonal from the two finite transition families. Between endpoints
only the bottom half is transported, one cap at a time. -/
namespace Laver.Dynamics.Diagonal
open Gamma11

variable {p k t T : Nat}

/-- A strict witness at T still works below it as long as p stays visible. -/
theorem Short.project_to (first : Short T p) (high : t ≤ T) (pt : p < t) : Short t p := by
  intro i lo hi
  rcases first i lo hi with slack | ⟨b,j,z,bl,bh,jh,iz,zh,hit,ge,prod⟩
  · left; rw [← project high,slack,Nat.zero_mod]
  right
  refine ⟨b,j,z,bl,bh,jh,iz,zh,?_,?_,?_⟩
  · rw [← Words.action_agree,act_at_smaller_degree tables high,Words.action_agree,
      hit,Nat.min_eq_right (Nat.le_of_lt pt)]
  · rw [at_least (Nat.le_of_lt pt),← at_least (Nat.le_trans (Nat.le_of_lt pt) high)]
    exact ge
  · have := Nat.pow_lt_pow_right (by decide : 1 < 2) pt
    rw [← project high,prod,Nat.mod_eq_of_lt (by omega)]

/-- The first digit persists for every cap starting at 256. -/
theorem first_digit (ht : 256 ≤ t) :
    ∀ j, j < 2^1 → table t (2^256-3) j = pi 256 1 j := by
  intro j hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · rw [table_col_zero,zero]
  have size := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  rw [table_one, Nat.mod_eq_of_lt (by omega), ← Nat.pow_zero 2,
    single (by decide),digit]

/-- At a block endpoint the old halfway entry gives the exact period. -/
theorem block_period (pos : 1 ≤ k) (le : k ≤ 256)
    (pre : ∀ i, i < 2^k → table (256^k) (2^256-3) i = pi 256 k i) :
    rowPeriod (256^k) (2^256-3) = 2^k := by
  cases k with
  | zero => omega
  | succ k =>
    have h := pre (2^k) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    rw [single (Nat.lt_succ_self _),digit] at h
    have low : 256 ≤ 256^(k+1) :=
      Nat.pow_le_pow_right (by decide : 0 < 256) pos
    exact (old_rank (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
      (Nat.le_trans le low) h).1

private theorem left_identity {m x : Nat} (fit : x < 2^m) : comp m 0 x = x :=
  (comp_zero m x).2.trans (Nat.mod_eq_of_lt fit)

/-- For w = p, project the strict transitions, handle g by the first two
digits, and take the identity row for the exceptional label P. -/
theorem base_steps (first : Short T 256) (room : 256*256 ≤ T) : SmallSteps 256 256 := by
  intro x lo hi
  by_cases last : x = 2^256-2
  · subst x
    right; right
    have fit : 2^256-2 < 2^(256*256) := by
      have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 256 < 256*256)
      omega
    exact ⟨0,by rw [table_zero,Nat.mod_eq_of_lt fit],
      left_identity fit⟩
  by_cases special : x = 2^256-3
  · subst x
    left
    have pre := complete_block (k := 1) (first_digit (by decide))
    have per := block_period (by decide : 1 ≤ 2) (by decide) pre
    rw [zero_iff,per]
    exact Nat.pow_dvd_pow 2 (by decide)
  rcases first.project_to room (by decide) x lo (by omega) with slack | step
  · exact Or.inl slack
  obtain ⟨b,j,z,_,_,_,xz,zh,hit,ge,prod⟩ := step
  exact Or.inr (Or.inl ⟨b,j,z,xz,Nat.le_of_lt zh,hit,ge,prod⟩)

/-- The remaining small-table witnesses start at w = p². -/
def Higher : Prop := ∀ s, 2 ≤ s → s < 256 → SmallSteps 256 (256^s)

theorem Higher.second (higher : Higher) (first : Short T 256) (room : 256*256 ≤ T) : Second := by
  intro s lo hi
  by_cases one : s = 1
  · subst s; exact base_steps first room
  exact higher s (by omega) hi

/-- At a cap t between consecutive endpoints only the completed digits
need to be carried. At the left endpoint the rank bound is automatic. -/
theorem grow_block (first : Short T 256) (second : Second)
    (hk : 2 ≤ k) (hk' : k ≤ 255) (bound : 256^(k+1) ≤ T)
    (start : ∀ i, i < 2^k → table (256^k) (2^256-3) i = pi 256 k i)
    (lo : 256^k ≤ t) (hi : t ≤ 256^(k+1)) :
    ∀ i, i < 2^k → table t (2^256-3) i = pi 256 k i := by
  have per := block_period (by omega) (by omega) start
  have pt : 256 < 256^k := Nat.pow_lt_pow_right (by decide : 1 < 256) (by omega : 1 < k)
  induction lo with
  | refl => exact start
  | @step t lower ih =>
    change 256^k ≤ t at lower
    have now : t ≤ 256^(k+1) := by omega
    have pre := ih now
    have ranks (r) (pos : 0 < r) (small : r < 2^k) :
        rowPeriod t (table t (2^256-3) r) ∣ 2^(256^k) := by
      rcases Nat.eq_or_lt_of_le lower with eq | lt
      · rw [eq]; exact rowPeriod_dvd ..
      have half := next_half lt now pre
      have size := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k)
      exact (old_rank lt (by omega : k+1 ≤ t) half).2 r pos (by omega)
    have vanishes : 2^(256^k) ∣ table t (2^256-3) (2^255) := by
      rw [Nat.dvd_iff_mod_eq_zero,project lower,zero_iff,per]
      exact Nat.pow_dvd_pow _ hk'
    have carry := carries_of_zero (by omega) vanishes
      (first.project_to (Nat.le_trans now bound) (by omega)) second
    exact preserve_block (by decide) (by omega) (by omega) lower small_survives pre ranks carry

/-- Construct the diagonal successively at the block endpoints. -/
theorem at_block (first : Short T 256) (second : Second)
    (hk : k ≤ 256) (bound : 256^k ≤ T) :
    ∀ i, i < 2^k → table (256^k) (2^256-3) i = pi 256 k i := by
  induction k with
  | zero =>
    intro i hi
    rw [show i = 0 by omega,table_col_zero,zero]
  | succ k ih =>
    by_cases base : k = 0
    · subst k; exact first_digit (Nat.le_refl _)
    apply complete_block
    by_cases one : k = 1
    · subst k; exact first_digit (by decide)
    have le := Nat.pow_le_pow_right (by decide : 0 < 256) (Nat.le_succ k)
    have start := ih (by omega) (Nat.le_trans le bound)
    exact grow_block first second (by omega) (by omega) bound start le (Nat.le_refl _)

theorem old_of_transitions (cap : 256^256 = T) (first : Short T 256)
    (second : Second) : Old T := by
  have done := at_block first second (Nat.le_refl _) (Nat.le_of_eq cap)
  rw [cap] at done
  exact done

/-- The old and lifted diagonals and the fourth-drop profiles, with only the
two finite transition families as inputs. -/
theorem from_transitions (cap : 256^256 = T) (first : Short T 256) (higher : Higher) :
    Old T ∧ Doubled T ∧ act (T+1) (2^256-3) 256 = T ∧
    (∀ m, fourth m (2^256-3) ↔ T < m) ∧
    Profile T (2^256-3) 256 1 0 0 ∧ Profile (T+1) (2^256-3) 257 2 1 0 := by
  have room : 256*256 ≤ T := by
    rw [← cap]
    exact Nat.pow_le_pow_right (by decide : 0 < 256) (by decide : 2 ≤ 256)
  have second := higher.second first room
  have old := old_of_transitions cap first second
  exact ⟨old,finish_diagonal cap old first second⟩

/-- The digit map is an injective shelf homomorphism on the indicated
representatives. -/
def Embeds (t : Nat) : Prop :=
  (∀ i, i < 2^256 → pi 256 256 i < 2^t) ∧
  (∀ i j, i < 2^256 → j < 2^256 → pi 256 256 i = pi 256 256 j → i = j) ∧
  (∀ i j, i < 2^256 → j < 2^256 →
    pi 256 256 (table 256 i j) = table t (pi 256 256 i) (pi 256 256 j))

theorem Old.embeds (old : Old T) (cap : 256^256 = T) : Embeds T := by
  have room : 256 ≤ T := by
    rw [← cap]
    exact Nat.pow_le_pow_right (by decide : 0 < 256) (by decide : 1 ≤ 256)
  have per : rowPeriod T (2^256-3) = 2^256 := by
    apply Eq.subst (motive := fun m ↦ rowPeriod m (2^256-3) = 2^256) cap
    exact block_period (by decide) (Nat.le_refl _) (by rw [cap]; exact old)
  refine ⟨fun i hi ↦ ?_, fun i j hi hj e ↦ ?_, fun i j hi hj ↦ ?_⟩
  · rw [← old i hi]
    exact table_lt ..
  · rwa [← old i hi,← old j hj,row_kernel,per,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at e
  · rw [← old _ (table_lt ..),← old i hi,← old j hj,← ld,row_kernel,per,
      Nat.mod_eq_of_lt (table_lt ..),project room]

set_option exponentiation.threshold 2048 in
/-- The diagonal, the embedding, the next bit and the fourth drop at the
explicit threshold. Neither hypothesis refers to a row at the successor cap. -/
theorem diagonal_256 (short : Short (2^2048) 256) (higher : Higher) :
    Old (2^2048) ∧ Embeds (2^2048) ∧ Doubled (2^2048) ∧
    act (2^2048+1) (2^256-3) 256 = 2^2048 ∧
    (∀ m, fourth m (2^256-3) ↔ 2^2048 < m) ∧
    Profile (2^2048) (2^256-3) 256 1 0 0 ∧ Profile (2^2048+1) (2^256-3) 257 2 1 0 := by
  have h := from_transitions cap_eq short higher
  exact ⟨h.1,h.1.embeds cap_eq,h.2⟩

end Laver.Dynamics.Diagonal
