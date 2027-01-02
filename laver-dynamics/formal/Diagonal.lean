import F19
import Lift

/-! F18–19 at T. Only finite old-level inputs enter the fourth-drop calculation. -/
namespace Laver.Dynamics.Diagonal
open Gamma11

variable {p t w D u A : Nat}

/-- The long bound restricted to the unshifted labels, and the strict witnesses
from F16. The exception at g will use the old diagonal itself. -/
def First (t p : Nat) : Prop :=
  ∀ i, 1 ≤ i → i < 2^p-2 →
    table t i (2^p) = 0 ∧ (i ≠ 2^p-3 → rowPeriod t i = 2^p → Strict t p i)

/-- Either an earlier period already suffices, or there is a strict
transition. The last short label g is handled by the growing diagonal. -/
def Short (t p : Nat) : Prop :=
  ∀ i, 1 ≤ i → i < 2^p-3 → table t i (2^(p-1)) = 0 ∨ Strict t p i

theorem First.short (first : First t p) (hp : 2 ≤ p) : Short t p := by
  intro i lo hi
  obtain ⟨bound,strict⟩ := first i lo (by omega)
  obtain ⟨j,_,per⟩ := rowPeriod_power t i
  rw [zero_iff,per,Nat.pow_dvd_pow_iff_le_right (by decide)] at bound
  by_cases eq : j = p
  · exact Or.inr (strict (by omega) (eq ▸ per))
  left
  rw [zero_iff,per]
  exact Nat.pow_dvd_pow _ (by omega)

theorem alternatives_of_zero (old : 2^u ∣ table t (2^p-3) (2^(p-1)))
    (rank : rowPeriod t A ∣ 2^u) (first : Short t p) (i : Nat) (lo : 1 ≤ i)
    (hi : i < 2^p-2) :
    table t (comp t A i) (2^(p-1)) = 0 ∨ Strict t p i := by
  by_cases ne : i = 2^p-3
  · left
    rw [comp_table,ne,zero_iff]
    exact Nat.dvd_trans rank old
  rcases first i lo (by omega) with slack | step
  · left
    rw [comp_table,slack,table_col_zero]
  exact Or.inr step

theorem alternatives (hp : 2 ≤ p) (room : u ≤ t)
    (old : table t (2^p-3) (2^(p-1)) = 2^t-2^u)
    (rank : rowPeriod t A ∣ 2^u) (first : First t p) (i : Nat) (lo : 1 ≤ i)
    (hi : i < 2^p-2) :
    table t (comp t A i) (2^(p-1)) = 0 ∨ Strict t p i := by
  apply alternatives_of_zero _ rank (first.short hp) i lo hi
  rw [old]
  exact Nat.dvd_sub (Nat.pow_dvd_pow 2 room) (Nat.dvd_refl _)

/-- Recover the initial actions of an aligned row and the exact hit of the
unshifted row. The latter needs one extra level, even at p*w = t. -/
theorem actions (pos : 0 < w) (room : p*w ≤ t) (div : 2^(p*w) ∣ D)
    (scale : ∀ j, j ≤ p → act (p*w+1) (2^w-2) j = w*j) :
    (∀ j, j < p → act t (D+(2^w-2)) j = w*j) ∧
    p*w ≤ act t (D+(2^w-2)) p ∧ act (t+1) (2^w-2) p = p*w := by
  have small (j) (hj : j ≤ p) : act (p*w) (D+(2^w-2)) j = w*j := by
    have cmp : w*j ≤ p*w := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right w hj
    rw [act,← table_mod_left,Nat.add_mod,Nat.mod_eq_zero_of_dvd div,Nat.zero_add,
      Nat.mod_mod,table_mod_left]
    change act (p*w) (2^w-2) j = w*j
    rw [← Words.action_agree, act_at_smaller_degree
      tables (Nat.le_succ (p*w)), Words.action_agree, scale j hj, Nat.min_eq_right cmp]
  have exactHit := scale p (Nat.le_refl _)
  rw [Nat.mul_comm w] at exactHit
  refine ⟨fun j hj ↦ persist ?_ room (small j (Nat.le_of_lt hj)), ?_,
    persist (Nat.lt_succ_self _) (Nat.succ_le_succ room) exactHit⟩
  · rw [Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_right hj pos
  · have high := small p (Nat.le_refl _)
    rw [Nat.mul_comm w] at high
    exact Nat.le_trans (Nat.le_of_eq high.symm) (extend room _ _)

/-- The exception needs only two adjacent columns in a single row. -/
def SmallSteps (p w : Nat) : Prop :=
  ∀ x, 1 ≤ x → x ≤ 2^w-2 →
    table (p*w) x (2^(w-1)) = 0 ∨
    (∃ b β z, x < z ∧ z ≤ 2^w-2 ∧ act (p*w) b β = w ∧
      w ≤ act (p*w) x β ∧ table (p*w) x b = z) ∨
    ∃ B, table (p*w) B (2^p-2) = x ∧ comp (p*w) B (2^p-2) = 2^w-2

theorem transport (hp : 2 ≤ p) (hw : 2 ≤ w) (room : p*w ≤ t)
    (scale : ∀ j, j < p → act (p*w) (2^w-2) j = w*j)
    (steps : SmallSteps p w) : Weak t p w := by
  intro x lo hi
  rcases steps x lo hi with slack | step | ⟨B,rfl,compB⟩
  · exact Or.inl slack
  · exact Or.inr (Or.inl step)
  right; right
  have pm : p < p*w := by have := Nat.mul_le_mul_left p hw; omega
  have wm : w < p*w := by have := Nat.mul_le_mul_right w hp; omega
  have acts (j) (hj : j < p) :
      act (p*w) (table (p*w) B (2^p-2)) (act (p*w) B j) = w*j := by
    rw [act_intertwine,← act_comp,compB,scale j hj]
  have at_p : act (p*w) B p = w := by
    have e := scale 1 hp
    have h : act (p*w) (2^p-2) 1 = p := run_action hp (Nat.le_of_lt pm)
    rw [← compB,act_comp,h,Nat.mul_one] at e
    exact e
  constructor
  · have low : act (p*w) B (p-1) < w := by
      have visible : act (p*w) B (p-1) < p*w :=
        Nat.lt_of_le_of_lt (act_mono (by omega : p-1 ≤ p)) (by omega : act (p*w) B p < p*w)
      have := act_strict visible (by omega : p-1 < p)
      omega
    rw [← acts (p-1) (by omega)]
    exact act_mono (by omega)
  intro c j _ _ jh hit
  have e : act (p*w) c j = p := by
    rw [← Words.action_agree,act_at_smaller_degree tables room,
      Words.action_agree,hit,Nat.min_eq_right (Nat.le_of_lt pm)]
  refine ⟨table (p*w) B c, act (p*w) B j, ?_, Nat.le_of_eq (acts _ jh).symm, ?_⟩
  · rw [act_intertwine,e,at_p]
  · rw [← ld,← comp_table,compB]

/-- The small-table alternatives at positive exponents. Width one has no
inner digits. -/
def Second : Prop := ∀ s, 1 ≤ s → s < 256 → SmallSteps 256 (256^s)

theorem carries_of_zero (pt : 256 < t)
    (old : 2^u ∣ table t (2^256-3) (2^255))
    (first : Short t 256) (second : Second) : OneLevel 256 t u := by
  intro s D hs size _ div rank pre i lo hi
  have scale := fun j hj ↦ wide_scale s j hj
  obtain ⟨hit,big,exactHit⟩ := actions (Nat.pow_pos (by decide : 0 < 256)) size div scale
  have steps := alternatives_of_zero old rank first
  have rep (j) (jl : 1 ≤ j) (jh : j ≤ 2^256-2) :
      table t (D+(2^(256^s)-2)) j = D+repeatBits (256^s) 256 j := by
    rw [pre j jl jh,wide_repeat s j (by omega)]
  have weak : Weak t 256 (256^s) := by
    by_cases zero : s = 0
    · subst s; intro x xl xh; simp at xh; omega
    have hw : 2 ≤ 256^s := Nat.le_trans (by decide : 2 ≤ 256)
      (Nat.pow_le_pow_right (by decide : 0 < 256) (by omega : 1 ≤ s))
    have zeroHit := (actions (by omega : 0 < 256^s) (Nat.le_refl _) (Nat.dvd_zero _) scale).1
    simp only [Nat.zero_add] at zeroHit
    exact transport (by decide) hw size zeroHit (second s (by omega) hs)
  have dy : IsDyadic (256^s) := ⟨8*s,Nat.pow_mul 2 8 s |>.symm⟩
  have name : D+(2^(256^s)-2)+1 = D+(2^(256^s)-1) := by
    have : 2 ≤ 2^(256^s) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 256^s from Nat.pow_pos (by decide))
    omega
  exact (lift_prefix (by decide) (Nat.pow_pos (by decide)) dy size div name pt rep pre
    hit big exactHit weak steps lo hi).trans (pre i lo hi)

theorem carries (pt : 256 < t) (room : u ≤ t)
    (old : table t (2^256-3) (2^255) = 2^t-2^u)
    (first : First t 256) (second : Second) : OneLevel 256 t u := by
  apply carries_of_zero pt _ (first.short (by decide)) second
  rw [old]
  exact Nat.dvd_sub (Nat.pow_dvd_pow 2 room) (Nat.dvd_refl _)

set_option exponentiation.threshold 2048

theorem finish_diagonal {t : Nat} (cap : 256^256 = t)
    (old : Old t) (first : Short t 256) (second : Second) :
    Doubled t ∧ act (t+1) (2^256-3) 256 = t ∧
    (∀ m, fourth m (2^256-3) ↔ t < m) ∧
    Profile t (2^256-3) 256 1 0 0 ∧ Profile (t+1) (2^256-3) 257 2 1 0 := by
  have pt : 256 < t := by
    rw [← cap]
    exact Nat.pow_lt_pow_right (by decide : 1 < 256) (by decide : 1 < 256)
  obtain ⟨u,prev⟩ : ∃ u, 256^255 = u := ⟨_,rfl⟩
  have room : u ≤ t := by rw [← prev,← cap]; exact Nat.pow_le_pow_right (by decide) (by decide)
  have vanishes : 2^u ∣ table t (2^256-3) (2^255) := by
    rw [half_entry cap prev old]
    exact Nat.dvd_sub (Nat.pow_dvd_pow 2 room) (Nat.dvd_refl _)
  have lift := carries_of_zero pt vanishes first second
  obtain ⟨both,exactHit⟩ := f19 cap prev old lift
  refine ⟨both,exactHit,?_⟩
  have eq := cap.symm.trans cap_eq
  rw [eq] at exactHit ⊢
  exact g23 exactHit

/-- F19 and G23 from the old diagonal and the two old-level transition inputs.
No hypothesis concerns a value of the table at T+1. -/
theorem diagonal_and_drops {t : Nat} (cap : 256^256 = t)
    (old : Old t) (first : First t 256) (second : Second) :
    Doubled t ∧ act (t+1) (2^256-3) 256 = t ∧
    (∀ m, fourth m (2^256-3) ↔ t < m) ∧
    Profile t (2^256-3) 256 1 0 0 ∧ Profile (t+1) (2^256-3) 257 2 1 0 := by
  exact finish_diagonal cap old (first.short (by decide)) second

end Laver.Dynamics.Diagonal
