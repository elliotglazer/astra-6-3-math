import Weak

/-! F18 at a fixed cap. Both descents concern lifts of auxiliary rows.
Only the last induction computes entries of the low lift of A. -/
namespace Laver.Dynamics.Diagonal
open Gamma11

variable {t p w l H D i A : Nat}

structure Fill (t p w A i H l : Nat) : Prop where
  mult : w ∣ l
  room : l+w ≤ p*w
  div : 2^(l+w) ∣ H
  fit : H+2^(l+w) ≤ 2^t
  curr : table t A i = H+(2^l-1)
  next : table t A (i+1) = H+2^l*(2^w-1)

/-- The left endpoint of an aligned block below a power of two leaves room
for the whole block. -/
private theorem fits {m d h : Nat} (le : d ≤ m) (div : 2^d ∣ h) (lt : h < 2^m) :
    h+2^d ≤ 2^m := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub (Nat.pow_dvd_pow 2 le) div)
  omega

theorem prepare (hp : 2 ≤ p) (room : p*w ≤ t)
    (div : 2^(p*w) ∣ D) (pre : ∀ j, 1 ≤ j → j ≤ 2^p-2 →
      table t A j = D + repeatBits w p j)
    (lo : 1 ≤ i) (hi : i < 2^p-2) :
    ∃ H l, Fill t p w A i H l := by
  have limit : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  obtain ⟨B,l,mult,bound,align,before,after⟩ :=
    repeatBits_carry w p i (by omega)
  have both := Nat.dvd_add (Nat.dvd_trans (Nat.pow_dvd_pow 2 bound) div) align
  have now : table t A i = D+B+(2^l-1) := by
    rw [pre i lo (by omega),before]
    have := Nat.two_pow_pos l
    omega
  have small : D+B < 2^t := by have := table_lt t A i; omega
  exact ⟨D+B,l,mult,bound,both,fits (Nat.le_trans bound room) both small,now,by
    rw [pre (i+1) (by omega) hi,after,Nat.add_assoc]⟩

theorem Fill.entries (f : Fill t p w A i H l) (dy : IsDyadic w)
    (room : p*w ≤ t) (div : 2^(p*w) ∣ D) (name : A+1 = D+(2^w-1)) :
    ∀ x, 1 ≤ x → x ≤ 2^w-1 → table t (table t A i) x = H+2^l*x := by
  have e := f.next
  rw [table_step, name, f.curr] at e
  rw [f.curr]
  exact fun _ ↦ old_fill dy f.mult f.room room f.div div f.fit e

theorem Fill.compose (f : Fill t p w A i H l) (dy : IsDyadic w)
    (room : p*w ≤ t) (div : 2^(p*w) ∣ D) (name : A+1 = D+(2^w-1)) :
    comp t (table t A i) (2^w-2) = comp t A i := by
  have pos : 2 ≤ 2^w := by
    obtain ⟨e,rfl⟩ := dy
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.two_pow_pos e)
  rw [comp,comp,show 2^w-2+1 = 2^w-1 by omega, f.entries dy room div name _ (by omega)
    (Nat.le_refl _), f.next]

theorem Fill.reach (f : Fill t p w A i H l) (room : p*w ≤ t) :
    l+w ≤ act t (table t A i) w := by
  rw [at_least (Nat.le_trans f.room room), f.curr, ← table_mod_left, Nat.add_mod,
    Nat.mod_eq_zero_of_dvd f.div,Nat.zero_add,Nat.mod_mod,table_mod_left,short_zero]

/-- The two descents only require the strict and weak alternatives at the old
level, with a visible scaling hit for the transfer between them. -/
theorem lift_prefix (hp : 2 ≤ p) (pos : 0 < w) (dy : IsDyadic w)
    (room : p*w ≤ t) (div : 2^(p*w) ∣ D) (name : A+1 = D+(2^w-1)) (pt : p < t)
    (pre : ∀ j, 1 ≤ j → j ≤ 2^p-2 → table t A j = D + repeatBits w p j)
    (small : ∀ j, 1 ≤ j → j ≤ 2^p-2 → table t A j = D + table (p*w) (2^w-2) j)
    (hit : ∀ j, j < p → act t A j = w*j) (big : p*w ≤ act t A p)
    (exactHit : act (t+1) (2^w-2) p = p*w)
    (weak : Weak t p w)
    (cases : ∀ j, 1 ≤ j → j < 2^p-2 →
      table t (comp t A j) (2^(p-1)) = 0 ∨ Strict t p j)
    (lo : 1 ≤ i) (hi : i ≤ 2^p-2) : table (t+1) A i = table t A i := by
  have fills := fun j ↦ prepare (i := j) hp room div pre
  have transfer (j : Nat) (a : 1 ≤ j) (b : j < 2^p-2) :
      comp t (table t A j) (2^w-2) = comp t A j := by
    obtain ⟨_,_,f⟩ := fills j a b
    exact f.compose dy room div name
  have bounds (j : Nat) (a : 1 ≤ j) (b : j < 2^p-2) :
      Bound t (table t A j) (p*w) := by
    refine (outer (P := 2^p-2) (by omega : 0 < p) exactHit transfer big ?_ j a b).2
    intro z zl zh
    rcases cases z zl zh with slack | ⟨c,β,k,_,_,_,zk,kh,hc,ge,prod⟩
    · exact Or.inl slack
    · exact Or.inr ⟨c,β,k,zk,kh,persist (by omega) (Nat.le_succ _) hc,ge,prod⟩
  induction i with
  | zero => omega
  | succ j ih =>
    by_cases e : j = 0
    · subst j
      have v := table_lt t A 1
      have now := small 1 (Nat.le_refl _) hi
      rw [table_one (p*w),Nat.mod_eq_of_lt (by
        have ww := Nat.pow_le_pow_right (by decide : 0 < 2)
          (Nat.le_mul_of_pos_left w (by omega : 0 < p))
        have : 2 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) pos
        omega : 2^w-2+1 < 2^(p*w))] at now
      have two : 2 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) pos
      have bigger := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ t)
      change table (t+1) A 1 = table t A 1
      rw [table_one (t+1),Nat.mod_eq_of_lt (by omega : A+1 < 2^(t+1))]
      omega
    have jl : 1 ≤ j := by omega
    obtain ⟨h,l,f⟩ := fills j jl hi
    have ents := f.entries dy room div name
    have fill := ents
    rw [f.curr] at fill
    have compEq (x) (xl : 1 ≤ x) (xh : x ≤ 2^w-2) :
        comp t (table t A j) x = h+2^l*x+2^l-1 := by
      rw [f.curr]; exact old_comp fill xl xh
    have bound := bounds j jl hi
    have rank : rowPeriod t (table t A j) ∣ 2^(p*w) := by
      rw [← zero_iff, ← project (Nat.le_succ t), bound _ (Nat.mod_eq_of_lt (table_lt ..)),
        Nat.zero_mod]
    have steps := inner_steps hp pos room weak rfl hit big rank (f.reach room) ents
      small div (cases j jl hi) (fun z jz hz ↦ bounds z (by omega) hz)
    have guard (x) (xl : 1 ≤ x) (xh : x ≤ 2^w-2) :
        table (t+1) (h+2^l*x+2^l-1) (2^w) = 0 := by
      have bx := (inner dy f.mult (Nat.le_trans f.room room) f.div f.fit compEq steps x xl xh).1
      rw [← compEq x xl xh]
      exact bx _ (Nat.mod_eq_of_lt (comp_lt ..))
    have per := Nat.dvd_trans ((zero_iff ..).mp
      (bound _ (Nat.mod_eq_of_lt (table_lt ..)))) div
    rw [f.curr] at per
    rw [table_step, ih jl (by omega),name,f.curr,f.next]
    exact low_step dy f.mult (by have := f.room; omega) f.div
      (Nat.le_trans f.fit (Nat.pow_le_pow_right (by decide) (Nat.le_succ t))) guard per

end Laver.Dynamics.Diagonal
