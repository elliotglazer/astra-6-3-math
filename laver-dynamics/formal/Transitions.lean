import Pure
import ShiftRank
import ShortReady
import ShiftTransport
import MixedDigit

/-! F17 by induction on the exponent of the digit width. -/
namespace Laver.Dynamics.Diagonal
open Gamma11

variable {d e s y : Nat}

private theorem dyadic_power (s : Nat) : IsDyadic (256^s) :=
  ⟨8*s,by rw [Nat.pow_mul]⟩

private theorem exceptional_start (s : Nat) :
    let d := 256^(s+1)
    let a := 256^s
    2^d-2^a < 2^d-1 ∧ table d (2^d-2^a) (2^a) = 0 := by
  have lt : 256^s < 256^(s+1) := Nat.pow_lt_pow_right (by decide : 1 < 256) (Nat.lt_succ_self s)
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) lt
  have := Nat.one_lt_two_pow (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 256) (n := s)))
  refine ⟨by omega,?_⟩
  exact (at_least (Nat.le_refl _) ..).mp (Nat.le_of_eq (run_action lt (Nat.le_refl _)).symm)

theorem CasesAt.at_double (h : CasesAt s) (hs : 1 ≤ s)
    (pos : 1 ≤ y) (top : y ≤ 2^(256^s)-2) :
    table (2*256^s) y (2^(256^s-1)) = 0 ∨ Transition (256^s) y := by
  rcases h y pos top with (hit | step) | eq
  · left
    rw [← project (by omega : 2*256^s ≤ 256*256^s),hit,Nat.zero_mod]
  · exact Or.inr step
  left
  cases s with
  | zero => omega
  | succ s =>
    obtain ⟨small,hit⟩ := exceptional_start s
    have dbl := dyad_double (dyadic_power (s+1)) (dyadic_power s)
      (Nat.lt_of_le_of_lt (Nat.mod_le ..) small) hit
    rw [eq,Nat.succ_sub_one,Nat.two_mul,zero_iff]
    apply Nat.dvd_trans ((zero_iff ..).mp dbl)
    apply Nat.pow_dvd_pow
    have := Nat.pow_pos (by decide : 0 < 256) (n := s)
    rw [Nat.pow_succ]; omega

/-- Two input bits suffice for the short row. Repeating them bounds
the rank of the shift row without the long shifted jump estimate. -/
theorem shift_period (j : Nat) (hd : d = 2^(2^j)) (r : Nat) (hr : 1 ≤ r)
    (eq : e = 256^r) (le : e ≤ d) :
    table (256*(e*d)) (2^((e-1)*d)-1) (2^(2*d)) = 0 := by
  have lo : 256 ≤ e := eq ▸ Nat.pow_le_pow_right (by decide : 0 < 256) hr
  have fit : 256*e ≤ d*d := Nat.mul_le_mul (by omega) le
  have lt : 2^(e-1)-1 < 2^(e-1) := by have := Nat.two_pow_pos (e-1); omega
  have more : e-1 ≤ 256*e := by omega
  have small := Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide : 0 < 2) more)
  have hit : table (256*e) (2^(e-1)-1) (2^2) = 0 := by rw [eq]; exact short_two r hr
  have rep := repeat_slack j hd fit (by omega) (by omega : 2 ≤ 256*e) small hit
  rwa [repeat_trim _ more lt,repeatBits_last,Nat.mul_assoc 256] at rep

private theorem base_cases {T : Nat} (first : Short T 256) (room : 256*256 ≤ T) :
    CasesAt 1 := by
  intro x lo hi
  change x ≤ 2^256-2 at hi
  by_cases last : x = 2^256-2
  · right; exact last
  left
  change Ready 256 x
  by_cases special : x = 2^256-3
  · subst x
    left
    have pre := complete_block (k := 1) (first_digit (by decide))
    have per := block_period (by decide : 1 ≤ 2) (by decide) pre
    rw [zero_iff,per]
    exact Nat.pow_dvd_pow 2 (by decide)
  rcases first.project_to room (by decide) x lo (by omega) with slack | strict
  · exact Or.inl slack
  obtain ⟨b,j,z,bl,bh,jh,xz,zh,hit,ge,prod⟩ := strict
  exact Or.inr ⟨b,j,z,bl,bh,jh,xz,Nat.le_of_lt zh,hit,ge,prod⟩

private theorem combine {r f : Nat} (first : Short (2^23) 256)
    (hr : 1 ≤ r) (rf : r ≤ f) (j : Nat) (hd : 256^f = 2^(2^j))
    (small : CasesAt r) (other : CasesAt f) : CasesAt (r+f) := by
  let e := 256^r
  let d := 256^f
  have lo : 256 ≤ e := Nat.pow_le_pow_right (by decide : 0 < 256) hr
  have le : e ≤ d := Nat.pow_le_pow_right (by decide) rf
  have width : 256^(r+f) = e*d := Nat.pow_add ..
  intro x pos top
  rw [width] at top ⊢
  rcases mixed_cases j hd lo le pos top with hit | ⟨y,yp,yt,rfl⟩ | ⟨y,yp,yt,rfl⟩ | ⟨xt,gt⟩
  · exact Or.inl (Or.inl hit)
  · rcases small y yp yt with step | special
    · exact Or.inl (pure_ready j hd lo le yp yt step)
    right
    rw [special,repeat_exception d (Nat.pow_le_pow_right (by decide) (Nat.sub_le r 1)),
      show r+f-1 = (r-1)+f by omega,Nat.pow_add 256 (r-1)]
  · have test := other.at_double (by omega) yp yt
    exact Or.inl (shift_ready ⟨_,hd⟩ lo le yp yt test
      (shifted_fill j hd lo le) (shifted_hit j hd lo le) (shift_period j hd r hr rfl le))
  · have same : r = f := by
      refine Nat.le_antisymm rf (Nat.le_of_not_gt ?_)
      intro lt
      have bound := Nat.pow_le_pow_right (by decide : 0 < 256) (show r+1 ≤ f from lt)
      rw [Nat.pow_succ'] at bound
      exact Nat.not_le_of_lt gt bound
    subst r
    exact Or.inl (short_ready j hd (by omega) first pos xt)

/-- Split off the largest square scale strictly below the working width. -/
theorem Short.all_cases (first : Short (2^23) 256) (s : Nat) (hs : 1 ≤ s) :
    CasesAt s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases base : s = 1
    · subst s
      exact base_cases first (by decide)
    let f := 2^(s-1).log2
    have low : f ≤ s-1 := Nat.log2_self_le (by omega)
    have high : s-1 < f*2 := by
      simpa only [Nat.pow_succ] using Nat.lt_log2_self (n := s-1)
    have dy : 256^f = 2^(2^(3+(s-1).log2)) := by rw [Nat.pow_add,Nat.pow_mul]
    have ans := combine first (by omega : 1 ≤ s-f) (by omega : s-f ≤ f) _ dy
      (ih (s-f) (by omega) (by omega)) (ih f (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega : f ≤ s)] at ans

private theorem exceptional_rank (s : Nat) :
    table (256*256^(s+1)) (2^(256^(s+1))-2^(256^s)) (2^(256^(s+1))) = 0 := by
  obtain ⟨small,hit⟩ := exceptional_start s
  have bound := dyad_iterate 8 (dyadic_power (s+1)) (dyadic_power s) small hit
  rwa [show 256*256^s = 256^(s+1) from Nat.pow_succ'.symm] at bound

/-- In a downward induction the transitions give the rank bound for free.
Only the exceptional label needs a separate estimate. -/
theorem CasesAt.rank (h : CasesAt s) (hs : 1 ≤ s)
    (x : Nat) (pos : 1 ≤ x) (top : x ≤ 2^(256^s)-2) :
    table (256*256^s) x (2^(256^s)) = 0 := by
  rcases h x pos top with (slack | step) | eq
  · rw [zero_iff] at slack ⊢
    exact Nat.dvd_trans slack (Nat.pow_dvd_pow _ (Nat.sub_le _ _))
  · obtain ⟨b,β,z,_,_,_,xz,zt,bh,ge,prod⟩ := step
    have next := CasesAt.rank h hs z (by omega) zt
    have carry := act_intertwine (256*256^s) x b β
    rw [prod,bh] at carry
    rw [← at_least (Nat.le_refl _)] at next ⊢
    exact Nat.le_trans next (Nat.le_trans (act_mono ge) (Nat.le_of_eq carry))
  · cases s with
    | zero => omega
    | succ s => rw [eq,Nat.succ_sub_one]; exact exceptional_rank s
termination_by 2^(256^s)-2-x
decreasing_by omega

/-- F17, including the upper rank bound. The proof works for every positive
exponent s, even beyond the range needed by the diagonal. -/
theorem f17 (first : Short (2^23) 256) (s : Nat) (hs : 1 ≤ s) :
    let w := 256^s
    ∀ x, 1 ≤ x → x ≤ 2^w-2 →
      rowPeriod (256*w) x ∣ 2^w ∧
      (rowPeriod (256*w) x = 2^w → Transition w x ∨ x = 2^w-2^(256^(s-1))) := by
  intro w x pos top
  have all := first.all_cases s hs
  refine ⟨(zero_iff ..).mp (all.rank hs x pos top),fun per ↦ ?_⟩
  rcases all x pos top with (slack | step) | eq
  · change table (256*w) x (2^(w-1)) = 0 at slack
    rw [zero_iff,per,Nat.pow_dvd_pow_iff_le_right (by decide)] at slack
    have : 0 < w := Nat.pow_pos (by decide)
    omega
  · exact Or.inl step
  · exact Or.inr eq

theorem Short.regular (first : Short (2^23) 256) : Regular := by
  intro s lo _ w x pos top ne
  rcases first.all_cases s (by omega) x pos (Nat.le_of_lt top) with (slack | step) | eq
  · exact Or.inl slack
  · obtain ⟨b,β,z,_,_,_,xz,zt,bh,xh,prod⟩ := step
    exact Or.inr ⟨b,β,z,xz,zt,bh,xh,prod⟩
  exact False.elim (ne eq)

set_option exponentiation.threshold 2048 in
theorem diagonal_of_short (first : Short (2^2048) 256) :
    Old (2^2048) ∧ Embeds (2^2048) ∧ Doubled (2^2048) ∧
    act (2^2048+1) (2^256-3) 256 = 2^2048 ∧
    (∀ m, fourth m (2^256-3) ↔ 2^2048 < m) ∧
    Profile (2^2048) (2^256-3) 256 1 0 0 ∧ Profile (2^2048+1) (2^256-3) 257 2 1 0 :=
  diagonal_of_regular first (first.project_to
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 23 ≤ 2048)) (by decide)).regular

end Laver.Dynamics.Diagonal
