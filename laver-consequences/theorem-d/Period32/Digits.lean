import Q5Bounds.Q5.Lower.AtlasDyadic
import Q5Bounds.Tables.Canonical

/-! A small instance of the shifted digit argument in Laver Dynamics.
We work at cap 17 throughout. Four-bit blocks suffice, and three
explicit rows transport the crossings. -/
namespace Period32.Digits
open Q5Bounds FiniteTable
local notation "J" => act tables 17

theorem one : J 1 1 = 2 :=
  act_from_low tables 17 1 1 12 2 (by decide) (LowProducts.v1_2 _) (by decide) (by decide)

theorem two : J 1 2 = 4 :=
  act_from_low tables 17 1 2 240 4 (by decide) (LowProducts.v1_4 _) (by decide) (by decide)

theorem thirteen : J 13 1 = 4 :=
  act_from_low tables 17 13 1 496 4 (by decide) (LowProducts.v13_2 _) (by decide) (by decide)

private theorem bridge (b : Nat) (lo : 1 ≤ b) (hi : b ≤ 3) :
    ∃ c, signature 17 c = b-1 ∧ J c b = 4 := by
  rcases (show b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl|rfl|rfl
  · exact ⟨13,by decide,thirteen⟩
  · exact ⟨2,by decide,act_from_low tables 17 2 2 304 4 (by decide)
      (LowProducts.v2_4 _) (by decide) (by decide)⟩
  · exact ⟨4,by decide,act_from_low tables 17 4 3 496 4 (by decide)
      (LowProducts.v4_8 _) (by decide) (by decide)⟩

private theorem larger {a b d : Nat} (fit : d ≤ 17) (nz : (tables 17).mul a b % 2^d ≠ 0) :
    a % 2^d < (tables 17).mul a b % 2^d := by
  rw [(tables 17).projection (tables d) (Nat.pow_dvd_pow 2 fit),
    ← (tables d).mul_mod_left a b] at nz ⊢
  exact ((tables d).row_grows _ b (Nat.mod_lt _ (Nat.two_pow_pos d))).resolve_left nz

private theorem clear {a l r : Nat} (order : l ≤ r) (vis : J a r < 17)
    (tight : J a r = J a l + (r-l)) : a % 2^(J a r+1) < 2^(J a l) := by
  let v := a % 2^(J a r+1)
  change v < _
  apply Nat.lt_of_not_ge
  intro high
  have nz : v ≠ 0 := by have := Nat.two_pow_pos (J a l); omega
  have lower := (Nat.le_log2 nz).mpr high
  have upper : v.log2 < J a r+1 := (Nat.log2_lt nz).mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  let i := l + (v.log2 - J a l)
  have li : l ≤ i := Nat.le_add_right ..
  have ir : i ≤ r := by unfold i; omega
  have vi := Nat.lt_of_le_of_lt (act_mono tables 17 a ir) vis
  have bottom := act_distance tables 17 a li vi
  have := act_distance tables 17 a ir vis
  have hit : J a i = v.log2 := by unfold i at *; omega
  have bit := act_residue_lt tables 17 a i vi
  rw [hit,← Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 (show v.log2+1 ≤ J a r+1 by omega))] at bit
  change v % 2^(v.log2+1) < _ at bit
  rw [Nat.mod_eq_of_lt Nat.lt_log2_self] at bit
  exact Nat.not_lt_of_ge (Nat.log2_self_le nz) bit

private theorem adj (k : Nat) (hi : k < 4) :
    J (2^k-1) 0 = k ∧ J (2^k-1) 1 = k+1 := by
  constructor
  · rw [act_zero,Nat.sub_add_cancel (Nat.two_pow_pos k),signature_pow _ _ (by omega)]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl|rfl
  · unfold act
    rw [zero_mul,Nat.mod_eq_of_lt (by decide),signature_pow _ _ (by decide)]
  · exact one
  · exact act_from_low tables 17 3 1 8 3 (by decide) (LowProducts.v3_2 _) (by decide) (by decide)
  · exact act_from_low tables 17 7 1 496 4 (by decide) (LowProducts.v7_2 _) (by decide) (by decide)

/-- The equality case of the linear growth inequality, only through index four. -/
private theorem linear {a k : Nat} (pos : 1 ≤ k) (hi : k ≤ 4) (vis : J a k < 17) :
    J a 0 + (J a 1-J a 0)*k ≤ J a k ∧
    (J a k = J a 0 + (J a 1-J a 0)*k → a % 2^(J a k+1) < 2^(J a 1)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have order := act_mono tables 17 a (show 0 ≤ 1 by decide)
    by_cases start : k = 0
    · subst k
      simp only [Nat.mul_one, Nat.zero_add]
      exact ⟨by omega,fun _ ↦ act_residue_lt tables 17 a 1 vis⟩
    have vk := Nat.lt_of_le_of_lt (act_mono tables 17 a (Nat.le_succ k)) vis
    obtain ⟨prior,eq⟩ := ih (by omega) (by omega) vk
    let w := (tables 17).mul a (2^k-1)
    obtain ⟨p,q⟩ := adj k (by omega)
    have l : J w (J a 0) = J a k := (act_application ..).trans (congrArg (J a) p)
    have r : J w (J a 1) = J a (k+1) := (act_application ..).trans (congrArg (J a) q)
    have vw : J w (J a 1) < 17 := by rwa [r]
    have gap := act_distance tables 17 w order vw
    rw [l,r] at gap
    rw [Nat.mul_succ]
    refine ⟨by omega,fun tight ↦ ?_⟩
    have small := clear order vw (by omega)
    rw [l,r] at small
    have sig : signature 17 w = J a 0 := by
      unfold w
      rw [signature_mul]
      have odd : signature 17 (2^k-1) = 0 := by
        rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl <;> decide
      rw [odd]
    have lt := act_strict_below_cap tables 17 a 0 k (by omega) vk
    have nz : w % 2^(J a (k+1)+1) ≠ 0 := by
      intro h
      have := (le_signature 17 w _ vis).mpr h
      omega
    have before := larger (a:=a) (b:=2^k-1) vis nz
    have low := Nat.lt_trans before small
    have rem := Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 (show J a k+1 ≤ J a (k+1)+1 by omega))
    rw [Nat.mod_eq_of_lt (Nat.lt_trans low (Nat.pow_lt_pow_succ (by decide)))] at rem
    exact rem.symm ▸ eq (by omega)

/-- Data about the lower bits needed for the next block. -/
structure Block (s : Nat) : Prop where
  fit : s+4 ≤ 16
  prefixRow : 0 < s → ∀ z, 2^s ∣ z → z % 2^(s+4) ≠ 0 → (tables 17).mul z (2^s-1) = (z+(2^s-1)) % 2^17
  shift : J (2^s-1) 4 = s+4

variable {s a : Nat}

private theorem initial (B : Block s) (div : 2^s ∣ a+1)
    (lo : 2^s ≤ a % 2^(s+4)) (hi : a % 2^(s+4) < 2^(s+4)-1) :
    s ≤ J a 0 ∧ J a 0 < s+4 ∧ s+4 ≤ J a 3 := by
  have fit := B.fit
  have l : s ≤ J a 0 := by
    rw [act_zero,le_signature _ _ _ (by omega)]
    exact Nat.mod_eq_zero_of_dvd div
  have u := act_zero_lt_of_residue tables 17 a (s+4) (by omega) hi
  refine ⟨l,u,Nat.le_of_not_gt fun fail ↦ ?_⟩
  have vis : J a 3 < 17 := by omega
  have gap := act_distance tables 17 a (Nat.zero_le 3) vis
  have cl := clear (Nat.zero_le 3) vis (by omega)
  rw [show J a 3+1 = s+4 by omega,show J a 0 = s by omega] at cl
  omega

private theorem far
    (start : J a 0 = s) (vis : J a 4 < 17) (bg : s = 0 → 16 ≤ a % 65536) :
    J a 1 < s+4 := by
  apply Nat.lt_of_not_ge
  intro over
  obtain ⟨low,tight⟩ := linear (a:=a) (k:=4) (by decide) (by decide) vis
  have zero : s = 0 := by omega
  have eq := tight (by omega)
  rw [show J a 4 = 16 by omega,show J a 1 = 4 by omega] at eq
  have rem := Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 (show 16 ≤ 17 by decide))
  have := bg zero
  change a % 131072 < 16 at eq
  change a % 131072 % 65536 = a % 65536 at rem
  omega

private theorem move (B : Block s) (div : 2^s ∣ a+1)
    (lo : 2^s ≤ a % 2^(s+4)) (hi : a % 2^(s+4) < 2^(s+4)-1)
    (bg : s = 0 → 16 ≤ a % 65536) (vis : J a 4 < 17) :
    ∃ z, 2^s ∣ z ∧ a % 2^(s+4) < z % 2^(s+4) ∧
      z % 2^(s+4) + 2^s < 2^(s+4) ∧
      (s = 0 → 16 ≤ z % 65536) ∧ J z (s+4) < 17 := by
  have fit := B.fit
  obtain ⟨l,u,top⟩ := initial B div lo hi
  have cross : ∃ b, 1 ≤ b ∧ b ≤ 3 ∧ s < J a (b-1) ∧ J a (b-1) < s+4 ∧ s+4 ≤ J a b := by
    by_cases first : s+4 ≤ J a 1
    · have ne : J a 0 ≠ s := fun h ↦ Nat.not_lt_of_ge first (far h vis bg)
      exact ⟨1,by decide,by decide,by change s < J a 0; omega,u,first⟩
    have strict := act_strict_below_cap tables 17 a 0 1 (by decide) (by omega)
    by_cases second : s+4 ≤ J a 2
    · exact ⟨2,by decide,by decide,Nat.lt_of_le_of_lt l strict,by change J a 1 < s+4; omega,second⟩
    have lt := act_strict_below_cap tables 17 a 0 2 (by decide) (by omega)
    exact ⟨3,by decide,by decide,Nat.lt_of_le_of_lt l lt,by change J a 2 < s+4; omega,top⟩
  obtain ⟨b,p,q,gt,lt,jump⟩ := cross
  obtain ⟨c,sig,endc⟩ := bridge b p q
  let z := (tables 17).mul a c
  have zs : signature 17 z = J a (b-1) := (signature_mul ..).trans (congrArg (J a) sig)
  have nz : z % 2^(s+4) ≠ 0 := fun h ↦ by
    have := (le_signature 17 z _ (show s+4 ≤ 17 by omega)).mpr h
    omega
  have even : 2^(s+1) ∣ z :=
    Nat.dvd_of_mod_eq_zero ((le_signature 17 z _ (by omega : s+1 ≤ 17)).mp (by omega))
  have step : z % 2^(s+4) + 2^s < 2^(s+4) := by
    have acl := Nat.dvd_mod_iff (m:=z) (Nat.pow_dvd_pow 2 (show s+1 ≤ s+4 by omega))
    have diff := Nat.dvd_sub (Nat.pow_dvd_pow 2 (show s+1 ≤ s+4 by omega)) (acl.mpr even)
    have bound := Nat.mod_lt z (Nat.two_pow_pos (s+4))
    have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt bound) diff
    rw [Nat.pow_succ] at gap
    have := Nat.two_pow_pos s
    omega
  refine ⟨z,Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ s)) even,
    larger (a:=a) (b:=c) (by omega) nz,step,?_,?_⟩
  · intro zero
    have high := bg zero
    subst s
    have nz' : z % 2^16 ≠ 0 := fun h ↦ nz (by
      rw [← Nat.mod_mod_of_dvd z (Nat.pow_dvd_pow 2 (show 0+4 ≤ 16 by decide)),h,Nat.zero_mod])
    exact Nat.le_trans high (Nat.le_of_lt (larger (a:=a) (b:=c) (by decide) nz'))
  · have h : J z (J a b) = J a 4 := (act_application ..).trans (congrArg (J a) endc)
    exact Nat.lt_of_le_of_lt (act_mono tables 17 z jump) (by rwa [h])

theorem shiftAct (B : Block s) (div : 2^s ∣ a) (nz : a % 2^(s+4) ≠ 0) :
    J (a+(2^s-1)) 4 ≤ J a (s+4) := by
  by_cases zero : s = 0
  · subst s; exact Nat.le_refl _
  have h := act_application tables 17 a (2^s-1) 4
  rw [B.prefixRow (by omega) a div nz,B.shift] at h
  rw [← h]
  unfold act
  rw [mul_mod_left]
  exact act_mono tables 17 _ (le_act tables 17 a 4 (by decide))

/-- Descend on the mixed digit. If the action were visible, transporting
the first crossing would give another visible row with a larger digit. -/
theorem mixed {a : Nat} (B : Block s) (div : 2^s ∣ a+1)
    (lo : 2^s ≤ a % 2^(s+4)) (hi : a % 2^(s+4) < 2^(s+4)-1)
    (bg : s = 0 → 16 ≤ a % 65536) : 17 ≤ J a 4 := by
  apply Nat.le_of_not_gt
  intro vis
  obtain ⟨z,dz,gt,ub,more,vz⟩ := move B div lo hi bg vis
  have nz : z % 2^(s+4) ≠ 0 := by omega
  have pos := Nat.two_pow_pos s
  have rem : (z+(2^s-1)) % 2^(s+4) = z % 2^(s+4) + (2^s-1) := by
    rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : 2^s-1 < 2^(s+4)),Nat.mod_eq_of_lt (by omega)]
  have dv : 2^s ∣ z+(2^s-1)+1 := by
    rw [Nat.add_assoc,Nat.sub_add_cancel pos]
    exact Nat.dvd_add dz (Nat.dvd_refl _)
  have high := mixed (a:=z+(2^s-1)) B dv (by omega) (by omega) (by intro h; subst s; exact more rfl)
  exact Nat.not_lt_of_ge (Nat.le_trans high (shiftAct B dz nz)) vz
termination_by 2^(s+4) - a % 2^(s+4)
decreasing_by omega

theorem lastBlock {a : Nat} (big : 4096 ≤ a % 65536) (div : 4096 ∣ a+1) :
    17 ≤ J a 4 := by
  have l : 12 ≤ J a 0 := by
    rw [act_zero,le_signature _ _ _ (by decide)]
    exact Nat.mod_eq_zero_of_dvd div
  apply Nat.le_of_not_gt
  intro vis
  have gap := act_distance tables 17 a (Nat.zero_le 4) vis
  have cl := clear (Nat.zero_le 4) vis (by omega)
  rw [show J a 4+1 = 17 by omega,show J a 0 = 12 by omega] at cl
  have rem := Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 (show 16 ≤ 17 by decide))
  change a % 131072 < 4096 at cl
  change a % 131072 % 65536 = a % 65536 at rem
  omega

end Period32.Digits
