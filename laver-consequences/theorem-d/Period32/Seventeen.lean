import Period32.Digits

/-! The first two nontrivial entries of row one at exponent seventeen. -/
namespace Period32.Digits
open Q5Bounds FiniteTable
attribute [local irreducible] Q5Bounds.tables
local notation "J" => act tables 17
local notation "M" => FiniteTable.mul (tables 17)

variable {a b i k : Nat}

private theorem flat (div : 2^k ∣ a) (pos : 0 < i)
    (guarded : ∀ j, 0 < j → j < i → 17 ≤ J (a+j) k) :
    M a i = (a+i) % 2^17 := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases base : i = 0
    · subst i
      exact mul_one ..
    have z := (le_act_iff tables 17 (a+i) k 17 (Nat.le_refl _)).mp
      (guarded i (by omega) (by omega))
    rw [row_recurrence,ih (by omega) (fun j h l ↦ guarded j h (by omega)),mul_mod_left]
    obtain ⟨q,hq⟩ := div
    rw [show a+1 = 2^k*q+1 by rw [← hq],periodic_multiple _ z,mul_one,Nat.add_assoc]

private theorem base : Block 0 where
  fit := by decide
  prefixRow p := by omega
  shift := by
    change J 0 4 = 4
    unfold act
    rw [zero_mul,Nat.mod_eq_of_lt (by decide),signature_pow _ _ (by decide)]

private theorem low {a j : Nat} (bg : 16 ≤ a % 65536)
    (div : 16 ∣ a) (pos : 0 < j) (hi : j < 15) : 17 ≤ J (a+j) 4 := by
  apply mixed base (Nat.one_dvd _)
  · change 1 ≤ (a+j)%16
    omega
  · change (a+j)%16 < 16-1
    omega
  · intro _
    omega

private theorem four : Block 4 where
  fit := by decide
  prefixRow _ z div nz := by
    change 16 ∣ z at div
    change z % 256 ≠ 0 at nz
    exact flat (k:=4) div (by decide) (fun _ p h ↦ low (by omega) div p h)
  shift := (standard_segment tables 17 2 (by decide)).2.2

private theorem byte {z : Nat} (nz : z%256 ≠ 0) (large : 256 < z%65536) :
    17 ≤ J z 8 :=
  (anchors_to_bound tables 17 3 (by decide) (dyadic_anchors tables 3 17 (by decide)) z nz).2 large

private theorem eight : Block 8 where
  fit := by decide
  prefixRow _ z div nz := by
    change 256 ∣ z at div
    change z % 4096 ≠ 0 at nz
    apply flat (k:=8) div (by decide)
    intro j p h
    change j < 255 at h
    exact byte (by omega) (by omega)
  shift := by
    obtain ⟨_,l,r⟩ := standard_segment tables 17 3 (by decide)
    exact act_rigid tables 17 255 8 l r (by decide) (show 4 ≤ 8 by decide)

private theorem lift4 (div : 16 ∣ a) (nz : a%256 ≠ 0) : J (a+15) 4 ≤ J a 8 := by
  have h := shiftAct (a:=a) four div nz
  rw [show 2^4-1 = 15 by decide,show 4+4 = 8 by decide] at h
  exact h

private theorem lift8 (div : 256 ∣ a) (nz : a%4096 ≠ 0) : J (a+255) 4 ≤ J a 12 := by
  have h := shiftAct (a:=a) eight div nz
  rw [show 2^8-1 = 255 by decide,show 8+4 = 12 by decide] at h
  exact h

private theorem step16 (div : 16 ∣ a) (lo : 16 ≤ a%256) (hi : a%256 < 240) :
    M a 16 = (a+16)%131072 ∧ M a 256 = 0 := by
  have endRow : 17 ≤ J (a+15) 4 := by
    apply mixed (a:=a+15) four
    · change 16 ∣ a+15+1; omega
    · change 16 ≤ (a+15)%256; omega
    · change (a+15)%256 < 256-1; omega
    · omega
  constructor
  · apply flat (k:=4) div (by decide)
    intro j p h
    by_cases last : j = 15
    · subst j; exact endRow
    exact low (by omega) div p (by omega)
  · exact (le_act_iff tables 17 a 8 17 (by decide)).mp
      (Nat.le_trans endRow (lift4 div (by change a%256 ≠ 0; omega)))

private theorem step256 (div : 256 ∣ a) (lo : 256 ≤ a%4096) (hi : a%4096 < 3840) :
    M a 256 = (a+256)%131072 ∧ M a 4096 = 0 := by
  have endRow : 17 ≤ J (a+255) 4 := by
    apply mixed (a:=a+255) eight
    · change 256 ∣ a+255+1; omega
    · change 256 ≤ (a+255)%4096; omega
    · change (a+255)%4096 < 4096-1; omega
    · omega
  constructor
  · apply flat (k:=8) div (by decide)
    intro j p h
    exact byte (by omega) (by omega)
  · exact (le_act_iff tables 17 a 12 17 (by decide)).mp
      (Nat.le_trans endRow (lift8 div (by change a%4096 ≠ 0; omega)))

private theorem step4096 (div : 4096 ∣ a) (lo : 4096 ≤ a%65536) (hi : a%65536 < 61440) :
    M a 4096 = (a+4096)%131072 := by
  apply flat (k:=12) div (by decide)
  intro j p h
  by_cases align : 256 ∣ j
  · by_cases last : j = 3840
    · subst j
      exact Nat.le_trans (lastBlock (a:=a+3840+255) (by omega) (by omega))
        (lift8 (a:=a+3840) (by change 256 ∣ a+3840; omega) (by change (a+3840)%4096 ≠ 0; omega))
    exact (le_act_iff tables 17 (a+j) 12 17 (by decide)).mpr
      (step256 (a:=a+j) (by omega) (by omega) (by omega)).2
  exact Nat.le_trans (byte (by omega : (a+j)%256 ≠ 0) (by omega))
    (act_mono tables 17 (a+j) (by decide : 8 ≤ 12))

private theorem run {w : Nat} (top : b + 15*w < 131072) (pos : 0 < w)
    (step : ∀ j, 1 ≤ j → j < 15 → M (b+j*w) (b+w) = b+j*w+w) :
    M (b+w-1) 15 = b+15*w := by
  suffices ∀ j, 1 ≤ j → j ≤ 15 → M (b+w-1) j = b+j*w from this 15 (by decide) (by decide)
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro lo hi
    by_cases first : j = 0
    · subst j
      rw [mul_one,Nat.sub_add_cancel (by omega),Nat.one_mul,Nat.mod_eq_of_lt (by omega)]
    rw [row_recurrence,ih (by omega) (by omega),Nat.sub_add_cancel (by omega),
      step j (by omega) (by omega),Nat.succ_mul,Nat.add_assoc]

private theorem sixteens (div : 256 ∣ b) (fit : b+15*16 < 131072) :
    M (b+16-1) 15 = b+15*16 := by
  apply run fit (by decide)
  intro j l u
  obtain ⟨value,per⟩ := step16 (a:=b+j*16) (by omega) (by omega) (by omega)
  obtain ⟨q,hq⟩ := div
  rw [show b+16 = 256*q+16 by rw [← hq],periodic_multiple _ per,value,Nat.mod_eq_of_lt (by omega)]

private theorem bytes (div : 4096 ∣ b) (fit : b+15*256 < 131072) :
    M (b+256-1) 15 = b+15*256 := by
  apply run fit (by decide)
  intro j l u
  obtain ⟨value,per⟩ := step256 (a:=b+j*256) (by omega) (by omega) (by omega)
  obtain ⟨q,hq⟩ := div
  rw [show b+256 = 4096*q+256 by rw [← hq],periodic_multiple _ per,value,Nat.mod_eq_of_lt (by omega)]

private theorem thousands : M 4095 15 = 61440 := by
  apply run (b:=0) (w:=4096) (by decide) (by decide)
  intro j l u
  rw [step4096 (a:=0+j*4096) (by omega) (by omega) (by omega),Nat.mod_eq_of_lt (by omega)]

private theorem ones (div : 16 ∣ a) (l : 16 ≤ a) (u : a ≤ 65520) :
    M a 15 = a+15 := by
  rw [flat (k:=4) div (by decide) (fun j p h ↦ low (by omega) div p h),Nat.mod_eq_of_lt (by omega)]

private theorem next14 {v w : Nat} (prev : M 14 i = v) (entry : M v 15 = w) :
    M 14 (i+1) = w := by rw [row_recurrence,prev]; exact entry

/-- The four-bit stretch of the first sixteen columns finishes at the midpoint. -/
private theorem stretch : M 14 16 = 65536 := by
  have p1 : M 14 1 = 15 := mul_one ..
  have p2 : M 14 2 = 240 := next14 p1 (sixteens (b:=0) (by decide) (by decide))
  have p3 : M 14 3 = 255 := next14 p2 (ones (by decide) (by decide) (by decide))
  have p4 : M 14 4 = 3840 := next14 p3 (bytes (b:=0) (by decide) (by decide))
  have p5 : M 14 5 = 3855 := next14 p4 (ones (by decide) (by decide) (by decide))
  have p6 : M 14 6 = 4080 := next14 p5 (sixteens (b:=3840) (by decide) (by decide))
  have p7 : M 14 7 = 4095 := next14 p6 (ones (by decide) (by decide) (by decide))
  have p8 := next14 p7 thousands
  have p9 : M 14 9 = 61455 := next14 p8 (ones (by decide) (by decide) (by decide))
  have p10 : M 14 10 = 61680 := next14 p9 (sixteens (b:=61440) (by decide) (by decide))
  have p11 : M 14 11 = 61695 := next14 p10 (ones (by decide) (by decide) (by decide))
  have p12 : M 14 12 = 65280 := next14 p11 (bytes (b:=61440) (by decide) (by decide))
  have p13 : M 14 13 = 65295 := next14 p12 (ones (by decide) (by decide) (by decide))
  have p14 : M 14 14 = 65520 := next14 p13 (sixteens (b:=65280) (by decide) (by decide))
  have p15 : M 14 15 = 65535 := next14 p14 (ones (by decide) (by decide) (by decide))
  have first : J 65535 0 = 16 := by rw [act_zero]; decide
  have per := (le_act_iff tables 17 65535 1 17 (by decide)).mp
    (show 17 ≤ J 65535 1 by have := act_next tables 17 65535 0 (by omega); rw [first] at this; exact this)
  apply next14 p15
  rw [reduce_period _ per,mul_one]

private theorem hit : J 13 2 = 16 := by
  have h := act_application tables 17 13 1 1
  rw [one,thirteen,mul_one] at h
  have eq : J 14 4 = 16 := by
    change signature 17 (M 14 16) = 16
    rw [stretch]
    decide
  exact h.symm.trans eq

private theorem back {x y j r v : Nat} (small : x+1 < 2^17)
    (step : J 1 y = j) (read : (tables 9).mul x (2^y) = v)
    (low : v % 2^r = 0) (fit : r ≤ 9) (next : 17 ≤ J (x+1) r) :
    17 ≤ J x j := by
  have le : r ≤ J x y := by
    rw [le_act_iff _ _ _ _ _ (by omega),← projection (tables 9) _ (Nat.pow_dvd_pow 2 fit),read]
    exact low
  have h := act_application tables 17 x 1 y
  rw [mul_one,Nat.mod_eq_of_lt small,step] at h
  rw [← h]
  exact Nat.le_trans next (act_mono tables 17 _ le)

private theorem short13 : 17 ≤ J 13 3 := by
  have := act_next tables 17 13 2 (by rw [hit]; decide)
  rw [hit] at this
  exact this

private theorem twelve : M 1 2 = 12 := by
  have h12 := back (x:=12) (by decide) two (LowProducts.v12_4 _) (by decide) (by decide) short13
  have h11 := back (x:=11) (by decide) one (LowProducts.v11_2 _) (by decide) (by decide) h12
  have h10 := back (x:=10) (by decide) one (LowProducts.v10_2 _) (by decide) (by decide) h11
  have h9 := back (x:=9) (by decide) one (LowProducts.v9_2 _) (by decide) (by decide) h10
  have h8 := back (x:=8) (by decide) two (LowProducts.v8_4 _) (by decide) (by decide) h9
  have h7 := back (x:=7) (by decide) one (LowProducts.v7_2 _) (by decide) (by decide) h8
  have h6 := back (x:=6) (by decide) one (LowProducts.v6_2 _) (by decide) (by decide) h7
  have h5 := back (x:=5) (by decide) one (LowProducts.v5_2 _) (by decide) (by decide) h6
  have a : M 4 4 = 8 := by
    apply flat (k:=2) (by decide) (by decide)
    intro j l u
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl
    · exact h5
    · exact h6
    · exact h7
  have b : M 8 4 = 12 := by
    apply flat (k:=2) (by decide) (by decide)
    intro j l u
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl
    · exact h9
    · exact h10
    · exact h11
  rw [row_recurrence _ 1 1,mul_one]
  change M 2 2 = _
  rw [row_recurrence _ 2 1,mul_one]
  change M 3 3 = _
  rw [row_recurrence _ 3 2,row_recurrence _ 3 1,mul_one]
  change M (M 4 4) 4 = _
  rw [a,b]

private theorem midpoint {v : Nat} (small : v < 2^17) (sig : signature 17 v = 16) : v = 65536 := by
  have eq := residue_at_signature (by decide : 16 < 17) sig
  rwa [Nat.mod_eq_of_lt small] at eq

private theorem mid : M 13 4 = 65536 :=
  midpoint ((tables 17).mul_lt 13 4) hit

private theorem midAdd : M 65536 14 = 65550 := by
  apply flat (k:=16) (by decide) (by decide)
  intro j l u
  apply act_gt_input tables 17 (65536+j) 16 _ (by decide)
  apply Nat.le_of_not_gt
  intro high
  have h := (le_signature 17 (65536+j) 17 (by decide)).mp high
  change (65536+j)%131072 = 0 at h
  omega

theorem entries : M 1 2 = 12 ∧ M 1 3 = 65550 := by
  have per := (le_act_iff tables 17 13 3 17 (by decide)).mp short13
  refine ⟨twelve,?_⟩
  rw [row_recurrence _ 1 2,twelve,row_recurrence _ 12 1,mul_one]
  change M 13 13 = _
  rw [reduce_period _ per]
  change M 13 5 = _
  rw [row_recurrence _ 13 4,mid]
  exact midAdd

end Period32.Digits
