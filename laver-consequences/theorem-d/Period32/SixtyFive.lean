import Period32.OnePair

/-! A larger lower bound for the first separation of all 31 words.
We use only the exact cuts already checked through three choices. -/
namespace Period32.Power.Spine
open Q5Bounds LDTerm FiniteTable

variable {d a k : Nat}

/-- Extract an actual first crossing from an unsaturated row-one action. -/
theorem firstAt (vis : act tables d 1 k < d) (i : Nat) :
    act tables d 1 k + 1 ≤ i ↔ 2^(k+1) ≤ period i 1 := by
  have localCut (j : Nat) (le : j ≤ d) :
      act tables d 1 k + 1 ≤ j ↔ 2^(k+1) ≤ period j 1 := by
    obtain ⟨e,_,hp⟩ := period_is_power_two tables j 1 _ (period_spec j 1)
    rw [Nat.succ_le_iff,lt_iff_not_ge,le_act_iff _ _ _ _ _ le,
      firstZero_iff_mod _ (period_spec j 1),hp,pow_mod_zero_iff,Nat.pow_le_pow_iff_right
        (by decide : 1 < 2)]
    omega
  rcases le_total i d with h|h
  · exact localCut i h
  · exact iff_of_true (vis.trans_le h) (((localCut d le_rfl).mp vis).trans (rising h))

private theorem double (vis : act tables d a (k+k) < d)
    (zero : act tables d a 0 = 0) {b : Nat}
    (start : act tables d b 0 = k) (stop : act tables d b k = k+k) :
    2 * act tables d a k ≤ act tables d a (k+k) := by
  have l := act_application tables d a b 0
  have r := act_application tables d a b k
  rw [start,zero] at l
  rw [stop] at r
  have gap := act_distance tables d ((tables d).mul a b) (Nat.zero_le (act tables d a k))
    (by rwa [r])
  rw [l,r] at gap
  omega

private theorem fourfold (fit : 9 ≤ d) (zero : act tables d a 0 = 0)
    (vis : act tables d a 4 < d) : 4 * act tables d a 1 ≤ act tables d a 4 := by
  have one : act tables d 1 0 = 1 := by
    rw [act_zero]
    exact signature_from_nine _ _ _ fit (by decide) (by decide)
  have two : act tables d 1 1 = 1+1 :=
    act_from_low tables d 1 1 12 2 fit (LowProducts.v1_2 _) (by decide) (by decide)
  have three : act tables d 3 0 = 2 := by
    rw [act_zero]
    exact signature_from_nine _ _ _ fit (by decide) (by decide)
  have four : act tables d 3 2 = 2+2 :=
    act_from_low tables d 3 2 464 4 fit (LowProducts.v3_4 _) (by decide) (by decide)
  have hi : 2 * act tables d a 2 ≤ act tables d a 4 := double vis zero three four
  have lo : 2 * act tables d a 1 ≤ act tables d a 2 :=
    double (by change act tables d a 2 < d; omega) zero one two
  omega

private theorem rowBound (fit : 17 ≤ d) (x : Nat)
    (s : act tables d x 0 = 1) (t : act tables d x 1 = 4)
    (u : act tables d x 2 = 16) (vis : act tables d x 3 < d) :
    64 ≤ act tables d x 3 := by
  let y := (tables d).mul x 3
  have first : act tables d 3 0 = 2 := by
    rw [act_zero]
    exact signature_from_nine _ _ _ (by omega) (by decide) (by decide)
  have next : act tables d 3 1 = 3 :=
    act_from_low tables d 3 1 8 3 (by omega) (LowProducts.v3_2 _) (by decide) (by decide)
  have sy : signature d y = 1 := by
    unfold y
    rw [signature_mul,signature_from_nine d 3 0 (by omega) (by decide) (by decide),s]
  have l : act tables d y 1 = 16 := by
    have h := act_application tables d x 3 0
    rw [s,first,u] at h
    exact h
  have r : act tables d y 4 = act tables d x 3 := by
    have h := act_application tables d x 3 1
    rw [t,next] at h
    exact h
  have bound := fourfold (a:=y) (by omega)
    (fixes_below_signature tables d y 0 (by omega)) (by rwa [r])
  rw [l,r] at bound
  exact bound

private theorem inputs (fit : 17 ≤ d) :
    let x := val d (app (comb 2) gen)
    act tables d x 0 = 1 ∧ act tables d x 1 = 4 ∧ act tables d x 2 = 16 := by
  have c0 : cut d (comb 0) = 0 := by
    change signature d (1%2^d) = 0
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega : d ≠ 0))]
    exact signature_from_nine _ _ _ (by omega) (by decide) (by decide)
  have c1 : cut d (comb 1) = 1 := by
    change cut d (app gen (comb 0)) = _
    rw [cut_left,c0,act_zero]
    exact signature_from_nine _ _ _ (by omega) (by decide) (by decide)
  have c2 : cut d (comb 2) = 2 := by
    change cut d (app gen (comb 1)) = _
    rw [cut_left,c1]
    exact act_from_low tables d 1 1 12 2 (by omega) (LowProducts.v1_2 _) (by decide) (by decide)
  have c3 : cut d (comb 3) = 4 := by
    change cut d (app gen (comb 2)) = _
    rw [cut_left,c2]
    exact act_from_low tables d 1 2 240 4 (by omega) (LowProducts.v1_4 _) (by decide) (by decide)
  have c : cut d (defect (comb 2)) = 16 := by
    have lt := (cut_live fit).mpr (simultaneous.mp (three_iff.mpr (le_refl 17)))
    have ge := (cut_zero (a:=defect (comb 2)) (show 16 ≤ d by omega)).mpr
      (Classical.byContradiction fun ne ↦ absurd (simultaneous.mpr ne).three (by decide))
    change cut d (defect (comb 2)) < 17 at lt
    omega
  have l := act_application tables d (val d (comb 2)) 1 0
  have j0 : act tables d 1 0 = 1 := by
    rw [act_zero]
    exact signature_from_nine _ _ _ (by omega) (by decide) (by decide)
  rw [j0,fixes_below_signature tables d _ 0 (show 0 < cut d (comb 2) by omega),
    fixes_below_signature tables d _ 1 (show 1 < cut d (comb 2) by omega)] at l
  have m := skipCut (n:=1) ((cut_live (le_refl d)).mp (by omega))
  rw [c1,c3] at m
  rw [defect,cut_app,c2] at c
  refine ⟨?_,m,c⟩
  change act tables d ((tables d).mul (val d (comb 2)) (1%2^d)) 0 = 1
  rwa [mul_mod_right]

/-- Read the translated row at index 8, the image of 3 under row one.
The row from the previous test sends 3 at least to 64. -/
theorem gap65 (test : Distinct 4 d) :
    act tables d 1 64 + (act tables d 1 4 - 8) ≤ cut d obstruction ∧
    8 < act tables d 1 4 ∧ cut d obstruction < d := by
  have fit : 17 ≤ d := by
    obtain ⟨e,le,hp⟩ := period_is_power_two tables d 1 _ (period_spec d 1)
    exact (test.down hp).three.trans le
  have vis : cut d obstruction < d := (cut_live le_rfl).mpr (simultaneous.mp test)
  have j3 : act tables d 1 3 = 8 :=
    act_from_low tables d 1 3 256 8 (by omega) (LowProducts.v1_8 _) (by decide) (by decide)
  have c3 : cut d (comb 3) = 4 := by
    have lt := (cut_live (show 5 ≤ d by omega)).mpr ((third 5).mpr le_rfl)
    have ge := (cut_zero (a:=comb 3) (show 4 ≤ d by omega)).mpr
      (Classical.byContradiction fun ne ↦ absurd ((third 4).mp ne) (by decide))
    omega
  have c4 : cut d (comb 4) = act tables d 1 4 := by
    change cut d (app gen (comb 3)) = _
    rw [cut_left,c3]
  have v4 : act tables d 1 4 < d := by
    rw [← c4]
    exact (cut_live le_rfl).mpr (defectLive (simultaneous.mp test))
  have gt : 8 < act tables d 1 4 :=
    j3 ▸ act_strict_below_cap tables d 1 3 4 (by decide) v4
  refine ⟨?_,gt,vis⟩
  let x := val d (app (comb 2) gen)
  have gap := transferGap (n:=2) (i:=8) (simultaneous.mp test) (by rw [c4]; exact gt)
  change act tables d ((tables d).mul (1%2^d) x) 8 + (cut d (comb 4)-8) ≤ cut d obstruction at gap
  have h := act_application tables d 1 x 3
  rw [j3] at h
  rw [mul_mod_left,h,c4] at gap
  have low : act tables d x 3 < d := by
    by_contra! over
    have a := act_mono tables d 1 over
    have b := le_act tables d 1 d le_rfl
    omega
  obtain ⟨s,t,u⟩ := inputs fit
  exact le_trans (Nat.add_le_add_right
    (act_mono tables d 1 (rowBound fit x s t u low)) _) gap

/-- Any working table supplies q(5), q(17) and q(65), with a residual
gap of at least q(5)-9 after the last crossing. -/
theorem thirtyOneBound (test : Distinct 4 d) :
    ∃ p q r, (∀ i, p ≤ i ↔ 2^5 ≤ period i 1) ∧
      (∀ i, q ≤ i ↔ 2^17 ≤ period i 1) ∧
      (∀ i, r ≤ i ↔ 2^65 ≤ period i 1) ∧
      9 < p ∧ q < r ∧ r + (p-9) ≤ d := by
  obtain ⟨gap,gt,vis⟩ := gap65 test
  have big : act tables d 1 64 < d := by omega
  have mid := act_strict_below_cap tables d 1 16 64 (by decide) big
  have low := act_strict_below_cap tables d 1 4 16 (by decide) (lt_trans mid big)
  exact ⟨_,_,_,firstAt (lt_trans low (lt_trans mid big)),firstAt (lt_trans mid big),
    firstAt big,by omega,by omega,by omega⟩

theorem beyondSeventeen {q r : Nat}
    (first : ∀ i, q ≤ i ↔ 131072 ≤ period i 1)
    (second : ∀ i, r ≤ i ↔ val i obstruction ≠ 0) : q < r := by
  have test : Distinct 4 r := simultaneous.mpr ((second r).mp le_rfl)
  obtain ⟨p,j,k,_,cut,_,_,lt,le⟩ := thirtyOneBound test
  have small : q ≤ j := (first j).mpr ((cut j).mp le_rfl)
  omega

end Period32.Power.Spine
