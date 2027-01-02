import Thirteen

/-! Unshifted estimates (12) and (13). The base case at valuation four
uses one entry at level 257. For the wider bridges we use the finite
stretch and growth theorems of hzyhhzy. -/
namespace Laver.Dynamics.Diagonal
open Words Gamma11 Gamma11.Backward LaverLowerBounds
open LaverLowerBounds.FiniteTable hiding act act_le act_mono
local notation "J" => LaverLowerBounds.FiniteTable.act tables

variable {t r : Nat}

private theorem wide_edge (room : 257 ≤ t) (prod : table 257 13 3 = 65534)
    (lo : 4 < r) (hi : r < 256) :
    ∃ a b w, 4 ≤ a ∧ a < r ∧ r ≤ b ∧ signature t w = a ∧ J t w a = b ∧ J t w b = 256 := by
  by_cases small : r ≤ 16
  · have sig : signature t 14 = 1 := dyadic_tail_signature t 4 1 (by decide) (by omega)
    have first : J t 14 1 = 4 := (action_agree ..).trans (scaling 1 rfl (by omega) (by decide))
    have last : J t 14 4 = 16 := (action_agree ..).trans (scaling 1 rfl (by omega) (by decide))
    have high := (thirteen_hits room prod).2.2.2
    refine ⟨4,16,(tables t).mul 14 14,by decide,lo,small,?_,?_,?_⟩
    · rw [signature_mul,sig,first]
    · have h := act_application tables t 14 14 1
      rwa [first,last] at h
    · have h := act_application tables t 14 14 4
      rwa [last,action_agree t 14 16,high] at h
  by_cases high : 240 < r
  · obtain ⟨i,lim,l,u⟩ := dyadic_interval (n := 256) 3 high hi
    obtain ⟨w,data⟩ := dyadic_anchors tables 8 t room i (by omega)
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i+1 ≤ 4)
    exact ⟨_,_,w,by omega,l,u,data⟩
  obtain ⟨a,b,w,p,l,u,sig,f,g⟩ :=
    double_width_bridges 2 t (by omega) ((r-1)/16+1) (by omega) (by omega)
  have lim : b ≤ 16 := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.le_trans (le_act tables t w 17 (by omega))
      (FiniteTable.act_mono tables t w (show 17 ≤ b by omega))
    omega
  have scale (i : Nat) (fit : i ≤ 16) : J t 65534 i = 16*i :=
    (action_agree ..).trans (scaling 2 rfl room fit)
  refine ⟨16*a,16*b,(tables t).mul 65534 w,by omega,by omega,by omega,?_,?_,?_⟩
  · rw [signature_mul,sig,scale _ (by omega)]
  · have h := act_application tables t 65534 w a
    rwa [f,scale a (by omega),scale b lim] at h
  · have h := act_application tables t 65534 w b
    rwa [g,scale b lim,scale _ (by decide)] at h

private theorem power_hit {z : Nat} (cap : t ≤ 256^256) (first : J t z 0 = 1)
    (next : 256 ≤ J t z 1) : t ≤ J t z 256 := by
  apply Nat.le_of_not_gt
  intro lt
  exact Nat.not_le_of_lt lt (Nat.le_trans cap (Nat.le_trans (Nat.pow_le_pow_left next _)
    (exponential_growth tables t z 256 first lt)))

private theorem jump_aux (room : 257 ≤ t) (cap : t ≤ 256^256)
    (prod : table 257 13 3 = 65534) (lo : 2 ≤ r) (hi : r < 256)
    (z : Nat) (sig : signature t z = r) (hit : 256 ≤ J t z r) : t ≤ J t z 256 := by
  induction r using Nat.strongRecOn generalizing z with
  | ind r ih =>
    by_cases base : r = 2 ∨ r = 4
    · obtain ⟨w,h0,h1,h2⟩ : ∃ w, J t w 0 = 1 ∧ J t w 1 = r ∧ J t w r ≤ 256 := by
        rcases base with rfl | rfl
        · obtain ⟨zero,one⟩ := adjacent_pair tables t 1 (by omega)
          have step := act_application tables t 1 1 1
          have first : (tables t).mul 1 1 = 2 := by
            rw [(tables t).mul_one]
            exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right
              (by decide : 1 < 2) (show 1 < t by omega))
          change J t 1 1 = 2 at one
          have two : J t 2 2 = 4 := (action_agree ..).trans (scaling 0 rfl (by omega) (by decide))
          rw [one,first,two] at step
          exact ⟨1,zero,one,by omega⟩
        · obtain ⟨h0,h1,h2,_⟩ := thirteen_hits room prod
          exact ⟨13,(action_agree ..).trans h0,(action_agree ..).trans h1,
            Nat.le_of_eq ((action_agree ..).trans h2)⟩
      have e := act_application tables t z w 0
      have f := act_application tables t z w 1
      rw [h0,fixes_below_signature tables t z 0 (by omega),
        fixes_below_signature tables t z 1 (by omega)] at e
      rw [h1,fixes_below_signature tables t z 1 (by omega)] at f
      rw [← f] at hit
      have reach := Nat.le_trans (power_hit cap e hit)
        (FiniteTable.act_mono tables t ((tables t).mul z w) hit)
      rw [f,act_application] at reach
      exact Nat.le_trans reach (FiniteTable.act_mono tables t z h2)
    obtain ⟨a,b,w,p,l,u,s,f,g⟩ : ∃ a b w, 2 ≤ a ∧ a < r ∧ r ≤ b ∧
        signature t w = a ∧ J t w a = b ∧ J t w b ≤ 256 := by
      by_cases three : r = 3
      · obtain ⟨w,s,f,g⟩ := dyadic_anchors tables 2 t (by omega) 0 (by decide)
        exact ⟨2,3,w,by decide,by omega,by omega,s,f,by rw [g]; decide⟩
      obtain ⟨a,b,w,p,l,u,s,f,g⟩ := wide_edge room prod (by omega : 4 < r) hi
      exact ⟨a,b,w,by omega,l,u,s,f,Nat.le_of_eq g⟩
    have fixed := fixes_below_signature tables t z a (by omega)
    have zs := signature_mul tables t z w
    have next := act_application tables t z w a
    rw [s,fixed] at zs
    rw [f,fixed] at next
    have pass := Nat.le_trans hit (FiniteTable.act_mono tables t z u)
    have reach := ih a l p (by omega) _ zs (next.symm ▸ pass)
    have endpt := Nat.le_trans reach (FiniteTable.act_mono tables t ((tables t).mul z w) pass)
    rw [act_application] at endpt
    exact Nat.le_trans endpt (FiniteTable.act_mono tables t z g)

/-- Estimate (13) at every admissible cap. -/
theorem long_jump (room : 257 ≤ t) (cap : t ≤ 256^256) (prod : table 257 13 3 = 65534)
    (z : Nat) (lo : 2 ≤ signature t z) (hi : signature t z < 256)
    (hit : 256 ≤ act t z (signature t z)) : act t z 256 = t := by
  rw [← action_agree] at hit ⊢
  exact Nat.le_antisymm (FiniteTable.act_le ..) (jump_aux room cap prod lo hi z rfl hit)

/-- Estimate (12) allows arbitrary higher bits. The residue 2^256-2 is excluded. -/
theorem long_rank (room : 257 ≤ t) (cap : t ≤ 256^256) (prod : table 257 13 3 = 65534)
    (x : Nat) (lo : 1 ≤ x%2^256) (hi : x%2^256 ≤ 2^256-3) : table t x (2^256) = 0 := by
  rw [← tables_agree,← le_act_iff tables _ _ _ _ (Nat.le_refl _)]
  have edge {a b w : Nat} (s : signature t w = a) (f : J t w a = b) (g : J t w b ≤ 256)
      (p : 2 ≤ J t x a) (u : J t x a < 256) (v : 256 ≤ J t x b) : t ≤ J t x 256 := by
    have sig := signature_mul tables t x w
    have next := act_application tables t x w a
    rw [s] at sig
    rw [f] at next
    have reach := jump_aux room cap prod p u _ sig (next.symm ▸ v)
    have endpt := Nat.le_trans reach (FiniteTable.act_mono tables t ((tables t).mul x w) v)
    rw [act_application] at endpt
    exact Nat.le_trans endpt (FiniteTable.act_mono tables t x g)
  have zero := act_zero_lt_of_residue tables t x 256 (by omega) (by omega)
  by_cases first : 256 ≤ J t x 1
  · by_cases one : J t x 0 = 1
    · exact power_hit cap one first
    have pos : 2 ≤ J t x 0 := by
      by_cases eq : J t x 0 = 0
      · have := first_two_cut tables (by omega : 256 ≤ t) (by decide : 0 < 256) eq first
        omega
      omega
    obtain ⟨h0,h1⟩ := adjacent_pair tables t 1 (by omega)
    change J t 1 1 = 2 at h1
    exact edge (signature_pow t 0 (by omega)) h0 (by change J t 1 1 ≤ 256; omega)
      pos zero first
  by_cases four : 256 ≤ J t x 4
  · have inc := act_next tables t x 0 (by omega)
    change J t x 0 + 1 ≤ J t x 1 at inc
    by_cases small : J t x 1 = 1
    · obtain ⟨h0,h1,h4,_⟩ := thirteen_hits room prod
      rw [← action_agree] at h0 h1 h4
      have u := act_application tables t x 13 0
      have v := act_application tables t x 13 1
      rw [h0,show J t x 0 = 0 by omega,small] at u
      rw [h1,small] at v
      have base := power_hit cap u (v.symm ▸ four)
      have h := Nat.le_trans base (FiniteTable.act_mono tables t ((tables t).mul x 13) four)
      rwa [act_application,h4] at h
    have s : signature t 14 = 1 := dyadic_tail_signature t 4 1 (by decide) (by omega)
    have f : J t 14 1 = 4 := (action_agree ..).trans (scaling 1 rfl (by omega) (by decide))
    have g : J t 14 4 = 16 := (action_agree ..).trans (scaling 1 rfl (by omega) (by decide))
    exact edge s f (by omega) (by omega) (by omega) four
  have high : 256 ≤ J t x 255 := by
    apply Nat.le_of_not_gt
    intro low
    have vis : J t x 255 < t := by omega
    have d := act_distance tables t x (by decide : 0 ≤ 255) vis
    have eq := consecutive_residue_lt tables (by decide : 0 ≤ 255) vis (by omega)
    rw [show J t x 255 = 255 by omega,show J t x 0 = 0 by omega] at eq
    omega
  obtain ⟨r,lt,hit,before⟩ :=
    least_bounded_hit (P := fun i ↦ 256 ≤ J t x i) 255 high
  have start : 4 < r := Nat.lt_of_not_ge fun h ↦
    four (Nat.le_trans hit (FiniteTable.act_mono tables t x h))
  obtain ⟨a,b,w,p,l,u,s,f,g⟩ := wide_edge room prod start (by omega)
  have := le_act tables t x a (by omega)
  exact edge s f (Nat.le_of_eq g) (by omega) (Nat.lt_of_not_ge (before a l))
    (Nat.le_trans hit (FiniteTable.act_mono tables t x u))

end Laver.Dynamics.Diagonal
