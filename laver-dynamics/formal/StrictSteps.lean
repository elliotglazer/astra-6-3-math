import LastDigits
import SmallProduct
import LastPrefix

/-! Reduction of F16 and the diagonal to the bottom digit and small rows.
No strict transition at width 256 is an input. -/
namespace Laver.Dynamics.Diagonal
open Words Gamma11

/-- The remaining inputs of §§5–6. Only the two bottom-digit bounds involve
a nonzero background. The small transitions all live at level 256. -/
structure DigitInputs (t : Nat) : Prop where
  steps : ∀ y, 1 ≤ y → y < 65534 → table 256 y (2^15) = 0 ∨ SmallStep y
  carry : table t 14 14 = 65520
  next : table t 65520 14 = 65534
  scan : ∀ i, 1 ≤ i → i < 65534 → i ≠ 12 → i ≠ 13 → i ≠ 14 → i ≠ 65520 →
    table t i (2^255) = 0
  bottom : ∀ y, 1 ≤ y → y ≤ 65532 → y%2 = 0 →
    ∀ i, 1 ≤ i → i ≤ 65534 → table t (repeatBits 16 16 y + i) (2^16) = 0
  full : ∀ i, 1 ≤ i → i < 65520 → table t (2^256-65536+i) (2^16) = 0

variable {t : Nat}

private theorem widen {x k : Nat} (le : k ≤ 255) (hit : table t x (2^k) = 0) :
    table t x (2^255) = 0 := by
  rw [zero_iff] at hit ⊢
  exact Nat.dvd_trans hit (Nat.pow_dvd_pow _ le)

-- Keep elimination on repeated digits symbolic, including the 65534 endpoint.
attribute [local irreducible] repeatBits

theorem DigitInputs.short (data : DigitInputs t) (room : 257 ≤ t) (cap : t ≤ 256^256) :
    Short t 256 := by
  have prod := thirteen_product
  have cross := jump_256 room cap
  have bound := rank_256 room cap
  have g := bound (2^256-3) (by decide) (by decide)
  have rank := bound 65534 (by decide) (by decide)
  have fill (k : Nat) (_ : 1 ≤ k) (fit : k ≤ 65534) :=
    last_prefix room cross data.bottom k fit
  have top : repeatBits 16 16 65534 = 2^256-65536 := repeat_exception (e := 16) 16
    (by decide : 1 ≤ 16)
  have wide := (fill 65534 (by decide) (by decide)).trans top
  have entry := (last_product room cap data.carry data.next wide data.full
    small_product (rank_thirteen room cap)).2.2
  obtain ⟨s12,s14,sc,sw,sh⟩ := last_rows room entry data.carry data.next fill
    (final_fill room data.full 14 (by decide) (by decide))
  intro x pos fit
  rcases last_digits pos fit with ⟨y,p,h,rfl⟩ | ⟨s,m,d,h,l,u⟩ | ⟨y,i,h,e,p,b,rfl⟩
  · by_cases last : y = 65534
    · rw [last,top]; exact Or.inr sh
    exact last_pure room fill rank p (by omega) (data.steps y p (by omega))
  · exact last_mixed room cap prod (last_shift_period room fill rank) data.steps fit m d h l u
  by_cases first : y = 0
  · rw [first,repeatBits_zero,Nat.zero_add]
    by_cases h12 : i = 12
    · subst i; exact Or.inr s12
    by_cases h13 : i = 13
    · subst i; exact Or.inl (widen (k := 16) (by decide) (rank_thirteen room cap))
    by_cases h14 : i = 14
    · subst i; exact Or.inr s14
    by_cases hc : i = 65520
    · subst i; exact Or.inr sc
    by_cases hw : i = 65534
    · subst i; exact Or.inr sw
    exact Or.inl (data.scan i p (by omega) h12 h13 h14 hc)
  by_cases last : y = 65534
  · rw [last,top] at fit ⊢
    by_cases low : i < 65520
    · exact Or.inl (widen (k := 16) (by decide) (data.full i p low))
    rw [show 2^256-65536+i = 2^256-16+(i-65520) by omega]
    by_cases endpt : i = 65520
    · rw [endpt,Nat.sub_self,Nat.add_zero]
      exact Or.inr (last_interval_strict room cross g (thirteen_hits room prod).2.2.1)
    exact Or.inl (widen (k := 4) (by decide)
      (last_interval_rank room cross g (i-65520) (by omega) (by omega)))
  exact Or.inl (widen (k := 16) (by decide) (data.bottom y (by omega) (by omega) e i p b))

/-- The full first descent, including the rank bound at g. -/
theorem f16 (data : DigitInputs t) (room : 257 ≤ t) (cap : t ≤ 256^256) : First t 256 := by
  intro i lo hi
  refine ⟨rank_256 room cap i (by rw [Nat.mod_eq_of_lt (by omega)]; exact lo)
    (by rw [Nat.mod_eq_of_lt (by omega)]; omega),?_⟩
  intro ne eq
  rcases data.short room cap i lo (by omega) with early | step
  · rw [zero_iff,eq,Nat.pow_dvd_pow_iff_le_right (by decide)] at early
    omega
  exact step

set_option exponentiation.threshold 2048 in
theorem diagonal_of_digits (data : DigitInputs (2^2048)) :
    Old (2^2048) ∧ Embeds (2^2048) ∧ Doubled (2^2048) ∧
    act (2^2048+1) (2^256-3) 256 = 2^2048 ∧
    (∀ m, fourth m (2^256-3) ↔ 2^2048 < m) ∧
    Profile (2^2048) (2^256-3) 256 1 0 0 ∧ Profile (2^2048+1) (2^256-3) 257 2 1 0 :=
  diagonal_of_short (data.short (by decide) (by decide))

end Laver.Dynamics.Diagonal
