import Consequences.Schedule

/-! The scale, least sufficient index and simpler upper bounds of Theorem C. -/
namespace Consequences.TreeColor
open Budget Rows Lines

private def search (p : Nat → Bool) : Nat → Nat → Nat
  | 0, s => s
  | t+1, s => if p s then s else search p t (s+1)

private theorem found {p : Nat → Bool} {t s i : Nat} (lo : s ≤ i) (hi : i ≤ s+t)
    (hit : p i) : s ≤ search p t s ∧ p (search p t s) ∧ search p t s ≤ i := by
  induction t generalizing s with
  | zero =>
    have : i = s := by omega
    subst i
    exact ⟨Nat.le_refl _,hit,Nat.le_refl _⟩
  | succ t ih =>
    rw [search]
    split
    next h => exact ⟨Nat.le_refl _,h,lo⟩
    next h =>
      have : s ≠ i := fun e ↦ h (e.symm ▸ hit)
      obtain ⟨a,b,c⟩ := ih (s := s+1) (by omega) (by omega)
      exact ⟨by omega,b,c⟩

def scale (k : Nat) := search (fun r ↦ decide (k ≤ 4^(r+2))) k 0

theorem scale_spec (k : Nat) :
    k ≤ 4^(scale k+2) ∧ ∀ r, k ≤ 4^(r+2) → scale k ≤ r := by
  have cap : k ≤ 4^(k+2) := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) k)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have key (i) (a : i ≤ k) (b : k ≤ 4^(i+2)) :=
    found (p := fun r ↦ decide (k ≤ 4^(r+2))) (Nat.zero_le i)
      (t := k) (by omega) (decide_eq_true b)
  have h := key k (Nat.le_refl _) cap
  refine ⟨of_decide_eq_true h.2.1,fun r hr ↦ ?_⟩
  by_cases le : r ≤ k
  · exact (key r le hr).2.2
  exact Nat.le_trans h.2.2 (by omega)

theorem scale_low {k} (hk : 5 ≤ k) : 4^(scale k)*4 < k := by
  cases e : scale k with
  | zero => exact hk
  | succ r =>
    rw [← Nat.pow_succ]
    exact Nat.lt_of_not_ge fun ge ↦ by have := (scale_spec k).2 r ge; omega

theorem scale_mono {a b} (h : a ≤ b) : scale a ≤ scale b :=
  (scale_spec a).2 _ (Nat.le_trans h (scale_spec b).1)

private theorem len_mono {a b} (h : a ≤ b) : Orbit.length a ≤ Orbit.length b := by
  have grow_le (d i : Nat) : d ≤ endpoint f d i := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      rw [endpoint]
      exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  induction b generalizing a with
  | zero => have : a = 0 := by omega
            subst a; exact Nat.le_refl _
  | succ b ih =>
    by_cases e : a = b+1
    · subst a; exact Nat.le_refl _
    rw [Orbit.length]
    exact Nat.le_trans (ih (by omega)) (grow_le _ _)

def budget (k : Nat) := tower (height (baseLength (scale k)))

theorem budget_mono {a b} (h : a ≤ b) : budget a ≤ budget b := by
  have mono {u v : Nat} (le : u ≤ v) : f u ≤ f v :=
    Nat.mul_le_mul le (Nat.pow_le_pow_right (by decide) le)
  exact tower_mono (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide)
    (mono (mono (len_mono (scale_mono h))))) _)

theorem budget_le_X (k : Nat) : budget k ≤ X (budget k) := by
  have sq : ∀ n : Nat, n ≤ n^2 := by
    intro n
    cases n with
    | zero => decide
    | succ n => rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  exact Nat.le_trans (sq _) (Nat.le_of_lt Nat.lt_two_pow_self)

def fits (A n j k : Nat) := A ≤ budget k ∧ max n (3*j) ≤ X (budget k)

instance (A n j k) : Decidable (fits A n j k) := by unfold fits; infer_instance

theorem fits_mono {A n j a b} (ha : fits A n j a) (h : a ≤ b) : fits A n j b :=
  ⟨Nat.le_trans ha.1 (budget_mono h),Nat.le_trans ha.2 (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_left (budget_mono h) 2))⟩

theorem fits_tower {A n j k} (h : max A (max n (3*j)) ≤ tower (max 250 k)) :
    fits A n j k := by
  have u : max A (max n (3*j)) ≤ budget k :=
    Nat.le_trans h (tower_mono (tower_index (scale_spec k).1))
  exact ⟨(Nat.max_le.mp u).1, Nat.le_trans (Nat.max_le.mp u).2 (budget_le_X k)⟩

def K (A n j : Nat) := search (fun k ↦ decide (fits A n j k)) (max A (max n (3*j))) 5

theorem K_spec (A n j : Nat) :
    5 ≤ K A n j ∧ fits A n j (K A n j) ∧ ∀ i, 5 ≤ i → fits A n j i → K A n j ≤ i := by
  let z := max A (max n (3*j))
  have key (i) (a : 5 ≤ i) (b : i ≤ 5+z) (f : fits A n j i) :=
    found (p := fun k ↦ decide (fits A n j k)) a b (decide_eq_true f)
  have cap : z ≤ tower (max 250 (5+z)) := by have := tower_gt (max 250 (5+z)); omega
  have h := key (5+z) (by omega) (Nat.le_refl _) (fits_tower cap)
  refine ⟨h.1,of_decide_eq_true h.2.1,fun i a f ↦ ?_⟩
  by_cases le : i ≤ 5+z
  · exact (key i a le f).2.2
  exact Nat.le_trans h.2.2 (by omega)

def logStar (z : Nat) := search (fun i ↦ decide (z ≤ tower i)) z 0

theorem logStar_spec (z : Nat) :
    z ≤ tower (logStar z) ∧ ∀ i, z ≤ tower i → logStar z ≤ i := by
  have key (i) (a : i ≤ z) (b : z ≤ tower i) :=
    found (p := fun k ↦ decide (z ≤ tower k)) (Nat.zero_le i)
      (t := z) (by omega) (decide_eq_true b)
  have h := key z (Nat.le_refl _) (Nat.le_of_lt (tower_gt _))
  refine ⟨of_decide_eq_true h.2.1, fun i hi ↦ ?_⟩
  by_cases le : i ≤ z
  · exact (key i le hi).2.2
  exact Nat.le_trans h.2.2 (by omega)

theorem K_logStar (A n j) : K A n j ≤ max 5 (logStar (max A (max n (3*j)))) :=
  (K_spec A n j).2.2 _ (by omega) (fits_tower
    (Nat.le_trans (logStar_spec _).1 (tower_mono (by omega))))

theorem K_five {A n j} (h : max A (max n (3*j)) ≤ tower 250) : K A n j = 5 :=
  Nat.le_antisymm ((K_spec A n j).2.2 5 (Nat.le_refl _) (fits_tower h)) (K_spec A n j).1

end Consequences.TreeColor
