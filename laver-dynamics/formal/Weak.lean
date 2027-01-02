import Inner
import OldFill

/-! Transfer the small-table alternatives of F17 into the second descent.
The exceptional branch uses a transition from the first descent. -/
namespace Laver.Dynamics.Diagonal

variable {t p w H l A D i x Y a b j m : Nat}

/-- The strict transition of F16, at the old level. -/
def Strict (t p i : Nat) : Prop :=
  ∃ b β z, 1 ≤ b ∧ b ≤ 2^p-2 ∧ β < p ∧ i < z ∧ z < 2^p-2 ∧
    act t b β = p ∧ p ≤ act t i β ∧ table t i b = z

/-- F17 with the two small-table calculations for its exceptional digit.
All arithmetic is at the old cap or below it. -/
def Weak (t p w : Nat) : Prop :=
  ∀ x, 1 ≤ x → x ≤ 2^w-2 →
    table (p*w) x (2^(w-1)) = 0 ∨
    (∃ b β z, x < z ∧ z ≤ 2^w-2 ∧ act (p*w) b β = w ∧
      w ≤ act (p*w) x β ∧ table (p*w) x b = z) ∨
    (w*(p-1) ≤ act (p*w) x (w-1) ∧
      ∀ c j, 1 ≤ c → c ≤ 2^p-2 → j < p → act t c j = p →
        ∃ b β, act (p*w) b β = w ∧ w*j ≤ act (p*w) x β ∧
          table (p*w) x b = table (p*w) (2^w-2) c)

theorem at_least (room : m ≤ t) (a j : Nat) :
    m ≤ act t a j ↔ table m a (2^j) = 0 :=
  (v_table room a (2^j)).trans (zero_iff ..).symm

theorem extend (room : m ≤ t) (x j : Nat) : act m x j ≤ act t x j := by
  have k := act_le m x j
  rw [at_least (Nat.le_trans k room), ← at_least k]
  exact Nat.le_refl _

theorem forget (rank : rowPeriod t Y ∣ 2^m) (eq : a % 2^m = b % 2^m) :
    table t Y a = table t Y b := by
  rw [row_kernel,← Nat.mod_mod_of_dvd a rank,← Nat.mod_mod_of_dvd b rank,eq]

/-- Feed the inner descent using only old products and visible small-table hits. -/
theorem inner_steps (hp : 2 ≤ p) (pos : 0 < w) (room : p*w ≤ t)
    (weak : Weak t p w) (eq : Y = table t A i)
    (hit : ∀ j, j < p → act t A j = w*j) (big : p*w ≤ act t A p)
    (rank : rowPeriod t Y ∣ 2^(p*w)) (reach : l+w ≤ act t Y w)
    (fill : ∀ z, 1 ≤ z → z ≤ 2^w-1 → table t Y z = H+2^l*z)
    (pre : ∀ c, 1 ≤ c → c ≤ 2^p-2 → table t A c = D+table (p*w) (2^w-2) c)
    (div : 2^(p*w) ∣ D)
    (cases : table t (comp t A i) (2^(p-1)) = 0 ∨ Strict t p i)
    (prior : ∀ z, i < z → z < 2^p-2 → Bound t (table t A z) (p*w)) :
    InnerSteps t Y H l w := by
  have lt : w < p*w := by
    have := Nat.mul_le_mul_right w hp
    omega
  intro x lo hi
  rcases weak x lo hi with slack | ⟨b,β,z,xz,zh,hw,ge,prod⟩ | ⟨large,transport⟩
  · left
    refine ⟨w-1,by omega,?_⟩
    rw [comp_table,forget (b := 0) rank (by rw [project room,slack,Nat.zero_mod]),table_col_zero]
  · right; left
    refine ⟨z,b,β,xz,zh,persist lt (by omega) hw,?_,?_⟩
    · rw [act_comp]
      exact Nat.le_trans reach (act_mono (Nat.le_trans ge (extend room _ _)))
    · rw [comp_table, forget (b := z) rank (by
        rw [project room,prod, Nat.mod_eq_of_lt (prod ▸ table_lt _ _ _ : z < 2^(p*w))]),
        fill _ (by omega) (by omega)]
  have via {a : Nat} (j : Nat) (hj : j < p) (le : w*j ≤ act (p*w) x a) :
      act t (comp t A i) j ≤ act t (comp t Y x) a := by
    rw [act_comp t Y,← comp_intertwine,← eq,act_comp,hit j hj]
    exact act_mono (Nat.le_trans le (extend room _ _))
  rcases cases with slack | ⟨c,j,z,cl,ch,jh,iz,zh,hc,ge,prod⟩
  · left
    refine ⟨w-1,by omega,?_⟩
    rw [← at_least (Nat.le_refl _)] at slack ⊢
    exact Nat.le_trans slack (via (p-1) (by omega) large)
  obtain ⟨b,β,hb,high,link⟩ := transport c j cl ch jh hc
  right; right
  refine ⟨b,β,p*w,persist lt (by omega) hb,?_,?_⟩
  · have le := via _ jh high
    rw [act_comp] at le
    exact Nat.le_trans (Nat.le_trans big (act_mono ge)) le
  · have same : table t x b % 2^(p*w) = table t A c % 2^(p*w) := by
      rw [project room, link, pre c cl ch, Nat.add_mod, Nat.mod_eq_zero_of_dvd div,
        Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (table_lt ..)]
    rw [comp_table, forget rank same, eq, ← ld, prod]
    exact prior z iz zh

end Laver.Dynamics.Diagonal
