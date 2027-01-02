import Height

/-! A fixed translation and the first level with a fourth drop.
The three action values are explicit inputs. In particular the third must
be known at the successor level, where it is strictly below the cap. -/
namespace Laver.Dynamics

private theorem height_test (m g i : Nat) :
    Drop (s := m) ⟨g%2^m, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ i ↔ R m g i ≠ 0 := by
  have eq : R m (g%2^m) i = R m g i := by
    induction i with
    | zero => simp [R]
    | succ i ih => rw [R, R, ih, table_mod_left]
  rw [drop_iff]; exact eq ▸ Iff.rfl

def fourth (m g : Nat) : Prop :=
  Drop (s := m) ⟨g%2^m, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ 3

theorem delayed_fourth {p T g : Nat} (small : p < T)
    (odd : g % 2 = 1)
    (first : act (T+1) g 0 = 1) (second : act (T+1) g 1 = p)
    (hit : act (T+1) g p = T) :
    (∀ m, fourth m g ↔ T < m) ∧
    R (T+1) g 3 = 2^T ∧ R (T+1) g 4 = 0 := by
  have z : v (T+1) g = 0 := by
    by_cases pos : 1 ≤ v (T+1) g
    · have := Nat.mod_eq_zero_of_dvd ((le_v (by omega : 1 ≤ T+1) _).mp pos)
      change g%2 = 0 at this
      omega
    omega
  have val : v (T+1) (R (T+1) g 3) = T := by
    rw [← gamma_R, gamma, gamma, gamma, gamma, z, first, second, hit]
  have ne := (v_ne (R_lt (T+1) g 3)).mp (by omega)
  have red : R (T+1) g 3 % 2^T = 0 :=
    Nat.mod_eq_zero_of_dvd ((le_v (by omega : T ≤ T+1) _).mp (Nat.le_of_eq val.symm))
  have ht := R_lt (T+1) g 3
  rw [Nat.pow_succ] at ht
  have eq := (residue_twice ht red).resolve_left ne
  refine ⟨?_,eq,?_⟩
  · intro m
    rw [fourth, height_test]
    constructor
    · intro hn
      by_cases lo : m ≤ T
      · apply False.elim
        apply hn
        rw [← R_project (by omega : m ≤ T+1), eq, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow _ lo)]
      omega
    · intro hi zero
      apply ne
      rw [← R_project (show T+1 ≤ m from hi),zero,Nat.zero_mod]
  · have up := act_strict (by omega : act (T+1) g p < T+1) small
    have cap := act_le (T+1) g T
    have top : v (T+1) (R (T+1) g 4) = T+1 := by
      rw [R, act_spec,val]; omega
    have := (v_top ..).mp top
    rwa [Nat.mod_eq_of_lt (R_lt ..)] at this

end Laver.Dynamics
