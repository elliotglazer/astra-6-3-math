import RankDescent

/-! The first descending induction of F18. -/
namespace Laver.Dynamics.Diagonal

variable {t A w p P U : Nat}

/-- Composition preserves lifts of the left argument. -/
theorem comp_lift {x y : Nat} (lift : y % 2^t = x) (U : Nat) :
    comp (t+1) y U % 2^t = comp t x U := by
  have first := project (Nat.le_succ t) (comp (t+1) y U) 1
  rw [comp_table, table_one, table_mod_right, project (Nat.le_succ t), table_one] at first
  symm
  rw [← lift, comp, table_mod_left, first, Nat.mod_add_mod, Nat.add_assoc,
    show 1 + (2^t-1) = 2^t by have := Nat.two_pow_pos t; omega, Nat.add_mod_right]

/-- A bound on the composite transfers to the outer row at a certified action value. -/
theorem transfer_bound {x z k : Nat} (hit : act (t+1) U p = k)
    (fill : comp t x U = z) (bound : Bound t z p) : Bound t x k := by
  intro y lift
  have old := bound _ ((comp_lift lift U).trans fill)
  have sat := (v_table (Nat.le_refl _) _ _).mpr ((zero_iff ..).mp old)
  change t+1 ≤ act (t+1) (comp (t+1) y U) p at sat
  rw [act_comp, hit] at sat
  exact (zero_iff ..).mpr ((v_table (Nat.le_refl _) _ _).mp sat)

theorem outer (pos : 0 < p) (hit : act (t+1) U p = p*w)
    (fill : ∀ i, 1 ≤ i → i < P → comp t (table t A i) U = comp t A i)
    (scale : p*w ≤ act t A p)
    (steps : ∀ i, 1 ≤ i → i < P → table t (comp t A i) (2^(p-1)) = 0 ∨
      ∃ b β z, i < z ∧ z < P ∧ act (t+1) b β = p ∧ p ≤ act t i β ∧ table t i b = z)
    (i : Nat) (lo : 1 ≤ i) (hi : i < P) :
    Bound t (comp t A i) p ∧ Bound t (table t A i) (p*w) := by
  refine descending (comp t A) (table t A) (fun _ ↦ p) (fun _ ↦ p*w)
    (fun j jl jh ↦ transfer_bound hit (fill j jl jh)) ?_ i lo hi
  intro j jl jh
  rcases steps j jl jh with slack | ⟨b, β, z, jz, zh, exactHit, ge, prod⟩
  · exact Or.inl ⟨p-1, by omega, slack⟩
  · have room := Nat.le_trans ge (v_le t _)
    refine Or.inr ⟨z, b, β, t+1, jz, zh, by omega, Nat.le_refl _, exactHit, ?_, ?_⟩
    · rw [act_comp]
      exact Nat.le_trans scale (act_mono ge)
    · rw [comp_table, prod]

end Laver.Dynamics.Diagonal
