import Width

/-! Compare the second color after full twists with the orbit of the first row. -/
namespace Laver.Dynamics.Braid
variable {s : Nat}

theorem next_turn (p : Pair s) (t : Nat) : turns (t+1) p = turn (turns t p) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => exact ih (turn p)

theorem invariant (p : Pair s) (t i : Nat) :
    act s (turns t p).1.val (act s (turns t p).2.val i) =
      act s p.1.val (act s p.2.val i) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [turns, ih]
    change act s (table s (table s p.1.val p.2.val) p.1.val)
      (act s (table s p.1.val p.2.val) i) = _
    rw [act_intertwine, act_intertwine]

theorem moves_above (a : A s) {i : Nat} (hi : i < s) (ge : crit a ≤ i) :
    i < act s a.val i := by
  have h := act_ge (Nat.le_of_lt hi) a.val
  apply Classical.byContradiction; intro eq
  have := (fix_iff hi a.val).mp (fixed_initial hi (by omega))
  unfold crit at ge
  omega

theorem step_crit (p : Pair s) :
    crit (turn p).2 = act s p.1.val (crit p.2) := act_spec ..

theorem pair_bound (p : Pair s) (hp : Ordered p) (t : Nat) :
    gamma s p.1.val t ≤ crit (turns t p).2 ∧
    (t = 0 ∨ crit p.2 < crit (turns t p).2 ∨ crit (turns t p).2 = s) := by
  induction t with
  | zero => exact ⟨hp,Or.inl rfl⟩
  | succ t ih =>
    rw [next_turn, step_crit, gamma]
    let q := turns t p
    have hq := still_ordered hp t
    have cap : crit q.2 ≤ s := v_le ..
    by_cases h : crit q.2 = s
    · change _ ≤ act s q.1.val (crit q.2) ∧ (_ ∨ _ ∨ act s q.1.val (crit q.2) = s)
      rw [h, act_top]
      exact ⟨act_le ..,Or.inr (Or.inr rfl)⟩
    have lt := moves_above q.1 (by omega : crit q.2 < s) hq
    have e : t = 0 ∨ crit p.2 < crit q.2 := ih.2.elim Or.inl
      (fun g => Or.inr (g.resolve_right h))
    rcases e with rfl | high
    · exact ⟨act_mono hp,Or.inr (Or.inl lt)⟩
    refine ⟨Nat.le_trans (act_mono ih.1) ?_,Or.inr (Or.inl (Nat.lt_trans high lt))⟩
    let i := crit q.2 - 1
    have il : i < crit q.2 := by unfold i; omega
    have m := moves_above p.2 (by omega : i < s) (by unfold i; omega)
    have inv := invariant p t i
    rw [act_fix_below _ _ i il] at inv
    exact Nat.le_trans (act_mono (show crit q.2 ≤ act s p.2.val i by unfold i at *; omega))
      (Nat.le_trans (Nat.le_of_eq inv.symm) (act_mono (Nat.le_of_lt il)))

theorem upper (n t : Nat) (hz : R s 1 t = 0) : Done s (n+2) t := by
  apply (width_independent ..).mpr
  intro p hp
  apply (top _).mp
  have hb := (pair_bound p hp t).1
  apply Nat.le_antisymm (v_le ..)
  apply Nat.le_trans _ hb
  apply Nat.le_of_not_lt
  intro h
  have hn := (gamma_iff_R ..).mp h
  have ha : 0 < p.1.val := by
    apply Classical.byContradiction; intro e
    have he : p.1.val = 0 := by omega
    rw [he] at hn
    apply hn
    clear hn hz h hb
    induction t with
    | zero => simp [R]
    | succ t ih => rw [R, ih, table_col_zero]
  exact R_from_row ha p.1.isLt hn hz

/-- A generator term of depth at most i transports all κᵣ with r ≥ i. -/
def Deep (i : Nat) (a : A s) : Prop :=
  ∀ r, i ≤ r → act s a.val (gamma s 1 r) = gamma s 1 (r+1)

theorem deeper {a b : A s} {i : Nat} (ha : Deep i a) (hb : Deep i b) :
    Deep (i+1) (row a b) := by
  intro r hr
  cases r with
  | zero => omega
  | succ r =>
    change act s (table s a.val b.val) _ = _
    rw [← ha r (by omega), act_intertwine, hb r (by omega), ha (r+1) (by omega)]

theorem survives {a : A s} {i : Nat} (ha : Deep i a) (hn : R s 1 i ≠ 0) :
    a ≠ nilColor s := by
  intro he
  have lt := (gamma_iff_R ..).mpr hn
  have move := moves_above (s := s) ⟨1,Nat.one_lt_two_pow (by omega)⟩ lt
    (by change v s 1 ≤ _; have := v_pow (Nat.zero_le s); simp at this; omega)
  have e := ha i (Nat.le_refl _)
  rw [he] at e
  change act s 0 _ = act s 1 _ at e
  rw [act_zero (Nat.le_of_lt lt)] at e
  exact (Nat.ne_of_lt move) e

theorem lower (n t : Nat) (hd : Done s (n+2) t) : R s 1 (2*t-1) = 0 := by
  apply Classical.byContradiction
  intro hn
  have hs := (R_period hn).1
  let g : A s := ⟨1,Nat.one_lt_two_pow (by omega)⟩
  have both (i : Nat) : Deep (2*i) (turns i (g,g)).1 ∧ Deep (2*i) (turns i (g,g)).2 := by
    induction i with
    | zero => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    | succ i ih =>
      rw [next_turn, Nat.mul_succ]
      have h := deeper ih.1 ih.2
      have j : Deep (2*i+1) (turns i (g,g)).1 := fun r hr => ih.1 r (by omega)
      exact ⟨deeper h j,fun r hr => h r (by omega)⟩
  have depth : Deep (2*t-1) (turns t (g,g)).2 := by
    cases t with
    | zero => exact fun _ _ => rfl
    | succ t =>
      rw [next_turn, Nat.mul_succ, show 2*t+2-1 = 2*t+1 by omega]
      exact deeper (both t).1 (both t).2
  exact survives depth hn ((width_independent ..).mp hd (g,g) (Nat.le_refl _))

end Laver.Dynamics.Braid
