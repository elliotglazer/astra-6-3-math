import TheoremE.Adaptive

/-! Semantic existence of the certificate, separately from its proof in set theory.
Only the totality implications for the accepted programs and exhaustiveness of the
counterexample search are used. Neither is required to decode a successful scan. -/

namespace TheoremE.Book

variable (b : Book)

structure Sound : Prop where
  terminates : ∀ c, b.valid c → (∀ j, b.premise c j) →
    ∀ x, ∃ i a, b.program c x i = some a
  exhaustive : ∀ c, b.valid c → (¬ ∀ j, b.premise c j) → ∃ i a, b.search c i = some a

variable {b}

theorem Sound.cell (h : b.Sound) (c x : Nat) : ∃ k, b.Cell c x k := by
  classical
  by_cases valid : b.valid c
  · have halts : ∃ t r, b.Hit c x t r := by
      by_cases ok : ∀ j, b.premise c j
      · obtain ⟨i,a,hit⟩ := h.terminates c valid ok x
        exact ⟨_,_,.program hit⟩
      · obtain ⟨i,a,hit⟩ := h.exhaustive c valid ok
        exact ⟨_,_,.search hit⟩
    obtain ⟨r,hit⟩ := Nat.find_spec halts
    exact ⟨_,.inr ⟨valid,_,r,⟨hit,fun _ lt _ a ↦ Nat.find_min halts lt ⟨_,a⟩⟩,rfl⟩⟩
  · exact ⟨0,.inl ⟨valid,rfl⟩⟩

private theorem maximum (n : Nat) (f : Nat → Nat) :
    ∃ m, (∀ i < n, f i ≤ m) ∧ (m = 0 ∨ ∃ i < n, f i = m) := by
  induction n with
  | zero => exact ⟨0,fun _ h ↦ False.elim (by omega),.inl rfl⟩
  | succ n ih =>
    obtain ⟨m,h,w⟩ := ih
    refine ⟨max m (f n), ?_, ?_⟩
    · intro i hi
      by_cases eq : i = n
      · subst i; exact le_max_right ..
      · exact (h i (by omega)).trans (le_max_left ..)
    · by_cases le : m ≤ f n
      · exact .inr ⟨n,by omega,(max_eq_right le).symm⟩
      rw [max_eq_left (by omega : f n ≤ m)]
      rcases w with h|⟨i,l,h⟩
      · exact .inl h
      · exact .inr ⟨i,by omega,h⟩

theorem Sound.scan (h : b.Sound) (n : Nat) : ∃ m, b.Scan n m := by
  choose f hf using h.cell
  choose row hr wr using fun c ↦ maximum (n+1) (f c)
  obtain ⟨k,hk,wk⟩ := maximum (limit n) row
  refine ⟨_,k,rfl,fun c hc x hx ↦ ⟨_,hf c x,(hr c x hx).trans (hk c hc)⟩,?_⟩
  rcases wk with rfl | ⟨c,lc,rfl⟩
  · exact .inl rfl
  rcases wr c with zero | ⟨x,lx,eq⟩
  · exact .inl zero
  · exact .inr ⟨c,x,lc,lx,eq ▸ hf c x⟩

theorem Sound.run (h : b.Sound) (n x : Nat) : ∃ y, Loop b.Scan n x y := by
  induction n generalizing x with
  | zero => exact ⟨x,.nil x⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := h.scan x
    obtain ⟨z,hz⟩ := ih y
    exact ⟨z,.step hy hz⟩

theorem Sound.sweep (h : b.Sound) (M : Nat) : ∃ r s v, b.Sweep M r s v := by
  obtain ⟨r,hr⟩ := h.run M M
  obtain ⟨s,hs⟩ := h.scan r
  obtain ⟨v,hv⟩ := h.run (3*s+3) s
  exact ⟨r,s,v,hr,hs,hv⟩

end TheoremE.Book
