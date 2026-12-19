import Height

/-!
Finite shelves are presented on Fin n. No generator is part of their data.
The first return of right multiplication by a generator supplies a cycle.
-/
namespace Laver.Dynamics

variable {n : Nat}

structure Shelf (n : Nat) where
  mul : Fin n → Fin n → Fin n
  ld : ∀ a b c, mul a (mul b c) = mul (mul a b) (mul a c)

def Shelf.Endo (S : Shelf n) (f : Fin n → Fin n) : Prop :=
  ∀ a b, f (S.mul a b) = S.mul (f a) (f b)

def Shelf.Faithful (S : Shelf n) : Prop := Function.Injective S.mul

def Shelf.Generates (S : Shelf n) (g : Fin n) : Prop :=
  ∀ P : Fin n → Prop, P g → (∀ a b, P a → P b → P (S.mul a b)) → ∀ a, P a

def Shelf.Monogenic (S : Shelf n) : Prop := ∃ g, S.Generates g

theorem Shelf.Generates.ext {S : Shelf n} {g : Fin n} (hg : S.Generates g)
    {f h : Fin n → Fin n} (hf : S.Endo f) (hh : S.Endo h) (he : f g = h g) : f = h := by
  funext x
  exact hg (fun a ↦ f a = h a) he (fun a b ha hb ↦ by rw [hf, hh, ha, hb]) x

theorem size_bound {m : Nat} {f : Fin m → Fin n} (hi : Function.Injective f) : m ≤ n := by
  have hn : ((List.finRange m).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange m).imp (fun h e ↦ h (hi e))
  have hsub : (List.finRange m).map f ⊆ List.finRange n := fun x _ ↦ List.mem_finRange x
  simpa using hn.length_le_of_subset hsub

theorem least {P : Nat → Prop} (h : ∃ i, P i) : ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  classical
  obtain ⟨i, hi⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∃ j, j < i ∧ P j
    · obtain ⟨j, hj, hp⟩ := h
      exact ih j hj hp
    · exact ⟨i, hi, fun j hj ↦ Nat.le_of_not_gt (fun lt ↦ h ⟨j, lt, hj⟩)⟩

def orbit {α : Type} (f : α → α) (x : α) : Nat → α
  | 0 => x
  | m + 1 => f (orbit f x m)

theorem cancel_orbit {f : Fin n → Fin n} (hi : Function.Injective f) (x : Fin n)
    {i j : Nat} (le : i ≤ j) (h : orbit f x i = orbit f x j) : orbit f x (j - i) = x := by
  induction i generalizing j with
  | zero => simpa [orbit] using h.symm
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => simp only [Nat.succ_sub_succ]; exact ih (Nat.le_of_succ_le_succ le) (hi h)

theorem first_return {f : Fin n → Fin n} (hi : Function.Injective f) (x : Fin n) :
    ∃ m, 0 < m ∧ orbit f x m = x ∧ ∀ j, 0 < j → orbit f x j = x → m ≤ j := by
  classical
  have ex : ∃ m, 0 < m ∧ orbit f x m = x := by
    apply Classical.byContradiction
    intro h
    have inj : Function.Injective (fun i : Fin (n+1) ↦ orbit f x i.val) := by
      intro i j e
      apply Fin.ext
      rcases Nat.lt_trichotomy i.val j.val with l | eq | l
      · exact False.elim (h ⟨_, Nat.sub_pos_of_lt l, cancel_orbit hi x (Nat.le_of_lt l) e⟩)
      · exact eq
      · exact False.elim (h ⟨_, Nat.sub_pos_of_lt l, cancel_orbit hi x (Nat.le_of_lt l) e.symm⟩)
    exact Nat.not_succ_le_self n (size_bound inj)
  obtain ⟨m, ⟨p, e⟩, min⟩ := least ex
  exact ⟨m, p, e, fun j hj he ↦ min j ⟨hj, he⟩⟩

/-- The cycle starts at the left identity, one step before the generator. -/
structure Cycle (S : Shelf n) where
  x : Nat → Fin n
  N : Nat
  pos : 0 < N
  id : ∀ y, S.mul (x 0) y = y
  next : ∀ i, x (i+1) = S.mul (x i) (x 1)
  closes : x N = x 0
  unique : ∀ i, 0 < i → i < N → x i ≠ x 0
  gen : S.Generates (x 1)
  cancel : Function.Injective (fun a ↦ S.mul a (x 1))

theorem cycle_exists {S : Shelf n} (hf : S.Faithful) (hm : S.Monogenic) :
    Nonempty (Cycle S) := by
  obtain ⟨g, hg⟩ := hm
  let f := fun a ↦ S.mul a g
  have hi : Function.Injective f := by
    intro a b he
    exact hf (hg.ext (S.ld a) (S.ld b) he)
  obtain ⟨k, hk, hr, _⟩ := first_return hi g
  let e := orbit f g (k-1)
  have fe : f e = g := by
    change orbit f g (k-1+1) = g
    rwa [Nat.sub_add_cancel hk]
  have eid : S.mul e = id := hg.ext (S.ld e) (fun _ _ ↦ rfl) fe
  obtain ⟨m, hp, hc, hmin⟩ := first_return hi e
  have h1 : orbit f e 1 = g := fe
  exact ⟨⟨orbit f e, m, hp, congrFun eid, fun i ↦ by rw [h1]; rfl, hc,
    fun i p l h ↦ Nat.not_le.mpr l (hmin i p h), h1.symm ▸ hg, by rw [h1]; exact hi⟩⟩

end Laver.Dynamics
