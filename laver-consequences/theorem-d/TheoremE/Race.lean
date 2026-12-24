import TheoremE.Loop

/-! Alternate one program step and one counterexample-search step.
A code is the natural number whose binary expansion is a leading one followed
by the bits of the triple. Zero is reserved for padding. -/

namespace TheoremE

structure Book where
  valid : Nat → Prop
  positive : ∀ c, valid c → 0 < c
  premise : Nat → Nat → Prop
  program : Nat → Nat → Nat → Option Nat
  search : Nat → Nat → Option Nat
  refutes : ∀ c i j, search c i = some j → ¬ premise c j

inductive Reply where
  | output (y : Nat)
  | counter (j : Nat)
  deriving DecidableEq

def Reply.value : Reply → Nat
  | .output y | .counter y => y

def limit (n : Nat) := 2^(n+1)

theorem limit_mono {m n : Nat} (le : m ≤ n) : limit m ≤ limit n :=
  Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ le)

namespace Book
variable (b : Book)

def Allowed (n c x : Nat) := b.valid c ∧ c < limit n ∧ x ≤ n

inductive Hit (c x : Nat) : Nat → Reply → Prop
  | program {i y} : b.program c x i = some y → Hit c x (2*i+1) (.output y)
  | search {i j} : b.search c i = some j → Hit c x (2*i+2) (.counter j)

def First (c x t : Nat) (r : Reply) :=
  b.Hit c x t r ∧ ∀ u < t, ∀ a, ¬ b.Hit c x u a

/-- Invalid strings contribute zero to the maximum. -/
def Cell (c x k : Nat) := (¬ b.valid c ∧ k = 0) ∨
  (b.valid c ∧ ∃ t r, b.First c x t r ∧ max t r.value = k)

def Scan (n m : Nat) := ∃ k, n + 2 + k = m ∧
  (∀ c < limit n, ∀ x < n+1, ∃ a, b.Cell c x a ∧ a ≤ k) ∧
  (k = 0 ∨ ∃ c x, c < limit n ∧ x < n+1 ∧ b.Cell c x k)

variable {b} {n m c x t u y z : Nat} {r a : Reply}

theorem Hit.unique (h : b.Hit c x t r) (g : b.Hit c x t a) : r = a := by
  generalize eq : t = v at g
  cases h <;> cases g <;> first | omega | skip
  all_goals
    rename_i i j hi k l hk
    have : i = k := by omega
    subst k
    rw [hi] at hk
    cases hk
    rfl

theorem First.unique (h : b.First c x t r) (g : b.First c x u a) : t = u ∧ r = a := by
  have eq : t = u := by
    have h1 : ¬ t < u := fun lt ↦ g.2 t lt _ h.1
    have h2 : ¬ u < t := fun lt ↦ h.2 u lt _ g.1
    omega
  subst u
  exact ⟨rfl,h.1.unique g.1⟩

theorem First.actual (h : b.First c x t r) (truth : ∀ i, b.premise c i) :
    ∃ i y, r = .output y ∧ b.program c x i = some y ∧ t = 2*i+1 := by
  cases h.1 with
  | program hit => exact ⟨_,_,rfl,hit,rfl⟩
  | search hit => exact False.elim (b.refutes _ _ _ hit (truth _))

theorem Cell.unique (h : b.Cell c x y) (g : b.Cell c x z) : y = z := by
  rcases h with ⟨nv,rfl⟩ | ⟨v,t,r,ht,rfl⟩ <;> rcases g with ⟨nu,rfl⟩ | ⟨u,w,a,hw,rfl⟩
  · rfl
  · exact False.elim (nv u)
  · exact False.elim (nu v)
  · obtain ⟨rfl,rfl⟩ := ht.unique hw
    rfl

theorem Scan.room (h : b.Scan n m) : n+2 ≤ m := by
  obtain ⟨k,rfl,_⟩ := h
  omega

theorem Scan.le (h : b.Scan n m) (g : b.Scan y z) (ny : n ≤ y) : m ≤ z := by
  obtain ⟨k,rfl,_,hk⟩ := h
  obtain ⟨l,rfl,covers,_⟩ := g
  rcases hk with rfl | ⟨c,x,lc,lx,hc⟩
  · omega
  · obtain ⟨a,ha,le⟩ := covers c (lc.trans_le (limit_mono ny)) x (by omega)
    have := hc.unique ha
    omega

theorem Scan.reply (h : b.Scan n m) (le : y ≤ n) (ok : b.Allowed y c x) :
    ∃ t r, b.First c x t r ∧ max y (max t r.value) < m := by
  obtain ⟨k,rfl,covers,_⟩ := h
  obtain ⟨v,lc,lx⟩ := ok
  obtain ⟨a,ha,small⟩ := covers c (lc.trans_le (limit_mono le)) x (by omega)
  rcases ha with ⟨nv,_⟩ | ⟨_,t,r,hr,rfl⟩
  · exact False.elim (nv v)
  · exact ⟨t,r,hr,by omega⟩

end Book
end TheoremE
