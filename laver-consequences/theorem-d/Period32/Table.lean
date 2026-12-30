import TheoremE.Loop
import Period32.Cyclic

/-! A square array of residues, with exactly the two defining Laver laws.
A single entry suffices. The size is unrestricted apart from the index check. -/
namespace Period32
open Q5Bounds TheoremE

def entry (s a b i j : Nat) := digit a b (s*i+j)

structure Laws (s : Nat) (f : Nat → Nat → Nat) : Prop where
  closed : ∀ i < s, ∀ j < s, f i j < s
  one : ∀ i < s, (i+1 < s ∧ f i 1 = i+1) ∨ (i+1 = s ∧ f i 1 = 0)
  ld : ∀ i < s, ∀ j < s, ∀ k < s, f i (f j k) = f (f i j) (f i k)

def Pass (s : Nat) (f : Nat → Nat → Nat) :=
  16 < s ∧ Laws s f ∧ 0 < f 1 16

variable {s : Nat} {f : Nat → Nat → Nat}

def Laws.table (h : Laws s f) (hs : 1 < s) : FiniteTable s where
  positive := by omega
  op i j := ⟨f i j, h.closed _ i.isLt _ j.isLt⟩
  left_distrib i j k := Fin.ext (h.ld _ i.isLt _ j.isLt _ k.isLt)
  right_one i := by
    apply Fin.ext
    change f i (1 % s) = (i.val + 1) % s
    rw [Nat.mod_eq_of_lt hs]
    rcases h.one i i.isLt with ⟨lt,e⟩ | ⟨eq,e⟩
    · rwa [Nat.mod_eq_of_lt lt]
    · rwa [eq,Nat.mod_self]

theorem single {d : Nat} (t : FiniteTable (2^d)) :
    t.mul 1 16 ≠ 0 ↔ 32 ≤ period d 1 := by
  have hp := period_spec d 1
  rw [t.mul_unique (tables d)]
  refine ⟨fun h ↦ ?_,fun h ↦ hp.2.2 _ (by decide) (by omega)⟩
  obtain ⟨k,_,eq⟩ := FiniteTable.period_is_power_two tables d 1 _ hp
  rw [eq]
  by_cases big : 5 ≤ k
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) big
  exfalso
  apply h
  apply ((tables d).firstZero_iff_mod hp 16).mpr
  rw [eq]
  exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show k ≤ 4 by omega))

theorem decode (pass : Pass s f) : ∃ d ≤ s, s = 2^d ∧ 32 ≤ period d 1 := by
  obtain ⟨hs,h,ok⟩ := pass
  obtain ⟨d,le,rfl⟩ := Cyclic.binary (h.table (by omega))
  refine ⟨d,le,rfl,(single (h.table (by omega))).mp ?_⟩
  change f (1 % 2^d) (16 % 2^d) ≠ 0
  rw [Nat.mod_eq_of_lt (by omega : 1 < 2^d),Nat.mod_eq_of_lt hs]
  omega

/-- One beta code for a whole square, with row-major addressing. -/
theorem store (s : Nat) (f : Nat → Nat → Nat) :
    ∃ a b, ∀ i < s, ∀ j < s, entry s a b i j = f i j := by
  let l := List.ofFn (fun k : Fin (s*s) ↦ f (k.val / s) (k.val % s))
  let c := Nat.unbeta l
  refine ⟨c.unpair.1,c.unpair.2,?_⟩
  intro i hi j hj
  have bound := Nat.mul_le_mul_left s hi
  rw [Nat.mul_succ] at bound
  have lt : s*i+j < l.length := by rw [show l.length = s*s from List.length_ofFn]; omega
  refine (Nat.beta_unbeta_coe l ⟨s*i+j,lt⟩).trans ?_
  change l[s*i+j] = _
  have pos : 0 < s := by omega
  simp only [l,List.getElem_ofFn,Nat.mul_add_div pos,Nat.div_eq_of_lt hj,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hj,Nat.add_zero]

theorem encode {d : Nat} (hit : 32 ≤ period d 1) :
    ∃ a b, Pass (2^d) (entry (2^d) a b) := by
  let t := tables d
  have hp := period_spec d 1
  have hs : 16 < 2^d := by
    have := Nat.le_of_dvd t.positive (t.firstZero_dvd_size hp)
    omega
  obtain ⟨a,b,read⟩ := store (2^d) t.mul
  have one : 1 < 2^d := by omega
  refine ⟨a,b,hs,⟨?_,?_,?_⟩,?_⟩
  · intro i hi j hj
    rw [read i hi j hj]
    exact t.mul_lt _ _
  · intro i hi
    rw [read i hi 1 one,t.mul_one]
    by_cases lt : i+1 < 2^d
    · exact Or.inl ⟨lt,Nat.mod_eq_of_lt lt⟩
    · have eq : i+1 = 2^d := by omega
      exact Or.inr ⟨eq,by rw [eq,Nat.mod_self]⟩
  · intro i hi j hj k hk
    rw [read j hj k hk,read i hi j hj,read i hi k hk,read i hi _ (t.mul_lt _ _),
      read _ (t.mul_lt _ _) _ (t.mul_lt _ _),t.mul_distrib]
  · rw [read 1 one 16 hs]
    exact Nat.pos_of_ne_zero (hp.2.2 _ (by omega) (by omega))

end Period32
