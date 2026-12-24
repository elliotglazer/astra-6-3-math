import Period32.Hardness

/-! Right cycles inside arbitrary left-distributive systems. -/
namespace Period32
open Q5Bounds Q5.Lower

def LD {A : Type} (op : A → A → A) :=
  ∀ a b c, op a (op b c) = op (op a b) (op a c)

/-- Write x[1] = x and x[j+1] = x[j] * x. If x recurs, then
(x * x[16]) * x = x. Only the distinguished orbit has to be periodic. -/
def OrbitLaw : Prop :=
  ∀ (A : Type) (op : A → A → A), LD op → ∀ x : A,
    (∃ n : Nat, 0 < n ∧ (fun a ↦ op a x)^[n] x = x) →
    op (op x ((fun a ↦ op a x)^[15] x)) x = x

namespace Orbit
variable {A : Type} {op : A → A → A} {s : Nat} {c : Nat → A}

structure Cycle (op : A → A → A) (s : Nat) (c : Nat → A) : Prop where
  pos : 0 < s
  step : ∀ i, op (c i) (c 1) = c (i+1)
  reduce : ∀ i, c (i%s) = c i
  inj : ∀ i j, i < s → j < s → c i = c j → i = j

theorem make {x : A} (hx : ∃ n : Nat, 0 < n ∧ (fun a ↦ op a x)^[n] x = x) :
    ∃ s c, Cycle op s c ∧ c 1 = x ∧
      ∀ n : Nat, 0 < n → (fun a ↦ op a x)^[n] x = x → s ≤ n := by
  classical
  let f := fun a ↦ op a x
  let s := Nat.find hx
  have pos : 0 < s := (Nat.find_spec hx).1
  have ret : f^[s] x = x := (Nat.find_spec hx).2
  let c := fun i : Nat ↦ f^[i] (f^[s-1] x)
  have add (i j : Nat) : c (i+j) = f^[i] (c j) := Function.iterate_add_apply ..
  have one : c 1 = x := by
    unfold c
    rw [← Function.iterate_add_apply,show 1+(s-1) = s by omega,ret]
  have period (j : Nat) : c (s+j) = c j := by
    unfold c
    rw [← Function.iterate_add_apply,show s+j+(s-1) = (j+(s-1))+s by omega,
      Function.iterate_add_apply,ret,Function.iterate_add_apply]
  have sep (i j : Nat) (less : i < j) (small : j < s) (eq : c i = c j) : False := by
    have v : f^[s-j+i] x = x := by
      calc
        _ = c (s-j+i+1) := by rw [add (s-j+i) 1,one]
        _ = c (s-j+1+i) := by congr 1; omega
        _ = c (s-j+1+j) := by rw [add (s-j+1) i,add (s-j+1) j,eq]
        _ = x := by rw [show s-j+1+j = s+1 by omega,period,one]
    have bound : s ≤ s-j+i := Nat.find_min' hx ⟨by omega,v⟩
    omega
  refine ⟨s,c,⟨pos,?_,?_,?_⟩,one,fun _ p e ↦ Nat.find_min' hx ⟨p,e⟩⟩
  · intro i
    rw [one,Nat.add_comm,add]
    rfl
  · intro i
    have all (k : Nat) : c (s*k+i%s) = c (i%s) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ,show s*k+s+i%s = s+(s*k+i%s) by omega,period,ih]
    have := all (i/s)
    rwa [Nat.div_add_mod,eq_comm] at this
  · intro i j hi hj eq
    exact Nat.le_antisymm (Nat.le_of_not_gt fun h ↦ sep j i h hi eq.symm)
      (Nat.le_of_not_gt fun h ↦ sep i j h hj eq)

variable (ld : LD op) (h : Cycle op s c)

include ld h in
theorem zero (j : Nat) : op (c 0) (c j) = c j := by
  have succ (k : Nat) : op (c 0) (c (k+1)) = c (k+1) := by
    induction k with
    | zero => exact h.step 0
    | succ k ih => rw [← h.step (k+1),ld,ih,h.step 0]
  cases j with
  | succ j => exact succ j
  | zero =>
    have := succ (s-1)
    have pos := h.pos
    have eq : c 0 = c s := by simpa using h.reduce s
    rwa [show s-1+1 = s by omega,← eq] at this

/- Closure follows by descending induction on the row. Every value
is the precursor c[0] or has strictly larger index than its row. -/
include ld h in
theorem closed (i : Nat) (hi : i < s) (j : Nat) :
    ∃ k < s, (k = 0 ∨ i < k) ∧ op (c i) (c j) = c k := by
  suffices aux : ∀ n i, s-i = n → i < s → ∀ j,
      ∃ k < s, (k = 0 ∨ i < k) ∧ op (c i) (c j) = c k from aux _ i rfl hi j
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a eq ha
    have endpt : c s = c 0 := by simpa using (h.reduce s).symm
    have first : ∃ k < s, (k = 0 ∨ a < k) ∧ c (a+1) = c k := by
      by_cases lt : a+1 < s
      · exact ⟨_,lt,Or.inr (by omega),rfl⟩
      · exact ⟨0,h.pos,Or.inl rfl,by rw [show a+1=s by omega,endpt]⟩
    have succ (b : Nat) : ∃ k < s, (k = 0 ∨ a < k) ∧ op (c a) (c (b+1)) = c k := by
      induction b with
      | zero => rw [h.step]; exact first
      | succ b hb =>
        obtain ⟨k,hk,step,e⟩ := hb
        rw [← h.step (b+1),ld,e,h.step a]
        rcases step with rfl|gt
        · rw [zero ld h]; exact first
        obtain ⟨l,hl,z,v⟩ := ih (s-k) (by omega) k rfl hk (a+1)
        exact ⟨l,hl,by omega,v⟩
    intro j
    cases j with
    | succ j => exact succ j
    | zero =>
      have := succ (s-1)
      have pos := h.pos
      rwa [show s-1+1 = s by omega,endpt] at this

include ld h in
theorem restrict : ∃ t : FiniteTable s, ∀ i j, c (t.mul i j) = op (c i) (c j) := by
  let g := fun i j : Fin s ↦ closed ld h i i.isLt j
  let m := fun i j : Fin s ↦ (⟨(g i j).choose,(g i j).choose_spec.1⟩ : Fin s)
  have act (i j : Fin s) : c (m i j) = op (c i) (c j) := (g i j).choose_spec.2.2.symm
  have inj {i j : Fin s} (e : c i = c j) : i = j := Fin.ext (h.inj i j i.isLt j.isLt e)
  refine ⟨⟨h.pos,m,?_,?_⟩,?_⟩
  · intro i j k
    apply inj
    rw [act,act,act,act,act,ld]
  · intro i
    apply inj
    rw [act]
    exact (congrArg (op (c i)) (h.reduce 1)).trans ((h.step i).trans (h.reduce _).symm)
  · intro i j
    exact (act ⟨i%s,Nat.mod_lt _ h.pos⟩ ⟨j%s,Nat.mod_lt _ h.pos⟩).trans
      (congrArg₂ op (h.reduce i) (h.reduce j))

include ld h in
theorem ofCycle (all : ∀ t : FiniteTable s, t.mul 1 16 = 0) :
    op (op (c 1) ((fun a ↦ op a (c 1))^[15] (c 1))) (c 1) = c 1 := by
  obtain ⟨t,act⟩ := restrict ld h
  have iter (n : Nat) : (fun a ↦ op a (c 1))^[n] (c 1) = c (n+1) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih]; exact h.step _
  rw [iter 15,← act,all,h.step]

theorem ofTables (all : ∀ s, ∀ t : FiniteTable s, t.mul 1 16 = 0) : OrbitLaw := by
  intro A op ld x hx
  obtain ⟨s,c,h,rfl,_⟩ := make hx
  exact ofCycle ld h (all s)

end Orbit

def BadReturn (n : Nat) : Prop :=
  0 < n ∧ ∃ (A : Type) (op : A → A → A), LD op ∧ ∃ x : A,
    (fun a ↦ op a x)^[n] x = x ∧ op (op x ((fun a ↦ op a x)^[15] x)) x ≠ x

namespace Orbit

theorem ofTable {s : Nat} (t : FiniteTable s) (ne : t.mul 1 16 ≠ 0) : BadReturn s := by
  let f := fun a ↦ t.op a (t.numeral 1)
  have step (i : Nat) : f (t.numeral i) = t.numeral (i+1) := Fin.ext (t.mul_one i)
  have iter (n : Nat) : f^[n] (t.numeral 1) = t.numeral (n+1) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,step]
  have ret : f^[s] (t.numeral 1) = t.numeral 1 := by
    rw [iter]
    exact Fin.ext (Nat.add_mod_left s 1)
  refine ⟨t.positive,_,t.op,t.left_distrib,t.numeral 1,ret,?_⟩
  intro eq
  apply ne
  change f (t.op (t.numeral 1) (f^[15] (t.numeral 1))) = t.numeral 1 at eq
  rw [iter,← t.numeral_val (t.op _ _),step] at eq
  have v : (t.mul 1 16 + 1) % s = 1 % s := congrArg Fin.val eq
  have lt := t.mul_lt 1 16
  by_cases small : t.mul 1 16 + 1 < s
  · rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (by omega : 1 < s)] at v
    omega
  · by_cases one : 1 < s
    · rw [show t.mul 1 16 + 1 = s by omega,Nat.mod_self,Nat.mod_eq_of_lt one] at v
      omega
    · omega

theorem toTables (law : OrbitLaw) (s : Nat) (t : FiniteTable s) : t.mul 1 16 = 0 := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨pos,A,op,ld,x,ret,bad⟩ := ofTable t ne
  exact bad (law A op ld x ⟨s,pos,ret⟩)

end Orbit

theorem orbit_iff : (∀ w, ¬ witnessed matrix w) ↔ OrbitLaw :=
  identity_iff.trans ⟨Orbit.ofTables,Orbit.toTables⟩

end Period32
