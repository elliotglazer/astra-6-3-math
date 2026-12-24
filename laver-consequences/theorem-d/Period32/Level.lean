import Period32.Boundary

/-! Exact thresholds for distinguishing the 2^h ways of extending x*x
by h single leaves. A single pair with different right heights suffices. -/
namespace Period32.Power.Spine
open Q5Bounds LDTerm FiniteTable

/-- Attach h leaves on the left. -/
def allLeft : Nat → List Bool
  | 0 => []
  | h+1 => true :: allLeft h

/-- First attach two on the right, then k on the left. -/
def twoRight : Nat → List Bool
  | 0 => [false,false]
  | k+1 => true :: twoRight k

theorem leftLength (h : Nat) : (allLeft h).length = h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [allLeft,List.length_cons,ih]

theorem rightLength (k : Nat) : (twoRight k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [twoRight,List.length_cons,ih]

theorem distinct (k : Nat) : allLeft (k+2) ≠ twoRight k := by
  induction k with
  | zero => simp [allLeft,twoRight]
  | succ k ih => rw [show k+1+2 = k+2+1 by omega,allLeft,twoRight]; simpa using ih

/-- The two special words are inequivalent even without any table hypothesis. -/
theorem invalidPair (k : Nat) :
    ¬ Valid (word (allLeft (k+2))) (word (twoRight k)) := by
  let op : Nat → Nat → Nat := fun _ b ↦ b+1
  have diff (i : Nat) :
      (word (allLeft (i+2))).eval op 0 ≠ (word (twoRight i)).eval op 0 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show i+1+2 = i+2+1 by omega,allLeft,twoRight]
      exact fun h ↦ ih (Nat.succ.inj h)
  exact fun h ↦ diff k (h Nat op (fun _ _ _ ↦ rfl) 0)

variable {n d k : Nat}

/-- When u_(k+2) vanishes, both special words of length k+2 vanish. -/
theorem deadPair (dead : ¬ Live (k+2) d) :
    val d (word (allLeft (k+2))) = 0 ∧ val d (word (twoRight k)) = 0 := by
  induction k generalizing d with
  | zero =>
    have cut : d ≤ 2 := by
      by_contra! high
      have nz : Live 2 3 := by unfold Live val tableEval; decide +kernel
      exact dead (persists (Nat.succ_le_of_lt high) nz)
    have small : val 2 (word (allLeft 2)) = 0 ∧ val 2 (word (twoRight 0)) = 0 := by
      unfold val tableEval
      decide +kernel
    have proj (t : LDTerm) (h : val 2 t = 0) : val d t = 0 := by
      rw [← show val 2 t % 2^d = val d t from tableEval_project tables cut _,h,Nat.zero_mod]
    exact ⟨proj _ small.1,proj _ small.2⟩
  | succ k ih =>
    obtain ⟨e,le,h⟩ := period_is_power_two tables d 1 _ (period_spec d 1)
    have prev : ¬ Live (k+2) e := fun ok ↦ dead ((not_congr (peel h (k+2))).mpr ok)
    obtain ⟨a,b⟩ := ih prev
    have lift (u : List Bool) (z : val e (word u) = 0) : val d (word (true::u)) = 0 := by
      change (tables d).mul (1 % 2^d) (val d (word u)) = 0
      rw [mul_mod_left,(tables d).firstZero_iff_mod (period_spec d 1),h,
        show val d (word u) % 2^e = val e (word u) from tableEval_project tables le _]
      exact z
    rw [show k+1+2 = k+2+1 by omega,allLeft,twoRight]
    exact ⟨lift _ a,lift _ b⟩

def Separate {X : Type} (op : X → X → X) (x : X) (h : Nat) :=
  ∀ u v : List Bool, u.length = h → v.length = h →
    (word u).eval op x = (word v).eval op x → u = v

variable {X : Type} {op : X → X → X} {x : X}
variable (ld : LD op) (ret : ∃ j : Nat, 0 < j ∧ (fun y ↦ op y x)^[j] x = x)

include ld ret in
theorem separate_iff (k : Nat) : Separate op x (k+2) ↔ NoReturn op x (k+2) := by
  rw [cyclicReturns ld ret]
  obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make ret
  obtain ⟨a,_⟩ := Orbit.restrict ld cyc
  obtain ⟨d,_,rfl⟩ := Cyclic.binary a
  change Separate op (c 1) (k+2) ↔
    (app (comb (k+2)) gen).eval op (c 1) ≠ gen.eval op (c 1)
  rw [Ne,cycleEq ld cyc,restore]
  constructor
  · intro h
    by_contra dead
    have fail : ¬ Live (k+2) d := fun ok ↦ ok dead
    obtain ⟨l,r⟩ := deadPair fail
    exact distinct k (h _ _ (leftLength _) (rightLength _)
      ((cycleEq ld cyc _ _).mpr (l.trans r.symm)))
  · intro live u v hu hv eq
    exact levelInjective (d:=d) live hu hv ((cycleEq ld cyc _ _).mp eq)

include ld ret in
theorem singlePair (k : Nat) :
    Separate op x (k+2) ↔
    (word (allLeft (k+2))).eval op x ≠ (word (twoRight k)).eval op x := by
  refine ⟨fun h e ↦ distinct k (h _ _ (leftLength _) (rightLength _) e),?_⟩
  rw [separate_iff ld ret,cyclicReturns ld ret]
  obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make ret
  obtain ⟨a,_⟩ := Orbit.restrict ld cyc
  obtain ⟨d,_,rfl⟩ := Cyclic.binary a
  intro ne eq
  have z := (restore d _).mp ((cycleEq ld cyc (app (comb (k+2)) gen) gen).mp eq)
  obtain ⟨l,r⟩ := deadPair (k:=k) (d:=d) (fun h ↦ h z)
  exact ne ((cycleEq ld cyc _ _).mpr (l.trans r.symm))

def LevelSize (h m : Nat) :=
  ∃ (f : Fin m → Fin m → Fin m) (z : Fin m), LD f ∧
    (∃ j : Nat, 0 < j ∧ (fun y ↦ f y z)^[j] z = z) ∧ Separate f z h

theorem sizes {m : Nat} : LevelSize (k+2) m ↔ ∃ d, Chain (k+2) d ∧ 2^d ≤ m := by
  rw [← returnSizes]
  constructor
  · rintro ⟨f,z,h,r,p⟩
    exact ⟨f,z,h,r,(separate_iff h r k).mp p⟩
  · rintro ⟨f,z,h,r,p⟩
    exact ⟨f,z,h,r,(separate_iff h r k).mpr p⟩

theorem allLevels : (∀ k, ∃ m, LevelSize (k+2) m) ↔ Unbounded := by
  constructor
  · intro h k
    obtain ⟨m,level⟩ := h k
    obtain ⟨d,p,_⟩ := sizes.mp level
    have live := (p.live_iff d).mpr le_rfl
    obtain ⟨e,_,eq⟩ := period_is_power_two tables d 1 _ (period_spec d 1)
    have earlier : Live (k+1) e := (not_congr (peel eq (k+1))).mp live
    exact ⟨d,eq.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by
      have := depthBound earlier; omega)⟩
  · intro h k
    exact ⟨_,sizes.mpr ⟨_,iterates h _,le_rfl⟩⟩

end Period32.Power.Spine
