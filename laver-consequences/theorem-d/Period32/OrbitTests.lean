import Period32.Extrema

/-! At a periodic point, testing against all short left-associated words
costs exactly as much as testing against the variable alone. -/
namespace Period32.Power
open Q5Bounds LDTerm
local notation "L" => LDTerm.numeral

namespace Initial
variable {a b t : LDTerm} {i n d : Nat}

private theorem noStep (e : Step a b) (i : Nat) : a ≠ L i ∧ b ≠ L i := by
  induction e generalizing i with
  | distribute a b c => cases i <;> simp [LDTerm.numeral]
  | left e c ih =>
    cases i with
    | zero => exact ⟨by simp [LDTerm.numeral],by simp [LDTerm.numeral]⟩
    | succ i => simp [LDTerm.numeral,(ih i).1,(ih i).2]
  | right a e ih =>
    have h := ih 0
    rw [LDTerm.numeral] at h
    cases i <;> simp [LDTerm.numeral,h.1,h.2]

theorem validNumeral : Valid t (L i) ↔ t = L i := by
  have keep {a b : LDTerm} (e : Expands a b) : a = L i ↔ b = L i := by
    induction e with
    | refl => exact Iff.rfl
    | tail _ step ih => exact ih.trans (iff_of_false (noStep step i).1 (noStep step i).2)
  constructor
  · intro h
    obtain ⟨w,a,b⟩ := (valid_iff ..).mp h
    exact (keep a).mpr ((keep b).mp rfl)
  · rintro rfl
    exact fun _ _ _ _ ↦ rfl

/-- One layer past the length cutoff. Only the first return can give a
spurious equation against a left comb. The orientation here puts L i last. -/
theorem nextLayer (live : Live n d) (pos : 0 < n) (fit : nodes t + i ≤ n+2)
    (eq : val d t = val d (L i)) (diff : t ≠ L i) :
    i = 0 ∧ t = app (comb (n+1)) gen ∧ ¬ Live (n+1) d := by
  by_cases z : i = 0
  · subst i
    exact ⟨rfl,(firstReturnTree live (by omega) diff).mp eq⟩
  by_cases small : i ≤ n
  · exact (diff (recognize live ((atDepth t).trans (by omega)) small eq)).elim
  have few : ∃ k ≤ 1, t = L k := by
    cases t with
    | gen => exact ⟨0,by decide,rfl⟩
    | app a b =>
      cases a <;> cases b <;> simp only [nodes] at fit
      · exact ⟨1,by decide,rfl⟩
      all_goals omega
  obtain ⟨k,lo,rfl⟩ := few
  have le : n+3 ≤ 2^d := by
    have p : 2 ≤ d := (by have := depthBound live; omega)
    have dbl : 2 * d ≤ 2^d := by
      clear live eq
      induction p with
      | refl => decide
      | @step d le ih => have := Nat.lt_two_pow_self (n:=d); rw [pow_succ]; omega
    have := depthBound live
    omega
  rw [value live (by omega),show val d (L i) = (i+1) % 2^d from numeral_eval ..] at eq
  rcases Nat.eq_or_lt_of_le (show i+1 ≤ 2^d by omega) with h|h
  · rw [h,Nat.mod_self] at eq; omega
  · rw [Nat.mod_eq_of_lt h] at eq; omega

theorem short (live : Live n d) (fit : nodes t + i ≤ n+1)
    (eq : val d t = val d (L i)) : t = L i := by
  by_cases h : i ≤ n
  · exact recognize live ((atDepth t).trans (by omega)) h eq
  have lt := space live
  have z : t = gen := by
    cases t with
    | gen => rfl
    | app a b => simp only [nodes] at fit; omega
  rw [z,live.gen,show val d (L i) = (i+1) % 2^d from numeral_eval ..] at eq
  rcases Nat.eq_or_lt_of_le (show i+1 ≤ 2^d by omega) with hi|hi
  · rw [hi,Nat.mod_self] at eq; omega
  · rw [Nat.mod_eq_of_lt hi] at eq; omega

end Initial

variable {X : Type} {op : X → X → X} {x : X} {n m : Nat}

/-- All equations with one left-associated side, through n+3 leaves in total. -/
def OrbitTest (op : X → X → X) (x : X) (n : Nat) :=
  ∀ (t : LDTerm) (i : Nat), leaves t + leaves (L i) ≤ n+3 →
    t.eval op x = (L i).eval op x → Valid t (L i)

/-- Recognize each of the first n+1 points by tree shape, allowing depth n+1. -/
def DepthTest (op : X → X → X) (x : X) (n : Nat) :=
  ∀ (t : LDTerm) (i : Nat), t.depth ≤ n+1 → i ≤ n →
    t.eval op x = (L i).eval op x → t = L i

variable (ld : LD op) (ret : ∃ j : Nat, 0 < j ∧ (fun y ↦ op y x)^[j] x = x)

include ld ret in
theorem orbitTest_iff (n : Nat) : OrbitTest op x n ↔ NoReturn op x n := by
  rw [cyclicReturns ld ret]
  constructor
  · intro h e
    exact invalid _ (h (app (comb n) gen) 0 (combCost n).le e)
  · intro h
    obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make ret
    obtain ⟨t,_⟩ := Orbit.restrict ld cyc
    obtain ⟨d,_,rfl⟩ := Cyclic.binary t
    have live : Live n d := fun z ↦
      h ((cycleEq ld cyc (app (comb n) gen) gen).mpr ((restore ..).mpr z))
    intro a i fit eq
    simp only [leaves,Initial.nodes_L] at fit
    exact Initial.validNumeral.mpr
      (Initial.short live (by omega) ((cycleEq ld cyc a (L i)).mp eq))

include ld ret in
theorem depthTest_iff (n : Nat) : DepthTest op x n ↔ NoReturn op x n := by
  rw [cyclicReturns ld ret]
  constructor
  · intro h e
    have := h (app (comb n) gen) 0 (by simp [depth,comb_depth]) (Nat.zero_le _) e
    cases this
  · intro h
    obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make ret
    obtain ⟨t,_⟩ := Orbit.restrict ld cyc
    obtain ⟨d,_,rfl⟩ := Cyclic.binary t
    have live : Live n d := fun z ↦
      h ((cycleEq ld cyc (app (comb n) gen) gen).mpr ((restore ..).mpr z))
    intro a i fit le eq
    exact Initial.recognize live fit le ((cycleEq ld cyc a (L i)).mp eq)

include ld ret in
/-- Even among all comparisons against left combs, the next false equality
is forced, when the preceding length was passed and n is positive. -/
theorem nextOrbitCollision (pos : 0 < n) (ok : OrbitTest op x n)
    {t : LDTerm} {i : Nat} (fit : leaves t + leaves (L i) ≤ n+4)
    (eq : t.eval op x = (L i).eval op x) (bad : ¬ Valid t (L i)) :
    i = 0 ∧ t = app (comb (n+1)) gen := by
  rw [orbitTest_iff ld ret,cyclicReturns ld ret] at ok
  obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make ret
  obtain ⟨a,_⟩ := Orbit.restrict ld cyc
  obtain ⟨d,_,rfl⟩ := Cyclic.binary a
  have live : Live n d := fun z ↦
    ok ((cycleEq ld cyc (app (comb n) gen) gen).mpr ((restore ..).mpr z))
  simp only [leaves,Initial.nodes_L] at fit
  have h := Initial.nextLayer live pos (by omega : nodes t + i ≤ n+2)
    ((cycleEq ld cyc t (L i)).mp eq) (fun e ↦ bad (Initial.validNumeral.mpr e))
  exact ⟨h.1,h.2.1⟩

/-- Both enlarged tasks can be required simultaneously at the same point. -/
def OrbitSize (n m : Nat) : Prop :=
  ∃ (f : Fin m → Fin m → Fin m) (z : Fin m), LD f ∧
    (∃ j : Nat, 0 < j ∧ (fun y ↦ f y z)^[j] z = z) ∧ OrbitTest f z n ∧ DepthTest f z n

theorem orbitSizes : OrbitSize n m ↔ ∃ d, Chain n d ∧ 2^d ≤ m := by
  rw [← returnSizes]
  constructor
  · rintro ⟨f,z,h,r,p,_⟩
    exact ⟨f,z,h,r,(orbitTest_iff h r n).mp p⟩
  · rintro ⟨f,z,h,r,p⟩
    exact ⟨f,z,h,r,(orbitTest_iff h r n).mpr p,(depthTest_iff h r n).mpr p⟩

include ld ret in
theorem rightTest (ok : OrbitTest op x n) {t : LDTerm} (fit : t.depth ≤ n) :
    t.eval op x = (comb n).eval op x ↔ Valid t (comb n) := by
  rw [orbitTest_iff ld ret,cyclicReturns ld ret] at ok
  obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make ret
  obtain ⟨a,_⟩ := Orbit.restrict ld cyc
  obtain ⟨d,_,rfl⟩ := Cyclic.binary a
  have live : Live n d := fun z ↦
    ok ((cycleEq ld cyc (app (comb n) gen) gen).mpr ((restore ..).mpr z))
  rw [cycleEq ld cyc,Initial.rightClass fit]
  exact (Initial.ceiling live fit).2

end Period32.Power
