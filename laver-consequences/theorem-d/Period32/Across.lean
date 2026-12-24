import Period32.Ties

/-! To separate every length through h+2 it suffices to compare a single
prescribed pair for each of the 2^h words of length h. -/
namespace Period32.Power.Spine
open Q5Bounds LDTerm

/-- For a shorter word ending in L, the only possible partner one level
up. The argument omits that final L. Lists are outermost first. -/
def partner : List Bool → List Bool
  | [] => [false,false]
  | false :: p => false :: false :: true :: p
  | true :: p => true :: partner p

theorem partner_length (p : List Bool) : (partner p).length = p.length+2 := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases b
    · rfl
    · exact congrArg Nat.succ ih

theorem partner_left (k : Nat) : partner (allLeft k) = twoRight k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (List.cons true) ih

theorem TieShape.unique {u v : List Bool} (h : TieShape u v) :
    ∃ p, u = partner p ∧ v = true :: p := by
  induction h with
  | rights => exact ⟨[],rfl,rfl⟩
  | exchange p => exact ⟨false :: p,rfl,rfl⟩
  | left _ ih =>
    obtain ⟨p,rfl,rfl⟩ := ih
    exact ⟨true :: p,rfl,rfl⟩

variable {X : Type} {op : X → X → X} {x : X} {k d : Nat}

def Through (op : X → X → X) (x : X) (h : Nat) :=
  ∀ u v : List Bool, u.length ≤ h → v.length ≤ h →
    (word u).eval op x = (word v).eval op x → u = v

def Adjacent (op : X → X → X) (x : X) (h : Nat) :=
  ∀ u v : List Bool, u.length = h → v.length + 1 = h →
    (word u).eval op x ≠ (word v).eval op x

def Pairs (op : X → X → X) (x : X) (k : Nat) :=
  ∀ p : List Bool, p.length = k →
    (word (partner p)).eval op x ≠ (word (true :: p)).eval op x

theorem Through.adjacent (h : Through op x (k+2)) : Adjacent op x (k+2) := by
  intro u v hu hv eq
  have := h u v hu.le (by omega) eq
  subst u
  omega

theorem Adjacent.pairs (h : Adjacent op x (k+2)) : Pairs op x k := by
  intro p len
  exact h _ _ (by rw [partner_length,len]) (by rw [List.length_cons,len])

private theorem allLeft_eq (k : Nat) : word (allLeft k) = comb (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (app gen) ih

/-- The pair with a shorter all-left word already forces survival. -/
private theorem survives (h : ∀ p : List Bool, p.length = k →
    val d (word (partner p)) ≠ val d (word (true :: p))) : Live (k+2) d := by
  by_contra dead
  have ne := h (allLeft k) (leftLength k)
  rw [partner_left,← allLeft,allLeft_eq] at ne
  exact ne ((deadPair dead).2.trans (Classical.byContradiction dead).symm)

theorem through_of_pairs (ld : LD op)
    (ret : ∃ j : Nat, 0 < j ∧ (fun y ↦ op y x)^[j] x = x)
    (pairs : Pairs op x k) : Through op x (k+2) := by
  obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make ret
  obtain ⟨a,_⟩ := Orbit.restrict ld cyc
  obtain ⟨d,_,rfl⟩ := Cyclic.binary a
  have tests (p : List Bool) (len : p.length = k) :
      val d (word (partner p)) ≠ val d (word (true::p)) :=
    fun e ↦ pairs p len ((cycleEq ld cyc _ _).mpr e)
  have live := survives tests
  have diff (u v : List Bool) (hu : u.length ≤ k+2) (lt : v.length < u.length)
      (e : val d (word u) = val d (word v)) : False := by
    obtain ⟨len,h⟩ := tieShape live hu lt e
    obtain ⟨p,rfl,rfl⟩ := h.unique
    rw [partner_length] at len
    exact tests p (by omega) e
  intro u v hu hv eq
  have e : val d (word u) = val d (word v) := (cycleEq ld cyc _ _).mp eq
  rcases Nat.lt_trichotomy u.length v.length with lt|same|gt
  · exact (diff v u hv lt e.symm).elim
  · have small : Live u.length d := live.protect ((comb_depth _).le.trans hu)
    exact levelInjective small rfl same.symm e
  · exact (diff u v hu gt e).elim

theorem through_iff_pairs (ld : LD op)
    (ret : ∃ j : Nat, 0 < j ∧ (fun y ↦ op y x)^[j] x = x) :
    Through op x (k+2) ↔ Pairs op x k :=
  ⟨fun h ↦ h.adjacent.pairs,through_of_pairs ld ret⟩

theorem through_iff_adjacent (ld : LD op)
    (ret : ∃ j : Nat, 0 < j ∧ (fun y ↦ op y x)^[j] x = x) :
    Through op x (k+2) ↔ Adjacent op x (k+2) :=
  ⟨Through.adjacent,fun h ↦ through_of_pairs ld ret h.pairs⟩

end Period32.Power.Spine
