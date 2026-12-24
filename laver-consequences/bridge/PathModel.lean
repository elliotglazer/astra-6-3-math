import Route
import ColorPath

/-! Standard meaning of the impredicative reachability relation. -/
namespace Consequences.Route
open ZOmega FiniteTypes.Lev
open FiniteTypes (Ctx VN)
open TraceFormula Bar ColorBar

def pair (i p : Nat) := (i+p)^2+i

private theorem below {i p j q} (lt : i+p < j+q) : pair i p < pair j q := by
  have t := Nat.mul_le_mul lt lt
  rw [Nat.succ_mul,Nat.mul_succ] at t
  unfold pair
  rw [Nat.pow_two,Nat.pow_two]
  omega

theorem unique {i p j q} (eq : pair i p = pair j q) : i = j ∧ p = q := by
  rcases Nat.lt_trichotomy (i+p) (j+q) with lt|same|gt
  · exact False.elim ((Nat.ne_of_lt (below lt)) eq)
  · unfold pair at eq
    rw [same] at eq
    omega
  exact False.elim ((Nat.ne_of_lt (below gt)) eq.symm)

noncomputable def child (F : Nat → Prop) (p : Nat) : Nat := by
  classical
  exact if F (2*p) then 2*p+1 else 2*p

noncomputable def walk (F : Nat → Prop) : Nat → Nat
  | 0 => 1
  | k+1 => child F (walk F k)

theorem walk_path (F) : Path (walk F) := by
  refine ⟨rfl,fun k ↦ ?_⟩
  rw [walk,child]
  split
  · exact ⟨1,by decide,rfl⟩
  exact ⟨0,by decide,rfl⟩

variable {g : Ctx}

theorem state_iff (e : S.Env g) (Z : SetVar g) (i p : VN g) :
    S.sat (state Z i p) e ↔ (e Z : Nat → Prop) (pair (e i) (e p)) := by
  change (∃ c : Nat, c = pair (e i) (e p) ∧ (e Z : Nat → Prop) c) ↔ _
  exact ⟨fun ⟨_,eq,h⟩ ↦ eq ▸ h,fun h ↦ ⟨_,rfl,h⟩⟩

theorem missing_iff (e : S.Env g) (Z : SetVar g) :
    S.sat (missing Z).neg e ↔ (e Z : Nat → Prop) (pair 0 1) := by
  simp only [missing,Model.sat,state_iff]
  change (¬∃ i p : Nat, i = 0 ∧ p = 1 ∧ ¬(e Z : Nat → Prop) (pair i p)) ↔ _
  simp

def Closed (F Z : Nat → Prop) :=
  ∀ i p : Nat, Z (pair i p) → Z (pair (i+1) (child F p))

theorem broken_iff (e : S.Env g) (F Z : SetVar g) :
    S.sat (broken F Z).neg e ↔ Closed (e F) (e Z) := by
  simp only [broken,fail,Model.sat,state_iff,ColorBar.either_iff]
  have spec (f z : Nat → Prop) :
      (¬∃ i j p l r : Nat, j = i+1 ∧ (l = 2*p ∧ r = l+1) ∧ z (pair i p) ∧
        ((¬f l ∧ ¬z (pair j l)) ∨ (f l ∧ ¬z (pair j r)))) ↔ Closed f z := by
    constructor
    · intro ok i p h
      apply Classical.byContradiction
      intro no
      refine ok ⟨i,i+1,p,2*p,2*p+1,rfl,⟨rfl,rfl⟩,h,?_⟩
      unfold child at no
      split at no
      · exact .inr ⟨by assumption,no⟩
      exact .inl ⟨by assumption,no⟩
    rintro cl ⟨i,_,p,_,_,rfl,⟨rfl,rfl⟩,h,fail⟩
    have := cl i p h
    unfold child at this
    split at this <;> grind
  exact spec (e F) (e Z)

theorem reachable (F : Nat → Prop) (i p : Nat) :
    (¬∃ Z : Nat → Prop, Z (pair 0 1) ∧ Closed F Z ∧ ¬Z (pair i p)) ↔ p = walk F i := by
  constructor
  · intro no
    let graph (z : Nat) := ∃ k, pair k (walk F k) = z
    have cl : Closed F graph := by
      rintro j q ⟨k,e⟩
      obtain ⟨rfl,rfl⟩ := unique e
      exact ⟨k+1,rfl⟩
    have yes : graph (pair i p) :=
      Classical.byContradiction fun f ↦ no ⟨graph,⟨0,rfl⟩,cl,f⟩
    obtain ⟨k,eq⟩ := yes
    obtain ⟨rfl,rfl⟩ := unique eq
    rfl
  rintro rfl ⟨Z,a,b,no⟩
  apply no
  clear no
  induction i with
  | zero => exact a
  | succ i ih => exact b _ _ ih

theorem reach_iff (e : S.Env g) (F : SetVar g) (i p : VN g) :
    S.sat (reach F i p) e ↔ (e p : Nat) = walk (e F) (e i) := by
  unfold reach counter
  rw [Model.sat,Model.sat]
  have conj (a b : Form (pwr n::g)) (v : S.Env (pwr n::g)) :
      S.sat (.conj a b) v ↔ S.sat a v ∧ S.sat b v := Iff.rfl
  have negState (Z : SetVar (pwr n::g)) (a b : VN (pwr n::g)) (v : S.Env (pwr n::g)) :
      S.sat (state Z a b).neg v ↔ ¬(v Z : Nat → Prop) (pair (v a) (v b)) :=
    not_congr (state_iff v Z a b)
  simp only [conj,missing_iff,broken_iff,negState]
  exact reachable (e F) (e i) (e p)

theorem selector {p : Nat → Nat} (h : Path p) : ∃ F, walk F = p := by
  let F (x : Nat) := ∃ k, x = 2*p k ∧ p (k+1) = 2*p k+1
  have mono (i j : Nat) (lt : i < j) : p i < p j :=
    Nat.lt_of_lt_of_le (level h i).2
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) lt) (level h j).1)
  refine ⟨F,?_⟩
  funext k
  induction k with
  | zero => exact h.1.symm
  | succ k ih =>
    rw [walk,ih,child]
    split
    · next u =>
      obtain ⟨j,e,t⟩ := u
      have eq : k = j := by
        rcases Nat.lt_trichotomy k j with a|a|a
        · have := mono _ _ a; omega
        · exact a
        have := mono _ _ a; omega
      exact eq.symm ▸ t.symm
    next u =>
      obtain ⟨b,hb,e⟩ := h.2 k
      have : p (k+1) ≠ 2*p k+1 := fun eq ↦ u ⟨_,rfl,eq⟩
      omega

theorem paths_iff :
    S.sat (paths D) S.empty ↔ ∀ r p, Path p → ∃ k, covered r (p k) (p k) := by
  simp only [paths,Model.sat_all,hits,hitAt,Model.sat,reach_iff,readD]
  change (∀ r (F : Nat → Prop), ∃ k, ¬∃ z, z = walk F k ∧ ¬covered r z z) ↔ _
  simp only [exists_eq_left,Classical.not_not]
  constructor
  · intro h r p hp
    obtain ⟨F,rfl⟩ := selector hp
    exact h r F
  exact fun h r F ↦ h r _ (walk_path F)

#print axioms reach_iff
#print axioms selector
#print axioms paths_iff

end Consequences.Route
