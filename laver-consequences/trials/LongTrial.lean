import Exclusion

/-! An interval of simultaneous trials in a single PA model. The model need not
satisfy LT. All uses of LT below concern the external natural numbers. -/
namespace LTF.GROWTH.LocalTrial
open LTF.A.Model
open Small Scale
open Laver.Arith (PA BForm)
variable {M : Type} [Ops M] [IsPA M] {k H t : M}

def Infinite (k : M) := ∀ n : Nat, lt (num n) k


/-- The first failure of an internal predicate containing the standard cut,
if it exists, has a nonstandard predecessor. -/
theorem spill (infinite : Infinite k) {P : M → Prop} (dp : Definable P)
    (std : ∀ n, P (num n)) : ∃ i, Infinite i ∧ P i := by
  by_cases ok : P k
  · exact ⟨k,infinite,ok⟩
  obtain ⟨i,no,least⟩ := E.Coded.PAQuery.least_hit (P := fun x ↦ ¬ P x) (by definable) ok
  rcases zero_or_succ i with e|⟨j,e⟩
  · exact (no (e.symm ▸ std 0)).elim
  subst i
  refine ⟨j,?_,Classical.byContradiction (least j (lt_succ_self _))⟩
  intro n
  apply Classical.byContradiction
  intro hn
  have b := succMono (le_of_not_lt hn)
  have ltj : lt (S j) (num (n+1+1)) := by rw [numeral,numeral]; exact lt_succ.mpr b
  obtain ⟨u,_,e⟩ := lt_num_iff.mp ltj
  exact no (e.symm ▸ std u)

/-- The same finite path controls all lengths through H. The bound U may
overestimate the last entry, which is important for the standard tests. -/
def Budgeted (k H : M) :=
  ∃ u y, Trail Next (tip (reserve H H)) (num 0) y ∧ le y u ∧
    le (cutoff (width u (cost H)) u) k

omit [IsPA M] in
theorem budgeted_def (k : M) : Definable (Budgeted k) := by
  have d := nextDef (M := M)
  unfold Budgeted Trail E.Coded.PAQuery.Digit tip reserve whereAt day
    cutoff width cost delta le S
  definable

theorem standard_budget (ltables : Laver.LT) (large : Infinite k) (n : Nat) :
    Budgeted k (num n) := by
  obtain ⟨u,a⟩ := seed ltables (depth n n)
  obtain ⟨f,d,hf⟩ := start (M := M) a
  rw [depth_eq] at d hf
  have path := Trail.trace (n := tip (reserve (num n) (num n))) nextDef d.graph d.step
  rw [d.zero] at path
  refine ⟨_,_,path,hf,le_of_lt ?_⟩
  have h := large (bound n (u (depth n n)))
  unfold bound budget at h
  unfold cutoff width cost delta
  simpa only [numeral,num_add,num_mul,num_pow] using h

def Covers (k t H : M) :=
  ∀ l, lt (num 0) l → le l H → ∃ η : Fin 33 → M,
    Trial.Realizes η l ∧ η 27 = H ∧ (∀ x, le x k → Trial.Fits η x) ∧ lt (η 26) t

theorem Budgeted.covers (b : Budgeted k H) (big : lt (num 5) H) (ht : Hit k t) :
    Covers k t H := by
  obtain ⟨u,y,path,uy,hk⟩ := b
  obtain ⟨f,g,z,e,steps⟩ := path.stream
  have d : Ladder (tip (reserve H H)) f := ⟨g,z,steps⟩
  intro l pos len
  have short : le (tip (reserve H l)) (tip (reserve H H)) :=
    succMono (succMono (succMono (whereMono H (dayLe len))))
  have a : Ladder (tip (reserve H l)) f :=
    ⟨g,z,fun i h ↦ steps i (lt_of_lt_of_le h short)⟩
  let b := f (S (S (reserve H l)))
  let W := width u (cost H)
  have low : le b u := le_trans
    (d.mono (le_trans (le_of_lt (lt_succ_self _)) short)) (e.symm ▸ uy)
  have wb : le b W := le_trans low (le_trans (le_add_right _ _) (le_add_left _ _))
  have wd : le (cost H) W := le_trans (le_add_left _ _) (le_add_left _ _)
  have smaller : le (cutoff W b) (cutoff W u) :=
    succMono (succMono (mul_le_mul_left low _))
  exact room (Small.build pos big len a) (a.before.pos (zero_lt_succ _))
    (le_add_right ..) wb wd (le_trans smaller hk) ht

theorem long_trials (ltables : Laver.LT) (large : Infinite k) (ht : Hit k t) :
    ∃ H, Infinite H ∧ Covers k t H := by
  obtain ⟨h,i,b⟩ := spill large (budgeted_def k) (standard_budget ltables large)
  exact ⟨h,i,b.covers (i 5) ht⟩

#print axioms spill
#print axioms long_trials
end LTF.GROWTH.LocalTrial
