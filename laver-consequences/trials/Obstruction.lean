import LongTrial

/-! The same input defeats an entire interval. This strengthens the obstruction
to independence without assuming a uniform choice of length. -/
namespace LTF.GROWTH.LocalTrial
open LTF.A.Model
open Laver.Arith (PA BForm)
variable {M : Type} [Ops M] [IsPA M] {p : BForm 2} {c : Nat}

theorem infinite_of_missing {a : M} (h : ∀ i, a ≠ num i) : Infinite a := by
  intro n
  apply Classical.byContradiction
  intro e
  have b : lt a (num (n+1)) := by rw [numeral]; exact lt_succ.mpr (le_of_not_lt e)
  obtain ⟨i,_,r⟩ := lt_num_iff.mp b
  exact h i r

def Block (p : BForm 2) (x k t H : M) :=
  Infinite x ∧ Infinite k ∧ Infinite H ∧ le x k ∧ Least k t ∧ Covers k t H ∧
    ¬ ∃ y, lt (S y) t ∧ result p x y

/-- Every countermodel already contains the obstruction. No elementary extension is used. -/
theorem block_of_failure (ltables : Laver.LT) (truth : ∀ i, c ≤ i → TrueAt p i)
    (failure : ¬ sat (M := M) Fin.elim0 (comparison c p)) :
    ∃ x k t H : M, Block p x k t H := by
  rw [least_iff] at failure
  obtain ⟨k,bad⟩ := Classical.not_forall.mp failure
  obtain ⟨low,bad⟩ := Classical.not_imp.mp bad
  obtain ⟨t,bad⟩ := Classical.not_forall.mp bad
  obtain ⟨q,bad⟩ := Classical.not_imp.mp bad
  obtain ⟨x,bad⟩ := Classical.not_forall.mp bad
  obtain ⟨hx,no⟩ := Classical.not_imp.mp bad
  have large : Infinite k := by
    apply infinite_of_missing
    rintro i rfl
    have ci : c ≤ i := by
      rcases low with a|a
      · exact Nat.le_of_lt (num_lt.mp a)
      · exact Nat.le_of_eq (num_inj.mp a)
    obtain ⟨s,pos,h⟩ := ltables i
    exact no (initial (truth i ci) pos h q.1 hx)
  have high : Infinite x := by
    apply infinite_of_missing
    rintro i rfl
    obtain ⟨s,pos,h⟩ := ltables (max c i)
    obtain ⟨y,_,v⟩ := truth (max c i) (Nat.le_max_left ..) s pos h i (Nat.le_max_right ..)
    exact no ⟨num y,by rw [← numeral]; exact lt_trans (large _) (Hit.above q.1),result_num v⟩
  obtain ⟨H,inf,full⟩ := long_trials ltables large q.1
  exact ⟨x,k,t,H,high,large,inf,hx,q,full,no⟩

/-- Even the single canonical Henkin countermodel suffices. -/
theorem obstruction (ltables : Laver.LT) (truth : ∀ i, c ≤ i → TrueAt p i)
    (h : ¬ PA (comparison c p)) :
    ∃ x k t H : Henkin.Domain (comparison c p), Block p x k t H := by
  letI := Henkin.isPA h
  exact block_of_failure ltables truth (Henkin.falsifies h)

/-- At each length the trial covers all inputs through k and defeats the same x. -/
theorem Block.defeat {x k t H : M} (b : Block p x k t H) {l : M}
    (pos : lt (num 0) l) (short : le l H) :
    ∃ η : Fin 33 → M, Trial.Realizes η l ∧ η 27 = H ∧ lt (η 26) t ∧
      (∀ u, le u k → Trial.Fits η u) ∧ ¬ ∃ y, lt y (η 26) ∧ result p x y := by
  obtain ⟨_,_,_,_,_,trials,bad⟩ := b
  obtain ⟨η,ok,height,fit,e⟩ := trials l pos short
  refine ⟨η,ok,height,e,fit,?_⟩
  rintro ⟨y,hy,v⟩
  exact bad ⟨y,lt_of_le_of_lt (succ_le_of_lt hy) e,v⟩

/-- Test only square trials (length = height) on nonstandard inputs. -/
def SquareTest (p : BForm 2) :=
  ∀ (A : Type) [Ops A] [IsPA A] (x H : A), Infinite x → Infinite H →
    ∀ η : Fin 33 → A, Trial.Realizes η H → η 27 = H → Trial.Fits η x →
      ∃ y, lt y (η 26) ∧ result p x y

theorem square_exclusion (ltables : Laver.LT) (truth : ∀ i, c ≤ i → TrueAt p i)
    (test : SquareTest p) : PA (comparison c p) := by
  apply Classical.byContradiction
  intro h
  letI := Henkin.isPA h
  obtain ⟨x,k,t,H,b⟩ := obstruction ltables truth h
  obtain ⟨η,ok,height,_,fit,no⟩ := b.defeat (b.2.2.1 0) (le_refl H)
  exact no (test _ x H b.1 b.2.2.1 η ok height (fit x b.2.2.2.1))

/-- The good length can depend on the model, input and height. -/
def Adaptive (p : BForm 2) :=
  ∀ (A : Type) [Ops A] [IsPA A] (x H : A), Infinite x → Infinite H →
    ∃ l, lt (num 0) l ∧ le l H ∧
      ∀ η : Fin 33 → A, Trial.Realizes η l → η 27 = H → Trial.Fits η x →
        ∃ y, lt y (η 26) ∧ result p x y

theorem adaptive_exclusion (ltables : Laver.LT) (truth : ∀ i, c ≤ i → TrueAt p i)
    (test : Adaptive p) : PA (comparison c p) := by
  apply Classical.byContradiction
  intro h
  letI := Henkin.isPA h
  obtain ⟨x,k,t,H,b⟩ := obstruction ltables truth h
  obtain ⟨l,pos,leH,pay⟩ := test _ x H b.1 b.2.2.1
  obtain ⟨η,ok,height,_,fit,no⟩ := b.defeat pos leH
  exact no (pay η ok height (fit x b.2.2.2.1))

#print axioms obstruction
#print axioms Block.defeat
#print axioms square_exclusion
#print axioms adaptive_exclusion
end LTF.GROWTH.LocalTrial
