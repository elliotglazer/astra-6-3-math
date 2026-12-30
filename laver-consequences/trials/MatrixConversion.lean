import TermConversion
import LTF.GROWTH.Witness.ArBind

/-! Lift the term comparison through the bounded matrix. This is the
standard-syntax variant of Hu's GROWTH/Witness/ArCompile. Its induction
uses the given syntax tree in place of an internal substitution mask. -/
namespace LTF.GROWTH.LocalTrial.Trace.Tape
open A.Model
open B.FromTape
open B.FromTape.Witness
open B.FromTape.Witness.Walk
open B.FromTape.Witness.Paired (FormulaLink firstRoom secondRoom)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}

private def Matching (d f p : M) := Scope d f p ∧ FormulaLink (E NaturalValues) d f p

private theorem connective {d f g p q : M} (l : Matching d f p) (r : Matching d g q) :
    Matching d (Source.impS f g) (Source.impS p q) ∧
    Matching d (Source.andS f g) (Source.andS p q) := by
  constructor
  · refine ⟨l.1.imp r.1,(l.1.imp r.1).2.1,?_⟩
    intro C u v e
    obtain ⟨i,j,a,b,rfl,rfl,left,right⟩ :=
      (env.mp e).join (op := Source.impS) (.inl rfl)
    exact (l.2.2 _ _ _ (env.mpr left)).imp (r.2.2 _ _ _ (env.mpr right))
  · refine ⟨l.1.conj r.1,(l.1.conj r.1).2.1,?_⟩
    intro C u v e
    obtain ⟨i,j,a,b,rfl,rfl,left,right⟩ :=
      (env.mp e).join (op := Source.andS) (.inr rfl)
    exact (l.2.2 _ _ _ (env.mpr left)).conj (r.2.2 _ _ _ (env.mpr right))

private theorem leftTerm (a : A.Tm n) :
    NaturalValue (num n : M) (num n) (num n) (rawTerm (num n) a) (wire (term (n+2) (n+3) a)) :=
  termLink a (by rw [numeral (n+1),numeral n]; exact firstRoom _)

private theorem rightTerm (a : A.Tm n) :
    NaturalValue (num n : M) (S (num n)) (S (num n)) (rawTerm (S (num n)) a)
      (wire (term (n+2) (n+1+3) a)) := by
  have h := termLink (z := S (num n : M)) (j := n+2) (y := n+1) a
    (by rw [numeral (n+1),numeral n]; exact secondRoom _)
  rw [numeral n] at h
  exact h

omit [IsPA M] in
private theorem boundedValue {d f p : M} (h : Value d (S d) (S d) f p) :
    Bounded.Value d f p :=
  ⟨h.1,h.2.1,fun C s u e t r w fc _ _ ↦ h.atTerm.2 C s u e t r w fc⟩

private theorem matchMatrix (p : A.Bd n) :
    Matching (num n : M) (rawMatrix p) (wire (matrix p)) := by
  induction p with
  | @eq n a b =>
    have w := (leftTerm (M := M) a).1.atTerm
    have x := (rightTerm (M := M) b).1.atTerm
    rw [rawMatrix,matrix,twoFm,someCode,someCode,bothCode,bothCode,eqCode,
      num_add n 3,num_add (n+1) 3,numeral n]
    exact ⟨Scope.atom (R := Source.equal) (.inl rfl) w.1 x.1,
      atomWith (T := NaturalValues) (R := Source.equal) (.inl rfl) w x⟩
  | @lt n a b =>
    have w := (leftTerm (M := M) a).1.atTerm
    have x := (rightTerm (M := M) b).1.atTerm
    rw [rawMatrix,matrix,twoFm,someCode,someCode,bothCode,bothCode,memCode,
      num_add n 3,num_add (n+1) 3,numeral n]
    exact ⟨Scope.atom (R := Source.member) (.inr rfl) w.1 x.1,
      atomWith (T := NaturalValues) (R := Source.member) (.inr rfl) w x⟩
  | imp p q hp hq => exact (connective hp hq).1
  | conj p q hp hq => exact (connective hp hq).2
  | @bot n =>
    rw [rawMatrix,matrix,negCode,allCode,eqCode]
    refine ⟨Scope.bottom _,(Scope.bottom (num n : M)).2.1,?_⟩
    intro C s u e
    have r := env.mp e
    obtain ⟨rfl,rfl⟩ := r.bottom
    exact ⟨MatrixEnv.fromBottom r.context _ _,MatrixEnv.fromBottom r.context _ _⟩
  | @all n a p ih =>
    have w := (rightTerm (M := M) a).1
    rw [numeral n] at ih
    obtain ⟨sg,sq⟩ := ih.1.2.2 (S (num n)) (lt_irrefl _)
    rw [rawMatrix,matrix,someCode,bothCode,allCode,impCode,testCode,
      num_add (n+1) 3,num_add n 3,numeral n]
    exact ⟨ih.1.univ w.atTerm.1,Bounded.allRule (boundedValue w) ih.1.1 sg sq ih.2⟩
  | @ex n a p ih =>
    have w := (rightTerm (M := M) a).1
    rw [numeral n] at ih
    obtain ⟨sg,sq⟩ := ih.1.2.2 (S (num n)) (lt_irrefl _)
    rw [rawMatrix,matrix,someCode,bothCode,someCode,bothCode,testCode,
      num_add (n+1) 3,num_add n 3,numeral n]
    exact ⟨ih.1.exist w.atTerm.1,Bounded.exRule (boundedValue w) ih.1.1 sg sq ih.2⟩

theorem matrixLink (p : A.Bd n) :
    Restricted.Carry (num n : M) (rawMatrix p) (wire (matrix p)) := by
  have h := matchMatrix (M := M) p
  exact ⟨h.1.1,h.2⟩

#print axioms matrixLink
end LTF.GROWTH.LocalTrial.Trace.Tape
