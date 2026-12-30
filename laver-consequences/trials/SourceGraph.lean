import SourceSyntax
import LTF.Transfer.Language.Emit
import LTF.Transfer.Language.Unique

/-! Specialize Hu's proofs in LTF.Transfer.Language.Emit and Translate to the
explicit output of each row. This retains the sentence needed by the checker. -/
namespace LTF.GROWTH.LocalTrial.Trace.Tape
open LTF.A.Model
open LTF.B.FromTape
open LTF.B.FromTape.Translate
open LTF.B.FromTape.Translate.Language

variable {M : Type} [Ops M] [IsPA M] {n : Nat}

private theorem higher {h z : M} (l : ¬ lt z h) : ¬ lt (S z) h :=
  fun a ↦ l (lt_trans (lt_succ_self _) a)

private theorem termRow (a : A.Tm n) (z : M) (l : ¬ lt z (num n)) :
    Sequence.Prov Gate (H.pack 0 [num n, num a.code, z, rawTerm z a]) := by
  induction a generalizing z <;> simp only [A.Tm.code, num_pair, rawTerm]
  case var i =>
    refine Sequence.emit gateMono (.inl ⟨_,_,_,_,rfl,l,
      .inl ⟨num i.val,num (n - (i.val+1)),rfl,?_,rfl⟩⟩)
    rw [← num_add, ← numeral]
    exact congrArg (num (M := M)) (show i.val + (n - (i.val+1)) + 1 = n by omega)
  case zero =>
    exact Sequence.emit gateMono (.inl ⟨_,_,_,_,rfl,l,.inr (.inl ⟨rfl,rfl⟩)⟩)
  case succ t ih =>
    exact Sequence.emitOne gateMono (ih _ (higher l))
      (.inl ⟨_,_,_,_,rfl,l,.inr (.inr (.inl ⟨_,_,rfl,rfl,rfl⟩))⟩)
  case add x y a b =>
    exact Sequence.emitTwo gateMono (a _ (higher l)) (b _ (higher (higher l)))
      (.inl ⟨_,_,_,_,rfl,l,.inr (.inr (.inr
        ⟨_,_,_,_,.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩))⟩)
  case mul x y a b =>
    exact Sequence.emitTwo gateMono (a _ (higher l)) (b _ (higher (higher l)))
      (.inl ⟨_,_,_,_,rfl,l,.inr (.inr (.inr
        ⟨_,_,_,_,.inl rfl,.inr rfl,.inr (.inl ⟨rfl,rfl⟩)⟩))⟩)
  case pow x y a b =>
    exact Sequence.emitTwo gateMono (a _ (higher l)) (b _ (higher (higher l)))
      (.inl ⟨_,_,_,_,rfl,l,.inr (.inr (.inr
        ⟨_,_,_,_,.inl rfl,.inr rfl,.inr (.inr ⟨rfl,rfl⟩)⟩))⟩)

private theorem matrixRow (p : A.Bd n) : Answer (num n : M) (num p.code) (rawMatrix p) := by
  induction p <;> simp only [A.Bd.code, num_pair, rawMatrix]
  case bot =>
    exact Sequence.emit gateMono (.inr (.inl ⟨_,_,_,rfl,.inl ⟨rfl,rfl⟩⟩))
  case eq x y =>
    exact Sequence.emitTwo gateMono (termRow x _ (lt_irrefl _))
      (termRow y _ (higher (lt_irrefl _)))
      (.inr (.inl ⟨_,_,_,rfl,.inr ⟨_,_,_,_,
        .inl ⟨.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩⟩⟩))
  case lt x y =>
    exact Sequence.emitTwo gateMono (termRow x _ (lt_irrefl _))
      (termRow y _ (higher (lt_irrefl _)))
      (.inr (.inl ⟨_,_,_,rfl,.inr ⟨_,_,_,_,
        .inl ⟨.inl rfl,.inr rfl,.inr ⟨rfl,rfl⟩⟩⟩⟩))
  case imp x y a b =>
    exact Sequence.emitTwo gateMono a b
      (.inr (.inl ⟨_,_,_,rfl,.inr ⟨_,_,_,_,
        .inr (.inl ⟨.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩)⟩⟩))
  case conj x y a b =>
    exact Sequence.emitTwo gateMono a b
      (.inr (.inl ⟨_,_,_,rfl,.inr ⟨_,_,_,_,
        .inr (.inl ⟨.inl rfl,.inr rfl,.inr ⟨rfl,rfl⟩⟩)⟩⟩))
  case all x y b =>
    rw [numeral] at b
    exact Sequence.emitTwo gateMono (termRow x _ (higher (lt_irrefl _))) b
      (.inr (.inl ⟨_,_,_,rfl,.inr ⟨_,_,_,_,
        .inr (.inr ⟨.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩)⟩⟩))
  case ex x y b =>
    rw [numeral] at b
    exact Sequence.emitTwo gateMono (termRow x _ (higher (lt_irrefl _))) b
      (.inr (.inl ⟨_,_,_,rfl,.inr ⟨_,_,_,_,
        .inr (.inr ⟨.inl rfl,.inr rfl,.inr ⟨rfl,rfl⟩⟩)⟩⟩))

private theorem prefixRow (q : WitnessBlock n) :
    Answer (num n : M) (prefixCode q) (rawPrefix q) := by
  induction q with
  | matrix p => exact matrixRow (request p)
  | witness p ih =>
    rw [numeral] at ih
    exact Sequence.emitOne gateMono ih
      (.inr (.inr ⟨_,_,_,rfl,prefixCode p,rawPrefix p,rfl,.inr ⟨rfl,rfl⟩⟩))

theorem sourceAnswer (q : WitnessBlock 1) :
    Answer (num 0 : M) (inputCode q) (rawSentence q) := by
  have row := prefixRow (M := M) q
  rw [numeral] at row
  exact Sequence.emitOne gateMono row
    (.inr (.inr ⟨_,_,_,rfl,prefixCode q,rawPrefix q,rfl,.inl ⟨rfl,rfl⟩⟩))

theorem sourceGraph (q : WitnessBlock 1) :
    Transfer.Graph (M := M) (inputCode q) (rawSentence q) := Language.direct (sourceAnswer q)

theorem sourceUnique {q : WitnessBlock 1} {f : M}
    (h : Transfer.Graph (inputCode q) f) : rawSentence q = f :=
  Language.unique (sourceAnswer q) h

#print axioms sourceGraph
#print axioms sourceUnique
end LTF.GROWTH.LocalTrial.Trace.Tape
