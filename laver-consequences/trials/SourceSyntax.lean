import TargetSyntax
import WitnessBlock
import LTF.B.FromTape.TranslateRows

/-! Spell out both sides of Hu's arithmetic translation graph on a standard
formula. The first side is the arithmetic code, the second is the set sentence
before conversion to the B proof checker. -/
namespace LTF.GROWTH.LocalTrial.Trace.Tape
open LTF.A.Model
open LTF.B.FromTape
open LTF.B.FromTape.Translate
variable {M : Type} [Ops M] {n : Nat}

def rawTerm (z : M) : A.Tm n → M
  | .var i => Source.equal z (num (n - (i.val+1)))
  | .zero => emptyAt z
  | .succ a => Graph.nextValue z (rawTerm (S z) a)
  | .add a b => Graph.binaryValue Graph.addZ z (rawTerm (S z) a) (rawTerm (S (S z)) b)
  | .mul a b => Graph.binaryValue Graph.mulZ z (rawTerm (S z) a) (rawTerm (S (S z)) b)
  | .pow a b => Graph.binaryValue Graph.powZ z (rawTerm (S z) a) (rawTerm (S (S z)) b)

def rawMatrix : {n : Nat} → A.Bd n → M
  | n, .eq a b => atom (num n) (rawTerm (num n) a) (rawTerm (S (num n)) b) Source.equal
  | n, .lt a b => atom (num n) (rawTerm (num n) a) (rawTerm (S (num n)) b) Source.member
  | _, .imp p q => Source.impS (rawMatrix p) (rawMatrix q)
  | _, .conj p q => Source.andS (rawMatrix p) (rawMatrix q)
  | n, .bot => Source.negS (Source.allS (num n) (Source.equal (num n) (num n)))
  | n, .all t p => Graph.univ (num n) (rawTerm (S (num n)) t) (rawMatrix p)
  | n, .ex t p => Graph.exist (num n) (rawTerm (S (num n)) t) (rawMatrix p)

def prefixCode : {n : Nat} → WitnessBlock n → M
  | _, .matrix p => num (request p).code
  | _, .witness p => A.Model.node 14 (num 0) (prefixCode p)

def rawPrefix : {n : Nat} → WitnessBlock n → M
  | _, .matrix p => rawMatrix (request p)
  | n, .witness p => Graph.binder (num n) (rawPrefix p)

def inputCode (q : WitnessBlock 1) : M := A.Model.node 13 (num 0) (prefixCode q)
def rawSentence (q : WitnessBlock 1) : M :=
  Source.allS (num 0) (Source.impS (Graph.natZ (num 0) (S (num 0))) (rawPrefix q))

def targetPrefix : {n : Nat} → WitnessBlock n → B.Fm
  | _, .matrix p => matrix (request p)
  | n, .witness p => someAt (n+3) (both (number (n+3)) (targetPrefix p))

def target (q : WitnessBlock 1) : B.Fm := .all 3 (.imp (number 3) (targetPrefix q))
end LTF.GROWTH.LocalTrial.Trace.Tape
