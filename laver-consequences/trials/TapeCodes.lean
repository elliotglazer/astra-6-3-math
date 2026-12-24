import SourceSyntax
import LTF.B.FromTape.GraphNames
import LTF.B.FromTape.TranslateFire

/-! Compare the codes of Hu's named templates constructor by constructor.
Working in an arbitrary model avoids reducing the enormous natural numerals. -/
namespace LTF.GROWTH.LocalTrial.Trace.Tape
open A.Model
open B (Fm)
open B.FromTape
open B.FromTape.Translate
open GraphTemplate (render renderNum)
variable {M : Type} [Ops M]

def wire (p : Fm) : M := render num p

theorem eqCode (x y : Nat) : (wire (.eq x y) : M) = Source.equal (num x) (num y) := rfl
theorem memCode (x y : Nat) : (wire (.mem x y) : M) = Source.member (num x) (num y) := rfl
theorem impCode (p q : Fm) : (wire (.imp p q) : M) = Source.impS (wire p) (wire q) := rfl
theorem negCode (p : Fm) : (wire (.neg p) : M) = Source.negS (wire p) := rfl
theorem allCode (x : Nat) (p : Fm) : (wire (.all x p) : M) = Source.allS (num x) (wire p) := rfl
theorem bothCode (p q : Fm) : (wire (both p q) : M) = Source.andS (wire p) (wire q) := rfl
theorem someCode (x : Nat) (p : Fm) : (wire (someAt x p) : M) = Source.exS (num x) (wire p) := rfl
theorem bindCode (i x : Nat) (p : Fm) : (wire (bindName i x p) : M) = loc i (num x) (wire p) := rfl

variable [IsPA M]
theorem wireNum (p : Fm) : (wire p : M) = num p.code := renderNum p

theorem numberCode (d : Nat) : (wire (number (d+3)) : M) = guardAt (num d) := by
  rw [number,bindCode,wireNum,num_add]
  rfl

theorem opCode (g : B.ArithGraph.Ternary) (j y : Nat) (p q : Fm) :
    (wire (opFm g j (y+3) p q) : M) =
      opAt g (num j) (high (num y)) (wire p) (wire q) := by
  rw [opFm,twoFm,someCode,someCode,bothCode,bothCode,bindCode,bindCode,bindCode,
    wireNum (g (j := 3) 0 1 2).body,num_add j 3,num_add (j+1) 3,num_add y 3,numeral j]
  rfl

theorem nextCode (j y : Nat) (p : Fm) :
    (wire (someAt (j+3) (both p (bindName 0 (j+3) (bindName 1 (y+3) (B.succAt 0 1))))) : M)
      = nextAt (num j) (high (num y)) (wire p) := by
  rw [someCode,bothCode,bindCode,bindCode,wireNum (B.succAt 0 1),num_add j 3,num_add y 3]
  rfl

theorem testCode (d : Nat) : (wire (guardFm d) : M) = testAt (num d) := by
  rw [guardFm,bothCode,numberCode,memCode,num_add d 3,num_add (d+1) 3,numeral d]
  rfl

end LTF.GROWTH.LocalTrial.Trace.Tape
