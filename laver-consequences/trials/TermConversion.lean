import TapeCodes
import LTF.B.FromTape.WalkCompile

/-! Specialize B. Hu's term comparison in WalkCompile and ArCompile to
standard syntax. Keeping the concrete target code allows us to read the
resulting proof in an externally ill-founded model. -/
namespace LTF.GROWTH.LocalTrial.Trace.Tape
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M]
open LTF.B.FromTape
open LTF.B.FromTape.Witness
open LTF.B.FromTape.Witness.Walk
open LTF.B.FromTape.Witness.Paired (Room)

private theorem operation {src : M → M → M → M → M} {dst : B.ArithGraph.Ternary}
    (tree : Templates.Built src) (check : Binary.Compared src dst) :
    Binary.NatBinary src dst :=
  Binary.binary ⟨tree.formed,fun l e h g ↦ tree.move l e h g,
    fun e h g ↦ tree.quiet e h g,check⟩

theorem termLink {n j y : Nat} {z : M} (t : A.Tm n)
    (room : Room (num n) z (num j) (num y)) :
    NaturalValue (num n) z (num y) (rawTerm z t) (wire (term j (y+3) t)) := by
  induction t generalizing z j y with
  | var i =>
    have low : lt (num (n - (i.val+1)) : M) (num n) := num_lt.mpr (by omega)
    rw [rawTerm,term,eqCode,num_add _ 3,num_add y 3]
    exact NaturalValue.var room low
  | zero =>
    rw [rawTerm,term,bindCode,wireNum,num_add y 3]
    exact NaturalValue.zero room
  | succ t ih =>
    rw [rawTerm,term,nextCode]
    exact NaturalValue.succ room
      (ih (j := j+1) (z := S z) (y := j) (by rw [numeral j]; exact room.step))
  | add a b l r =>
    have left := l (j := j+2) (y := j) (z := S z) (by rw [numeral (j+1),numeral j]; exact room.left)
    have right := r (j := j+2) (y := j+1) (z := S (S z))
      (by rw [numeral (j+1),numeral j]; exact room.step.step)
    rw [numeral j] at right
    rw [rawTerm,term,opCode]
    exact operation Templates.add Binary.addCompare _ _ _ _ _ _ _ _ room left right
  | mul a b l r =>
    have left := l (j := j+2) (y := j) (z := S z) (by rw [numeral (j+1),numeral j]; exact room.left)
    have right := r (j := j+2) (y := j+1) (z := S (S z))
      (by rw [numeral (j+1),numeral j]; exact room.step.step)
    rw [numeral j] at right
    rw [rawTerm,term,opCode]
    exact operation Templates.mul Binary.mulCompare _ _ _ _ _ _ _ _ room left right
  | pow a b l r =>
    have left := l (j := j+2) (y := j) (z := S z) (by rw [numeral (j+1),numeral j]; exact room.left)
    have right := r (j := j+2) (y := j+1) (z := S (S z))
      (by rw [numeral (j+1),numeral j]; exact room.step.step)
    rw [numeral j] at right
    rw [rawTerm,term,opCode]
    exact operation Templates.pow Binary.powCompare _ _ _ _ _ _ _ _ room left right

#print axioms termLink
end LTF.GROWTH.LocalTrial.Trace.Tape
