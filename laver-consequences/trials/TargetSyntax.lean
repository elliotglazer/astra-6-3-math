import SearchSyntax
import LTF.B.Sound

/-! The named formulas of Hu's I.Translate, specialized to standard syntax.
Slots 0, 1 and 2 are private to the operation templates. -/
namespace LTF.GROWTH.LocalTrial.Trace.Tape
open LTF.B (Fm)
open LTF.B.ArithGraph
variable {n : Nat}

def both (p q : Fm) := Fm.neg (.imp p (.neg q))
def someAt (i : Nat) (p : Fm) := Fm.neg (.all i (.neg p))
def bindName (i x : Nat) (p : Fm) := someAt i (both (.eq i x) p)
def number (x : Nat) := bindName 0 x (natural (m := 1) 0).body
def twoFm (j : Nat) (P Q R : Fm) :=
  someAt (j+3) (someAt (j+1+3) (both P (both Q R)))
def guardFm (d : Nat) := both (number (d+3)) (.mem (d+3) (d+1+3))
def opFm (g : Ternary) (j z : Nat) (p q : Fm) :=
  twoFm j p q (bindName 0 (j+3) (bindName 1 (j+1+3)
    (bindName 2 z (g (j := 3) 0 1 2).body)))

def term (j z : Nat) : A.Tm n → Fm
  | .var i => .eq (n - (i.val+1) + 3) z
  | .zero => bindName 0 z (B.nm 0 0)
  | .succ a => someAt (j+3) (both (term (j+1) (j+3) a)
      (bindName 0 (j+3) (bindName 1 z (B.succAt 0 1))))
  | .add a b => opFm addition j z (term (j+2) (j+3) a) (term (j+2) (j+1+3) b)
  | .mul a b => opFm multiplication j z (term (j+2) (j+3) a) (term (j+2) (j+1+3) b)
  | .pow a b => opFm exponentiation j z (term (j+2) (j+3) a) (term (j+2) (j+1+3) b)

def matrix : {n : Nat} → A.Bd n → Fm
  | n, .eq a b => twoFm n (term (n+2) (n+3) a) (term (n+2) (n+1+3) b) (.eq (n+3) (n+1+3))
  | n, .lt a b => twoFm n (term (n+2) (n+3) a) (term (n+2) (n+1+3) b) (.mem (n+3) (n+1+3))
  | _, .imp p q => .imp (matrix p) (matrix q)
  | _, .conj p q => both (matrix p) (matrix q)
  | _, .bot => .neg (.all 0 (.eq 0 0))
  | n, .all a p => someAt (n+1+3) (both (term (n+2) (n+1+3) a)
      (.all (n+3) (.imp (guardFm n) (matrix p))))
  | n, .ex a p => someAt (n+1+3) (both (term (n+2) (n+1+3) a)
      (someAt (n+3) (both (guardFm n) (matrix p))))

end LTF.GROWTH.LocalTrial.Trace.Tape
