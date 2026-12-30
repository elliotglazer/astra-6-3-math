import Consequences.CheckedSearch

namespace Consequences.SearchTrace

private theorem pack_sum {f : Nat → Bool} {y} (h : First f y) (z i k : Nat)
    (e : i+k=y) :
    z^2 * pack (z+1) (fun j ↦ row f (i+j)) (k+1) +
      2*(i*z+(y+2)*(z+1)^(k+1)) =
      z^2*((z+1)^(k+1)+(z+1)^k) + 2*(1+(y+1)*(z+1)^(k+2)) := by
  induction k generalizing i with
  | zero =>
    simp at e
    subst i
    simp only [pack,row,Nat.add_zero,h.1,Bool.toNat_true,Nat.pow_succ,Nat.pow_zero]
    grind
  | succ k ih =>
    have eq := ih (i+1) (by omega)
    have m := congrArg (fun x ↦ (z+1)*x) eq
    rw [pack]
    simp only [row,Nat.add_zero,h.2 i (by omega),Bool.toNat_false,Nat.add_assoc,
      Nat.add_comm 1] at m ⊢
    simp only [Nat.pow_succ] at m ⊢
    grind


/-- The first-success condition fixes all the bits, so even the whole
history can be written as an arithmetic term in the answer alone. -/
def record (y : Nat) :=
  let b := base y
  let d := (b-1)^2
  (d*(b^(y+1)+b^y)+2*(1+(y+1)*b^(y+2))-2*((y+2)*b^(y+1))) / d

theorem record_eq {f : Nat → Bool} {y} (h : First f y) : record y = code f y := by
  have b : 1 < base y := by unfold base; omega
  have e := pack_sum h (base y-1) 0 y (by omega)
  simp only [Nat.sub_add_cancel (Nat.le_of_lt b),Nat.zero_add,Nat.zero_mul] at e
  simp only [record,code]
  rw [← e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]

def raiseBy : Nat → Nat → Nat
  | 0, y => y
  | h+1, y => 2^raiseBy h y

theorem raise_mono (h) {a b : Nat} (e : a ≤ b) : raiseBy h a ≤ raiseBy h b := by
  induction h with
  | zero => exact e
  | succ h ih => exact Nat.pow_le_pow_right (by decide) ih

#print axioms record_eq

end Consequences.SearchTrace
