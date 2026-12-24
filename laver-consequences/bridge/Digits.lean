import TraceFormula

/-! Finite tables as digits and basic constructors in the pinned language. -/
namespace Consequences.Digits
open SearchTrace TraceFormula ZOmega FiniteTypes.Lev
open FiniteTypes (Ctx)

def room (b k : Nat) := 2*b^k

theorem encode {b k : Nat} (hb : 0 < b) (f : Nat → Nat) (h : ∀ i, i < k → f i < b) :
    ∃ c, c < room b k ∧ ∀ i, i < k → digit c b i = f i := by
  obtain ⟨top,read⟩ := (pack_iff hb h (c := pack b f k)).mpr rfl
  exact ⟨_,Nat.lt_mul_of_div_lt (by rw [top]; decide) (Nat.pow_pos hb),read⟩

theorem encodeBits (k w : Nat) (P : Nat → Nat → Prop) :
    ∃ c, c < room 2 (k*w) ∧ ∀ i, i < k → ∀ z, z < w →
      (digit c 2 (z+w*i) = 1 ↔ P i z) := by
  classical
  obtain ⟨c,lt,h⟩ := encode (k := k*w) (by decide : 0 < 2)
    (fun j ↦ if P (j / w) (j % w) then 1 else 0) (by intros; split <;> decide)
  refine ⟨c,lt,fun i hi z hz ↦ ?_⟩
  have a : z+w*i < k*w := by
    have u := Nat.mul_le_mul_left w hi
    rw [Nat.mul_succ,Nat.mul_comm w k] at u
    omega
  rw [h _ a,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hz,
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hz]
  simp

variable {g : Ctx}
def valN (e : S.Env g) (t : Tm g) : Nat := S.val e t

def digitT (c b i : Tm g) := Tm.bin .mod (.bin .div c (.bin .pow b i)) b
def roomT (b k : Tm g) := Tm.bin .mul LT.two (.bin .pow b k)

theorem all_iff (t : Tm g) (p : Form (n::g)) (e : S.Env g) :
    S.sat (LT.allLt t p) e ↔
      ∀ i : Nat, i < valN e t → S.sat p (S.push (k := n) e i) := by
  rw [Model.allLt]
  apply forall_congr'
  intro i
  change Nat at i
  apply imp_congr_left
  change valN e t - i ≠ (0 : Nat) ↔ i < valN e t
  generalize valN e t = v
  change Nat at v
  omega

theorem ex_iff (t : Tm g) (p : Form (n::g)) (e : S.Env g) :
    S.sat (LT.someLt t p) e ↔
      ∃ i : Nat, i < valN e t ∧ S.sat p (S.push (k := n) e i) := by
  rw [Model.someLt]
  apply exists_congr
  intro i
  change Nat at i
  apply and_congr_left
  intro _
  change valN e t - i ≠ (0 : Nat) ↔ i < valN e t
  generalize valN e t = v
  change Nat at v
  omega

theorem lt_iff (a b : Tm g) (e : S.Env g) :
    S.sat (.ar (.lt a b)) e ↔ valN e a < valN e b := by
  change valN e b - valN e a ≠ 0 ↔ _
  generalize valN e a = x
  generalize valN e b = y
  change Nat at x y
  omega

theorem eq_iff (a b : Tm g) (e : S.Env g) :
    S.sat (.ar (.eq a b)) e ↔ valN e a = valN e b := Iff.rfl

end Consequences.Digits
