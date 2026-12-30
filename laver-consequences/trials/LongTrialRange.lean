import ScaleIndex
import ScaleRows
import LongPrefix
import TrialSearch

/-! Theorem 14 for lengths at least six. Hu spaces observations two
columns apart. The extra unit of height in the paper's *budget* pays
for the extra columns while the actual trial uses height l. -/
namespace LTF.GROWTH.LocalTrial.Long
open scoped LTF.HUGE.Finite
open LTF.A.Model LTF.GROWTH.Small
open Laver.Arith (PA)
variable {l b m k s : Nat} {q : WitnessBlock 1} {u : Nat → Nat}

/-- The index a + delta from the manuscript. -/
def paperDepth (l : Nat) :=
  let H := max 6 (l+1)
  let δ := 1 + H * 2^H
  H + (l+2) * δ + δ

theorem budget (big : 6 ≤ l) :
    tip (reachIndex l l) ≤ paperDepth l ∧ 32 ≤ reachIndex l l := by
  unfold paperDepth
  rw [Nat.max_eq_right (by omega : 6 ≤ l+1)]
  change l + (4+l*2) * (l * 2^l + 1) + (l * 2^l + 1) + 3 ≤
      l+1 + (l+2) * (1 + (l+1) * 2^(l+1)) + (1 + (l+1) * 2^(l+1)) ∧
    32 ≤ l + (4+l*2) * (l * 2^l + 1) + (l * 2^l + 1)
  have base : 64 ≤ 2^l := Nat.pow_le_pow_right (by decide : 0 < 2) big
  have large := Nat.le_mul_of_pos_left (2^l) (by omega : 0 < l)
  have inc : 2 * (l * 2^l + 1) ≤ 1 + (l+1) * 2^(l+1) := by
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.succ_mul l (2^l)]
    omega
  have cost := Nat.mul_le_mul_left (l+2) inc
  rw [← Nat.mul_assoc,show (l+2)*2 = 4+l*2 by omega] at cost
  omega

theorem shortenLadder {i j : Nat} {f : Nat → Nat} (d : Ladder j f) (leq : i ≤ j) :
    Ladder i f := ⟨d.graph,d.zero,fun a small ↦ d.step a (Nat.lt_of_lt_of_le small leq)⟩

def lineLength (m : Nat) := Consequences.Rows.Orbit.length (Long.index m)

/-- One trial at a strictly smaller order admits the whole long interval.
The seed need only give upper bounds at the preliminary orders. -/
theorem longTrial (big : 6 ≤ l) (seed : Seed (paperDepth l) u)
    (sel : Selected (u (paperDepth l)) k m) (hit : Hit k s) :
    ∃ η : Fin 33 → Nat, Trial.Realizes η l ∧
      Trial.Fits η (2 ^ lineLength m) ∧ η 26 < s := by
  let r := reachIndex l l
  obtain ⟨f,d,endLe⟩ := start (M := Nat) seed
  change Ladder (paperDepth l) f at d
  have ladder : Ladder (tip r) f := shortenLadder d (budget big).1
  let a := f (r+2)
  have large : 4 ≤ a := by
    have floor : r+2 ≤ a := joinLe ladder.before.floor
    have room : 32 ≤ r := (budget big).2
    omega
  have smaller : a < u (paperDepth l) := by
    have lt : a < f (paperDepth l) := d.inc (i := r+2) (j := paperDepth l)
      (show r+2 < paperDepth l from (budget big).1) (le_refl _)
    exact Nat.lt_of_lt_of_le lt (joinLe endLe)
  have fit : scale m * a + 1 < k := Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_of_lt smaller)) _) sel.fits
  obtain ⟨v,least,below⟩ := earlier hit (j := scale m * a + 1) fit
  obtain ⟨c,tab,C,eq⟩ := field (x := scale m * a) least
  have live : J C 1 (scale m * a) < v := Nat.lt_of_succ_le (Nat.le_of_eq eq.symm)
  have top : J C 1 (scale m * 4) < v := lt_of_le_of_lt
    (C.table.act_mono (splitLe (Nat.mul_le_mul_left _ large))) live
  have path := longLine (i := Long.index m) C (by rwa [← scale_eq sel.large])
  rw [← scale_eq sel.large] at path
  obtain ⟨K,A,g,one,two⟩ := startSpine C (m := m) ladder (splitLe sel.large)
    (Nat.lt_of_lt_of_le smaller sel.above) least eq
  have pos : 1 < v := Nat.lt_trans (show 1 < scale m * a + 1 by
    have lo := Nat.le_mul_of_pos_right (scale m) (by omega : 0 < a)
    have := sel.large
    omega) (Hit.above least.1)
  obtain ⟨η,ok,wide,e⟩ := Long.realize g tab pos (by omega) (by omega)
    (Nat.le_refl l) one two path
  exact ⟨η,ok,wide,e.symm ▸ below⟩

#print axioms budget
#print axioms longTrial
end LTF.GROWTH.LocalTrial.Long
