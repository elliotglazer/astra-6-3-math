import TheoremD.Compile
import TheoremD.Long

/-! Optional larger interval using the low configuration of laver-table-results. -/

namespace TheoremD.Long
open Q5Bounds Q5 Q5.Lower FiniteTable

private theorem iterate_le {f : Nat → Nat} (step : ∀ x, x ≤ f x) {k n : Nat} (h : k ≤ n)
    (x : Nat) : f^[k] x ≤ f^[n] x := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (step _)

private theorem oneStep {f : Nat → Nat} (inc : ∀ x, x ≤ f x) (x k : Nat) :
    f x ≤ f^[2^k] x := iterate_le inc (show 1 ≤ 2^k from Nat.two_pow_pos k) x

private theorem blockInc (x : Nat) : x ≤ block x :=
  (grow_le x).trans (oneStep grow_le x x)

private theorem blocks (x k : Nat) : grow x ≤ block^[2^k] x :=
  (oneStep grow_le x x).trans (oneStep blockInc x k)

private theorem allLengths (n : Nat) : 2048 ≤ extendedLength n :=
  (show 2048 ≤ grow 8 by decide).trans (blocks 8 _)

theorem extended_large : 2048 ≤ extendedLength 256 := allLengths 256

theorem longSeed {m i : Nat} {A : BinaryFamily} (hm : PeriodAtLeast32 (A m))
    (range : eligible (extendedLength 256) i) :
    Seed A m (theta A m 7) (bill (max allowance (second i))) := by
  obtain ⟨_, line, top⟩ := longLine hm
  exact fund (i := i) hm extended_large line top.le range

theorem ofReflection {m i : Nat} (valid : Reflection) (hm : PeriodAtLeast32 (tables m))
    (hi : eligible (extendedLength 256) i) :
    WitnessBound ZFCsuperhuge (ceiling tables m) (second i) := by
  intro p hp
  exact fromSeed (i := i) valid hm (longSeed (i := i) hm hi) hp

end TheoremD.Long
