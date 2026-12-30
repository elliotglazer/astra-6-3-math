import Range

/-! Effective preprocessing for term-sized intervals. We use the depth
and budget of LocalTrial.fixed. These differ from the parameters of
Theorem 14 in the manuscript. -/
namespace LTF.GROWTH.LocalTrial.Trace.Tape
open scoped LTF.HUGE.Finite
open LTF.A.Model
open Laver.Arith (PA Term)
variable {q : WitnessBlock 1}

/-- Search positive orders starting at 1 and return the order minus one. -/
def nextOrder (i : Nat) (hit : ∃ s, 1 ≤ s ∧ 2^(i+1) ≤ Laver.period s) :=
  Search.least (fun j ↦ decide (2^(i+1) ≤ Laver.period (j+1))) (by
    obtain ⟨s,pos,h⟩ := hit
    exact ⟨s-1,by rw [Nat.sub_add_cancel pos]; exact decide_eq_true h⟩)

def orders (ltables : Laver.LT) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let i := orders ltables j
    (nextOrder i (ltables (i+1))).val

theorem ordersSeed (ltables : Laver.LT) (r : Nat) : Seed r (orders ltables) := by
  refine ⟨rfl,?_⟩
  intro i _
  rw [orders]
  exact of_decide_eq_true (nextOrder _ _).property.1

theorem ordersMinimal (ltables : Laver.LT) (j s : Nat) (pos : 1 ≤ s)
    (hit : 2^(orders ltables j+1) ≤ Laver.period s) : orders ltables (j+1)+1 ≤ s := by
  rw [orders]
  let i := orders ltables j
  let a := nextOrder i (ltables (i+1))
  change a.val + 1 ≤ s
  apply Nat.le_of_not_lt
  intro low
  have miss := a.property.2 (s-1) (by omega)
  simp only [Nat.sub_add_cancel pos,decide_eq_false_iff_not] at miss
  exact miss hit

def rangeCutoff (h : HugeProof q) (ltables : Laver.LT) (t : Term 1) :=
  let n := lengthFor h t
  let H := max 6 n
  bound H (orders ltables (depth n H))

theorem rangeCutoffPA (h : HugeProof q) (ltables : Laver.LT) (t : Term 1) :
    PA (rangeClaim (rangeCutoff h ltables t) q t) :=
  rangeSeed h t (by omega) (Nat.le_max_right 6 _) (ordersSeed ltables _)

/-- If desired, enumerate the PA derivation at this exact cutoff. -/
def cutoffProof (h : HugeProof q) (ltables : Laver.LT) (t : Term 1) :
    Search.Found (fun _ ↦ rangeClaim (rangeCutoff h ltables t) q t) :=
  Search.find _ ⟨0,rangeCutoffPA h ltables t⟩

theorem exponentialRange (h : HugeProof q) (ltables : Laver.LT) {k s : Nat}
    (large : rangeCutoff h ltables exponential ≤ k) (pos : 1 ≤ s)
    (hit : 2^k ≤ Laver.period s) :
    ∃ z : Nat, z+1 < s ∧ ∀ x : Nat, x ≤ 2^k → q.Below (fun _ ↦ x) (z+1) := by
  have good := (exponential_iff (M := Nat) _ q).mp (sound (rangeCutoffPA h ltables _) _)
  obtain ⟨z,hz,all⟩ := good k (Nat.lt_or_eq_of_le large) s (LocalTrial.ground pos hit)
  exact ⟨z,hz,fun x hx ↦ all x (Nat.lt_or_eq_of_le hx)⟩

-- The first two thresholds are attained at orders 2 and 3.
#guard (nextOrder 0 ⟨2,by decide⟩).val == 1
#guard (nextOrder 1 ⟨3,by decide⟩).val == 2

#print axioms ordersSeed
#print axioms ordersMinimal
#print axioms rangeCutoffPA
#print axioms cutoffProof
#print axioms exponentialRange
end LTF.GROWTH.LocalTrial.Trace.Tape
