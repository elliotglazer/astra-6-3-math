import LongTrialRange
import RangeCutoff

/-! Computing the cutoff and the long interval from Theorems 13 and 14.
The finite version takes just a certificate and a list of period hits.
The preprocessing version obtains both from the original proof and LT. -/
namespace LTF.GROWTH.LocalTrial.Long
open scoped LTF.HUGE.Finite
open LTF.A.Model
open Laver.Arith (PA)
open Trace.Tape
variable {k l m b s : Nat} {u : Nat → Nat} {q : WitnessBlock 1}

/-- The least square scale at least max(16,b), as in equation (15). -/
def firstScale (b : Nat) :=
  Search.least (fun j ↦ decide (max 16 b ≤ scale j)) (by
    obtain ⟨m,large,more⟩ := startScale b
    exact ⟨m,decide_eq_true (by omega)⟩)

theorem firstSpec (b : Nat) :
    max 16 b ≤ scale (firstScale b).val ∧
    ∀ j, max 16 b ≤ scale j → (firstScale b).val ≤ j := by
  refine ⟨of_decide_eq_true (firstScale b).property.1,?_⟩
  intro j large
  apply Nat.le_of_not_gt
  intro bad
  exact Bool.noConfusion (((firstScale b).property.2 j bad).symm.trans (decide_eq_true large))

def cutoff (b : Nat) := scale (firstScale b).val * b + 2

theorem cutoff_le (fit : max 16 b ≤ scale m) : cutoff b ≤ scale m * b + 2 :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
      ((firstSpec b).2 _ fit)))) _

theorem Selected.largest (a : Selected b k m) (j : Nat) (fit : scale j * b + 2 ≤ k) :
    j ≤ m := by
  apply Nat.le_of_not_gt
  intro later
  have ge : scale (m+1) ≤ scale j :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) later)
  have sq : scale (m+1) = scale m * scale m := by
    unfold scale
    rw [Nat.pow_succ,Nat.pow_mul,Nat.pow_two]
  rw [sq] at ge
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right b ge) 2) fit) a.last

theorem seedLarge (big : 6 ≤ l) (seed : Seed (paperDepth l) u) :
    32 ≤ u (paperDepth l) := by
  obtain ⟨f,d,last⟩ := start (M := Nat) seed
  have order : paperDepth l ≤ u (paperDepth l) :=
    Nat.le_trans (joinLe d.floor) (joinLe last)
  have r := (budget big).2
  have t : reachIndex l l + 3 ≤ paperDepth l := (budget big).1
  omega

def allowed (b k j : Nat) :=
  32 ≤ scale j ∧ b ≤ scale j ∧ scale j * b + 1 < k ∧ k < scale j * scale j * b + 2

instance {j : Nat} : Decidable (allowed b k j) := by unfold allowed; infer_instance

/-- Finite search for the unique scale allowed by the input index. -/
def chooseScale (large : 32 ≤ b) (low : cutoff b ≤ k) :=
  Search.least (fun j ↦ decide (allowed b k j)) (by
    have first : b ≤ scale (firstScale b).val :=
      Nat.le_trans (Nat.le_max_right ..) (firstSpec b).1
    obtain ⟨m,a⟩ := select (by omega : 0 < b) (Nat.le_trans large first) first low
    exact ⟨m,decide_eq_true ⟨a.large,a.above,a.fits,a.last⟩⟩)

theorem chooseSpec (large : 32 ≤ b) (low : cutoff b ≤ k) :
    Selected b k (chooseScale large low).val := by
  obtain ⟨x,y,z,w⟩ := of_decide_eq_true (chooseScale large low).property.1
  exact ⟨x,y,z,w⟩

/-- A certificate can be used at any greater length, including six. -/
theorem pad {n : Nat} (pos : 0 < n) (cert : PA (q.noBad n)) (up : n ≤ l) :
    PA (q.noBad l) := by
  apply completeness
  intro M _ _
  apply (q.noBadAt l).mpr
  intro η ok x fit
  have leq : le (num n : M) (num l) := by
    rcases Nat.lt_or_eq_of_le up with h | rfl
    · exact .inl (num_lt.mpr h)
    · exact le_refl _
  obtain ⟨e,valid,equal,_,fits⟩ := shorten ok (num_lt.mpr pos) leq
  rw [← equal]
  exact (q.noBadAt n).mp (sound cert _) e valid x ((fits x).mpr fit)

/-- At any hit s, one trial supplies the separate component bounds
on the full interval. There is no unbounded-period assumption. -/
theorem finiteRange (big : 6 ≤ l) (cert : PA (q.noBad l)) (seed : Seed (paperDepth l) u)
    (sel : Selected (u (paperDepth l)) k m) (pos : 1 ≤ s) (hit : 2^k ≤ Laver.period s) :
    k ≤ lineLength m ∧
    ∀ x : Nat, x ≤ 2 ^ lineLength m → q.Below (fun _ ↦ x) (s-1) := by
  obtain ⟨η,ok,fit,small⟩ := longTrial big seed sel (LocalTrial.ground pos hit)
  change η 26 < s at small
  refine ⟨selectedLength sel,?_⟩
  intro x hx
  have env : (fun _ : Fin 1 ↦ x) = ext x Fin.elim0 := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  rw [env]
  exact q.mono (splitLe (by omega : η 26 ≤ s-1)) _
    ((q.noBadAt l).mp (sound cert _) η ok x (Trial.earlier fit (splitLe hx)))

/-- The finite form at exactly b N₀ + 2. Any finite prefix of the
manuscript orbit is eligible. We allow nonminimal positive hits too. -/
theorem theorem14Finite (big : 6 ≤ l) (cert : PA (q.noBad l)) (seed : Seed (paperDepth l) u)
    (low : cutoff (u (paperDepth l)) ≤ k) (pos : 1 ≤ s) (hit : 2^k ≤ Laver.period s) :
    ∃ m, let b := u (paperDepth l)
         scale m = 4 ^ Long.index m ∧ scale m * b + 2 ≤ k ∧
         (∀ j, scale j * b + 2 ≤ k → j ≤ m) ∧ k ≤ lineLength m ∧
         ∀ x : Nat, x ≤ 2 ^ lineLength m → q.Below (fun _ ↦ x) (s-1) := by
  have sel := chooseSpec (seedLarge big seed) low
  exact ⟨_,scale_eq sel.large,sel.fits,sel.largest,finiteRange big cert seed sel pos hit⟩

def length (h : HugeProof q) := max 6 (trialLength h)

theorem certificate (h : HugeProof q) : PA (q.noBad (length h)) :=
  pad (trialChecked h).1 (trialChecked h).2.2 (Nat.le_max_right ..)

def lastOrder (h : HugeProof q) (ltables : Laver.LT) :=
  orders ltables (paperDepth (length h))

def paperCutoff (h : HugeProof q) (ltables : Laver.LT) := cutoff (lastOrder h ltables)

def chosen (h : HugeProof q) (ltables : Laver.LT) (low : paperCutoff h ltables ≤ k) :=
  (chooseScale (seedLarge (Nat.le_max_left 6 (trialLength h)) (ordersSeed ltables _)) low).val

/-- Full long range at the manuscript cutoff for the computed length.
This is a theorem about ordinary natural numbers. -/
theorem theorem14 (h : HugeProof q) (ltables : Laver.LT) (low : paperCutoff h ltables ≤ k)
    (pos : 1 ≤ s) (hit : 2^k ≤ Laver.period s) :
    let m := chosen h ltables low
    Selected (lastOrder h ltables) k m ∧ k ≤ lineLength m ∧
      ∀ x : Nat, x ≤ 2 ^ lineLength m → q.Below (fun _ ↦ x) (s-1) := by
  have big : 6 ≤ length h := Nat.le_max_left ..
  have seed := ordersSeed ltables (paperDepth (length h))
  have sel := chooseSpec (seedLarge big seed) low
  exact ⟨sel,finiteRange big (certificate h) seed sel pos hit⟩

theorem throughPower (h : HugeProof q) (ltables : Laver.LT) (low : paperCutoff h ltables ≤ k)
    (pos : 1 ≤ s) (hit : 2^k ≤ Laver.period s) :
    ∀ x : Nat, x ≤ 2^k → q.Below (fun _ ↦ x) (s-1) := by
  obtain ⟨_,large,all⟩ := theorem14 h ltables low pos hit
  exact fun x hx ↦ all x (Nat.le_trans hx (Nat.pow_le_pow_right (by decide) large))

-- The first scale is allowed at equality. The next one is its square.
#guard (firstScale 256).val == 3
#guard (firstScale 257).val == 4
#guard (chooseScale (b := 256) (by decide) (cutoff_le (m := 3) (by decide))).val == 3

#print axioms firstSpec
#print axioms Selected.largest
#print axioms finiteRange
#print axioms theorem14Finite
#print axioms certificate
#print axioms theorem14
#print axioms throughPower
end LTF.GROWTH.LocalTrial.Long
