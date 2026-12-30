import Consequences.TheoremA
import Consequences.Indices

/-! Each iteration consumes three requests. Only soundness of accepted
traces is needed here. The winning strategy supplies the traces. -/
namespace Consequences.TreeColor
open Forest Hindman Game

inductive Call
  | tree
  | colors

def meaning : Call → Nat → Nat → Prop
  | .tree => Result
  | .colors => Diagonal

structure Traces where
  check : Call → Nat → Nat → Nat → Prop
  sound : ∀ op x y c, check op x y c → meaning op x y

def Traces.requests (t : Traces) : Requests Call where
  inputs _ := 1
  replies _ := 2
  tests _ := 0
  matrix op u v _ := match u, v with
    | [x], [y,c] => t.check op x y c
    | _, _ => False

noncomputable def answer : Call → Nat → Nat
  | .tree => TREE
  | .colors => diag

variable {t : Traces} {limit p r : Nat} {h : List (Commitment Call)}

theorem request_trace (op : Call) {x} (le : x ≤ p) (hp : p < limit)
    (win : Win t.requests limit (r+1) h p) :
    ∃ h' p', answer op x ≤ p' ∧ meaning op x (answer op x) ∧
      (∃ c, c < limit ∧ t.check op x (answer op x) c) ∧ p' < limit ∧
      Win t.requests limit r h' p' := by
  obtain ⟨v,len,low,next⟩ := win.2 op [x] ⟨rfl,by simp [le]⟩
  change v.length = 2 at len
  match v with
  | [y,c] =>
    have ok : t.check op x y c := safe_now next _ List.mem_cons_self [] ⟨rfl,by simp⟩
    have valid := t.sound op x y c ok
    have eq : y = answer op x := by
      cases op with
      | tree => exact Result.eq valid
      | colors => exact Diagonal.eq valid
    simp only [← eq]
    exact ⟨_,_,(peak_le _).2 y List.mem_cons_self,valid,
      ⟨c,low c (by simp),ok⟩,peak_lt hp low,next⟩
  | [] | [_] | _::_::_::_ => simp at len

theorem request (op : Call) {x} (le : x ≤ p) (hp : p < limit)
    (win : Win t.requests limit (r+1) h p) :
    ∃ h' p', answer op x ≤ p' ∧ meaning op x (answer op x) ∧
      p' < limit ∧ Win t.requests limit r h' p' := by
  obtain ⟨h',p',a,b,_,d,w⟩ := request_trace op le hp win
  exact ⟨h',p',a,b,d,w⟩

/-- A genuine successful search at every step rules out using the default
value of S₀ on any positive query along the way. -/
def Completed (n : Nat) : Nat → Prop
  | 0 => True
  | j+1 => TreeColor.block.Run n (W n) ∧ Completed (W n) j

theorem iterate_trace (n j : Nat) (le : n ≤ p) (hp : p < limit)
    (cost : 3*j ≤ r) (win : Win t.requests limit r h p) :
    Completed n j ∧ endpoint W n j < limit ∧
      (0 < j → ∃ x c, c < limit ∧ t.check .tree x (endpoint W n j) c) := by
  have front (x i) : endpoint W x (i+1) = endpoint W (W x) i := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg W ih
  induction j generalizing n p h r with
  | zero => exact ⟨trivial,Nat.lt_of_le_of_lt le hp,by omega⟩
  | succ j ih =>
    have eq : r = (r-3)+3 := by omega
    rw [eq] at win
    obtain ⟨_,_,a,tree,b,w⟩ := request .tree le hp win
    obtain ⟨_,_,c,col,d,w⟩ := request .colors a b w
    obtain ⟨_,_,e,last,cert,f,w⟩ := request_trace .tree c d w
    rw [front]
    obtain ⟨rest,low,tail⟩ := ih _ e f (by omega) w
    refine ⟨⟨⟨_,tree,_,col,last⟩,rest⟩,low,fun _ ↦ ?_⟩
    cases j with
    | zero => exact ⟨_,cert⟩
    | succ j => exact tail (Nat.succ_pos _)

theorem iterate (n j : Nat) (le : n ≤ p) (hp : p < limit)
    (cost : 3*j ≤ r) (win : Win t.requests limit r h p) :
    Completed n j ∧ endpoint W n j < limit := by
  obtain ⟨done,low,_⟩ := iterate_trace n j le hp cost win
  exact ⟨done,low⟩

/-- The charge hypothesis connects two specific proof lengths to the
availability of a strategy. It does not assume any numerical value for them. -/
theorem theoremC (t : Traces) {a b n j k : Nat}
    (hk : K (max a b) n j ≤ k)
    (funded : a ≤ budget k → b ≤ budget k →
      Budget.X (budget k) < limit ∧
        Win t.requests limit (Budget.X (budget k)) [] (Budget.X (budget k))) :
    Completed n j ∧ endpoint W n j < limit := by
  obtain ⟨charges,capacity⟩ := fits_mono (K_spec _ _ _).2.1 hk
  obtain ⟨ha,hb⟩ := Nat.max_le.mp charges
  obtain ⟨hp,w⟩ := funded ha hb
  exact iterate n j (Nat.max_le.mp capacity).1 hp (Nat.max_le.mp capacity).2 w


/-- Once the two charges fit, the same table covers both inputs used in A.
Even the larger input leaves the full round budget available. -/
theorem K_diagonal {a k n j : Nat} (hk : K a 0 0 ≤ k)
    (hn : n ≤ 2^k) (hj : 3*j ≤ Budget.X (budget k)) : K a n j ≤ k := by
  have charges := (fits_mono (K_spec a 0 0).2.1 hk).1
  have idx := Budget.tower_index (scale_spec k).1
  have big : k < budget k :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) idx) (Budget.tower_gt _)
  have sq : budget k ≤ budget k ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have cap : 2^k ≤ Budget.X (budget k) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact (K_spec a n j).2.2 k (Nat.le_trans (K_spec a 0 0).1 hk)
    ⟨charges,Nat.max_le.mpr ⟨Nat.le_trans hn cap,hj⟩⟩

theorem one_fits (k) : 3*1 ≤ Budget.X (budget k) := by
  have large : 4096 ≤ budget k :=
    Budget.large_L (Budget.height_min (Budget.base_min (scale k)))
  exact Nat.le_trans (by omega) (budget_le_X k)
end Consequences.TreeColor
