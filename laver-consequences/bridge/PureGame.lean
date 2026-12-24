import Concrete
import RecordTerm

/-! Use the three replies directly. The witness for the predecessor
may be arbitrary at zero, so retain the actual game peak throughout. -/
namespace Consequences.Crossing
open SearchTrace Game TreeColor Forest Hindman Budget Tables LaverLowerBounds.FiniteTable

def requests (h : Nat) : Requests Call where
  inputs _ := 1
  replies _ := 3
  tests _ := 0
  matrix op u v _ := match u,v with
    | [x],[y,z,c] => accept h op x y z c
    | _,_ => False

variable {h limit p r : Nat} {hist : List (Commitment Call)}

theorem step (op : Call) {x} (le : x ≤ p) (hp : p < limit)
    (win : Win (requests h) limit (r+1) hist p) :
    ∃ hist' p', answer op x ≤ p' ∧ meaning op x (answer op x) ∧
      raiseBy h (record (answer op x)) ≤ p' ∧ p' < limit ∧
      Win (requests h) limit r hist' p' := by
  obtain ⟨v,len,low,next⟩ := win.2 op [x] ⟨rfl,by simp [le]⟩
  change v.length = 3 at len
  match v with
  | [y,z,c] =>
    have ok : accept h op x y z c := safe_now next _ List.mem_cons_self [] ⟨rfl,by simp⟩
    obtain ⟨first,_,eq⟩ := (accept_iff ..).mp ok
    have valid : meaning op x y := by
      cases op
      · exact (first_tree ..).mp first
      · exact (first_colors ..).mp first
    have ans : y = answer op x := by
      cases op
      · exact Result.eq valid
      · exact Diagonal.eq valid
    simp only [← ans]
    exact ⟨_,_,(peak_le _).2 y List.mem_cons_self,valid,
      by rw [record_eq first,← eq]; exact (peak_le _).2 c (by simp),peak_lt hp low,next⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

theorem raise_add (a b y) : raiseBy (a+b) y = raiseBy a (raiseBy b y) := by
  induction a with
  | zero => rw [Nat.zero_add,raiseBy]
  | succ a ih => rw [Nat.succ_add,raiseBy,ih,raiseBy]

theorem next_height (x h) :
    raiseBy (h+1) x ≤ raiseBy h (record (answer .tree x)) := by
  rw [raise_add]
  apply raise_mono
  have ok := (first_tree x _).mpr (Forest.spec x)
  change 2^x ≤ record (TREE x)
  rw [record_eq ok]
  refine Nat.le_trans ?_ (code_bounds _ _).1
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_succ_of_le (Forest.lower x)))
    (Nat.pow_le_pow_left (by unfold SearchTrace.base; omega) _)

/-- Every remaining TREE call permits h+1 more exponentiations.
Only the numerical peak has to be passed between calls. -/
theorem spare (hp : p < limit) (win : Win (requests h) limit r hist p) :
    raiseBy ((h+1)*r) p < limit := by
  induction r generalizing p hist with
  | zero => simpa only [Nat.mul_zero,raiseBy] using hp
  | succ r ih =>
    obtain ⟨_,_,_,_,hi,lt,next⟩ := step .tree (Nat.le_refl p) hp win
    rw [Nat.mul_succ,raise_add]
    exact Nat.lt_of_le_of_lt (raise_mono _ (Nat.le_trans (next_height p h) hi)) (ih lt next)

def conclusion (h limit r x j : Nat) :=
  Completed x j ∧ endpoint TreeColor.W x j < limit ∧
    (0 < j → raiseBy ((h+1)*(r-3*j)+h) (record (endpoint TreeColor.W x j)) < limit)

theorem run (x j : Nat) (le : x ≤ p) (hp : p < limit)
    (cost : 3*j ≤ r) (win : Win (requests h) limit r hist p) :
    conclusion h limit r x j := by
  have front (x i) : endpoint TreeColor.W x (i+1) = endpoint TreeColor.W (TreeColor.W x) i := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg TreeColor.W ih
  unfold conclusion
  induction j generalizing x p hist r with
  | zero => exact ⟨trivial,Nat.lt_of_le_of_lt le hp,by omega⟩
  | succ j ih =>
    have eq : r = (r-3)+3 := by omega
    rw [eq] at win
    obtain ⟨_,_,a,tree,_,b,w⟩ := step .tree le hp win
    obtain ⟨_,_,c,col,_,d,w⟩ := step .colors a b w
    obtain ⟨_,_,e,last,cert,f,w⟩ := step .tree c d w
    rw [front]
    obtain ⟨rest,low,tail⟩ := ih _ e f (by omega) w
    refine ⟨⟨⟨_,tree,_,col,last⟩,rest⟩,low,fun _ ↦ ?_⟩
    cases j with
    | zero =>
      rw [show r-3*(0+1) = r-3 by omega,raise_add]
      exact Nat.lt_of_le_of_lt (raise_mono _ cert) (spare f w)
    | succ j =>
      rw [show r-3*(j+1+1) = r-3-3*(j+1) by omega]
      exact tail (Nat.succ_pos _)

def charge (a b h : Nat) := max (a+(876712+236*h)) (b+(364906+236*h))

theorem five {a b x j : Nat} (ha : a ≤ tower 249) (hb : b ≤ tower 249)
    (hh : h ≤ tower 249) (low : max x (3*j) ≤ tower 250) :
    K (charge a b h) x j = 5 := by
  have small : 4096 ≤ tower 249 :=
    Nat.le_trans (show 4096 ≤ tower 4 from by decide) (tower_mono (by decide))
  have large := Budget.square (n := tower 249) (by omega)
  have gap := Nat.mul_le_mul_left (tower 249) small
  rw [Nat.pow_two] at large
  rw [← tower_succ] at large
  change 3 * (tower 249 * tower 249) < tower 250 at large
  apply K_five
  unfold charge
  exact Nat.max_le.mpr ⟨by omega,low⟩

variable (F : BinaryFamily) (m : Nat)

def Rules (a b h k : Nat) :=
  charge a b h ≤ TreeColor.budget k →
    ∀ B, ∃ I : Interpretation (requests h) (TreeColor.budget k) (m-1),
      Starts (rows F (m-1)) B I

theorem q_pure {a b x j k : Nat} (hk : K (charge a b h) x j ≤ k)
    (q : QAt F m k) (s : Squares F m (scale k)) (rules : Rules F m a b h k) :
    conclusion h (m-1) (X (TreeColor.budget k)) x j := by
  have lo := scale_low (Nat.le_trans (K_spec _ _ _).1 hk)
  obtain ⟨money,cap⟩ := fits_mono (K_spec _ _ _).2.1 hk
  obtain ⟨low,w⟩ := q_adaptive F m k _ q lo s (requests h) (rules money)
  exact run x j (Nat.max_le.mp cap).1 low (Nat.max_le.mp cap).2 w

theorem q5_pure {a b x j : Nat} (ha : a ≤ tower 249) (hb : b ≤ tower 249)
    (hh : h ≤ tower 249) (low : max x (3*j) ≤ tower 250)
    (q : QAt F m 5) (rules : Rules F m a b h 5) :
    conclusion h (m-1) (X (TreeColor.budget 5)) x j := by
  refine q_pure F m (Nat.le_of_eq (five ha hb hh low)) q ?_ rules
  change Squares F m 0
  intro i E fits
  have : 4 ≤ E := Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.two_pow_pos i)
  rw [Nat.pow_zero] at fits
  omega

#print axioms spare
#print axioms run
#print axioms five
#print axioms q_pure
#print axioms q5_pure

end Consequences.Crossing
