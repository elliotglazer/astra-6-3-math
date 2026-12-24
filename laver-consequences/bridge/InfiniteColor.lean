import PathModel
import PathBar
import RecordTerm

/-! Exact standard equivalence with the infinite theorem, and a
metered source deduction in the forward direction from the path sentence. -/
namespace Consequences.Route
open ZOmega TraceFormula Transfer SearchTrace ColorBar ColorArithmetic Hindman

variable {r : Nat}

def answer (c : Nat → Fin r) (i : Nat) :=
  if (c (i/r)).val = i%r then 1 else 0

def encode (c : Nat → Fin r) : Nat → Nat
  | 0 => 1
  | i+1 => 2 * encode c i + answer c i

theorem encoded (c : Nat → Fin r) : Path (encode c) :=
  ⟨rfl,fun k ↦ ⟨answer c k,by unfold answer; split <;> decide,rfl⟩⟩

theorem agrees_encode (c : Nat → Fin r) (k : Nat) :
    agrees r (encode c k) (encode c k) (fun i ↦ (c i).val) := by
  have h := encoded c
  refine ⟨k,Nat.lt_succ_of_lt (large h _),level h _,fun i hi _ ↦ ?_⟩
  rw [stable h hi,encode,digit,Nat.pow_zero,Nat.div_one,Nat.add_comm,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show answer c i < 2 by
      unfold answer; split <;> decide)]
  simp [answer]

theorem diagonal (u : S.sat (paths D) S.empty) (c : Nat → Fin r) :
    ∃ m, found r m c := by
  obtain ⟨k,ok⟩ := paths_iff.mp u r _ (encoded c)
  have hr := Nat.lt_of_le_of_lt (Nat.zero_le _) (c 0).isLt
  exact ⟨_,((ColorBar.spec hr).mp ok).2 c (agrees_encode c k)⟩

/-- Recover arbitrary finite palettes and arbitrary lengths from
one diagonal request. No uniform finite coloring theorem is used. -/
theorem equivalence : S.sat (paths D) S.empty ↔ Bare := by
  refine ⟨?_,fun b ↦ paths_iff.mpr (fun r _ h ↦ meets b h r)⟩
  intro u α palette c hc d
  let r := max palette.length d
  have index (i) := List.mem_iff_get.mp (hc i)
  let f (i) : Fin r :=
    ⟨(index i).choose.val,Nat.lt_of_lt_of_le (index i).choose.isLt (Nat.le_max_left _ _)⟩
  let decode (a : Fin r) := palette[a.val]?.getD (c 0)
  have eq (i) : decode (f i) = c i := by
    simp only [decode,f,List.getElem?_eq_getElem (index i).choose.isLt,Option.getD_some]
    exact (index i).choose_spec
  obtain ⟨_,l,len,pos,ord,⟨a,mono⟩,_⟩ := diagonal u f
  have sub := List.take_sublist d l
  refine ⟨l.take d,by simp [len,r]; omega,fun _ h ↦ pos _ (sub.subset h),
    ord.sublist sub,decode a,fun s hs ne ↦ ?_⟩
  obtain ⟨sum,prod⟩ := mono s (hs.trans sub) ne
  exact ⟨(eq _).symm.trans (congrArg decode sum),(eq _).symm.trans (congrArg decode prod)⟩

open ColorFormula Bar

theorem size : nodes (paths D) = 859 := by rw [paths_size,ColorBar.sizes.1]

theorem cost : ∃ k, Frame [paths D,(bar D).neg] k ∧ charge D k = 316336 ∧
    (Proves (paths D) → Proves (bar D)) := by
  have t := reduce D
  rw [ColorBar.sizes.1] at t
  exact t

theorem history_cost :
    ∃ k i j, Frame [paths D,(bar D).neg] k ∧ Frame (premises formula D) i ∧
      Frame (assumptions formula) j ∧ charge D k + supplement i j = 2144382 ∧
      (Proves (paths D) → Refute finish) := by
  obtain ⟨k,f,e,t⟩ := cost
  obtain ⟨i,j,a,b,c,g⟩ := certificate
  exact ⟨k,i,j,f,a,b,by rw [e,c],fun h ↦ g (t h)⟩

def pureCharge (k i : Nat) :=
  charge D k + (costOf formula D i + fee (first formula D) [Bar.join D,(simple formula).neg] +
    fee (Bar.join D) [(simple formula).neg])

theorem pure_cost (h : Nat) :
    ∃ k i c, Frame [paths D,(bar D).neg] k ∧ Frame (premises formula D) i ∧
      Crossing.Paid formula (Crossing.term h) c ∧
      pureCharge k i + c = 2215725 + 236*h ∧
      (Proves (paths D) → Proves (first formula D) → Proves (Bar.join D) →
        Proves (Crossing.demand formula (Crossing.term h))) := by
  obtain ⟨k,f,e,t⟩ := cost
  obtain ⟨i,a,b,g⟩ := ColorBar.pure_cost
  have c := Crossing.color_cost h
  refine ⟨k,i,_,f,a,c,?_,fun u v w ↦ ?_⟩
  · unfold pureCharge
    rw [e,b]
    omega
  obtain ⟨_,_,_,_,_,_,finish⟩ := c
  exact finish (g (t u) v w)

open Budget TreeColor in
theorem five {a b x j : Nat} (ha : a ≤ tower 249) (hb : b ≤ tower 249)
    (low : max x (3*j) ≤ tower 250) :
    K (max (a+695584) (b+2144382)) x j = 5 := by
  have small : 4096 ≤ tower 249 :=
    Nat.le_trans (show 4096 ≤ tower 4 from by decide) (tower_mono (by decide))
  have large := Budget.square (n := tower 249) (by omega)
  have gap := Nat.mul_le_mul_left (tower 249) small
  rw [Nat.pow_two] at large
  rw [← tower_succ] at large
  change 3 * (tower 249 * tower 249) < tower 250 at large
  apply K_five
  exact Nat.max_le.mpr ⟨by omega,low⟩

#print axioms equivalence
#print axioms size
#print axioms cost
#print axioms history_cost
#print axioms pure_cost
#print axioms five

end Consequences.Route
