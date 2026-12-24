import TargetSyntax
import ValueTransfer

/-! The target formulas evaluate in the internal ω, including nonstandard numbers.
The slot conventions follow Hu's ArithmeticCopy and ValueSemantics. -/
namespace LTF.GROWTH.LocalTrial.Trace.Tape
open B.Fm B.ArithGraph
open Laver.Arith (Term BForm)
variable {X : Type} {r : X → X → Prop} {n j z : Nat} {s : Nat → X}
  {e : Fin n → Numbers r}

def Align (e : Fin n → Numbers r) (s : Nat → X) :=
  ∀ (i : Fin n) (l : Nat), n = l + (i.val + 1) → s (l+3) = (e i).val

private theorem Align.keep (h : Align e s) (hj : n ≤ j) (x : X) :
    Align e (setAt s (j+3) x) := by
  intro i l eq
  exact (ite_eq_right (show l+3 ≠ j+3 by omega)).trans (h i l eq)

theorem Align.push (h : Align e s) (x : Numbers r) :
    Align (extendVal x e) (setAt s (n+3) x.val) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    intro l hl
    change n+1 = l+(0+1) at hl
    have : l = n := by omega
    subst l
    exact ite_eq_left rfl
  | succ i =>
    intro l hl
    change n+1 = l+(i.val+1+1) at hl
    exact (ite_eq_right (show l+3 ≠ n+3 by omega)).trans (h i l (by omega))

private theorem andSat (p q : B.Fm) :
    Holds r s (both p q) ↔ Holds r s p ∧ Holds r s q := B.holds_andF p q

private theorem exSat (i : Nat) (p : B.Fm) :
    Holds r s (someAt i p) ↔ ∃ x, Holds r (setAt s i x) p := B.holds_exF i p

private theorem bindSat {i x : Nat} (ne : x ≠ i) (p : B.Fm) :
    Holds r s (bindName i x p) ↔ Holds r (setAt s i (s x)) p := by
  simp [bindName,exSat,andSat,Holds,setAt,ne]

theorem numberSat (s : Nat → X) (d : Nat) :
    Holds r s (number (d+3)) ↔ ∃ y : Numbers r, s (d+3) = y.val := by
  rw [number,bindSat (x := d+3) (i := 0) (by omega),holds_natural]
  change InOmega r (s (d+3)) ↔ _
  exact ⟨fun h ↦ ⟨⟨_,h⟩,rfl⟩,fun ⟨y,h⟩ ↦ h.symm ▸ y.property⟩

private def Stored (e : Fin n → Numbers r) (t : Term n) :=
  ∀ {s : Nat → X} {j z : Nat}, Align e s → n ≤ j → 3 ≤ z → z < j+3 →
    (Holds r s (term j z (requestTerm t)) ↔ TV r (fun i ↦ (e i).val) t (s z))

private theorem twoSat {a b : Term n} (ha : Stored e a) (hb : Stored e b)
    (h : Align e s) (hj : n ≤ j) (P : B.Fm) :
    Holds r s (twoFm j (term (j+2) (j+3) (requestTerm a))
      (term (j+2) (j+1+3) (requestTerm b)) P) ↔
      ∃ x y, TV r (fun i ↦ (e i).val) a x ∧ TV r (fun i ↦ (e i).val) b y ∧
        Holds r (setAt (setAt s (j+3) x) (j+1+3) y) P := by
  simp only [twoFm,exSat,andSat]
  refine exists_congr fun x ↦ exists_congr fun y ↦ ?_
  have h' := (h.keep hj x).keep (j := j+1) (by omega) y
  rw [ha h' (by omega) (by omega) (by omega),hb h' (by omega) (by omega) (by omega)]
  simp [setAt]

private theorem numSat (k : Nat) (hj : n ≤ j) (hz : 3 ≤ z) (lt : z < j+3) :
    Holds r s (term j z (A.Tm.num k : A.Tm n)) ↔ B.IsNum r k (s z) := by
  induction k generalizing j z s with
  | zero =>
    change Holds r s (term j z (A.Tm.zero : A.Tm n)) ↔ _
    rw [term,bindSat (x := z) (i := 0) (by omega),B.holds_nm]
    rfl
  | succ k ih =>
    change Holds r s (term j z ((A.Tm.num k).succ : A.Tm n)) ↔ _
    rw [term,exSat,B.IsNum]
    refine exists_congr fun x ↦ ?_
    rw [andSat,ih (by omega) (by omega) (by omega),
      bindSat (x := j+3) (i := 0) (by omega),bindSat (x := z) (i := 1) (by omega),
      B.holds_succAt]
    simp [setAt,show z ≠ 0 by omega,show z ≠ j+3 by omega]

private theorem stored (e : Fin n → Numbers r) (t : Term n) : Stored e t := by
  induction t with
  | var i =>
    intro s j z h _ _ _
    rw [requestTerm,term,Holds,TV,h i _ (by omega)]
  | num k => exact fun _ hj hz lt ↦ numSat k hj hz lt
  | add a b ha hb | mul a b ha hb | pow a b ha hb =>
    intro s j z h hj hz lt
    rw [requestTerm,term,opFm,twoSat ha hb h hj,TV]
    refine exists_congr fun x ↦ exists_congr fun y ↦ ?_
    rw [bindSat (x := j+3) (i := 0) (by omega),bindSat (x := j+1+3) (i := 1) (by omega),
      bindSat (x := z) (i := 2) (by omega)]
    first | rw [holds_addition] | rw [holds_multiplication] | rw [holds_exponentiation]
    simp [setAt,show z ≠ 0 by omega,show z ≠ 1 by omega,show z ≠ j+3 by omega,
      show z ≠ j+1+3 by omega]

private theorem boundSat (h : Align e s) (t : Term n) (y : Numbers r)
    (hy : ∀ v, TV r (fun i ↦ (e i).val) t v ↔ v = y.val) (P : B.Fm) :
    Holds r s (someAt (n+1+3) (both (term (n+2) (n+1+3) (requestTerm t)) P)) ↔
      Holds r (setAt s (n+1+3) y.val) P := by
  have step (x : X) :
      Holds r (setAt s (n+1+3) x) (term (n+2) (n+1+3) (requestTerm t)) ↔ x = y.val := by
    rw [stored e t (h.keep (j := n+1) (by omega) x) (by omega) (by omega) (by omega),hy]
    simp [setAt]
  simp only [exSat,andSat,step,exists_eq_left]

private theorem guardSat (x : X) (y : Numbers r) :
    Holds r (setAt (setAt s (n+1+3) y.val) (n+3) x) (guardFm n) ↔
      InOmega r x ∧ r x y.val := by
  rw [guardFm,andSat,numberSat,Holds]
  simp [setAt,Subtype.exists]

open A.Model (Ops IsPA add mul pow)
theorem matrixSat {M : Type} [Ops M] [IsPA M] {p : BForm 2} {x : M}
    (l : Labeling r p x) (zf : B.Satisfies r .zf)
    (plus : Computes l.value add (AddGraph r)) (times : Computes l.value mul (MulGraph r))
    (power : Computes l.value pow (PowGraph r)) {n : Nat} {e : Fin n → Numbers r}
    {s : Nat → X} (hs : Align e s) (q : BForm n) :
    Holds r s (matrix (request q)) ↔ Sat r (fun i ↦ (e i).val) q.toForm := by
  induction q generalizing s with
  | eq a b | lt a b =>
    rw [request,matrix,twoSat (stored e a) (stored e b) hs (Nat.le_refl _)]
    simp [BForm.toForm,Sat,Holds,setAt]
  | neg q ih =>
    rw [request,matrix,Holds,ih hs,matrix,BForm.toForm,Sat]
    simp [Holds]
  | imp a b ha hb => rw [request,matrix,Holds,ha hs,hb hs,BForm.toForm,Sat]
  | and a b ha hb => rw [request,matrix,andSat,ha hs,hb hs,BForm.toForm,satAnd]
  | @all n t q ih | @ex n t q ih =>
    obtain ⟨y,_,hy⟩ := termValue l zf plus times power e t
    rw [request,matrix,boundSat hs t y hy,BForm.toForm]
    have low (v : X) := belowTerm _ _ v _ hy
    have body (v : Numbers r) :
        Holds r (setAt (setAt s (n+1+3) y.val) (n+3) v.val) (matrix (request q)) ↔
          Sat r (extendVal v.val (fun i ↦ (e i).val)) q.toForm := by
      have env : (fun i ↦ (extendVal v e i).val) =
          extendVal v.val (fun i ↦ (e i).val) := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [ih ((hs.keep (j := n+1) (by omega) y.val).push v),env]
    first
    | rw [Holds,satAll]
      simp only [Holds.eq_4,guardSat,Sat.eq_4,low]
      exact ⟨fun h v hv ↦ (body v).mp (h _ ⟨v.property,hv⟩),
        fun h v hv ↦ (body ⟨v,hv.1⟩).mpr (h ⟨v,hv.1⟩ hv.2)⟩
    | rw [exSat,satEx]
      simp only [andSat,guardSat,satAnd,low]
      exact ⟨fun ⟨v,⟨h,hv⟩,hb⟩ ↦ ⟨⟨v,h⟩,hv,(body ⟨v,h⟩).mp hb⟩,
        fun ⟨v,hv,hb⟩ ↦ ⟨v.val,⟨v.property,hv⟩,(body v).mpr hb⟩⟩

#print axioms matrixSat
end LTF.GROWTH.LocalTrial.Trace.Tape
