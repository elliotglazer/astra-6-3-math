import LTF.A.ArithmeticNum
import LTF.A.TruthPA
import LTF.GROWTH.Threshold

/-! The bounded initial segment of the comparison argument, using the arithmetic
and the period certificate of B. Hu's Laver reflection formalization. -/
namespace LTF.GROWTH.LocalTrial
open LTF.A.Model
open Laver.Arith (Form BForm PA empty push matrix)
variable {M : Type} [Ops M] [IsPA M]

theorem bounded {n : Nat} (p : BForm n) (e : Fin n → Nat) :
    sat (fun i ↦ (num (e i) : M)) p.toForm ↔ p.eval e := by
  let σ : Laver.Arith.Sub n 0 := fun i ↦ .num (e i)
  have b := LTF.A.Outer.verify p σ
  have eq : (p.toForm.sub σ).eval empty ↔ p.eval e :=
    (Form.eval_sub ..).trans (BForm.toForm_correct e p)
  have ev := sat_sub (M := M) Fin.elim0 σ p.toForm
  constructor
  · intro h
    exact eq.mp (Classical.byContradiction fun f ↦
      (show ¬ sat (M := M) Fin.elim0 (p.toForm.sub σ) from sound (b.2 f) _) (ev.mpr h))
  · exact fun h ↦ ev.mp (sound (b.1 (eq.mpr h)) _)

theorem standard {k s : Nat} (h : Hit (num k : M) (num s)) :
    1 ≤ s ∧ 2^k ≤ Laver.period s := by
  obtain ⟨c,w⟩ := (sat_ex ..).mp h
  have small : lt c (num ((2^s+1)^(2^s*2^s))) := by
    simp only [matrix,Laver.Arith.certF,BForm.toForm,sat_and] at w
    rw [num_pow,num_add,num_mul,num_pow]
    exact w.2.1
  obtain ⟨d,_,rfl⟩ := lt_num_iff.mp small
  apply Laver.Certificate.cert_sound (code := d)
  apply (Laver.Arith.matrix_correct ..).mp
  apply (bounded (M := M) _ _).mp
  have eq : (fun i ↦ (num ((push d (push s (push k empty))) i) : M)) =
      ext (num d) (ext (num s) (ext (num k) Fin.elim0)) := by
    funext i
    refine Fin.cases rfl (fun j ↦ ?_) i
    refine Fin.cases rfl (fun l ↦ ?_) j
    exact Fin.cases rfl (fun l ↦ Fin.elim0 l) l
  rwa [eq]

def result (p : BForm 2) (x y : M) := sat (ext y (ext x Fin.elim0)) p.toForm

theorem result_num {p : BForm 2} {x y : Nat} (h : p.eval (push y (push x empty))) :
    result p (num x : M) (num y) := by
  have eq : (fun i ↦ (num ((push y (push x empty)) i) : M)) =
      ext (num y) (ext (num x) Fin.elim0) := by
    funext i
    refine Fin.cases rfl (fun j ↦ ?_) i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) j
  unfold result; rw [← eq]; exact (bounded (M := M) p _).mpr h

/-- Slot 0 is y, slot 1 is x, slot 2 is the supplied level t, slot 3 is k. -/
def comparison (c : Nat) (p : BForm 2) : Form 0 :=
  .all (.imp (.neg (.lt (.var 0) (.num c))) (.all (.imp reach
    (.all (.imp (.neg (.lt (.var 2) (.var 0)))
      (.ex (.and (.lt (.add (.var 0) (.num 1)) (.var 2))
        (p.toForm.sub (Fin.cases (.var 0) (fun _ ↦ .var 1))))))))))

theorem comparison_iff (c : Nat) (p : BForm 2) :
    sat (M := M) Fin.elim0 (comparison c p) ↔
    ∀ k : M, le (num c) k → ∀ t, Hit k t → ∀ x, le x k →
      ∃ y, lt (S y) t ∧ result p x y := by
  unfold comparison
  simp only [sat, sat_ex, sat_and, sat_sub]
  have leq (x y : M) : ¬lt y x ↔ le x y := ⟨le_of_not_lt,not_lt_of_le⟩
  simp only [val,leq]
  apply forall_congr'; intro k
  apply imp_congr Iff.rfl
  apply forall_congr'; intro t
  apply imp_congr Iff.rfl
  apply forall_congr'; intro x
  apply imp_congr Iff.rfl
  apply exists_congr; intro y
  apply and_congr Iff.rfl
  unfold result
  apply iff_of_eq
  congr 1
  funext i
  refine Fin.cases rfl (fun j ↦ ?_) i
  exact Fin.cases rfl (fun j ↦ Fin.elim0 j) j

def TrueAt (p : BForm 2) (k : Nat) :=
  ∀ t, 1 ≤ t → 2^k ≤ Laver.period t → ∀ x, x ≤ k →
    ∃ y, y+1 < t ∧ p.eval (push y (push x empty))

/-- A single standard test bounds the only potentially nonstandard level in the premise. -/
theorem initial {p : BForm 2} {k s : Nat} {t x : M} (truth : TrueAt p k)
    (hs : 1 ≤ s) (test : 2^k ≤ Laver.period s)
    (ht : Hit (num k) t) (hx : le x (num k)) :
    ∃ y, lt (S y) t ∧ result p x y := by
  have a : lt x (num (k+1)) := by rw [numeral]; exact lt_succ.mpr hx
  obtain ⟨i,hi,rfl⟩ := lt_num_iff.mp a
  have witness (u : Nat) (pos : 1 ≤ u) (ok : 2^k ≤ Laver.period u) (low : le (num u) t) :
      ∃ y, lt (S y) t ∧ result p (num i) y := by
    obtain ⟨y,small,e⟩ := truth u pos ok i (by omega)
    exact ⟨num y,lt_of_lt_of_le (by rw [← numeral]; exact num_lt.mpr small) low,result_num e⟩
  by_cases h : lt t (num s)
  · obtain ⟨u,_,rfl⟩ := lt_num_iff.mp h
    exact witness u (standard ht).1 (standard ht).2 (le_refl _)
  · exact witness s hs test (le_of_not_lt h)

#print axioms standard
#print axioms comparison_iff
#print axioms initial

/-- Equivalence over all PA models with testing only the least level, without LT. -/
theorem least_iff (c : Nat) (p : BForm 2) :
    sat (M := M) Fin.elim0 (comparison c p) ↔
    ∀ k : M, le (num c) k → ∀ t, Least k t → ∀ x, le x k →
      ∃ y, lt (S y) t ∧ result p x y := by
  rw [comparison_iff]
  constructor
  · exact fun h k hk t ht ↦ h k hk t ht.1
  · intro h k hk t ht x hx
    obtain ⟨s,u,v⟩ := E.Coded.PAQuery.least_hit (hit_def k) ht
    obtain ⟨y,hy,q⟩ := h k hk s ⟨u,v⟩ x hx
    exact ⟨y,lt_of_lt_of_le hy (le_of_not_lt (fun e ↦ v t e ht)),q⟩

#print axioms least_iff
end LTF.GROWTH.LocalTrial
