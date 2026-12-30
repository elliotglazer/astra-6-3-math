import Obstruction

/-! Truncate a concrete Hu trial by changing only its length slot. -/
namespace LTF.GROWTH.LocalTrial
open LTF.A.Model
open Laver.Arith (Term Form BForm)
open LTF.D.Internal (below)
open LTF.E.Coded.PAQuery (sat_below)
open LTF.D.Internal.Supply (slots usable chain)

namespace Prefix
variable {M : Type} [Ops M] {n : Nat} {e d : Fin n → M} {i : Fin n}

def freeTerm (i : Fin n) : Term n → Bool
  | .var j => j != i
  | .num _ => true
  | .add x y | .mul x y | .pow x y => freeTerm i x && freeTerm i y

def avoids {n} (i : Fin n) : Form n → Bool
  | .eq x y | .lt x y => freeTerm i x && freeTerm i y
  | .neg p => avoids i p
  | .imp p q => avoids i p && avoids i q
  | .all p => avoids i.succ p

def Agree (i : Fin n) (e d : Fin n → M) := ∀ j, j ≠ i → e j = d j

omit [Ops M] in
theorem Agree.extends (a : Agree i e d) (x : M) :
    Agree i.succ (ext x e) (ext x d) := by
  intro j
  cases j using Fin.cases with
  | zero => exact fun _ ↦ rfl
  | succ j => exact fun h ↦ a j (fun b ↦ h (congrArg Fin.succ b))

theorem Agree.term (a : Agree i e d) (t : Term n) (h : freeTerm i t = true) :
    val e t = val d t := by
  induction t with
  | var j => exact a j (by simpa [freeTerm] using h)
  | num => rfl
  | add t u ht hu | mul t u ht hu | pow t u ht hu =>
    simp only [freeTerm,Bool.and_eq_true] at h
    rw [val,val,ht h.1,hu h.2]

theorem Agree.form (a : Agree i e d) (p : Form n) (h : avoids i p = true) :
    sat e p ↔ sat d p := by
  induction p with
  | eq t u | lt t u =>
    simp only [avoids,Bool.and_eq_true] at h
    rw [sat,sat,a.term t h.1,a.term u h.2]
  | neg _ ih => exact not_congr (ih a h)
  | imp _ _ ih jh =>
    simp only [avoids,Bool.and_eq_true] at h
    exact imp_congr (ih a h.1) (jh a h.2)
  | all _ ih => exact forall_congr' fun x ↦ ih (a.extends x) h

theorem smaller [IsPA M] (a : Agree i e d) {t : Term n} {p : Form (n+1)}
    (h : sat e (below t p)) (b : le (val d t) (val e t)) (free : avoids i.succ p = true) :
    sat d (below t p) := by
  rw [sat_below] at h ⊢
  exact fun j hj ↦ ((a.extends j).form p free).mp (h j (lt_of_lt_of_le hj b))

end Prefix

variable {M : Type} [Ops M] [IsPA M] {a l : M} {e : Fin 33 → M}

/-- Slot 32 is the length minus one. The two universal bounds decrease,
and neither body nor the moving cell formulas inspect this slot. -/
theorem shorten (ok : Trial.Realizes e l) (ha : lt (num 0) a) (h : le a l) :
    ∃ d : Fin 33 → M, Trial.Realizes d a ∧ d 26 = e 26 ∧ d 27 = e 27 ∧
      ∀ x, Trial.Fits d x ↔ Trial.Fits e x := by
  obtain ⟨v,rfl⟩ := pos_is_succ ha
  let d := fun j : Fin 33 ↦ if j = 32 then v else e j
  have agree : Prefix.Agree 32 e d := fun j r ↦ by simp [d,r]
  obtain ⟨len,big,sz,pr,tab,f,g,u,o,avail,walk,cells⟩ := ok
  have low : le (S v) (S (e 32)) := len.symm ▸ h
  refine ⟨d,⟨rfl,big,le_trans h sz,pr,tab,f,g,u,o,?_,?_,?_⟩,rfl,rfl,fun _ ↦ Iff.rfl⟩
  · unfold usable at avail ⊢
    exact Prefix.smaller agree avail (Small.succMono low) (by rfl)
  · unfold chain at walk ⊢
    exact Prefix.smaller agree walk low (by rfl)
  · exact (agree.form slots.w.result (by rfl)).mp cells

#print axioms shorten
end LTF.GROWTH.LocalTrial
