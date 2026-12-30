import Consequences.Basic
import LTF.HUGE.Natural
import LTF.GROWTH.Small.Complete

/-! The long prefix of Theorem 14. Transport a whole motion of the base
column at once. Each step of a three-point line doubles the number of
available motions, without dividing by the per-column cost. -/
namespace LTF.GROWTH.LocalTrial.Long
open scoped LTF.HUGE.Finite
open LTF.A.Model LTF.GROWTH.Small LTF.E.Coded.PAQuery
open Checked Consequences.Lines
variable {s c H K r b x y z n : Nat} {C : Spec s c} {A : Nat → Nat}

theorem splitLe {i j : Nat} (h : i ≤ j) : le i j := Nat.lt_or_eq_of_le h
theorem joinLe {i j : Nat} (h : le i j) : i ≤ j := h.elim Nat.le_of_lt Nat.le_of_eq

theorem restrict (g : Spine C r K A) (h : b ≤ r) : Spine C b K A := by
  have sub : le (tip b) (tip r) := splitLe (Nat.add_le_add_right h 3)
  exact ⟨g.dag,g.zero,g.small,fun e f ↦ g.inc e (le_trans f sub),g.low sub,
    fun i hi ↦ g.next i (lt_of_lt_of_le hi sub)⟩

theorem mapPath {E F : Nat → Nat → Prop} (f : Nat → Nat)
    (move : ∀ {u v}, E u v → F (f u) (f v)) (a : Path E x y n) :
    Path F (f x) (f y) n := by
  induction a with
  | nil => exact .nil
  | snoc _ step ih => exact ih.snoc (move step)

theorem copyMove (h : Move C A H x y) (w : Nat)
    (fix : ∀ i, le i H → J C w (A i) = A i)
    (keep : ∀ i, le i H → J C w (target A H i) = target A H i) :
    Move C A H (J C w x) (J C w y) := by
  obtain ⟨a,low,act⟩ := h
  refine ⟨C.table.star w a,le_trans (.inr (C.table.act_intertwine ..))
    (C.table.act_mono low),?_⟩
  intro i hi
  exact (congrArg (J C (C.table.star w a)) (fix i hi).symm).trans
    ((C.table.act_intertwine ..).trans ((congrArg (J C w) (act i hi)).trans (keep i hi)))

/-- The image of the existing path starts at its old endpoint. The
critical point is above *both* columns, so the same move relation works. -/
theorem duplicate (g : Spine C r K A) (room : H + Scale.delta H < b) (cap : b ≤ r)
    (step : Three C (A b) x y) (p : Path (Move C A H) (A b) x n) :
    Path (Move C A H) x y n := by
  obtain ⟨w,crit,first,last⟩ := step
  have fix (i : Nat) (lo : le i (H + Scale.delta H)) : J C w (A i) = A i :=
    (C.table.fixed_iff (le_of_lt (g.bound (splitLe cap)))).mpr (.inr crit.symm) _
      (g.inc (lt_of_le_of_lt lo room) (le_trans (splitLe cap) (le_of_lt (belowTip _))))
  have q := mapPath (F := Move C A H) (J C w) (fun a ↦ copyMove a w
    (fun i hi ↦ fix i (le_trans hi (le_add_right ..))) (fun _ hi ↦ fix _ (indexLe hi))) p
  rwa [first,last] at q

/-- Read a path from right to left, composing the rows and recording a
trail in Hu's original arithmetic format. -/
theorem march (p : Path (Move C A H) x y n) {d k : Nat}
    (last : Trail (Follows C A H) k 0 d) (cap : le (J C d y) z) :
    ∃ w, Trail (Follows C A H) (k+n) 0 w ∧ le (J C w x) z := by
  induction p generalizing d k with
  | nil => exact ⟨d,last,cap⟩
  | @snoc u v m _ step ih =>
    obtain ⟨w,t,l⟩ := marchStep last cap step
    rw [show k+(m+1) = (k+1)+m by omega]
    exact ih t l

/-- Shift the three control points 0, 1, J(1,N) to positions b,
b + delta, b + delta + 1 of the spine. -/
theorem shuttle (g : Spine C r K A) {d N : Nat} (eq : r = b + (d+1))
    (one : A 1 = 1) (two : A 2 = J C 1 N) :
    ∃ w, J C w 0 = A b ∧ J C w 1 = A r ∧ J C w (J C 1 N) = A (r+1) := by
  have bd : ∀ i : Nat, i ≤ r + 3 → le i (tip r) := fun _ h ↦ splitLe h
  obtain ⟨u,off⟩ := g.offset d
  obtain ⟨v,shift⟩ := g.offset b
  let a := C.table.star K u
  have f (i : Nat) (hi : i ≤ 1) : J C a (A (i+1)) = A (i+d+1) := by
    have pre : J C K (A i) = A (i+1) := g.next i (show i < r+3 by omega)
    have mid : J C u (A i) = A (i+d) := off i (bd _ (by change i+d ≤ r+3; omega))
    rw [← pre]
    exact (C.table.act_intertwine ..).trans ((congrArg (J C K) mid).trans
      (g.next _ (show i+d < r+3 by omega)))
  have next : J C K 0 = 1 := by
    have h := g.next 0 (show 0 < r+3 by omega)
    change J C K (A 0) = A 1 at h
    rw [show A 0 = 0 from g.zero,one] at h
    exact h
  have crit : le 1 (val2 s a) := by
    have e : val2 s a = J C K (val2 s u) := C.table.action_spec ..
    rw [e,← next]
    exact C.table.act_mono (zero_le _)
  have fixes : J C a 0 = 0 :=
    (C.table.fixed_iff (le_trans crit (val2_bound ..))).mpr crit 0 (by exact zero_lt_one)
  obtain ⟨w,h⟩ := TOP3.Command.compose C.table v a
  have comp (x) : J C w x = J C v (J C a x) := h.action x
  have shifts (i) (hi : i+b ≤ r+3) : J C v (A i) = A (i+b) := shift i (bd _ hi)
  have f0 := f 0 (by decide)
  have f1 := f 1 (by decide)
  rw [show 0+1 = 1 by rfl,one] at f0
  rw [show 1+1 = 2 by rfl,two] at f1
  refine ⟨w,?_,?_,?_⟩
  · have t := shifts 0 (by omega)
    rw [show A 0 = 0 from g.zero,Nat.zero_add] at t
    rw [comp,fixes,t]
  · rw [comp,f0,shifts _ (by omega),show 0+d+1+b = r by omega]
  · rw [comp,f1,shifts _ (by omega),show 1+d+1+b = r+1 by omega]

/-- Begin with a row sending the base column to its target. Hu's advance
law identifies its action on the top entry, so the first motion is free. -/
theorem longPrefix (g : Spine C r K A) (room : H + Scale.delta H < b)
    (eq : r = b + Scale.delta H) {N : Nat}
    (one : A 1 = 1) (two : A 2 = J C 1 N)
    (line : Path (Three C 0) 1 (J C 1 N) n) :
    ∃ w, Trail (Follows C A H) (2^n) 0 w ∧ J C w (A b) < s := by
  have cap : b ≤ r := by omega
  obtain ⟨w,u,v,t⟩ := shuttle (b := b) (d := H * 2^H) g eq one two
  have p := mapPath (F := Three C (J C w 0)) (J C w) (fun a ↦ a.move w) line
  rw [u,v,t] at p
  obtain ⟨a,_,advance,act⟩ := g.fixed (H := H) (splitLe
    (show H + Scale.delta H ≤ r by omega))
  have init : Move C A H (A b) (A r) :=
    ⟨a,.inr ((advance b (splitLe (by omega)) (.inr eq.symm)).trans (congrArg A eq.symm)),act⟩
  have start : Path (Move C A H) (A b) (A r) 1 := .snoc .nil init
  obtain ⟨m,tail,len⟩ := doubling start p (fun _ _ _ ↦ duplicate g room cap)
  have path := start.append tail
  rw [len,Nat.one_mul] at path
  have low : lt (A (r+1)) s := g.low (splitLe (show r+1 ≤ r+3 by omega))
  have e : J C 0 (A (r+1)) = A (r+1) := C.table.atZero (le_of_lt low)
  obtain ⟨a,steps,ok⟩ := march path (Trail.nil _ _) (.inr e)
  rw [show (num 0 : Nat) = 0 from rfl,Nat.zero_add] at steps
  exact ⟨a,steps,lt_of_le_of_lt ok low⟩

def reachIndex (H l : Nat) := reserve H l + Scale.delta H

theorem realize {l N : Nat} (g : Spine C (reachIndex H l) K A)
    (tab : TOP3.Trial.Table s c) (pos : 1 < s) (big : 5 < H) (len : 0 < l) (enough : l ≤ H)
    (one : A 1 = 1) (two : A 2 = J C 1 N)
    (line : Path (Three C 0) 1 (J C 1 N) n) :
    ∃ η : Fin 33 → Nat, Trial.Realizes η l ∧ Trial.Fits η (2^n) ∧ η 26 = s := by
  have room : H + Scale.delta H < reserve H l := by
    change H + (H * 2^H + 1) < H + (4 + l*2) * (H * 2^H + 1)
    have := Nat.mul_le_mul_right (H * 2^H + 1) (show 2 ≤ 4 + l*2 by omega)
    omega
  obtain ⟨w,steps,low⟩ := longPrefix g room rfl one two line
  have trim := restrict g (show reserve H l ≤ reachIndex H l from Nat.le_add_right ..)
  obtain ⟨η,ok,_,fits,level⟩ := trim.realize (le_refl _) tab pos big len (splitLe enough)
    (Nat.two_pow_pos n) (le_refl _) steps low
  exact ⟨η,ok,fits,level⟩

#print axioms longPrefix
#print axioms realize
end LTF.GROWTH.LocalTrial.Long
