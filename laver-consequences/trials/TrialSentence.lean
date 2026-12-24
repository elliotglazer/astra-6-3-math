import Uniform
import LTF.D.Bind

/-! An arithmetic sentence for a fixed standard length. We reuse Hu's 33
slots and his column, action, table, chain and cell formulas. The orbit
may start at the first moved point of any nonidentity row. -/
namespace LTF.GROWTH.LocalTrial.Sentence
open LTF.A.Model
open Laver.Arith (Form Term BForm PA)
open LTF.D.Internal (readF actionF close)
open LTF.D.Internal.Supply (slots usable chain tableOK column edge)
open LTF.E.Coded.PAQuery (sat_read sat_column sat_action)
variable {M : Type} [Ops M] {n : Nat}

def orbit (s c h b : Term n) : Form n :=
  .and (column h s b) (.ex (.ex (
    let k := Term.var (n := n+2) 1
    let a := Term.var (n := n+2) 0
    let S := s.lift.lift
    let C := c.lift.lift
    let B := b.lift.lift
    .and (.lt (.num 0) k) <| .and (.lt k (.pow (.num 2) S)) <|
    .and (readF S B (.num 0) a) <|
    .and (.all (.imp (.lt (.var 0) a.lift)
      (actionF S.lift C.lift k.lift (.var 0) (.var 0)))) <|
    .all (.imp (.lt (.var 0) h.lift.lift.lift) <| .ex <| .ex <|
      let d := S.lift.lift.lift
      let t := B.lift.lift.lift
      .and (readF d t (.var 2) (.var 1)) <|
      .and (readF d t (.add (.var 2) (.num 1)) (.var 0)) <|
      actionF d C.lift.lift.lift k.lift.lift.lift (.var 1) (.var 0)))))

theorem orbitAt (e : Fin n → M) (s c h b : Term n) :
    sat e (orbit s c h b) ↔ Trial.Orbit (val e s) (val e c) (val e h) (val e b) := by
  simp only [orbit,Trial.Orbit,sat_and,sat_column,sat_ex,sat,sat_read,sat_action,val_lift,val]
  <;> rfl

def realizes (l : Nat) : Form 33 :=
  let w := slots.w
  let len := Laver.Arith.next slots.count
  .and (.eq (.add (.var 32) (.num 1)) (.num l)) <|
  .and (.lt (.num 5) (.var 27)) <|
  .and (.neg (.lt (.var 27) (.num l))) <|
  .and (.eq (.add (.var 30) (.num 1)) (.var 27)) <|
  .and (tableOK (.var 26) (.var 25)) <|
  .and (readF (.var 26) (.var 28) (.var 30) (.var 22)) <|
  .and (readF (.var 26) (.var 28) (.var 27) (.var 21)) <|
  .and (readF (.pow (.var 26) (.add (.var 27) (.num 1))) (.var 29) (.num 0) (.var 24)) <|
  .and (orbit (.var 26) (.var 25) (.var 27) (.var 28)) <|
  .and (usable len w.H w.s w.M slots.B slots.X) <|
  .and (chain len w.H w.s w.M w.P slots.X) w.result

theorem realizesAt [IsPA M] (e : Fin 33 → M) (l : Nat) :
    sat e (realizes l) ↔ Trial.Realizes e (num l) := by
  have leq (x y : M) : ¬lt y x ↔ le x y := ⟨le_of_not_lt,not_lt_of_le⟩
  simp only [realizes,Trial.Realizes,sat_and,sat,sat_read,TOP3.Trial.tableAt,orbitAt,val,leq]
  <;> rfl

/-- Substitute into exactly the five-variable edge used by FitsAt. -/
def segment (h s c u v : Term n) : Form n :=
  (edge (n := 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)).sub
    (Fin.cases v (Fin.cases u (Fin.cases c (Fin.cases s (fun _ ↦ h)))))

theorem segmentAt (e : Fin n → M) (h s c u v : Term n) :
    sat e (segment h s c u v) ↔ TOP3.Command.segment
      (val e h) (val e s) (val e c) (val e u) (val e v) := by
  unfold segment TOP3.Command.segment
  rw [sat_sub]
  apply iff_of_eq
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 => rfl

/-- The two outer witnesses encode the path and its first column.
Here h is the shortened height, one less than the trial height. -/
def fits (s c h b t x : Term n) : Form n :=
  let base := Term.pow s (.add h (.num 1))
  .ex <| .ex <|
    let W := Term.var (n := n+2) 1
    let z := Term.var (n := n+2) 0
    let H := h.lift.lift.lift
    let S := s.lift.lift.lift
    let D := base.lift.lift.lift.lift.lift
    let path := W.lift.lift.lift
    .and (readF base.lift.lift W (.num 0) z) <|
    .and (.all (.imp (.neg (.lt H (.var 0))) <| .ex <|
      .and (readF S.lift b.lift.lift.lift.lift (.var 1) (.var 0))
        (readF S.lift z.lift.lift (.var 1) (.var 0)))) <|
    .and (.all (.imp (.neg (.lt x.lift.lift.lift (.var 0))) <| .ex <| .ex <|
      .and (readF D path (.var 2) (.var 1)) <|
      .and (column H.lift.lift S.lift.lift (.var 1)) <|
      .and (readF S.lift.lift (.var 1) H.lift.lift (.var 0))
        (.lt (.var 0) t.lift.lift.lift.lift.lift))) <|
    .all (.imp (.lt (.var 0) x.lift.lift.lift) <| .ex <| .ex <|
      .and (readF D path (.var 2) (.var 1)) <|
      .and (readF D path (.add (.var 2) (.num 1)) (.var 0)) <|
      segment H.lift.lift S.lift.lift c.lift.lift.lift.lift.lift (.var 1) (.var 0))

theorem fitsAt [IsPA M] (e : Fin n → M) (s c h b t x : Term n) :
    sat e (fits s c h b t x) ↔ Trial.FitsAt (val e s) (val e c) (val e h)
      (val e b) (val e t) (val e x) := by
  have leq (x y : M) : ¬lt y x ↔ le x y := ⟨le_of_not_lt,not_lt_of_le⟩
  simp only [fits,Trial.FitsAt,sat_ex,sat_and,sat,sat_read,sat_column,segmentAt,val_lift,val,leq]
  <;> rfl

theorem closeAt (p : Form n) :
    sat (M := M) Fin.elim0 (close p) ↔ ∀ e : Fin n → M, sat e p := by
  induction n with
  | zero =>
    rw [close]
    refine ⟨fun h e ↦ ?_,fun h ↦ h Fin.elim0⟩
    have eq : e = Fin.elim0 := funext (fun i ↦ Fin.elim0 i)
    exact eq.symm ▸ h
  | succ n ih =>
    rw [close,ih]
    refine ⟨fun h e ↦ ?_,fun h e x ↦ h (ext x e)⟩
    have eq : ext (e 0) (fun i : Fin n ↦ e i.succ) = e := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [← eq]
    exact h _ _

/-- After binding x and y, the level in slot 26 is in slot 28. -/
def noBad (l : Nat) (p : BForm 2) : Form 0 :=
  close <| Form.imp (realizes l) <| .all <|
    .imp (fits (.var 27) (.var 26) (.var 31) (.var 29) (.var 24) (.var 0)) <|
    .ex <| .and (.lt (.var 0) (.var 28))
      (p.toForm.sub (Fin.cases (.var 0) (fun _ ↦ .var 1)))

theorem noBadAt [IsPA M] (l : Nat) (p : BForm 2) :
    sat (M := M) Fin.elim0 (noBad l p) ↔
      ∀ e : Fin 33 → M, Trial.Realizes e (num l) →
        ∀ x, Trial.Fits e x → Reaches p x e := by
  rw [noBad,closeAt]
  simp only [sat,realizesAt,fitsAt,sat_ex,sat_and,sat_sub,val]
  apply forall_congr'; intro e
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

theorem provable (l : Nat) (p : BForm 2) :
    PA (noBad l p) ↔ Certificate p l :=
  ⟨fun d _ _ _ ↦ (noBadAt l p).mp (sound d _),
   fun h ↦ completeness (fun M _ _ ↦ (noBadAt l p).mpr (h M))⟩

#print axioms noBadAt
#print axioms provable
end LTF.GROWTH.LocalTrial.Sentence
