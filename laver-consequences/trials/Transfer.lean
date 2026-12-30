import Product
import Obstruction

/-! Transfer of Hu's trial conditions across a varying sequence of PA models. -/
namespace TrialLimit.Ultra
open LTF.A.Model LTF.GROWTH LTF.GROWTH.LocalTrial
open LTF.E.Coded.PAQuery (Digit Act ColumnM Entry)
variable (U : Ultra) {A : Nat → Type} [∀ i, Ops (A i)]

theorem digits (s b i x : ∀ n, A n) :
    Digit (U.cls s) (U.cls b) (U.cls i) (U.cls x) ↔
      U.big (fun n ↦ Digit (s n) (b n) (i n) (x n)) := by
  unfold Digit
  apply U.conj Iff.rfl
  apply U.ex; intro q
  apply U.conj Iff.rfl
  apply U.ex; intro r
  apply U.conj Iff.rfl
  exact U.eqv b (fun n ↦ add (r n) (mul (pow (s n) (i n)) (add (x n) (mul (s n) (q n)))))

theorem col (h s b : ∀ n, A n) :
    ColumnM (U.cls h) (U.cls s) (U.cls b) ↔
      U.big (fun n ↦ ColumnM (h n) (s n) (b n)) := by
  unfold ColumnM
  apply U.all; intro j
  apply U.imp Iff.rfl
  apply U.ex; intro a
  apply U.ex; intro d
  exact U.conj (U.digits s b j a) (U.conj (U.digits s b (fun i ↦ S (j i)) d) Iff.rfl)

omit [∀ i, Ops (A i)] in
theorem nullEnv : (Fin.elim0 : Fin 0 → U.Domain A) =
    U.env (fun i ↦ (Fin.elim0 : Fin 0 → A i)) := funext fun i ↦ Fin.elim0 i

theorem action (s b k x y : ∀ n, A n) :
    Act (U.cls s) (U.cls b) (U.cls k) (U.cls x) (U.cls y) ↔
      U.big (fun n ↦ Act (s n) (b n) (k n) (x n) (y n)) := by
  unfold Act LTF.E.Coded.PAQuery.Entry
  apply U.conj Iff.rfl
  apply U.ex; intro z
  apply U.conj (U.digits (fun i ↦ S (pow (num 2) (s i))) b
    (fun i ↦ add (pow (num 2) (x i)) (mul (pow (num 2) (s i)) (k i))) z)
  apply U.conj Iff.rfl
  apply U.conj
  · apply U.ex; intro v; exact U.eqv z (fun i ↦ mul (pow (num 2) (y i)) (v i))
  · apply U.neg; apply U.ex; intro v
    exact U.eqv z (fun i ↦ mul (pow (num 2) (S (y i))) (v i))

theorem orbit (s b h d : ∀ n, A n) :
    Trial.Orbit (U.cls s) (U.cls b) (U.cls h) (U.cls d) ↔
      U.big (fun n ↦ Trial.Orbit (s n) (b n) (h n) (d n)) := by
  unfold Trial.Orbit
  apply U.conj (U.col h s d)
  apply U.ex; intro k
  apply U.ex; intro start
  apply U.conj Iff.rfl
  apply U.conj Iff.rfl
  apply U.conj (U.digits s d (fun _ ↦ num 0) start)
  apply U.conj
  · apply U.all; intro x
    exact U.imp Iff.rfl (U.action s b k x x)
  · apply U.all; intro j
    apply U.imp Iff.rfl
    apply U.ex; intro u
    apply U.ex; intro v
    exact U.conj (U.digits s d j u)
      (U.conj (U.digits s d (fun i ↦ S (j i)) v) (U.action s b k u v))

theorem leq (x y : ∀ i, A i) :
    le (U.cls x) (U.cls y) ↔ U.big (fun i ↦ le (x i) (y i)) :=
  U.disj Iff.rfl (U.eqv x y)

theorem table (s t : ∀ i, A i) :
    LTF.TOP3.Trial.Table (U.cls s) (U.cls t) ↔
      U.big (fun i ↦ LTF.TOP3.Trial.Table (s i) (t i)) := by
  unfold LTF.TOP3.Trial.Table
  rw [U.nullEnv,U.env_ext,U.env_ext,U.los]

theorem realizes (e : ∀ i, Fin 33 → A i) (l : ∀ i, A i) :
    Trial.Realizes (U.env e) (U.cls l) ↔
      U.big (fun i ↦ Trial.Realizes (e i) (l i)) := by
  let v (j : Fin 33) := fun i ↦ e i j
  unfold Trial.Realizes
  apply U.conj (U.eqv (fun i ↦ S (e i 32)) l)
  apply U.conj Iff.rfl
  apply U.conj (U.leq l (v 27))
  apply U.conj (U.eqv (fun i ↦ S (e i 30)) (v 27))
  apply U.conj (U.table (v 26) (v 25))
  apply U.conj (U.digits (v 26) (v 28) (v 30) (v 22))
  apply U.conj (U.digits (v 26) (v 28) (v 27) (v 21))
  apply U.conj (U.digits (fun i ↦ pow (e i 26) (S (e i 27))) (v 29) (fun _ ↦ num 0) (v 24))
  apply U.conj (U.orbit (v 26) (v 25) (v 27) (v 28))
  apply U.conj (U.los e _)
  exact U.conj (U.los e _) (U.los e _)

theorem segment (h s t u v : ∀ i, A i) :
    LTF.TOP3.Command.segment (U.cls h) (U.cls s) (U.cls t) (U.cls u) (U.cls v) ↔
      U.big (fun i ↦ LTF.TOP3.Command.segment (h i) (s i) (t i) (u i) (v i)) := by
  unfold LTF.TOP3.Command.segment
  rw [U.nullEnv,U.env_ext,U.env_ext,U.env_ext,U.env_ext,U.env_ext,U.los]

theorem fits (e : ∀ i, Fin 33 → A i) (x : ∀ i, A i) :
    Trial.Fits (U.env e) (U.cls x) ↔ U.big (fun i ↦ Trial.Fits (e i) (x i)) := by
  let v (j : Fin 33) := fun i ↦ e i j
  let b := fun i ↦ pow (e i 26) (S (e i 30))
  unfold Trial.Fits Trial.FitsAt
  apply U.ex; intro w
  apply U.ex; intro z
  apply U.conj (U.digits b w (fun _ ↦ num 0) z)
  apply U.conj
  · apply U.all; intro j
    apply U.imp (U.leq j (v 30))
    apply U.ex; intro a
    exact U.conj (U.digits (v 26) (v 28) j a) (U.digits (v 26) z j a)
  apply U.conj
  · apply U.all; intro j
    apply U.imp (U.leq j x)
    apply U.ex; intro a
    apply U.ex; intro top
    apply U.conj (U.digits b w j a)
    apply U.conj (U.col (v 30) (v 26) a)
    exact U.conj (U.digits (v 26) a (v 30) top) Iff.rfl
  · apply U.all; intro j
    apply U.imp Iff.rfl
    apply U.ex; intro a
    apply U.ex; intro d
    apply U.conj (U.digits b w j a)
    exact U.conj (U.digits b w (fun i ↦ S (j i)) d) (U.segment (v 30) (v 26) (v 25) a d)

theorem payoff (p : Laver.Arith.BForm 2) (x s : ∀ i, A i) :
    (∃ y, lt y (U.cls s) ∧ result p (U.cls x) y) ↔
      U.big (fun i ↦ ∃ y, lt y (s i) ∧ result p (x i) y) := by
  apply U.ex; intro y
  apply U.conj Iff.rfl
  unfold result
  rw [U.nullEnv,U.env_ext,U.env_ext,U.los]

#print axioms realizes
#print axioms fits
#print axioms payoff
end TrialLimit.Ultra
