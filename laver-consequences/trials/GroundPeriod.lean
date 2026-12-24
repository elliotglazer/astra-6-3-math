import LTF.A.ArithmeticNum
import LTF.A.TruthPA

namespace LTF.GROWTH.LocalTrial
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M]

/-- A true finite positive period test transfers to every PA model. -/
theorem ground {k s : Nat} (hs : 1 ≤ s) (h : 2^k ≤ Laver.period s) :
    sat (ext (num s : M) (ext (num k) Fin.elim0)) (.ex Laver.Arith.matrix.toForm) := by
  let e := Laver.Arith.push s (Laver.Arith.push k Laver.Arith.empty)
  let σ : Laver.Arith.Sub 2 0 := fun i ↦ .num (e i)
  have d := LTF.A.Ground.ex (LTF.A.Ground.bounded Laver.Arith.matrix)
  have a : Laver.Arith.PA ((Laver.Arith.Form.ex Laver.Arith.matrix.toForm).sub σ) := by
    apply (d.iff_eval σ).mpr
    change (Laver.Arith.Form.ex Laver.Arith.matrix.toForm).eval e
    simp only [e,Laver.Arith.Form.eval_ex,Laver.Arith.BForm.toForm_correct,
      Laver.Arith.matrix_correct,Laver.Certificate.cert_iff]
    exact ⟨hs,h⟩
  have b := (sat_sub (M := M) Fin.elim0 σ _).mp (sound a _)
  have eq : (fun i ↦ val (M := M) Fin.elim0 (σ i)) =
      ext (num s) (ext (num k) Fin.elim0) := by
    funext i
    refine Fin.cases rfl (fun j ↦ ?_) i
    exact Fin.cases rfl (fun i ↦ Fin.elim0 i) j
  rwa [eq] at b

end LTF.GROWTH.LocalTrial
