import FourCarry
import CarryEdge
import CarryRows

/-! The certificate is a list of rank bounds, each valid on a whole residue
class. A link must name an earlier bound. The last check covers every carry. -/
namespace Laver.Dynamics.Cert.GuardRows
open Diagonal Words

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def check (n : Nat) : Bool :=
  let y := label n
  let u := bound n
  let w := factor n
  let i := column n
  let j := hit n
  let c := child n
  let v := data.read w (2^i)
  let z := data.read y w
  let b := data.read y (2^i)
  y < 65536 && w < 65536 && data.known w (2^i) && data.known y w &&
    data.known y (2^i) &&
    ((j < 16 && v % 2^j == 0 && v % 2^(j+1) != 0) || (w == 14 && i == 4 && j == 16)) &&
    ((u == j && c < n && label c == z && bound c ≤ 16 && b % 2^(bound c) == 0) ||
      (u == j+1 && b == 0 && 1 ≤ z && z ≤ 65534))

private theorem checks : all check size = true := by decide +kernel

private theorem roots : all (fun k ↦ all (fun i ↦
    let n := root (15*k+i)
    decide (1 ≤ k → 1 ≤ i → i ≤ (if k = 14 then 13 else 14) →
      n < size ∧ fourLabel k i % 65536 = label n ∧ bound n ≤ 4)) 15) 15 = true := by
  decide +kernel

attribute [local irreducible] label factor column hit bound child root data

private theorem read {a b : Nat} (ha : a < 65536) (h : data.known a b = true) :
    data.read a b = table 16 a b :=
  data.read_correct valid ha h (data.correct valid a ha)

theorem node (n : Nat) (lt : n < size) :
    ∀ x, x % 65536 = label n → 257 ≤ act 257 x (bound n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx
    have h := at_all checks lt
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
      bne_iff_ne,and_assoc] at h
    obtain ⟨hy,hw,hv,hz,hb,step,mode⟩ := h
    rw [read hw hv] at step
    rw [read hy hz,read hy hb] at mode
    apply jump_edge (w := factor n) (i := column n) (j := hit n) _ hx
    · rcases mode with ⟨eq,prev,key,hi,test⟩ | seed
      · refine Or.inl ⟨eq,bound (child n),hi,test,?_⟩
        rw [← key]
        exact ih _ prev (Nat.lt_trans prev lt)
      exact Or.inr seed
    · rcases step with ⟨hj,a,b⟩ | ⟨e,f,g⟩
      · exact jump_witness hj a b
      rw [e,f,g]
      exact jump_fourteen

theorem guards : FourGuards 257 := by
  intro k hk top i hi lim
  have row := at_all roots (show k < 15 by omega)
  have h := at_all row (show i < 15 by split at lim <;> omega)
  simp only [decide_eq_true_eq] at h
  obtain ⟨lt,key,le⟩ := h hk hi lim
  rw [← at_least (Nat.le_refl _)]
  exact Nat.le_trans (node _ lt _ key) (act_mono le)

end Laver.Dynamics.Cert.GuardRows
