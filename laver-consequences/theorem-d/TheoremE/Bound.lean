import TheoremE.Certificate
import TheoremD

/-! Both routes to the adaptive bound, on exactly the same bounded request. -/

namespace TheoremE
open Q5Bounds Q5 Q5.Lower Hierarchy
open TheoremD

abbrev seed := fastEpsilon 120

variable {b : Book}

structure Result (b : Book) (m r s v : Nat) : Prop where
  sweep : b.Sweep seed r s v
  ordered : seed ≤ r ∧ r ≤ s ∧ s ≤ v
  small : v < m - 1
  adaptive : b.Control s v

theorem extract (e : b.Encoding) (start : Start seed) {m cap L}
    (funded : WitnessBound ZFCsuperhuge cap L) (fits : cap ≤ m)
    (d : Request ZFCsuperhuge (certificate e start)) (cost : proofSize d ≤ L) :
    ∃ r s v, Result b m r s v ∧ v+2 < cap := by
  obtain ⟨w,lt,hw⟩ := funded (bounded e start) d cost
  obtain ⟨r,s,v,run,le⟩ := decode e start hw
  have rs := run.2.1.room
  exact ⟨r,s,v,⟨run,⟨Book.increasing run.1,by omega,Book.increasing run.2.2⟩,
    by omega,run.control⟩,le.trans_lt lt⟩

variable (e : b.Encoding) (start : Start seed) (h : ∃ d, 32 ≤ period d 1)

/-- The original route uses only Goucher's witness theorem. -/
theorem original (d : Request ZFCsuperhuge (certificate e start))
    (cost : proofSize d ≤ seed) :
    ∃ r s v, Result b (q5 h) r s v ∧ v+2 < q5 h :=
  extract e start (q5_witness_bound h) le_rfl d cost

/-- Theorem D also improves the output ceiling in the adaptive application. -/
theorem improved (d : Request ZFCsuperhuge (certificate e start))
    (cost : proofSize d ≤ second 2047) :
    ∃ r s v, Result b (q5 h) r s v ∧ v+2 < ceiling tables (q5 h) :=
  extract e start (theoremD h).2.1 ((theoremD h).1.le.trans (Nat.sub_le ..)) d cost

/-- Consequences for any two certified functions, in particular TREE and the
diagonal finite sums and products number, if their code and proof sizes fit. -/
theorem Result.applications {m r s v} (res : Result b m r s v)
    {f g : Nat → Nat} (hf : b.Computes r f) (hg : b.Computes r g) :
    f seed < s ∧ (fun i ↦ f (g i))^[f seed] (f seed) ≤ v ∧
    (∀ n ≤ s, ∀ j ≤ s, (fun i ↦ f (g (f i)))^[j] n ≤ v) ∧ f (g (f 32)) < m-1 := by
  have large : 120 < s := (Comparison.epsilon_gt 120).trans_le
    (res.ordered.1.trans res.ordered.2.1)
  exact ⟨res.sweep.initial hf,res.sweep.diagonal hf hg,
    fun _ hn _ hj ↦ res.sweep.words hf hg hn hj,
    (res.sweep.words hf hg (by omega : 32 ≤ s) (by omega : 1 ≤ s)).trans_lt res.small⟩

end TheoremE
