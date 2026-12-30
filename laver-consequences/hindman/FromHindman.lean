import HindmanSumsProducts.Main
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Consequences.ColorRounds
import InfiniteColor
import Concrete

/-! Use Yao Xu's Lean proof of the ordinary sums and products theorem.
This proves truth in the standard model. It does not construct a tableau. -/
namespace Consequences.FromHindman
open Consequences.Hindman TreeColor Forest

/-- Choose one index for each actual color, then sort the finite set.
A sublist has no repeated elements, so passing back to a finite set
preserves both its sum and its product. -/
theorem bare : Bare := by
  intro α palette c hc d
  have index (i) := List.mem_iff_get.mp (hc i)
  let f (i) : Fin palette.length := (index i).choose
  have eq (i) : palette.get (f i) = c i := (index i).choose_spec
  obtain ⟨A, a, size, pos, mono⟩ :=
    HindmanSumsProducts.hindman_finite_sums_products palette.length f d
  refine ⟨A.sort (· ≥ ·), (A.length_sort _).trans size,
    fun x hx ↦ pos x ((A.mem_sort _).mp hx), A.sortedGT_sort.pairwise,
    palette.get a, ?_⟩
  intro s sub ne
  have nd := sub.nodup (A.sort_nodup _)
  have incl : s.toFinset ⊆ A := fun x hx ↦
    (A.mem_sort _).mp (sub.subset (List.mem_toFinset.mp hx))
  have some : s.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s ne
    exact ⟨x, List.mem_toFinset.mpr hx⟩
  obtain ⟨add, mul⟩ := mono s.toFinset incl some
  have mapped : s.map (fun i ↦ i) = s := List.map_id _
  rw [List.sum_toFinset (fun i ↦ i) nd, mapped] at add
  rw [List.prod_toFinset (fun i ↦ i) nd, mapped] at mul
  exact ⟨(eq _).symm.trans (congrArg palette.get add),
    (eq _).symm.trans (congrArg palette.get mul)⟩

theorem separated {b D R : Nat} (hb : 0 < b) (hd : 1 ≤ D) (hr : 2 ≤ R) (r d : Nat) :
    ∃ M, Works r d b D R M ∧ ∀ n, Works r d b D R n → M ≤ n :=
  finiteInterval bare hb hd hr r d

theorem least (r d : Nat) : LeastInterval r d (S₀ r d) := S₀_spec bare r d

theorem search (n : Nat) :
    (computeColors bare n).1 = diag n ∧
      verify .colors n (computeColors bare n).1 (computeColors bare n).2 = true :=
  computeColors_spec bare n

open ZOmega TraceFormula in
theorem standard :
    S.sat (Route.paths ColorBar.D) S.empty ∧ S.sat (Bar.bar ColorBar.D) S.empty ∧
    S.sat (statement ColorFormula.formula) S.empty ∧ S.sat (statement TreeFormula.formula) S.empty :=
  ⟨Route.equivalence.mpr bare, ColorBar.bar_true bare, ColorFormula.total bare, TreeFormula.total⟩

open LaverLowerBounds.FiniteTable Tables

variable (F : BinaryFamily) (hu : Hu (Tables.exponent F))
include hu

theorem threshold (lt : ∀ k, ∃ n, QAt F n k) :
    ∃ K, ∀ k, K ≤ k → ∀ q, QAt F q k → TREE (S₀ (TREE k) (TREE k)) < q-1 :=
  q_theoremA F bare hu lt

theorem period :
    ∃ M, ∀ n, M ≤ n → ∀ p, (F n).FirstZero 1 p →
      TREE (S₀ (TREE p) (TREE p)) < n ∧ BareWorks (TREE p) (TREE p) n :=
  period_A F bare hu

theorem period17 :
    ∃ N, ∀ m, N ≤ m → ∀ p, (F m).FirstZero 1 p → target p m := by
  obtain ⟨N,h⟩ := ColorRounds.period17 bare hu
  exact ⟨N,fun m le p hp ↦ by rw [period_eq F m p hp]; exact h m le⟩

theorem adaptive (lt : ∀ k, ∃ n, QAt F n k) (a : Program) (j : Nat) :
    ∃ K, ∀ k, K ≤ k → ∀ q, QAt F q k →
      ∃ B, TREE B < q-1 ∧ ColorRounds.Rounds B j (a.value k) := by
  have hits (k) : ∃ m, Hits (Tables.exponent F) k m := by
    obtain ⟨m,h⟩ := lt (k+1)
    obtain ⟨pos,le⟩ := ((firstHit_iff F m (Nat.succ_pos k)).mpr h).1
    exact ⟨m,pos,by omega⟩
  obtain ⟨K,h⟩ := ColorRounds.threshold bare hu hits a j
  exact ⟨K+1,fun k le q hit ↦ h k (by omega) q ((firstHit_iff F q (by omega)).mpr hit)⟩

theorem adaptivePeriod (a : Program) (j : Nat) :
    ∃ N, ∀ m, N ≤ m → ∀ p, (F m).FirstZero 1 p →
      ∃ B, TREE B < m ∧ ColorRounds.Rounds B j (a.value p) := by
  obtain ⟨N,h⟩ := ColorRounds.period bare hu a j
  exact ⟨N,fun m le p hp ↦ by rw [period_eq F m p hp]; exact h m le⟩

omit hu in
theorem growing (growth : ColorRounds.LoopGrowth (Tables.exponent F))
    (lt : ∀ k, ∃ n, QAt F n k) :
    ∃ K, ∀ k, K ≤ k → ∀ q, QAt F q k →
      let j := TREE (ColorRounds.allowance k)
      ∃ B, TREE B < q-1 ∧ ColorRounds.Rounds B j j := by
  have hits (k) : ∃ m, Hits (Tables.exponent F) k m := by
    obtain ⟨m,h⟩ := lt (k+1)
    obtain ⟨pos,le⟩ := ((firstHit_iff F m (Nat.succ_pos k)).mpr h).1
    exact ⟨m,pos,by omega⟩
  obtain ⟨K,h⟩ := ColorRounds.growing bare growth hits
  exact ⟨K+1,fun k le q hit ↦ h k (by omega) q ((firstHit_iff F q (by omega)).mpr hit)⟩

omit hu in
theorem commonBound (k : Nat) :
    let j := TREE (ColorRounds.allowance k)
    ∃ B, ColorRounds.execute bare k = TREE B ∧ ColorRounds.Rounds B j j :=
  ColorRounds.covers bare k

#print axioms HindmanSumsProducts.hindman_finite_sums_products
#print axioms bare
#print axioms separated
#print axioms least
#print axioms search
#print axioms standard
#print axioms threshold
#print axioms period
#print axioms period17
#print axioms adaptive
#print axioms adaptivePeriod
#print axioms growing
#print axioms commonBound

end Consequences.FromHindman
