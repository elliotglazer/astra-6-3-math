import Consequences.Eventual
import Consequences.Trees

/-! The two comparisons in Theorem A. The external growth implication is
restricted to compositions of three specified searches. -/

namespace Consequences.TreeColor
open Forest Hindman

def LeastInterval (r d m : Nat) :=
  BareWorks r d m ∧ ∀ k, BareWorks r d k → m ≤ k

/-- Zero is a default only. Theorem A proves success for every positive
input under Bare. Theorem C proves it for every call in the run. -/
noncomputable def S₀ (r d : Nat) : Nat := by
  classical
  exact if h : ∃ m, LeastInterval r d m then Classical.choose h else 0

theorem LeastInterval.eq {r d m} (h : LeastInterval r d m) : m = S₀ r d := by
  have ex : ∃ y, LeastInterval r d y := ⟨_,h⟩
  rw [S₀,dite_eq_left ex]
  have s := Classical.choose_spec ex
  exact Nat.le_antisymm (h.2 _ s.1) (s.2 _ h.1)

theorem S₀_spec (bare : Bare) (r d : Nat) : LeastInterval r d (S₀ r d) := by
  obtain ⟨m,h⟩ := bareFinite bare r d
  rwa [← LeastInterval.eq (m := m) h]

/-- The diagonal search returns zero at the exceptional input zero. -/
def Diagonal (n m : Nat) := if n = 0 then m = 0 else LeastInterval n n m

noncomputable def diag (n : Nat) := if n = 0 then 0 else S₀ n n

theorem diag_spec (bare : Bare) (n : Nat) : Diagonal n (diag n) := by
  unfold Diagonal diag
  split
  · rfl
  · exact S₀_spec bare _ _

theorem Diagonal.eq {n m} (h : Diagonal n m) : m = diag n := by
  unfold Diagonal at h
  unfold diag
  split
  next z => simpa [z] using h
  next nz =>
    rw [ite_eq_right nz] at h
    exact LeastInterval.eq h

noncomputable def W (n : Nat) := TREE (diag (TREE n))

theorem W_zero : W 0 = 0 := by simp [W,diag,Forest.zero]

theorem W_pos {n : Nat} (hn : 0 < n) :
    W n = TREE (S₀ (TREE n) (TREE n)) := by
  have ne : TREE n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le hn (Forest.lower _))
  simp only [W,diag,ite_eq_right ne]

inductive Program
  | tree
  | colors
  | power
  | seq (first next : Program)

namespace Program

def Run : Program → Nat → Nat → Prop
  | tree => Result
  | colors => Diagonal
  | power => fun n m ↦ m = 2^n
  | seq a b => fun n m ↦ ∃ t, Run a n t ∧ Run b t m

noncomputable def value : Program → Nat → Nat
  | tree => TREE
  | colors => diag
  | power => fun n ↦ 2^n
  | seq a b => fun n ↦ value b (value a n)

theorem correct (bare : Bare) (p : Program) (n m : Nat) :
    p.Run n m ↔ m = p.value n := by
  induction p generalizing n m with
  | tree =>
    change Result n m ↔ m = TREE n
    exact ⟨Result.eq,fun h ↦ h.symm ▸ spec n⟩
  | colors =>
    change Diagonal n m ↔ m = diag n
    exact ⟨Diagonal.eq,fun h ↦ h.symm ▸ diag_spec bare n⟩
  | power => exact Iff.rfl
  | seq a b ha hb =>
    simp only [Run,value,ha,hb,exists_eq_left]

theorem total (bare : Bare) (p : Program) (n) : ∃ m, p.Run n m :=
  ⟨_,(correct bare p n _).mpr rfl⟩

end Program

/-- The semantic consequence of H5 needed for these programs. Supplying
the arithmetic encodings and their ZFC totality proofs is external. -/
def Hu (e : Nat → Nat) : Prop :=
  ∀ p : Program, (∀ n, ∃ m, p.Run n m) → BoundedOutput e p.Run

def block := Program.seq .tree (.seq .colors .tree)

theorem estimate (bare : Bare) {e} (hu : Hu e) (p : Program) (lt : ∀ k, ∃ m, Hits e k m) :
    ∃ K, ∀ k, K ≤ k → ∀ q, FirstHit e k q → p.value k < q-1 := by
  obtain ⟨K,h⟩ := hu p (Program.total bare p) lt
  refine ⟨K,fun k le q hit ↦ ?_⟩
  obtain ⟨out,run,low⟩ := h _ le _ hit
  rwa [← (Program.correct bare p _ _).mp run]

theorem theoremA_threshold (bare : Bare) {e} (hu : Hu e) (lt : ∀ k, ∃ m, Hits e k m) :
    ∃ K, ∀ k, K ≤ k → ∀ q, FirstHit e k q →
      TREE (S₀ (TREE k) (TREE k)) < q-1 := by
  obtain ⟨K,h⟩ := estimate bare hu block lt
  refine ⟨K+1,fun k hk q hit ↦ ?_⟩
  rw [← W_pos (by omega : 0 < k)]
  exact h k (by omega) q hit

theorem theoremA_period (bare : Bare) {e} (hu : Hu e) :
    ∃ M, ∀ m, M ≤ m → TREE (S₀ (TREE (2^e m)) (TREE (2^e m))) < m := by
  obtain ⟨M,h⟩ := period_transfer e (fun k ↦ W (2^k))
    (estimate bare hu (.seq .power block))
  exact ⟨M,fun m hm ↦ by rw [← W_pos (Nat.two_pow_pos (e m))]; exact h m hm⟩

theorem extend_interval {r d u m} (w : BareWorks r d u) (le : u ≤ m) :
    BareWorks r d m := by
  obtain ⟨pos,works⟩ := w
  refine ⟨Nat.le_trans pos le,fun c ↦ ?_⟩
  obtain ⟨l,len,p,ord,col,bound⟩ := works c
  refine ⟨l,len,p,ord,col,fun s hs ne ↦ ?_⟩
  obtain ⟨a,b,d,f⟩ := bound s hs ne
  exact ⟨a,Nat.le_trans b le,d,Nat.le_trans f le⟩

theorem theoremA_color (bare : Bare) {e} (hu : Hu e) :
    ∃ M, ∀ m, M ≤ m → BareWorks (TREE (2^e m)) (TREE (2^e m)) m := by
  obtain ⟨M,h⟩ := theoremA_period bare hu
  refine ⟨M,fun m hm ↦ ?_⟩
  let t := TREE (2^e m)
  have le := Nat.le_trans (Forest.lower _) (Nat.le_of_lt (h m hm))
  exact extend_interval (S₀_spec bare t t).1 le

end Consequences.TreeColor
