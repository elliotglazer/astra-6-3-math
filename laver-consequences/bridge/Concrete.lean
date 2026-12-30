import Tables
import Consequences.Projection
import Consequences.Schedule
import Consequences.Concordance
import Consequences.CheckedSearch

/-! Apply the abstract edge theorem in the smaller *actual* table. -/
namespace Consequences.Tables

open LaverLowerBounds.FiniteTable Rows Budget Game

variable (F : BinaryFamily) (m : Nat)

/-- Clipping the large action agrees everywhere with totalizing the smaller one. -/
theorem clip_eq {n : Nat} (hn : n ≤ m) (P x : Nat) :
    (rows F m).clip n P x = (rows F n).act P x := by
  by_cases h : x < n
  · rw [Rows.clip, ite_eq_left h, read F m P x (by omega), read F n P x (by omega),
      Tables.project F m n P x hn]
  rw [Rows.clip, ite_eq_right h]
  by_cases hx : x ≤ n
  · rw [read F n P x hx]
    have := act_le F n P x
    have := le_act F n P x hx
    omega
  exact (ite_eq_right hx).symm

theorem edge_of_project {n d : Nat} {A B : Col} (hn : n ≤ m)
    (e : (Rows.project (cutoff F m) hn).Edge d A B) : (rows F n).Edge d A B := by
  refine ⟨⟨e.src.inc, e.src.top⟩, ⟨e.dst.inc, e.dst.top⟩, e.sep, ?_⟩
  intro i hi
  obtain ⟨P, hp, align, up⟩ := e.witness i hi
  obtain ⟨an, am⟩ := Nat.le_min.mp hp
  refine ⟨P, ?_, ?_, ?_⟩
  · exact (le_signature n P _ an).mpr ((le_signature m P _ (Nat.le_trans an hn)).mp am)
  · intro j hj
    exact (clip_eq F m hn P (A j)).symm.trans (align j hj)
  · exact Nat.le_trans (Nat.le_of_eq (clip_eq F m hn P (B i)).symm) up

theorem q_edge (k r : Nat) (q : QAt F m k) (hk : 4 ^ r * 4 < k) (s : Squares F m r) :
    ∃ A B, (rows F (m-1)).Edge (edgeHeight (baseLength r)) A B := by
  obtain ⟨O, _, L, ⟨E⟩⟩ := q_inputs F m k r q hk s
  obtain ⟨A, B, e⟩ := projected (cutoff F m) O L E
  exact ⟨A, B, edge_of_project F m (Nat.sub_le m 1) e⟩

theorem q_adaptive (k r : Nat) (q : QAt F m k) (hk : 4 ^ r * 4 < k) (s : Squares F m r)
    {R : Type} (Q : Requests R)
    (localRules : ∀ B, ∃ I : Interpretation Q (tower (height (baseLength r))) (m-1),
      Starts (rows F (m-1)) B I) :
    let L := tower (height (baseLength r))
    X L < m-1 ∧ Win Q (m-1) (X L) [] (X L) := by
  obtain ⟨A, B, e⟩ := q_edge F m k r q hk s
  obtain ⟨I, start⟩ := localRules A
  exact adaptive r e I start

/-- For the initial scale no square products are required. -/
theorem q5_edge (q : QAt F m 5) :
    ∃ A B, (rows F (m-1)).Edge (edgeHeight (baseLength 0)) A B := by
  refine q_edge F m 5 0 q (by decide) ?_
  intro i E fits
  have : 4 ≤ E := Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.two_pow_pos i)
  rw [Nat.pow_zero] at fits
  omega

theorem q5_adaptive (q : QAt F m 5) {R : Type} (Q : Requests R)
    (localRules : ∀ B, ∃ I : Interpretation Q (tower (height (baseLength 0))) (m-1),
      Starts (rows F (m-1)) B I) :
    let L := tower (height (baseLength 0))
    X L < m-1 ∧ Win Q (m-1) (X L) [] (X L) := by
  obtain ⟨A, B, e⟩ := q5_edge F m q
  obtain ⟨I, start⟩ := localRules A
  exact adaptive 0 e I start

open Game.Conditional in
theorem q_interval (k r : Nat) (q : QAt F m k) (hk : 4 ^ r * 4 < k) (s : Squares F m r)
    {R : Type} (Q : Requests R) (S : Premises R)
    (rules : ∀ B, ∃ I : Local Q S (tower (height (baseLength r))) (m-1),
      Conditional.Starts (rows F (m-1)) B I)
    (A : List (Ask R)) (D : List R) (c : R → Nat → Nat)
    (h : Costs Q S D c) (r0 : R) (succ : Successor Q S r0)
    (tail : Ask R → Nat → Prop)
    (meaning : ∀ a ∈ A, Q.tests a.1 = 1 ∧
      ∀ v z, (∀ x ∈ v, x < z) → Q.matrix a.1 a.2 v [z] → tail a z) :
    let L := tower (height (baseLength r))
    (∀ a ∈ A, Legal Q (X L) a) → A.length ≤ (L+1) * 2^(L+1) →
    ∃ M, X L ≤ M ∧ M < endpoint (envelope D c) M L ∧ endpoint (envelope D c) M L < m-1 ∧
      ∀ a ∈ A, Genuine S a.1 → ∀ z, M < z → z ≤ endpoint (envelope D c) M L → tail a z := by
  intro L legal count
  obtain ⟨B, Y, edge⟩ := q_edge F m k r q hk s
  obtain ⟨I, start⟩ := rules B
  obtain ⟨hp, w⟩ := Conditional.adaptive r edge I start
  have big : 4096 ≤ L := large_L (height_min (base_min r))
  exact theorem12 w hp A legal h succ (by change 0 < L; omega) (schedule_cost big count) tail meaning

theorem exponent_exists (n : Nat) : ∃ k, (F n).FirstZero 1 (2^k) := by
  obtain ⟨p, hp⟩ := (F n).exists_firstZero 1
  obtain ⟨k, _, eq⟩ := period_is_power_two F n 1 p hp
  exact ⟨k, eq ▸ hp⟩

noncomputable def exponent (n : Nat) := Classical.choose (exponent_exists F n)

theorem period_eq (n p : Nat) (hp : (F n).FirstZero 1 p) : p = 2 ^ exponent F n := by
  have spec : (F n).FirstZero 1 (2 ^ exponent F n) := Classical.choose_spec (exponent_exists F n)
  exact Nat.le_antisymm ((F n).firstZero_le_of_zero hp spec.1 spec.2.1)
    ((F n).firstZero_le_of_zero spec hp.1 hp.2.1)

theorem period_color (bare : Hindman.Bare)
    (growth : BoundedOutput (exponent F) (fun k ↦ Hindman.ordinary (2^k))) :
    ∃ M, ∀ n, M ≤ n → ∀ p, (F n).FirstZero 1 p → Hindman.target p n := by
  obtain ⟨M, large⟩ := Hindman.corollary17 bare (exponent F) (fun k ↦ 2^k)
    Nat.two_pow_pos growth
  exact ⟨M, fun n h p hp ↦ by rw [period_eq F n p hp]; exact large n h⟩

theorem firstHit_iff {k : Nat} (pos : 0 < k) :
    FirstHit (exponent F) k m ↔ QAt F m k := by
  have equiv (n : Nat) : Hits (exponent F) k n ↔ Reaches F n k := by
    constructor
    · rintro ⟨_, le⟩ p hp
      rw [period_eq F n p hp]
      exact Nat.pow_le_pow_right (by decide) le
    intro reach
    have spec : (F n).FirstZero 1 (2 ^ exponent F n) :=
      Classical.choose_spec (exponent_exists F n)
    have bound := reach _ spec
    have le : k ≤ exponent F n := Nat.le_of_not_gt fun lt ↦
      Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide) lt) bound
    obtain ⟨a, an, eq⟩ := period_is_power_two F n 1 _ spec
    have : exponent F n ≤ a := Nat.le_of_not_gt fun lt ↦
      Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide) lt) (Nat.le_of_eq eq)
    exact ⟨by omega, le⟩
  exact ⟨fun h ↦ ⟨(equiv _).mp h.1, fun n lt hn ↦
    Nat.not_le_of_lt lt (h.2 n ((equiv _).mpr hn))⟩, fun h ↦
    ⟨(equiv _).mpr h.1, fun n hn ↦ Nat.le_of_not_gt fun lt ↦ h.2 n lt ((equiv _).mp hn)⟩⟩

/-- The uniform coloring request at all sufficiently large scales suffices.
The finite-order interpretation for this request replaces the growth input. -/
theorem period_color_of_phi (bare : Hindman.Bare) (K : Nat) (start : 5 ≤ K)
    (data : ∀ k, K ≤ k → ∀ n, QAt F n k → ∀ r, 4^r * 4 < k → k ≤ 4^(r+2) →
      Squares F n r ∧ ∀ B, ∃ I : Interpretation Hindman.phi (tower (height (baseLength r))) (n-1),
        Starts (rows F (n-1)) B I) :
    ∃ M, ∀ n, M ≤ n → ∀ p, (F n).FirstZero 1 p → Hindman.target p n := by
  obtain ⟨M, large⟩ := Hindman.period_of_games bare (exponent F) K (by
    intro k le n hit
    have q := (firstHit_iff F n (by omega : 0 < k)).mp hit
    obtain ⟨r, lo, hi⟩ := scale_exists (Nat.le_trans start le)
    obtain ⟨s, rules⟩ := data k le n q r lo hi
    exact ⟨r, hi, (q_adaptive F n k r q lo s Hindman.phi rules).2⟩)
  exact ⟨M, fun n h p hp ↦ by rw [period_eq F n p hp]; exact large n h⟩

open TreeColor Forest

theorem q_theoremA (bare : Hindman.Bare) (hu : Hu (exponent F))
    (lt : ∀ k, ∃ n, QAt F n k) :
    ∃ N, ∀ k, N ≤ k → ∀ n, QAt F n k → TREE (S₀ (TREE k) (TREE k)) < n-1 := by
  have hits (k) : ∃ n, Hits (exponent F) k n := by
    obtain ⟨n,q⟩ := lt (k+1)
    obtain ⟨pos,le⟩ := ((firstHit_iff F n (Nat.succ_pos k)).mpr q).1
    exact ⟨n,pos,by omega⟩
  obtain ⟨N,h⟩ := theoremA_threshold bare hu hits
  exact ⟨N+1,fun k hk n q ↦ h k (by omega) n ((firstHit_iff F n (by omega)).mpr q)⟩

theorem period_A (bare : Hindman.Bare) (hu : Hu (exponent F)) :
    ∃ M, ∀ n, M ≤ n → ∀ p, (F n).FirstZero 1 p →
      TREE (S₀ (TREE p) (TREE p)) < n ∧ Hindman.BareWorks (TREE p) (TREE p) n := by
  obtain ⟨u,a⟩ := theoremA_period bare hu
  obtain ⟨v,b⟩ := theoremA_color bare hu
  refine ⟨max u v,fun n h p hp ↦ ?_⟩
  rw [period_eq F n p hp]
  exact ⟨a n (by omega),b n (by omega)⟩

theorem q_theoremC (t : Traces) {a b n j k : Nat}
    (hk : K (max a b) n j ≤ k) (q : QAt F m k) (s : Squares F m (scale k))
    (rules : a ≤ TreeColor.budget k → b ≤ TreeColor.budget k →
      ∀ B, ∃ I : Interpretation t.requests (TreeColor.budget k) (m-1),
        Starts (rows F (m-1)) B I) :
    Completed n j ∧ endpoint TreeColor.W n j < m-1 := by
  have lo := scale_low (Nat.le_trans (K_spec _ _ _).1 hk)
  exact theoremC t hk fun ha hb ↦ q_adaptive F m k _ q lo s t.requests (rules ha hb)

theorem q5_theoremC (t : Traces) {a b n j : Nat}
    (small : max (max a b) (max n (3*j)) ≤ tower 250) (q : QAt F m 5)
    (rules : a ≤ TreeColor.budget 5 → b ≤ TreeColor.budget 5 →
      ∀ B, ∃ I : Interpretation t.requests (TreeColor.budget 5) (m-1),
        Starts (rows F (m-1)) B I) :
    Completed n j ∧ endpoint TreeColor.W n j < m-1 :=
  theoremC t (Nat.le_of_eq (K_five small)) fun ha hb ↦
    q5_adaptive F m q t.requests (rules ha hb)

/-- Both uniform proofs provide local interpretations whenever their charges
fit. At larger scales the required square products are separate data. -/
def Available (t : Traces) (a b k : Nat) :=
  Squares F m (scale k) ∧ (a ≤ TreeColor.budget k → b ≤ TreeColor.budget k →
    ∀ B, ∃ I : Interpretation t.requests (TreeColor.budget k) (m-1),
      Starts (rows F (m-1)) B I)

/-- No assumption of unbounded periods or of an eventual growth theorem. -/
theorem q_diagonal {t : Traces} {a b k : Nat}
    (hk : K (max a b) 0 0 ≤ k) (q : QAt F m k) (data : Available F m t a b k) :
    ∀ n j, n ≤ 2^k → 3*j ≤ X (TreeColor.budget k) →
      Completed n j ∧ endpoint TreeColor.W n j < m-1 :=
  fun _ _ hn hj ↦ q_theoremC F m t (K_diagonal hk hn hj) q data.1 data.2

theorem period_A_of_games {t : Traces} {a b : Nat}
    (data : ∀ k, K (max a b) 0 0 ≤ k → ∀ n, QAt F n k → Available F n t a b k)
    (finite : ∀ r, 0 < r → ∃ M, Hindman.BareWorks r r M) :
    ∃ M, ∀ n, M ≤ n → ∀ p, (F n).FirstZero 1 p →
      TREE (S₀ (TREE p) (TREE p)) < n ∧ Hindman.BareWorks (TREE p) (TREE p) n := by
  obtain ⟨M,h⟩ := period_transfer (exponent F) (fun k ↦ TreeColor.W (2^k)) (by
    intro _
    refine ⟨K (max a b) 0 0,fun k hk n hit ↦ ?_⟩
    have lo := Nat.le_trans (K_spec _ _ _).1 hk
    have q := (firstHit_iff F n (by omega : 0 < k)).mp hit
    exact (q_diagonal F n hk q (data k hk n q) _ 1 (Nat.le_refl _) (one_fits k)).2)
  refine ⟨M,fun n le p hp ↦ ?_⟩
  rw [period_eq F n p hp]
  have low := h n le
  have pos := Nat.two_pow_pos (exponent F n)
  rw [W_pos pos] at low
  refine ⟨low,?_⟩
  have ok := finite _ (Nat.lt_of_lt_of_le pos (Forest.lower _))
  obtain ⟨m,works⟩ := least ok
  rw [← LeastInterval.eq works] at low
  exact extend_interval works.1 (Nat.le_trans (Forest.lower _) (Nat.le_of_lt low))

/-- Concrete trace verifier. At positive iteration counts its last
history yields a stronger bound on the value than the answer alone. -/
theorem q_checked {a b n j k : Nat} (hk : K (max a b) n j ≤ k)
    (q : QAt F m k) (data : Available F m checked a b k) :
    Completed n j ∧ endpoint TreeColor.W n j < m-1 ∧
      (0 < j → (2*(endpoint TreeColor.W n j+2))^(endpoint TreeColor.W n j+1) < m-1) := by
  have lo := scale_low (Nat.le_trans (K_spec _ _ _).1 hk)
  exact theoremC_checked hk fun ha hb ↦
    q_adaptive F m k _ q lo data.1 checked.requests (data.2 ha hb)

theorem q5_checked {a b n j : Nat}
    (small : max (max a b) (max n (3*j)) ≤ tower 250) (q : QAt F m 5)
    (rules : a ≤ TreeColor.budget 5 → b ≤ TreeColor.budget 5 →
      ∀ B, ∃ I : Interpretation checked.requests (TreeColor.budget 5) (m-1),
        Starts (rows F (m-1)) B I) :
    Completed n j ∧ endpoint TreeColor.W n j < m-1 ∧
      (0 < j → (2*(endpoint TreeColor.W n j+2))^(endpoint TreeColor.W n j+1) < m-1) :=
  theoremC_checked (Nat.le_of_eq (K_five small)) fun ha hb ↦
    q5_adaptive F m q checked.requests (rules ha hb)

#print axioms q_checked
#print axioms q5_checked
#print axioms q_diagonal
#print axioms period_A_of_games
#print axioms q5_edge
#print axioms q_theoremA
#print axioms period_A
#print axioms q_theoremC
#print axioms q5_theoremC
#print axioms firstHit_iff
#print axioms period_color_of_phi
#print axioms q5_adaptive
#print axioms q_edge
#print axioms q_adaptive
#print axioms q_interval
#print axioms period_color

end Consequences.Tables
