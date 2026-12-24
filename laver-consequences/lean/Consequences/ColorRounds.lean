import Consequences.CheckedSearch

/-! Fixed numbers of adaptive five-parameter requests under Theorem A's
growth hypothesis. The next input may use the least length just obtained.
The integer bounding the whole strategy is chosen before the first request. -/
namespace Consequences.ColorRounds
open TreeColor Hindman Forest

private theorem shrink {s r d M : Nat} (w : BareWorks s s M) (hr : r ≤ s) (hd : d ≤ s) :
    BareWorks r d M := by
  refine ⟨w.1, fun c ↦ ?_⟩
  let f (i) : Fin s := Fin.castLE hr (c i)
  let decode (i : Fin s) := if h : i.val < r then (⟨i.val,h⟩ : Fin r) else c 0
  have eq (i) : decode (f i) = c i := by simp [decode, f]
  obtain ⟨l,len,pos,ord,⟨a,mono⟩,bound⟩ := w.2 f
  have sub := List.take_sublist d l
  refine ⟨l.take d,by simp [len, Nat.min_eq_left hd],fun x h ↦ pos x (sub.subset h),
    ord.sublist sub,⟨decode a,?_⟩,fun t h ↦ bound t (h.trans sub)⟩
  intro t h ne
  obtain ⟨sum,prod⟩ := mono t (h.trans sub) ne
  exact ⟨(eq _).symm.trans (congrArg decode sum),(eq _).symm.trans (congrArg decode prod)⟩

private theorem lower {s M} (pos : 0 < s) (w : BareWorks s s M) : s ≤ M := by
  obtain ⟨l,len,h,_,_,bound⟩ := w.2 (fun _ ↦ ⟨0,pos⟩)
  have add (xs : List Nat) (hp : ∀ x ∈ xs, 0 < x) : xs.length ≤ xs.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have := ih (fun y hy ↦ hp y (List.mem_cons_of_mem x hy))
      have := hp x List.mem_cons_self
      simp only [List.length_cons,List.sum_cons]
      omega
  have ne : l ≠ [] := by intro e; simp [e] at len; omega
  exact len ▸ Nat.le_trans (add l h) (bound l (List.Sublist.refl _) ne).2.1

private def twice : Program := .seq .power .power
private def pad : Program := .seq twice twice
private def step : Program := .seq pad (.seq .power (.seq twice .colors))

private theorem padded (n : Nat) : 16 ≤ pad.value n ∧ n ≤ pad.value n := by
  have h (m : Nat) : m < 2^m := Nat.lt_two_pow_self
  have mono {x y : Nat} (le : x ≤ y) := Nat.pow_le_pow_right (by decide : 0 < 2) le
  change 16 ≤ 2^2^2^2^n ∧ n ≤ 2^2^2^2^n
  exact ⟨mono (mono (mono (mono (Nat.zero_le _)))),
    Nat.le_of_lt (Nat.lt_trans (h _) (Nat.lt_trans (h _) (Nat.lt_trans (h _) (h _))))⟩

/-- Seven powers of two followed by a diagonal search suffice for one
round, including the enlarged palette and the two-term minimum. -/
private theorem room (bare : Bare) (n : Nat) :
    n ≤ step.value n ∧ ∀ r d b D R, r ≤ n → d ≤ n → b ≤ n → D ≤ n → R ≤ n →
      0 < b → 1 ≤ D → 2 ≤ R → Works r d b D R (step.value n) := by
  let x := pad.value n
  let y := 2^x
  let z := 2^y
  let s := 2^z
  have hx : 16 ≤ x := (padded n).1
  have hn : n ≤ x := (padded n).2
  have hy : x < y := Nat.lt_two_pow_self
  have hz : y < z := Nat.lt_two_pow_self
  have hs : z < s := Nat.lt_two_pow_self
  have w : BareWorks s s (step.value n) := by
    change BareWorks s s (diag s)
    rw [diag,ite_eq_right (by omega : s ≠ 0)]
    exact (S₀_spec bare s s).1
  refine ⟨Nat.le_trans (by omega : n ≤ s) (lower (by omega) w),?_⟩
  intro r d b D R hr hd hb hD hR pb pD pR
  apply finiteReduction pb pD pR
  apply shrink w _ (by omega)
  have hxy : 3*x^2 < y := Budget.square hx
  have hyz : 3*y^2 < z := Budget.square (by omega)
  have hzs : 3*z^2 < s := Budget.square (by omega)
  have big : 16*x ≤ x^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ hx
  have sq : y*y ≤ z := by rw [Nat.pow_two] at hyz; omega
  have sq' : z*z ≤ s := by rw [Nat.pow_two] at hzs; omega
  have left := Nat.le_trans (Nat.mul_le_mul (by omega : r ≤ y) (by omega : b ≤ y)) sq
  have right := Nat.le_trans (Nat.mul_le_mul (by omega : R+1 ≤ y) (by omega : 3*D+2 ≤ y)) sq
  rw [← Nat.mul_assoc, Nat.mul_assoc (r*b)]
  exact Nat.le_trans (Nat.mul_le_mul left right) sq'

/-- The peak includes the initial allowance and all replies. Every
legal question gets its least answer, with a common inclusive bound B. -/
def Rounds (B : Nat) : Nat → Nat → Prop
  | 0, p => p ≤ B
  | j+1, p => p ≤ B ∧ ∀ r d b D R, r ≤ p → d ≤ p → b ≤ p → D ≤ p → R ≤ p →
      1 ≤ r → 1 ≤ d → 1 ≤ b → 1 ≤ D → 2 ≤ R →
        ∃ M, Works r d b D R M ∧ (∀ m, Works r d b D R m → M ≤ m) ∧
          Rounds B j (max p M)

private def repeatStep (a : Program) : Nat → Program
  | 0 => a
  | j+1 => repeatStep (.seq a step) j

private theorem plan (bare : Bare) (j k : Nat) (a : Program) :
    a.value k ≤ (repeatStep a j).value k ∧
      ∀ p ≤ a.value k, Rounds ((repeatStep a j).value k) j p := by
  induction j generalizing a with
  | zero => exact ⟨Nat.le_refl _,fun _ le ↦ le⟩
  | succ j ih =>
    obtain ⟨le,next⟩ := ih (.seq a step)
    obtain ⟨grow,all⟩ := room bare (a.value k)
    have up := Nat.le_trans grow le
    refine ⟨up,fun p hp ↦ ⟨Nat.le_trans hp up,?_⟩⟩
    intro r d b D R hr hd hb hD hR _ _ pb pD pR
    obtain ⟨M,works,least⟩ := finiteInterval bare pb pD pR r d
    have cover := all r d b D R (Nat.le_trans hr hp) (Nat.le_trans hd hp)
      (Nat.le_trans hb hp) (Nat.le_trans hD hp) (Nat.le_trans hR hp) pb pD pR
    exact ⟨M,works,least,next _ (Nat.max_le.mpr ⟨Nat.le_trans hp grow,least _ cover⟩)⟩

/-- The depth is fixed before taking the eventual cutoff. A single
bound works for all branches, even after applying TREE to that bound. -/
theorem threshold (bare : Bare) {e} (hu : Hu e) (lt : ∀ k, ∃ m, Hits e k m)
    (a : Program) (j : Nat) :
    ∃ K, ∀ k, K ≤ k → ∀ q, FirstHit e k q →
      ∃ B, TREE B < q-1 ∧ Rounds B j (a.value k) := by
  obtain ⟨K,h⟩ := estimate bare hu (.seq (repeatStep a j) .tree) lt
  exact ⟨K,fun k le q hit ↦ ⟨_,h k le q hit,(plan bare j k a).2 _ (Nat.le_refl _)⟩⟩

theorem period (bare : Bare) {e} (hu : Hu e) (a : Program) (j : Nat) :
    ∃ N, ∀ m, N ≤ m → ∃ B, TREE B < m ∧ Rounds B j (a.value (2^e m)) := by
  let p := Program.seq .power a
  obtain ⟨N,h⟩ := period_transfer e _ (estimate bare hu (.seq (repeatStep p j) .tree))
  exact ⟨N,fun m le ↦ ⟨_,h m le,(plan bare j (e m) p).2 _ (Nat.le_refl _)⟩⟩

/-- Corollary 17 needs no extra estimate for the enlarged palette.
One round suffices. The initial power also covers the minimum R = 2. -/
theorem period17 (bare : Bare) {e} (hu : Hu e) :
    ∃ N, ∀ m, N ≤ m → target (2^e m) m := by
  obtain ⟨N,h⟩ := period bare hu .power 1
  refine ⟨N,fun m le ↦ ?_⟩
  obtain ⟨B,small,_,ask⟩ := h m le
  let p := 2^e m
  have pos : 0 < p := Nat.two_pow_pos _
  have a : p ≤ 2^p := Nat.le_of_lt Nat.lt_two_pow_self
  have b : max 2 p ≤ 2^p := Nat.max_le.mpr ⟨Nat.pow_le_pow_right (by decide : 0 < 2) pos,a⟩
  obtain ⟨M,w,_,peak⟩ := ask p p p (max 2 p) (max 2 p) a a a b b pos pos pos
    (by omega) (Nat.le_max_left _ _)
  have hm : M ≤ B := Nat.le_trans (Nat.le_max_right _ _) peak
  exact larger (p := p) w (Nat.le_trans hm (Nat.le_trans (Forest.lower B) (Nat.le_of_lt small)))

/-! A single computation with variable depth. The external growth
estimate is for the entire loop. The fixed-program hypothesis Hu does
not give a cutoff uniform in the program. -/

private def eval (bare : Bare) : Program → Nat → Nat
  | .tree, n => (computeTree n).1
  | .colors, n => (computeColors bare n).1
  | .power, n => 2^n
  | .seq a b, n => eval bare b (eval bare a n)

private theorem eval_eq (bare : Bare) (a : Program) (n : Nat) :
    eval bare a n = a.value n := by
  induction a generalizing n with
  | tree => exact (computeTree_spec n).1
  | colors => exact (computeColors_spec bare n).1
  | power => rfl
  | seq a b ha hb => rw [eval,Program.value,ha,hb]

def allowance (k : Nat) := Budget.X (TreeColor.budget k)

/-- First compute TREE(X(k)). Use it both as the initial allowance
and as the number of updates. Finally apply TREE to the bound. -/
def loop (k y : Nat) : Prop :=
  ∃ j, Result (allowance k) j ∧
    (Program.seq (repeatStep .tree j) .tree).Run (allowance k) y

def execute (bare : Bare) (k : Nat) : Nat :=
  let x := allowance k
  let j := (computeTree x).1
  eval bare (.seq (repeatStep .tree j) .tree) x

theorem execute_spec (bare : Bare) (k y : Nat) : loop k y ↔ y = execute bare k := by
  dsimp only [loop, execute]
  rw [(computeTree_spec _).1,eval_eq]
  constructor
  · rintro ⟨j,h,run⟩
    rw [h.eq] at run
    exact (Program.correct bare _ _ _).mp run
  · exact fun eq ↦ ⟨_,spec _,(Program.correct bare _ _ _).mpr eq⟩

/-- The loop contains no quantification over plays or strategies. -/
theorem covers (bare : Bare) (k : Nat) :
    let j := TREE (allowance k)
    ∃ B, execute bare k = TREE B ∧ Rounds B j j := by
  intro j
  dsimp only [execute]
  rw [(computeTree_spec _).1,eval_eq]
  exact ⟨_,rfl,(plan bare j (allowance k) .tree).2 _ (Nat.le_refl _)⟩

/-- Growth for one search, with the ZFC coding and proof of termination
left external, as in the fixed-program hypothesis. -/
def LoopGrowth (e : Nat → Nat) :=
  (∀ k, ∃ y, loop k y) → BoundedOutput e loop

theorem growing (bare : Bare) {e} (growth : LoopGrowth e) (lt : ∀ k, ∃ m, Hits e k m) :
    ∃ K, ∀ k, K ≤ k → ∀ q, FirstHit e k q →
      let j := TREE (allowance k)
      ∃ B, TREE B < q-1 ∧ Rounds B j j := by
  obtain ⟨K,h⟩ := growth (fun k ↦ ⟨_,(execute_spec bare k _).mpr rfl⟩) lt
  refine ⟨K,fun k le q hit ↦ ?_⟩
  obtain ⟨y,run,small⟩ := h k le q hit
  obtain ⟨B,eq,all⟩ := covers bare k
  rw [(execute_spec bare k y).mp run,eq] at small
  exact ⟨B,small,all⟩

end Consequences.ColorRounds
