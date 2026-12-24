import Interval
import TrialSearch

/-! Term-sized input intervals with a single strict bound on the witnesses.
The trial length and cutoff may depend on the term. -/
namespace LTF.GROWTH.LocalTrial.Trace.Tape
open scoped LTF.HUGE.Finite
open LTF.A.Model
open Laver.Arith (Form Term PA)
variable {q : WitnessBlock 1} {M : Type} [Ops M] [IsPA M]

/-- Apply induction at the value of the term in a failed trial model.
There is no need for that value itself to be an admitted input. -/
theorem intervalCertificate (h : HugeProof q) (t : Term 1) :
    ∃ n, 0 < n ∧ Certificate (q.interval t) n := by
  obtain ⟨d,proof⟩ := converted (q := q) (Transfer.toEmbeddings _ _ (sourceGraph q) h)
  apply extraction.mpr
  intro A _ _ l hi η ok _ x fit
  apply Classical.byContradiction
  intro miss
  obtain ⟨X,r,o,agree,plus,times,power⟩ := arithmeticModel hi ok fit miss
  have good := B.prf_sound (o.motion.embedding o.laws o.zf) proof
  have total := targetImplies o.numbers o.zf plus times power good
  obtain ⟨i,hi⟩ := o.numbers.input
  obtain ⟨s,_,low,bad⟩ := o.numbers.bound
  obtain ⟨j,hj,_⟩ := termValue o.numbers o.zf plus times power (fun _ : Fin 1 ↦ i) t
  obtain ⟨z,hz⟩ := intervalBound o agree total j
  apply bad
  refine ⟨_,low z,(q.intervalAt t (ext x Fin.elim0) _).mpr ?_⟩
  have env : o.numbers.value ∘ (fun _ : Fin 1 ↦ i) = ext x Fin.elim0 := by
    funext k
    exact Fin.cases hi (fun j ↦ Fin.elim0 j) k
  rwa [hj,env] at hz

/-- At every hit of index k from c onwards, a *single* z with z+1 below
the hit level bounds all the witnesses on the interval [0,t(k)). -/
def rangeClaim (c : Nat) (q : WitnessBlock 1) (t : Term 1) : Form 0 :=
  .all (.imp (.neg (.lt (.var 0) (.num c))) (.all (.imp reach
    (.ex (.and (.lt (.add (.var 0) (.num 1)) (.var 1))
      ((q.interval t).toForm.sub (Fin.cases (.var 0) (fun _ ↦ .var 2))))))))

theorem rangeClaim_iff (c : Nat) (q : WitnessBlock 1) (t : Term 1) :
    sat (M := M) Fin.elim0 (rangeClaim c q t) ↔
    ∀ k : M, le (num c) k → ∀ s, Hit k s →
      ∃ z, lt (S z) s ∧ q.Covers (val (ext k Fin.elim0) t) z := by
  unfold rangeClaim
  have leq (x y : M) : ¬lt y x ↔ le x y := ⟨le_of_not_lt,not_lt_of_le⟩
  simp only [sat,sat_ex,sat_and,sat_sub,val,leq]
  apply forall_congr'; intro k
  apply imp_congr Iff.rfl
  apply forall_congr'; intro s
  apply imp_congr Iff.rfl
  apply exists_congr; intro z
  apply and_congr Iff.rfl
  rw [← q.intervalAt]
  apply iff_of_eq
  congr 1
  funext i
  exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun u ↦ Fin.elim0 u) j) i

theorem rangeOfComparison {c : Nat} {t : Term 1} (h : PA (comparison c (q.interval t))) :
    PA (rangeClaim c q t) := by
  apply completeness
  intro A _ _
  apply (rangeClaim_iff ..).mpr
  intro k hk s hit
  obtain ⟨z,small,yes⟩ := (comparison_iff ..).mp (sound h _) k hk s hit k (le_refl k)
  exact ⟨z,small,(q.intervalAt ..).mp yes⟩

/-- The first search uses no period oracle. Its proof certifies the
whole interval in a trial, for each admitted input. -/
def intervalSearch (h : HugeProof q) (t : Term 1) :
    Search.Found (fun i ↦ Sentence.noBad (i+1) (q.interval t)) :=
  Search.find _ (by
    obtain ⟨n,pos,cert⟩ := intervalCertificate h t
    exact ⟨n-1,by rw [Nat.sub_add_cancel pos]; exact (Sentence.provable ..).mpr cert⟩)

def lengthFor (h : HugeProof q) (t : Term 1) := (intervalSearch h t).index + 1

/-- A finite seed suffices once the length is known. -/
theorem rangeSeed (h : HugeProof q) (t : Term 1) {H : Nat} {u : Nat → Nat}
    (big : 5 < H) (len : lengthFor h t ≤ H) (a : Seed (depth (lengthFor h t) H) u) :
    PA (rangeClaim (bound H (u (depth (lengthFor h t) H))) q t) := by
  have cert := (Sentence.provable _ _).mp (intervalSearch h t).proved
  exact rangeOfComparison (tail (Nat.succ_pos _) big len a cert)

theorem rangeTail (h : HugeProof q) (ltables : Laver.LT) (t : Term 1) :
    ∃ c, PA (rangeClaim c q t) := by
  let n := lengthFor h t
  obtain ⟨u,a⟩ := seed ltables (depth n (max 6 n))
  exact ⟨_,rangeSeed h t (by omega) (Nat.le_max_right 6 n) a⟩

def rangeSearch (h : HugeProof q) (ltables : Laver.LT) (t : Term 1) :
    Search.Found (fun c ↦ rangeClaim c q t) :=
  Search.find _ (rangeTail h ltables t)

def exponential : Term 1 := .add (.pow (.num 2) (.var 0)) (.num 1)

theorem exponential_iff (c : Nat) (q : WitnessBlock 1) :
    sat (M := M) Fin.elim0 (rangeClaim c q exponential) ↔
    ∀ k : M, le (num c) k → ∀ s, Hit k s →
      ∃ z, lt (S z) s ∧ ∀ x, le x (pow (num 2) k) → q.Below (fun _ ↦ x) (S z) := by
  rw [rangeClaim_iff]
  simp only [exponential,WitnessBlock.Covers,val,ext_zero]
  simp only [← show ∀ y : M, S y = add y (num 1) from fun _ ↦ rfl,lt_succ,le]

theorem exponentialTail (h : HugeProof q) (ltables : Laver.LT) :
    ∃ c, PA (rangeClaim c q exponential) := rangeTail h ltables _

#print axioms intervalCertificate
#print axioms rangeSeed
#print axioms rangeTail
#print axioms rangeSearch
#print axioms exponential_iff
#print axioms exponentialTail
end LTF.GROWTH.LocalTrial.Trace.Tape
