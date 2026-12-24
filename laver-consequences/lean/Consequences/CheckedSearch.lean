import Consequences.ColorTest
import Consequences.TreeTest
import Consequences.SearchTrace

/-! Computing and certifying the two least searches used by Theorem C. -/
namespace Consequences.TreeColor
open Forest Hindman SearchTrace

/-- Trial i for TREE tests the next level. The coloring search tests
length i itself. The stipulated zero-input answer is zero in both cases. -/
def stop : Call → Nat → Nat → Bool
  | .tree, n, i => !levelTest n (i+1)
  | .colors, 0, _ => true
  | .colors, n+1, i => intervalTest (n+1) (n+1) i

theorem first_tree (n y : Nat) : First (stop .tree n) y ↔ Result n y := by
  simp only [First,stop,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    Classical.not_not,levelTest_spec]
  constructor
  · rintro ⟨last,earlier⟩
    refine ⟨?_,last⟩
    cases y with
    | zero => exact ⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
    | succ i => exact earlier i (Nat.lt_succ_self _)
  exact fun h ↦ ⟨h.2,fun _ lt ↦ truncate h.1 lt⟩

theorem first_colors (n y : Nat) : First (stop .colors n) y ↔ Diagonal n y := by
  cases n with
  | zero =>
    simp only [First,stop,Diagonal,ite_true]
    constructor
    · rintro ⟨_,h⟩
      exact Nat.eq_zero_of_not_pos fun pos ↦ Bool.noConfusion (h 0 pos)
    rintro rfl
    exact ⟨trivial,fun _ h ↦ by omega⟩
  | succ n =>
    simp only [First,stop,Diagonal,Nat.succ_ne_zero,ite_false,Bool.eq_false_iff,
      ne_eq,intervalTest_spec]
    exact ⟨fun h ↦ ⟨h.1,fun i w ↦ Nat.le_of_not_lt fun lt ↦ h.2 i lt w⟩,
      fun h ↦ ⟨h.1,fun i lt w ↦ Nat.not_le_of_lt lt (h.2 i w)⟩⟩

def verify (op : Call) (n y c : Nat) := check (stop op n) y c

theorem verify_iff (op : Call) (n y c : Nat) :
    verify op n y c = true ↔ meaning op n y ∧ c = code (stop op n) y := by
  rw [verify,check_iff]
  cases op with
  | tree => rw [first_tree]; rfl
  | colors => rw [first_colors]; rfl

def checked : Traces where
  check op n y c := verify op n y c = true
  sound op n y c h := ((verify_iff op n y c).mp h).1

theorem accepted_iff (op : Call) (n y : Nat) :
    (∃ c, checked.check op n y c) ↔ meaning op n y :=
  ⟨fun ⟨c,h⟩ ↦ checked.sound op n y c h,
    fun h ↦ ⟨_,(verify_iff op n y _).mpr ⟨h,rfl⟩⟩⟩

theorem unique (op : Call) (n y c z d : Nat) (a : verify op n y c = true)
    (b : verify op n z d = true) : y = z ∧ c = d := by
  obtain ⟨ha,rfl⟩ := check_iff.mp a
  obtain ⟨hb,rfl⟩ := check_iff.mp b
  have eq : y = z := by
    rcases Nat.lt_trichotomy y z with lt|eq|gt
    · exact Bool.noConfusion (ha.1.symm.trans (hb.2 y lt))
    · exact eq
    exact Bool.noConfusion (hb.1.symm.trans (ha.2 z gt))
  exact ⟨eq,congrArg _ eq⟩

theorem tree_halts (n) : ∃ i, stop .tree n i = true :=
  ⟨TREE n,((first_tree n _).mpr (spec n)).1⟩

def computeTree (n) := run (stop .tree n) (tree_halts n)

theorem computeTree_spec (n) :
    (computeTree n).1 = TREE n ∧ verify .tree n (computeTree n).1 (computeTree n).2 = true := by
  have h := run_ok _ (tree_halts n)
  exact ⟨Result.eq (checked.sound .tree _ _ _ h),h⟩

theorem colors_halt (bare : Bare) (n) : ∃ i, stop .colors n i = true :=
  ⟨diag n,((first_colors n _).mpr (diag_spec bare n)).1⟩

def computeColors (bare : Bare) (n) := run (stop .colors n) (colors_halt bare n)

theorem computeColors_spec (bare : Bare) (n) :
    (computeColors bare n).1 = diag n ∧
      verify .colors n (computeColors bare n).1 (computeColors bare n).2 = true := by
  have h := run_ok _ (colors_halt bare n)
  exact ⟨Diagonal.eq (checked.sound .colors _ _ _ h),h⟩

/-- At every positive iteration count, even the delimiter of the last
history must fit below the game ceiling. This uses the specific coding above. -/
theorem theoremC_checked {a b n j k limit : Nat} (hk : K (max a b) n j ≤ k)
    (funded : a ≤ budget k → b ≤ budget k →
      Budget.X (budget k) < limit ∧
        Game.Win checked.requests limit (Budget.X (budget k)) [] (Budget.X (budget k))) :
    Completed n j ∧ endpoint W n j < limit ∧
      (0 < j → (2*(endpoint W n j+2))^(endpoint W n j+1) < limit) := by
  obtain ⟨charges,capacity⟩ := fits_mono (K_spec _ _ _).2.1 hk
  obtain ⟨ha,hb⟩ := Nat.max_le.mp charges
  obtain ⟨hp,w⟩ := funded ha hb
  obtain ⟨done,low,last⟩ :=
    iterate_trace n j (Nat.max_le.mp capacity).1 hp (Nat.max_le.mp capacity).2 w
  refine ⟨done,low,fun pos ↦ ?_⟩
  obtain ⟨x,c,lt,hc⟩ := last pos
  rw [((verify_iff _ _ _ _).mp hc).2] at lt
  exact Nat.lt_of_le_of_lt (code_bounds _ _).1 lt

end Consequences.TreeColor
