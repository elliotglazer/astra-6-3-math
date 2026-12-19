import PeanoPunctures.Paths

/-!
# Simultaneous extension along finitely many branches

This is the extension step of Lemma 12 after constructing the enlarged
source and finding the isomorphisms of stabilized ideals separately on
each branch. Their simultaneous compatibility is a conclusion.
-/

open Set Filter Function
open PeanoPunctures.Survivors

namespace PeanoPunctures.Configurations

variable {N A ι : Type*} [Finite ι] {T : Tree N A}

/-- A path prescription includes all selected representatives on the
path, even if the node also lies on a different prescribed path. -/
def Realizes (T : Tree N A) (m : ℕ → Layer N A) (b c : ℕ → N) (j : Class A → Class A) :
    Prop :=
  Along T m b c ∧ ∀ n, Respects (transport T b) (transport T c)
    (selected (source m) b) j (action m b) n

/-- Extend an old match to the enlarged source F. The hypotheses on g
are per branch and eventual. No agreement with the old match on actual
representatives and no common stabilization bound are assumed. -/
theorem extend_paths (ext : FiniteExtension T) {old : ℕ → Layer N A}
    (hm : Match T old) {b c : ι → ℕ → N} (distinct : Injective b)
    (j : ι → Class A → Class A) (jd : ∀ i, j i dead = dead)
    (prev : ∀ i, Realizes T old (b i) (c i) (j i))
    (paths : ∀ᶠ n in atTop, (old n).nodes = range fun i ↦ b i n)
    (cover : ∀ i, ∀ᶠ n in atTop, Covers (transport T (b i)) (selected (source old) (b i)) n)
    (F : ℕ → Slice N A) (valid : ∀ n, Valid T n (F n))
    (follows : ∀ n, Follows T n (F n) (F (n+1)))
    (inc : ∀ n, Included (source old n) (F n))
    (same : ∀ᶠ n in atTop, (F n).nodes = (old n).nodes)
    (g : ι → ℕ → A → A)
    (maps : ∀ i, ∀ᶠ n in atTop, LocalMatch T n (b i n) (c i n) ((F n).reps (b i n)) (g i n))
    (comm : ∀ i, ∀ᶠ n in atTop, Commutes (transport T (b i)) (transport T (c i))
      (selected F (b i)) (g i) n)
    (new : ∀ i, ∀ᶠ n in atTop, Respects (transport T (b i)) (transport T (c i))
      (selected F (b i)) (j i) (g i) n) :
    ∃ m, Match T m ∧ (∀ n, source m n = F n) ∧ (∀ n, Extends (old n) (m n)) ∧
      (∀ i, Realizes T m (b i) (c i) (j i)) ∧
      ∀ᶠ n in atTop, ∀ i, EqOn (action m (b i) n) (g i n) (selected F (b i) n) := by
  have hp (i) := (prev i).1
  have dis := Branches.eventually_disjoint b distinct fun i k n e ↦
    (hp i).parent n |>.symm.trans ((congrArg (T.parent n) e).trans ((hp k).parent n))
  have agree (i) := (hp i).agreement hm inc (prev i).2 (cover i) (comm i) (new i)
  obtain ⟨L,bound⟩ := eventually_atTop.mp
    (paths.and (same.and (dis.and ((eventually_all.mpr maps).and
      ((eventually_all.mpr comm).and (eventually_all.mpr agree))))))
  have level (n) (hn : L ≤ n) := by
    obtain ⟨onlyPaths,sameNodes,separated,localMaps,_,agreed⟩ := bound n hn
    exact assemble_level hm hp (valid n) (inc n) sameNodes onlyPaths separated localMaps agreed
  have edges (n) (hn : L ≤ n) := by
    obtain ⟨_,_,disjoint,_,commute,_⟩ := bound n hn
    obtain ⟨onlyPaths,sameNodes,separated,_⟩ := bound (n+1) (Nat.le_succ_of_le hn)
    exact assemble_edge hm hp (follows n) sameNodes onlyPaths disjoint separated commute
  obtain ⟨m,matchM,dom,extendsOld,extendsTail⟩ :=
    extend_at_cut ext (tail := assemble old F b g) hm F L
      ⟨fun n _ ↦ valid n, fun n _ ↦ follows n⟩ (fun n _ ↦ inc n)
      (bound L le_rfl).2.1 (fun _ _ ↦ rfl)
      (fun n hn ↦ (level n hn).2) (fun n hn ↦ (level n hn).1) edges
  have tail : ∀ᶠ n in atTop, ∀ i, EqOn (action m (b i) n) (g i n) (selected F (b i) n) := by
    filter_upwards [eventually_ge_atTop L, dis] with n hn hd
    intro i
    have mem : b i n ∈ (F n).nodes := (inc n).1 ((hp i).mem n)
    have e := (extendsTail n hn).reps (b i n) mem
    rw [assemble_apply hd i] at e
    exact e
  refine ⟨m,matchM,dom,extendsOld,?_,tail⟩
  intro i
  have along := (hp i).grow extendsOld
  refine ⟨along, along.read matchM (jd i) ?_⟩
  filter_upwards [tail,new i] with n he hn
  intro x hx
  have hx' : x ∈ selected F (b i) n := by
    change x ∈ (m n).reps (b i n) at hx
    exact (congrArg (fun s : Slice N A ↦ s.reps (b i n)) (dom n)).subset hx
  rw [he i hx']
  exact hn x hx'

end PeanoPunctures.Configurations
