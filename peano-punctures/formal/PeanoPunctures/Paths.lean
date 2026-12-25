import PeanoPunctures.Cut
import PeanoPunctures.Survivors
import PeanoPunctures.Branches

/-!
# Prescribed maps on a finite family of paths

We keep the old node map on the tails. Only the fiber maps change. Once
branches have separated we may choose these maps independently. Agreement
at earlier levels will follow from the single extension at the cut.
-/

open Set Filter Function
open PeanoPunctures.Survivors

namespace PeanoPunctures.Configurations

variable {N A ι : Type*} {T : Tree N A} {m : ℕ → Layer N A}

def transport (T : Tree N A) (b : ℕ → N) (n : ℕ) := T.step n (b (n+1))

def selected (F : ℕ → Slice N A) (b : ℕ → N) (n : ℕ) := (F n).reps (b n)

def action (m : ℕ → Layer N A) (b : ℕ → N) (n : ℕ) := (m n).rep (b n)

abbrev source (m : ℕ → Layer N A) (n : ℕ) := (m n).toSlice

structure Along (T : Tree N A) (m : ℕ → Layer N A) (b c : ℕ → N) : Prop where
  parent : ∀ n, T.parent n (b (n+1)) = b n
  mem : ∀ n, b n ∈ (m n).nodes
  image : ∀ n, (m n).node (b n) = c n

variable {b c : ℕ → N}

theorem Along.grow {r : ℕ → Layer N A} (h : Along T m b c)
    (e : ∀ n, Extends (m n) (r n)) : Along T r b c where
  parent := h.parent
  mem := fun n ↦ (e n).dom.1 (h.mem n)
  image := fun n ↦ ((e n).nodes (h.mem n)).trans (h.image n)

theorem Along.commutes (h : Along T m b c) (hm : Match T m) (n : ℕ) :
    Commutes (transport T b) (transport T c) (selected (source m) b) (action m b) n := by
  intro x hx
  have e := (hm.edge n).commute _ (h.mem (n+1))
  rw [h.parent, h.image] at e
  exact e x hx

theorem Along.read (h : Along T m b c) (hm : Match T m) {j : Class A → Class A}
    (jd : j dead = dead)
    (tail : ∀ᶠ n in atTop, Respects (transport T b) (transport T c)
      (selected (source m) b) j (action m b) n) :
    ∀ n, Respects (transport T b) (transport T c) (selected (source m) b) j (action m b) n := by
  apply respects_all jd _ (h.commutes hm) tail
  intro n x hx y hy
  have e := (hm.edge n).follows.carry _ (h.mem (n+1))
  rw [h.parent] at e
  exact e x hx y hy

/-- The old and new maps realize the same prescribed class map. The old
tail must eventually be covered by the previous selection, as happens for
a stabilized ideal. This includes the empty selection. -/
theorem Along.agreement (h : Along T m b c) (hm : Match T m)
    {F : ℕ → Slice N A} (inc : ∀ n, Included (source m n) (F n))
    {j : Class A → Class A} {g : ℕ → A → A}
    (old : ∀ n, Respects (transport T b) (transport T c) (selected (source m) b)
      j (action m b) n)
    (cover : ∀ᶠ n in atTop, Covers (transport T b) (selected (source m) b) n)
    (comm : ∀ᶠ n in atTop, Commutes (transport T b) (transport T c) (selected F b) g n)
    (new : ∀ᶠ n in atTop, Respects (transport T b) (transport T c) (selected F b) j g n) :
    ∀ᶠ n in atTop, EqOn (action m b n) (g n) (selected (source m) b n) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (cover.and (comm.and new))
  have sub (n) : selected (source m) b n ⊆ selected F b n := (inc n).2 _ (h.mem n)
  refine eventual_agreement (p := transport T b) (q := transport T c) (m := k)
    ((hm.level k).valid.closed _ (h.mem k)).1 (fun n hn ↦ (hk n hn).1)
    (fun n _ ↦ h.commutes hm n) ?_ ?_
  · exact fun n hn x hx ↦ (hk n hn).2.1 x (sub n hx)
  · exact fun x hx ↦ (old k x hx).symm.trans ((hk k le_rfl).2.2 x (sub k hx))

/-- Assemble a level from independent branch maps. Outside the branch nodes
we use the old map as a default. -/
noncomputable def assemble (m : ℕ → Layer N A) (F : ℕ → Slice N A)
    (b : ι → ℕ → N) (g : ι → ℕ → A → A) (n : ℕ) : Layer N A :=
  ⟨F n, (m n).node, Function.extend (fun i ↦ b i n) (fun i ↦ g i n) (m n).rep⟩

variable {paths targets : ι → ℕ → N} {F : ℕ → Slice N A} {g : ι → ℕ → A → A}

theorem assemble_apply {n : ℕ} (dis : Injective fun i ↦ paths i n) (i : ι) :
    (assemble m F paths g n).rep (paths i n) = g i n :=
  dis.extend_apply (fun i ↦ g i n) (m n).rep i

/-- Verify all node-local tests and agreement with the old layer. -/
theorem assemble_level (hm : Match T m) (hp : ∀ i, Along T m (paths i) (targets i))
    {n : ℕ} (valid : Valid T n (F n)) (inc : Included (source m n) (F n))
    (same : (F n).nodes = (m n).nodes)
    (pathsOnly : (m n).nodes = range fun i ↦ paths i n)
    (dis : Injective fun i ↦ paths i n)
    (maps : ∀ i, LocalMatch T n (paths i n) (targets i n) ((F n).reps (paths i n)) (g i n))
    (agree : ∀ i, EqOn (action m (paths i) n) (g i n) (selected (source m) (paths i) n)) :
    Matched T n (assemble m F paths g n) ∧ Extends (m n) (assemble m F paths g n) := by
  have old := hm.level n
  have sub : (assemble m F paths g n).nodes ⊆ (m n).nodes := same.subset
  constructor
  · refine ⟨valid, fun _ hu ↦ old.actual (sub hu), old.root, old.inj.mono sub, ?_⟩
    intro u hu
    obtain ⟨i,rfl⟩ := pathsOnly.subset (sub hu)
    rw [assemble_apply dis i]
    change LocalMatch T n _ ((m n).node _) _ _
    rw [(hp i).image]
    exact maps i
  · refine ⟨inc, fun _ _ ↦ rfl, ?_⟩
    intro u hu
    obtain ⟨i,rfl⟩ := pathsOnly.subset hu
    rw [assemble_apply dis i]
    exact (agree i).symm

theorem assemble_edge (hm : Match T m) (hp : ∀ i, Along T m (paths i) (targets i))
    {n : ℕ} (follows : Follows T n (F n) (F (n+1)))
    (same : (F (n+1)).nodes = (m (n+1)).nodes)
    (pathsOnly : (m (n+1)).nodes = range fun i ↦ paths i (n+1))
    (dis : Injective fun i ↦ paths i n) (dis' : Injective fun i ↦ paths i (n+1))
    (comm : ∀ i, Commutes (transport T (paths i)) (transport T (targets i))
      (selected F (paths i)) (g i) n) :
    Edge T n (assemble m F paths g n) (assemble m F paths g (n+1)) := by
  refine ⟨follows, fun v hv ↦ (hm.edge n).parent v (same.subset hv), ?_⟩
  intro v hv
  obtain ⟨i,rfl⟩ := pathsOnly.subset (same.subset hv)
  rw [(hp i).parent, assemble_apply dis i, assemble_apply dis' i]
  change ∀ x ∈ (F n).reps _, T.step n ((m (n+1)).node _) _ = _
  rw [(hp i).image]
  exact comm i

end PeanoPunctures.Configurations
