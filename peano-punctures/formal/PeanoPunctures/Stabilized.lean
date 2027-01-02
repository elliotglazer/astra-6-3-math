import PeanoPunctures.Enlargement
import PeanoPunctures.Simultaneous
import Mathlib.Data.Set.Card

/-!
# Stable tails and one-item extension

The two local successor rules imply that an evolving selection eventually
travels by total bijections. We use this result to discharge the old-tail
coverage hypothesis in simultaneous extension.
-/

open Set Filter Function
open PeanoPunctures.Survivors

namespace PeanoPunctures.Configurations

variable {N A ι : Type*} {T : Tree N A}

/-- On bounded closed selections the defined image is already closed and
bounded. Otherwise ranks decrease for as long as they are present. -/
structure RankRules (T : Tree N A) : Prop where
  bounded : ∀ n, ∀ v ∈ T.nodes (n+1), ∀ S, ClosedAt T n (T.parent n v) S →
    T.rank n (T.parent n v) S = none →
    T.rank (n+1) v (successor T n v S) = none ∧ successor T n v S = images T n v S
  decrease : ∀ n, ∀ v ∈ T.nodes (n+1), ∀ S, ClosedAt T n (T.parent n v) S →
    ∀ r s, T.rank n (T.parent n v) S = some r →
      T.rank (n+1) v (successor T n v S) = some s → s < r

structure Stable (p : ℕ → A → Option A) (S : ℕ → Set A) (n : ℕ) : Prop where
  cover : Covers p S n
  total : ∀ x ∈ S n, ∃ y ∈ S (n+1), p n x = some y
  inj : InjOn (p n) (S n)

private theorem stable_of_equal_size {p : ℕ → A → Option A} {S : ℕ → Set A} {n : ℕ}
    (fin : (S n).Finite) (cover : Covers p S n)
    (size : (S (n+1)).ncard = (S n).ncard) : Stable p S n := by
  have sub : some '' S (n+1) ⊆ p n '' S n := by
    rintro _ ⟨y,hy,rfl⟩
    exact cover y hy
  have eq : some '' S (n+1) = p n '' S n := by
    apply eq_of_subset_of_ncard_le sub _ (fin.image _)
    rw [ncard_image_of_injective _ (Option.some_injective A), size]
    exact ncard_image_le fin
  refine ⟨cover, ?_, (ncard_image_iff fin).mp ?_⟩
  · intro x hx
    obtain ⟨y,hy,e⟩ := eq.symm.subset (mem_image_of_mem (p n) hx)
    exact ⟨y,hy,e.symm⟩
  · rw [← eq, ncard_image_of_injective _ (Option.some_injective A), size]

/-- Stabilization on an actual sequence of selections, including tails
that become empty and the case of an arbitrarily long initial exception. -/
theorem stabilize_path (rules : RankRules T) {F : ℕ → Slice N A}
    (valid : ∀ n, Valid T n (F n)) (e : Evolves T F)
    {b : ℕ → N} (par : ∀ n, T.parent n (b (n+1)) = b n)
    (mem : ∀ n, b n ∈ (F n).nodes) :
    ∀ᶠ n in atTop, Stable (transport T b) (selected F b) n := by
  let S := selected F b
  let p := transport T b
  let r (n : ℕ) := T.rank n (b n) (S n)
  have fin (n) : (S n).Finite := ((valid n).closed _ (mem n)).1
  obtain ⟨m,hm⟩ := eventually_atTop.mp e
  have succ (n) (hn : m ≤ n) : S (n+1) = successor T n (b (n+1)) (S n) := by
    have h := hm n hn _ (mem (n+1))
    rw [par] at h
    exact h
  have bounded (n) (hn : m ≤ n) (hr : r n = none) :
      r (n+1) = none ∧ Covers p S n := by
    have h := rules.bounded n _ ((valid _).actual (mem (n+1))) (S n)
    rw [par, ← succ n hn] at h
    obtain ⟨he,eq⟩ := h ((valid n).closed _ (mem n)) hr
    exact ⟨he, fun y hy ↦ eq.subset hy⟩
  have dec (n) (hn : m ≤ n) (h : r n ≠ none) (h' : r (n+1) ≠ none) :
      (r (n+1)).getD 0 < (r n).getD 0 := by
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp h'
    have step := rules.decrease n _ ((valid _).actual (mem (n+1))) (S n)
    rw [par, ← succ n hn] at step
    rw [ha,hd]
    exact step ((valid n).closed _ (mem n)) a d ha hd
  have shrink (n) (hn : m ≤ n) (hr : r n = none) : (S (n+1)).ncard ≤ (S n).ncard := by
    have c := (bounded n hn hr).2
    exact (ncard_le_ncard_of_injOn (s := S (n+1)) (t := p n '' S n)
      some (fun y hy ↦ c y hy) (Option.some_injective A).injOn
      ((fin n).image (p n))).trans (ncard_image_le (fin n))
  obtain ⟨k,hk⟩ := Branches.stabilization (fun t ↦ r (m+t) = none)
    (fun t ↦ (r (m+t)).getD 0) (fun t ↦ (S (m+t)).ncard)
    (fun t h ↦ (bounded _ (Nat.le_add_right m t) h).1)
    (fun t ↦ dec _ (Nat.le_add_right m t)) (fun t ↦ shrink _ (Nat.le_add_right m t))
  obtain ⟨l,hl⟩ := eventually_atTop.mp hk
  filter_upwards [eventually_ge_atTop (m+l)] with n hn
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right m l).trans hn)
  have ht := Nat.le_of_add_le_add_left hn
  have h := hl t ht
  exact stable_of_equal_size (fin _) (bounded _ (Nat.le_add_right m t) h.1).2
    ((hl (t+1) (Nat.le_succ_of_le ht)).2.trans h.2.symm)

/-- Two distinct members of a stable selection cannot merge. -/
theorem Stable.unique_class {p : ℕ → A → Option A} {S : ℕ → Set A} {n : ℕ}
    (h : ∀ l ≥ n, Stable p S l) :
    InjOn (fun x ↦ cls p n (some x)) (S n) := by
  intro x hx y hy he
  obtain ⟨k,hk,eq⟩ := ((eventually_ge_atTop n).and (Germ.coe_eq.mp he)).exists
  have aux (l : ℕ) (hl : n ≤ l) :
      ∃ a ∈ S l, ∃ b ∈ S l, track p n (some x) l = some a ∧
        track p n (some y) l = some b ∧ (a = b → x = y) := by
    induction l, hl using Nat.le_induction with
    | base => exact ⟨x,hx,y,hy,track_start _ _ _,track_start _ _ _,id⟩
    | succ l hl ih =>
      obtain ⟨a,ha,b,hb,hx',hy',back⟩ := ih
      obtain ⟨a',ha',ea⟩ := (h l hl).total a ha
      obtain ⟨b',hb',eb⟩ := (h l hl).total b hb
      refine ⟨a',ha',b',hb',?_,?_,fun e ↦ back ((h l hl).inj ha hb ?_)⟩
      · rw [track_step hl,hx',Option.bind_some,ea]
      · rw [track_step hl,hy',Option.bind_some,eb]
      · rw [ea,eb,e]
  obtain ⟨a,_,b,_,ea,eb,back⟩ := aux k hk
  exact back (Option.some.inj (ea.symm.trans (eq.trans eb)))

/-- Commutation is forced by the prescribed classes. The maps at consecutive
levels need not have been chosen coherently. -/
theorem stable_commutes {p q : ℕ → A → Option A} {S : ℕ → Set A}
    {j : Class A → Class A} {g : ℕ → A → A}
    (hs : ∀ᶠ n in atTop, Stable p S n)
    (ht : ∀ᶠ n in atTop, Stable q (fun l ↦ g l '' S l) n)
    (hr : ∀ᶠ n in atTop, Respects p q S j g n) :
    ∀ᶠ n in atTop, Commutes p q S g n := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hs.and (ht.and hr))
  filter_upwards [eventually_ge_atTop m] with n hn
  intro x hx
  obtain ⟨src,tgt,res⟩ := hm n hn
  obtain ⟨y,hy,ey⟩ := src.total x hx
  obtain ⟨z,hz,ez⟩ := tgt.total _ (mem_image_of_mem _ hx)
  rw [ey,ez,Option.map_some]
  have inj := Stable.unique_class (n := n+1)
    (fun l hl ↦ (hm l ((Nat.le_succ_of_le hn).trans hl)).2.1)
  refine congrArg some (inj hz (mem_image_of_mem _ hy) ?_)
  have e := res x hx
  rw [cls_step p,cls_step q,ey,ez] at e
  exact e.symm.trans ((hm (n+1) (Nat.le_succ_of_le hn)).2.2 y hy)

/-- The remaining single-branch input. A stable source selection admits
local realizations of its prescribed classes on a stable target selection.
The maps themselves need not be chosen compatibly across levels or paths. -/
def LiftsIdeals (T : Tree N A) (b c : ℕ → N) (j : Class A → Class A) : Prop :=
  ∀ S : ℕ → Set A, (∀ n, ClosedAt T n (b n) (S n)) →
    (∀ᶠ n in atTop, Stable (transport T b) S n) →
    ∃ g : ℕ → A → A, (∀ᶠ n in atTop, LocalMatch T n (b n) (c n) (S n) (g n)) ∧
      (∀ᶠ n in atTop, Stable (transport T c) (fun l ↦ g l '' S l) n) ∧
      ∀ᶠ n in atTop, Respects (transport T b) (transport T c) S j g n

/-- One full source request in the simultaneous back-and-forth. The finite
extension property and lifting of individual stable ideals are hypotheses.
The enlarged source, cut, agreement and gluing are all constructed here. -/
theorem extend_request [Finite ι] (localFin : LocallyFiniteClosure T)
    (rules : RankRules T) (ext : FiniteExtension T) {old : ℕ → Layer N A}
    (hm : Match T old) (e : Evolves T (source old))
    {b c : ι → ℕ → N} (distinct : Injective b)
    (j : ι → Class A → Class A) (jd : ∀ i, j i dead = dead)
    (prev : ∀ i, Realizes T old (b i) (c i) (j i))
    (paths : ∀ᶠ n in atTop, (old n).nodes = range fun i ↦ b i n)
    (lift : ∀ i, LiftsIdeals T (b i) (c i) (j i))
    (k : ℕ) (v : N) (hv : v ∈ T.nodes k) (W : Set A) (fin : W.Finite) (hw : W ⊆ T.fiber k v) :
    ∃ m, Match T m ∧ Evolves T (source m) ∧ (∀ n, Extends (old n) (m n)) ∧
      v ∈ (m k).nodes ∧ W ⊆ (m k).reps v ∧
      (∀ᶠ n in atTop, (m n).nodes = range fun i ↦ b i n) ∧
      ∀ i, Realizes T m (b i) (c i) (j i) := by
  obtain ⟨F,valid,follows,inc,hit,got,same,ev⟩ := enlarge_source localFin hm e k v hv W fin hw
  have hp (i) := (prev i).1
  have mem (i n) : b i n ∈ (F n).nodes := (inc n).1 ((hp i).mem n)
  have stable (i) := stabilize_path rules valid ev (hp i).parent (mem i)
  have cover (i) := (stabilize_path rules (fun n ↦ (hm.level n).valid) e
    (hp i).parent (hp i).mem).mono fun _ h ↦ h.cover
  choose g maps tgt res using fun i ↦ lift i (selected F (b i))
    (fun n ↦ (valid n).closed _ (mem i n)) (stable i)
  have comm (i) := stable_commutes (stable i) (tgt i) (res i)
  have same' : ∀ᶠ n in atTop, (F n).nodes = (old n).nodes :=
    (eventually_gt_atTop k).mono same
  obtain ⟨m,h,dom,sub,real,_⟩ := extend_paths ext hm distinct j jd prev paths cover F
    valid follows inc same' g maps comm res
  refine ⟨m,h,by rwa [funext dom],sub,?_,?_,?_,real⟩
  · exact (congrArg Slice.nodes (dom k)).symm.subset hit
  · exact got.trans (congrArg (fun s : Slice N A ↦ s.reps v) (dom k)).symm.subset
  · filter_upwards [same',paths] with n he hn
    exact (congrArg Slice.nodes (dom n)).trans (he.trans hn)

end PeanoPunctures.Configurations
