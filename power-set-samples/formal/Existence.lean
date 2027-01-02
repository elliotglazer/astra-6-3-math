import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.SetTheory.Cardinal.Finite
import Ordinals
import Compactness

/-! Passing lists of every length, with sizes in any unbounded set. The samples
come from the small ordinals. Two labels of an unbounded class with the same row
below a bound replace the reserved places in the papers. The proof is for all
lengths at once and uses the strength of Lean, so it does not give the upper
bounds over PA. -/

open Set hiding univ
open Classical

namespace Samples.Existence
open Ordinals

abbrev O := Ordinal.{0}
abbrev E : O → O → Prop := long.E

/-- Types of pairs of rank `r`. -/
def T : ℕ → Type
  | 0 => Prop × Prop × Prop × Prop
  | r+1 => T r × Set (T r × T r)

instance T.finite : ∀ r, Finite (T r)
  | 0 => inferInstanceAs (Finite (Prop × Prop × Prop × Prop))
  | r+1 => by have := T.finite r; exact inferInstanceAs (Finite (T r × Set (T r × T r)))

def typ : (r : ℕ) → O → O → T r
  | 0, x, y => (x < y, y < x, E y x, E x y)
  | r+1, x, y => (typ r x y, {p | ∃ z, p = (typ r x z, typ r z y)})

theorem typ_base : ∀ {r x y x' y'}, typ r x y = typ r x' y' → typ 0 x y = typ 0 x' y'
  | 0, _, _, _, _, h => h
  | _+1, _, _, _, _, h => typ_base (Prod.ext_iff.1 h).1

/-- A sample with `n` finite ordinals and `n` others, among them `ω`. -/
structure St where
  n : ℕ
  U : Finset O
  om : Ordinal.omega0 ∈ U
  ge : ∀ x ∈ U, Ordinal.omega0 ≤ x
  card : U.card = n

def St.D (S : St) : Set O := {x | (∃ k < S.n, x = (k : O)) ∨ x ∈ S.U}

theorem St.finite (S : St) : S.D.Finite :=
  (((Set.finite_lt_nat S.n).image fun k : ℕ => (k : O)).union S.U.finite_toSet).subset (by
    rintro x (⟨k, h, rfl⟩ | h)
    · exact .inl ⟨k, h, rfl⟩
    · exact .inr h)

theorem St.pos (S : St) : 0 < S.n := S.card ▸ Finset.card_pos.2 ⟨_, S.om⟩

/-- Every large size admits a larger sample containing given labels. -/
theorem St.extend (S : St) {Q : Set O} (hQ : Q.Finite) :
    ∃ m, ∀ n' ≥ m, ∃ S' : St, S'.n = n' ∧ S.n < n' ∧ S.U ⊆ S'.U ∧ Q ⊆ S'.D := by
  let up : Finset O := S.U ∪ hQ.toFinset.filter (Ordinal.omega0 ≤ ·)
  have low : ∃ b : ℕ, ∀ k : ℕ, (k : O) ∈ Q → k ≤ b := by
    have := (hQ.preimage (f := fun k : ℕ => (k : O)) (Nat.cast_injective.injOn)).bddAbove
    exact this.imp fun b h k hk => h hk
  obtain ⟨b, hb⟩ := low
  refine ⟨max (S.n + 1) (max (b + 1) up.card), fun n' hn => ?_⟩
  have h1 : S.n + 1 ≤ n' := le_trans (le_max_left _ _) hn
  have h2 : b + 1 ≤ n' := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hn
  have h3 : up.card ≤ n' := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hn
  have inf : (Ici Ordinal.omega0 : Set O).Infinite := by
    refine infinite_of_injective_forall_mem (f := fun k : ℕ => Ordinal.omega0 + (k : O))
      (fun a b h => by simpa using h) fun k => ?_
    exact (le_self_add : Ordinal.omega0 ≤ Ordinal.omega0 + (k : O))
  obtain ⟨V, fV, v1, v2, v3⟩ := inf.exists_superset_ncard_eq (s := (up : Set O)) (by
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · exact S.ge x h
    · exact (Finset.mem_filter.1 h).2) up.finite_toSet (k := n') (by rw [ncard_coe_finset]; exact h3)
  have sub : S.U ⊆ fV.toFinset := fun x h =>
    fV.mem_toFinset.2 (v1 (Finset.mem_coe.2 (Finset.mem_union_left _ h)))
  refine ⟨⟨n', fV.toFinset, sub S.om, fun x h => v2 (fV.mem_toFinset.1 h), ?_⟩, rfl, h1, sub,
    fun x hx => ?_⟩
  · rw [← v3, ncard_eq_toFinset_card V fV]
  · by_cases h : Ordinal.omega0 ≤ x
    · exact .inr (fV.mem_toFinset.2 (v1 (Finset.mem_coe.2 (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨hQ.mem_toFinset.2 hx, h⟩)))))
    · obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 (not_le.1 h)
      exact .inl ⟨k, lt_of_lt_of_le (Nat.lt_succ_of_le (hb k hx)) h2, rfl⟩

/-- The class of labels whose type with `a` belongs to `Θ`. -/
def X {r} (Θ : Set (T r)) (a : O) : Set O := {x | typ r x a ∈ Θ}

/-- Labels that come first for their type with `a`. -/
def firsts (q : ℕ) (a : O) : Set O := {x | ∀ y, typ q y a = typ q x a → x ≤ y}

theorem firsts_finite (q : ℕ) (a : O) : (firsts q a).Finite :=
  Finite.of_injOn (f := fun x => typ q x a) (t := Set.univ) (fun _ _ => trivial)
    (fun _ hx _ hy e => le_antisymm (hx _ e.symm) (hy _ e)) finite_univ

/-- What the sample after `D` contains, for witnesses of rank `r` and faces of
rank `q`. -/
structure Good (r q : ℕ) (D D' : Set O) : Prop where
  wit : ∀ x ∈ D, ∀ y ∈ D, ∀ z, ∃ z' ∈ D', typ r x z' = typ r x z ∧ typ r z' y = typ r z y
  first : ∀ a ∈ D, ∀ Θ : Set (T q), (X Θ a).Nonempty → ∃ m ∈ D', m ∈ X Θ a ∧ ∀ x ∈ X Θ a, m ≤ x
  far : ∀ a ∈ D, ∀ c ∈ D, ∀ Θ : Set (T q), (∃ x ∈ X Θ a, c < x) → ∃ x ∈ D', x ∈ X Θ a ∧ c < x
  row : ∀ a ∈ D, ∀ c ∈ D, ∀ Θ : Set (T q), (∀ x ∈ X Θ a, x ≤ c) →
    ∃ t ∈ D', c < t ∧ ∀ x, E t x ↔ x ∈ X Θ a
  twins : ∀ a ∈ D, ∀ c ∈ D, ∀ Θ : Set (T q), (∃ g ∈ D', ∀ x ∈ X Θ a, x ≤ g) ∨
    ∃ u ∈ D', ∃ v ∈ D', u ∈ X Θ a ∧ v ∈ X Θ a ∧ u ≠ v ∧ (∀ k ≤ c, E u k ↔ E v k) ∧ c < u ∧ c < v
  bdd : ∀ a ∈ D, ∀ Θ : Set (T q), (∃ g, ∀ x ∈ X Θ a, x ≤ g) → ∃ t ∈ D', ∀ x, E t x ↔ x ∈ X Θ a
  sub : ∀ a ∈ D, ∀ S : Set (T q), ∃ t ∈ D', ∀ x, E t x ↔ typ q x a ∈ S ∧ x ∈ firsts q a

/-- Finitely many requests have a finite set of answers. -/
theorem answers {ι : Type*} [Finite ι] (P : ι → O → Prop) :
    ∃ Q : Set O, Q.Finite ∧ ∀ i, (∃ z, P i z) → ∃ z ∈ Q, P i z := by
  let f : ι → O := fun i => if h : ∃ z, P i z then h.choose else 0
  refine ⟨range f, finite_range f, fun i h => ⟨f i, ⟨i, rfl⟩, ?_⟩⟩
  have : f i = h.choose := dite_eq_left h
  rw [this]; exact h.choose_spec

theorem exists_good (r q : ℕ) {D : Set O} (hD : D.Finite) :
    ∃ Q : Set O, Q.Finite ∧ ∀ D', Q ⊆ D' → Good r q D D' := by
  have : Finite D := hD
  obtain ⟨Q1, f1, h1⟩ := answers fun (i : (D × D) × T r × T r) z =>
    typ r i.1.1 z = i.2.1 ∧ typ r z i.1.2 = i.2.2
  obtain ⟨Q2, f2, h2⟩ := answers fun (i : D × Set (T q)) m =>
    m ∈ X i.2 i.1.1 ∧ ∀ x ∈ X i.2 i.1.1, m ≤ x
  obtain ⟨Q3, f3, h3⟩ := answers fun (i : (D × D) × Set (T q)) x => x ∈ X i.2 i.1.1.1 ∧ i.1.2.1 < x
  obtain ⟨Q4, f4, h4⟩ := answers fun (i : (D × D) × Set (T q)) t =>
    i.1.2.1 < t ∧ ∀ x, E t x ↔ x ∈ X i.2 i.1.1.1
  obtain ⟨Q5, f5, h5⟩ := answers fun (i : D × Set (T q)) g => ∀ x ∈ X i.2 i.1.1, x ≤ g
  obtain ⟨Q6, f6, h6⟩ := answers fun (i : (D × D) × Set (T q)) u => ∃ v, u ∈ X i.2 i.1.1.1 ∧
    v ∈ X i.2 i.1.1.1 ∧ u ≠ v ∧ (∀ k ≤ i.1.2.1, E u k ↔ E v k) ∧ i.1.2.1 < u ∧ i.1.2.1 < v
  have : Finite Q6 := f6
  obtain ⟨Q7, f7, h7⟩ := answers fun (i : Q6 × (D × D) × Set (T q)) v => i.1.1 ∈ X i.2.2 i.2.1.1.1 ∧
    v ∈ X i.2.2 i.2.1.1.1 ∧ i.1.1 ≠ v ∧ (∀ k ≤ i.2.1.2.1, E i.1.1 k ↔ E v k) ∧
      i.2.1.2.1 < i.1.1 ∧ i.2.1.2.1 < v
  obtain ⟨Q8, f8, h8⟩ := answers fun (i : D × Set (T q)) t => ∀ x, E t x ↔ x ∈ X i.2 i.1.1
  obtain ⟨Q9, f9, h9⟩ := answers fun (i : D × Set (T q)) t =>
    ∀ x, E t x ↔ typ q x i.1.1 ∈ i.2 ∧ x ∈ firsts q i.1.1
  refine ⟨Q1 ∪ Q2 ∪ Q3 ∪ Q4 ∪ Q5 ∪ Q6 ∪ Q7 ∪ Q8 ∪ Q9,
    ((((((((f1.union f2).union f3).union f4).union f5).union f6).union f7).union f8).union f9),
    fun D' s => ?_⟩
  have s1 : Q1 ⊆ D' := fun x h => s (by simp [h])
  have s2 : Q2 ⊆ D' := fun x h => s (by simp [h])
  have s3 : Q3 ⊆ D' := fun x h => s (by simp [h])
  have s4 : Q4 ⊆ D' := fun x h => s (by simp [h])
  have s5 : Q5 ⊆ D' := fun x h => s (by simp [h])
  have s6 : Q6 ⊆ D' := fun x h => s (by simp [h])
  have s7 : Q7 ⊆ D' := fun x h => s (by simp [h])
  have s8 : Q8 ⊆ D' := fun x h => s (by simp [h])
  have s9 : Q9 ⊆ D' := fun x h => s (by simp [h])
  refine ⟨fun x hx y hy z => ?_, fun a ha Θ ⟨x, hx⟩ => ?_, fun a ha c hc Θ h => ?_,
    fun a ha c hc Θ h => ?_, fun a ha c hc Θ => ?_, fun a ha Θ ⟨g, hg⟩ => ?_, fun a ha S => ?_⟩
  · obtain ⟨z', h, k⟩ := h1 ((⟨x, hx⟩, ⟨y, hy⟩), typ r x z, typ r z y) ⟨z, rfl, rfl⟩
    exact ⟨z', s1 h, k⟩
  · obtain ⟨m, hm, l⟩ := long.least (· ∈ X Θ a) ⟨x, hx⟩
    obtain ⟨m, h, k⟩ := h2 (⟨a, ha⟩, Θ) ⟨m, hm, fun x hx => not_lt.1 (l x hx)⟩
    exact ⟨m, s2 h, k⟩
  · obtain ⟨x, h, k⟩ := h3 ((⟨a, ha⟩, ⟨c, hc⟩), Θ) h
    exact ⟨x, s3 h, k⟩
  · obtain ⟨t, h, k⟩ := h4 ((⟨a, ha⟩, ⟨c, hc⟩), Θ)
      (long.late (· ∈ X Θ a) c (fun x hx => not_lt.2 (h x hx)) c)
    exact ⟨t, s4 h, k⟩
  · by_cases b : ∃ g, ∀ x ∈ X Θ a, x ≤ g
    · obtain ⟨g, h, k⟩ := h5 (⟨a, ha⟩, Θ) b
      exact .inl ⟨g, s5 h, k⟩
    · obtain ⟨u, v, ⟨hu, cu⟩, ⟨hv, cv⟩, ne, e⟩ := long.twins (fun x => x ∈ X Θ a ∧ c < x) (fun b' => by
        by_contra n
        exact b ⟨max b' c, fun x hx => not_lt.1 fun l =>
          n ⟨x, ⟨hx, (le_max_right _ _).trans_lt l⟩, (le_max_left _ _).trans_lt l⟩⟩) c
      obtain ⟨u, h, w⟩ := h6 ((⟨a, ha⟩, ⟨c, hc⟩), Θ)
        ⟨u, v, hu, hv, ne, fun k hk => e k (not_lt.2 hk), cu, cv⟩
      obtain ⟨v, h', w⟩ := h7 (⟨u, h⟩, (⟨a, ha⟩, ⟨c, hc⟩), Θ) w
      exact .inr ⟨u, s6 h, v, s7 h', w⟩
  · obtain ⟨t, _, k⟩ := long.late (· ∈ X Θ a) g (fun x hx => not_lt.2 (hg x hx)) g
    obtain ⟨t, h, k⟩ := h8 (⟨a, ha⟩, Θ) ⟨t, k⟩
    exact ⟨t, s8 h, k⟩
  · obtain ⟨g, hg⟩ := (firsts_finite q a).bddAbove
    obtain ⟨t, _, k⟩ := long.late (fun x => typ q x a ∈ S ∧ x ∈ firsts q a) g
      (fun x hx => not_lt.2 (hg hx.2)) g
    obtain ⟨t, h, k⟩ := h9 (⟨a, ha⟩, S) ⟨t, k⟩
    exact ⟨t, s9 h, k⟩

theorem St.next (S : St) (r q : ℕ) : ∃ m, ∀ n' ≥ m, ∃ S' : St, S'.n = n' ∧ S.n < n' ∧
    S.U ⊆ S'.U ∧ Good r q S.D S'.D := by
  obtain ⟨Q, f, h⟩ := exists_good r q S.finite
  obtain ⟨m, hm⟩ := S.extend f
  exact ⟨m, fun n' hn => (hm n' hn).imp fun S' k => ⟨k.1, k.2.1, k.2.2.1, h _ k.2.2.2⟩⟩

/-- Increasing samples of length `d+1` with sizes in `A`. -/
structure Seq (d : ℕ) where
  S : ℕ → St
  lt : ∀ i, (S i).n < (S (i+1)).n
  sub : ∀ i, (S i).U ⊆ (S (i+1)).U
  good : ∀ i, Good (d-(i+1)) (d-(i+2)) (S i).D (S (i+1)).D
  om : (S 0).U ⊆ (S d).U

theorem exists_seq {A : ℕ → Prop} (hA : ∀ m, ∃ n ≥ m, A n) (d : ℕ) :
    ∃ s : Seq d, ∀ i, A (s.S i).n := by
  have step : ∀ (i : ℕ) (S : St), ∃ S' : St, A S'.n ∧ S.n < S'.n ∧ S.U ⊆ S'.U ∧
      Good (d-(i+1)) (d-(i+2)) S.D S'.D := by
    intro i S
    obtain ⟨m, hm⟩ := S.next (d-(i+1)) (d-(i+2))
    obtain ⟨n, hn, a⟩ := hA m
    obtain ⟨S', rfl, k⟩ := hm n hn
    exact ⟨S', a, k⟩
  have start : ∃ S : St, A S.n := by
    let S0 : St := ⟨1, {Ordinal.omega0}, by simp, by simp, by simp⟩
    exact (step 0 S0).imp fun _ h => h.1
  let S : ℕ → St := fun i => Nat.rec start.choose (fun i S => (step i S).choose) i
  have hS : ∀ i, A (S (i+1)).n ∧ (S i).n < (S (i+1)).n ∧ (S i).U ⊆ (S (i+1)).U ∧
      Good (d-(i+1)) (d-(i+2)) (S i).D (S (i+1)).D := fun i => (step i (S i)).choose_spec
  have mono : Monotone fun i => (S i).U := monotone_nat_of_le_succ fun i => (hS i).2.2.1
  exact ⟨⟨S, fun i => (hS i).2.1, fun i => (hS i).2.2.1, fun i => (hS i).2.2.2,
    mono (Nat.zero_le d)⟩, fun i => by
      cases i with
      | zero => exact start.choose_spec
      | succ i => exact (hS i).1⟩

namespace Seq
variable {d : ℕ} (s : Seq d)

def N : ℕ := (s.S d).n

/-- The ordinal with a given number. -/
noncomputable def φ (x : ℕ) : O :=
  if x ≤ s.N then ((x-1 : ℕ) : O) else
    if h : x - (s.N+1) < s.N then (s.S d).U.orderEmbOfFin (s.S d).card ⟨_, h⟩ else 0

theorem φ_low {x} (h : x ≤ s.N) : s.φ x = ((x-1 : ℕ) : O) := ite_eq_left h
theorem φ_up {x} (h : s.N < x) (h' : x ≤ 2 * s.N) :
    s.φ x = (s.S d).U.orderEmbOfFin (s.S d).card ⟨x - (s.N+1), by unfold N at *; omega⟩ := by
  unfold φ
  rw [ite_eq_right (by omega), dite_eq_left (by omega)]
theorem φ_mem {x} (h : s.N < x) (h' : x ≤ 2 * s.N) : s.φ x ∈ (s.S d).U := by
  rw [s.φ_up h h']; exact Finset.orderEmbOfFin_mem _ _ _

theorem φ_lt {x y} (hx : 1 ≤ x) (hy : y ≤ 2 * s.N) (l : x < y) : s.φ x < s.φ y := by
  by_cases h : y ≤ s.N
  · rw [s.φ_low h, s.φ_low (by omega)]; exact_mod_cast (by omega : x-1 < y-1)
  · by_cases k : x ≤ s.N
    · rw [s.φ_low k]
      exact (Ordinal.natCast_lt_omega0 _).trans_le ((s.S d).ge _ (s.φ_mem (by omega) hy))
    · rw [s.φ_up (by omega) hy, s.φ_up (by omega) (by omega)]
      exact (Finset.orderEmbOfFin _ _).strictMono (Fin.mk_lt_mk.2 (by omega))

theorem φ_iff {x y} (hx : 1 ≤ x) (hx' : x ≤ 2 * s.N) (hy : 1 ≤ y) (hy' : y ≤ 2 * s.N) :
    s.φ x < s.φ y ↔ x < y := by
  refine ⟨fun h => ?_, s.φ_lt hx hy'⟩
  by_contra n
  rcases eq_or_lt_of_le (not_lt.1 n) with e | e
  · subst e; exact lt_irrefl _ h
  · exact lt_asymm h (s.φ_lt hy hx' e)

theorem U_mono {i j} (h : i ≤ j) : (s.S i).U ⊆ (s.S j).U :=
  monotone_nat_of_le_succ (f := fun i => (s.S i).U) s.sub h
theorem n_mono {i j} (h : i ≤ j) : (s.S i).n ≤ (s.S j).n :=
  monotone_nat_of_le_succ (f := fun i => (s.S i).n) (fun i => (s.lt i).le) h

/-- Every upper ordinal has a number. -/
theorem φ_surj {y} (h : y ∈ (s.S d).U) : ∃ x, s.N < x ∧ x ≤ 2 * s.N ∧ s.φ x = y := by
  have : y ∈ Set.range ((s.S d).U.orderEmbOfFin (s.S d).card) := by
    rw [Finset.range_orderEmbOfFin]; exact h
  obtain ⟨⟨j, hj⟩, rfl⟩ := this
  have hj : j < s.N := hj
  refine ⟨j + (s.N+1), by omega, by omega, ?_⟩
  rw [s.φ_up (by omega) (by omega)]
  congr 2; omega

noncomputable def choice : Choice d where
  n i := (s.S i).n
  pos := (s.S 0).pos
  grow {i} _ := s.lt i
  Up i x := s.N < x ∧ x ≤ 2 * s.N ∧ s.φ x ∈ (s.S i).U
  up h := ⟨h.1, h.2.1⟩
  up_mono _ h := ⟨h.1, h.2.1, s.sub _ h.2.2⟩
  up_first := by
    obtain ⟨x, h1, h2, e⟩ := s.φ_surj (s.om (s.S 0).om)
    have p : 0 < s.N := (s.S d).pos
    have : s.φ (s.N+1) = Ordinal.omega0 := by
      refine le_antisymm ?_ ((s.S d).ge _ (s.φ_mem (by omega) (by omega)))
      rw [← e]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h1) with k | k
      · exact (congrArg s.φ k).le
      · exact (s.φ_lt (by omega) h2 k).le
    exact ⟨Nat.lt_succ_self _, by unfold N at *; omega, (by
      show s.φ (s.N+1) ∈ _
      rw [this]; exact (s.S 0).om)⟩
  E t x := (1 ≤ x ∧ x < t ∧ t ≤ 2 * s.N) ∧ E (s.φ t) (s.φ x)
  E_lt h := ⟨h.1.1, h.1.2.1⟩

theorem D_iff {i} (hi : i ≤ d) (x : ℕ) :
    s.choice.D i x ↔ (1 ≤ x ∧ x ≤ 2 * s.N) ∧ s.φ x ∈ (s.S i).D := by
  have e : min i d = i := by omega
  have m : (s.S i).n ≤ s.N := s.n_mono hi
  unfold Choice.D
  rw [e]
  constructor
  · rintro (h | h)
    · have h2 : x ≤ (s.S i).n := h.2
      exact ⟨⟨h.1, by omega⟩, .inl ⟨x-1, by omega, s.φ_low (by omega)⟩⟩
    · have h1 : s.N < x := h.1
      exact ⟨⟨by omega, h.2.1⟩, .inr h.2.2⟩
  · rintro ⟨⟨h1, h2⟩, h⟩
    by_cases k : x ≤ s.N
    · refine .inl ⟨h1, ?_⟩
      rw [s.φ_low k] at h
      rcases h with ⟨j, hj, e⟩ | h
      · have : x - 1 = j := by exact_mod_cast e
        show x ≤ (s.S i).n
        omega
      · exact absurd ((s.S i).ge _ h) (not_le.2 (Ordinal.natCast_lt_omega0 _))
    · refine .inr ⟨by omega, h2, ?_⟩
      rcases h with ⟨j, hj, e⟩ | h
      · have := (s.S d).ge _ (s.φ_mem (by omega) h2)
        rw [e] at this
        exact absurd this (not_le.2 (Ordinal.natCast_lt_omega0 _))
      · exact h

theorem label {i} (hi : i ≤ d) {y} (h : y ∈ (s.S i).D) : ∃ x, s.choice.D i x ∧ s.φ x = y := by
  have m : (s.S i).n ≤ s.N := s.n_mono hi
  rcases h with ⟨k, hk, rfl⟩ | h
  · have e : s.φ (k+1) = (k : O) := by rw [s.φ_low (by omega)]; simp
    exact ⟨k+1, (s.D_iff hi _).2 ⟨by omega, .inl ⟨k, hk, e⟩⟩, e⟩
  · obtain ⟨x, h1, h2, e⟩ := s.φ_surj (s.U_mono hi h)
    exact ⟨x, (s.D_iff hi _).2 ⟨by omega, .inr (by rw [e]; exact h)⟩, e⟩

theorem lt_iff {i j x y} (hi : i ≤ d) (hj : j ≤ d) (hx : s.choice.D i x) (hy : s.choice.D j y) :
    s.φ x < s.φ y ↔ x < y :=
  have a := ((s.D_iff hi x).1 hx).1
  have b := ((s.D_iff hj y).1 hy).1
  s.φ_iff a.1 a.2 b.1 b.2
theorem le_iff {i j x y} (hi : i ≤ d) (hj : j ≤ d) (hx : s.choice.D i x) (hy : s.choice.D j y) :
    s.φ x ≤ s.φ y ↔ x ≤ y := by
  rw [← not_lt, s.lt_iff hj hi hy hx, not_lt]
theorem inj {i j x y} (hi : i ≤ d) (hj : j ≤ d) (hx : s.choice.D i x) (hy : s.choice.D j y)
    (e : s.φ x = s.φ y) : x = y :=
  le_antisymm ((s.le_iff hi hj hx hy).1 e.le) ((s.le_iff hj hi hy hx).1 e.ge)
theorem E_iff {i j t x} (hi : i ≤ d) (hj : j ≤ d) (ht : s.choice.D i t) (hx : s.choice.D j x) :
    s.choice.E t x ↔ E (s.φ t) (s.φ x) := by
  refine ⟨fun h => h.2, fun h => ⟨⟨((s.D_iff hj x).1 hx).1.1, ?_, ((s.D_iff hi t).1 ht).1.2⟩, h⟩⟩
  exact (s.lt_iff hj hi hx ht).1 (long.E_lt h)

/-- Visible tables depend only on the type of a pair. -/
theorem vis_typ {i A} (h : s.choice.Vis i A) : i ≤ d → ∀ x y x' y', s.choice.D i x →
    s.choice.D i y → s.choice.D i x' → s.choice.D i y' →
    typ (d-i) (s.φ x) (s.φ y) = typ (d-i) (s.φ x') (s.φ y') → A x y = A x' y' := by
  induction h with
  | ext e _ ih =>
      intro hi x y x' y' hx hy hx' hy' t
      rw [← e x y hx hy, ← e x' y' hx' hy']; exact ih hi x y x' y' hx hy hx' hy' t
  | const c _ => exact fun _ _ _ _ _ _ _ _ _ _ => rfl
  | lt _ =>
      intro hi x y x' y' hx hy hx' hy' t
      have b := (Prod.ext_iff.1 (typ_base t)).1
      refine congrArg bit (propext ?_)
      rw [← s.lt_iff hi hi hx hy, ← s.lt_iff hi hi hx' hy']; exact iff_of_eq b
  | gt _ =>
      intro hi x y x' y' hx hy hx' hy' t
      have b := (Prod.ext_iff.1 (Prod.ext_iff.1 (typ_base t)).2).1
      refine congrArg bit (propext ?_)
      rw [← s.lt_iff hi hi hy hx, ← s.lt_iff hi hi hy' hx']; exact iff_of_eq b
  | matrix _ =>
      intro hi x y x' y' hx hy hx' hy' t
      have t := typ_base t
      have b1 := iff_of_eq (Prod.ext_iff.1 t).1
      have b2 := iff_of_eq (Prod.ext_iff.1 (Prod.ext_iff.1 t).2).1
      have b3 := iff_of_eq (Prod.ext_iff.1 (Prod.ext_iff.1 (Prod.ext_iff.1 t).2).2).1
      have b4 := iff_of_eq (Prod.ext_iff.1 (Prod.ext_iff.1 (Prod.ext_iff.1 t).2).2).2
      change s.φ x < s.φ y ↔ s.φ x' < s.φ y' at b1
      change s.φ y < s.φ x ↔ s.φ y' < s.φ x' at b2
      change E (s.φ y) (s.φ x) ↔ E (s.φ y') (s.φ x') at b3
      change E (s.φ x) (s.φ y) ↔ E (s.φ x') (s.φ y') at b4
      rw [s.lt_iff hi hi hx hy, s.lt_iff hi hi hx' hy'] at b1
      rw [s.lt_iff hi hi hy hx, s.lt_iff hi hi hy' hx'] at b2
      rw [← s.E_iff hi hi hy hx, ← s.E_iff hi hi hy' hx'] at b3
      rw [← s.E_iff hi hi hx hy, ← s.E_iff hi hi hx' hy'] at b4
      have e : x = y ↔ x' = y' := by omega
      simp only [e, b3, b4]
  | add _ _ h k =>
      intro hi x y x' y' hx hy hx' hy' t
      dsimp only
      rw [h hi x y x' y' hx hy hx' hy' t, k hi x y x' y' hx hy hx' hy' t]
  | smul c _ h =>
      intro hi x y x' y' hx hy hx' hy' t
      dsimp only
      rw [h hi x y x' y' hx hy hx' hy' t]
  | @prod i A B S hi _ _ sp h k =>
    intro _
    have e : d - i = (d-(i+1)) + 1 := by omega
    have half : ∀ x y x' y', s.choice.D i x → s.choice.D i y → s.choice.D i x' →
        s.choice.D i y' → typ (d-i) (s.φ x) (s.φ y) = typ (d-i) (s.φ x') (s.φ y') →
        S x y ≤ S x' y' := by
      intro x y x' y' hx hy hx' hy' t
      rw [e] at t
      obtain ⟨⟨z', hz', ez⟩, _⟩ := sp x' y' hx' hy'
      have : (typ (d-(i+1)) (s.φ x') (s.φ z'), typ (d-(i+1)) (s.φ z') (s.φ y')) ∈
          (typ (d-(i+1)+1) (s.φ x) (s.φ y)).2 := by rw [t]; exact ⟨_, rfl⟩
      obtain ⟨w, ew⟩ := this
      obtain ⟨z, hz, z1, z2⟩ := (s.good i).wit _ ((s.D_iff hi.le x).1 hx).2 _
        ((s.D_iff hi.le y).1 hy).2 w
      obtain ⟨z, dz, rfl⟩ := s.label hi hz
      have m : ∀ {x}, s.choice.D i x → s.choice.D (i+1) x := s.choice.D_mono
      rw [ez, ← h hi x z x' z' (m hx) dz (m hx') hz' (z1.trans (Prod.ext_iff.1 ew).1.symm),
        ← k hi z y z' y' dz (m hy) hz' (m hy') (z2.trans (Prod.ext_iff.1 ew).2.symm)]
      exact (sp x y hx hy).2 z dz
    exact fun x y x' y' hx hy hx' hy' t =>
      le_antisymm (half x y x' y' hx hy hx' hy' t) (half x' y' x y hx' hy' hx hy t.symm)

/-- Tables in the class `W` depend only on the type of a pair. -/
def Inv (W : ℕ → (ℕ → ℕ → ℤ) → Prop) : Prop := ∀ {i A}, W i A → i ≤ d → ∀ x y x' y',
  s.choice.D i x → s.choice.D i y → s.choice.D i x' → s.choice.D i y' →
    typ (d-i) (s.φ x) (s.φ y) = typ (d-i) (s.φ x') (s.φ y') → A x y = A x' y'

/-- Faces are traces of classes given by types. -/
theorem face {W} (hW : s.Inv W) {j A a} (hj : j ≤ d) (hA : W j A) (ha : s.choice.D j a) :
    ∃ Θ : Set (T (d-j)), ∀ x, s.choice.tables.Face j A a x ↔
      s.choice.D j x ∧ s.φ x ∈ X Θ (s.φ a) := by
  refine ⟨{t | ∃ x, s.choice.tables.Face j A a x ∧ t = typ (d-j) (s.φ x) (s.φ a)}, fun x =>
    ⟨fun h => ⟨h.1, x, h, rfl⟩, fun ⟨hx, y, hy, e⟩ => ⟨hx, fun z hz => ?_⟩⟩⟩
  rw [hW hA hj x a y a hx ha hy.1 ha e]
  exact hy.2 z hz

end Seq

/-- Two labels with the same row exclude the relation space of clause (b). -/
theorem no_twins {E : ℕ → ℕ → Prop} {K Y : List ℕ} (h : Cycle.SixVertex E K Y) (nd : Y.Nodup)
    {u v : ℕ} (hu : u ∈ Y) (hv : v ∈ Y) (ne : u ≠ v) (e : ∀ k ∈ K, E u k ↔ E v k) : False := by
  obtain ⟨w, _, pos, _, gen⟩ := h
  have one : ∀ (a : ℕ), a ∈ Y → ∀ f : ℕ → ℤ, Cycle.sum Y (fun t => bit (t = a) * f t) = f a := by
    intro a ha f
    rw [Cycle.sum_one nd ha fun t _ n => by rw [bit_false n, zero_mul], bit_true rfl, one_mul]
  have split : ∀ f : ℕ → ℤ,
      Cycle.sum Y (fun t => (bit (t = u) + -1 * bit (t = v)) * f t) = f u - f v := by
    intro f
    have : (fun t => (bit (t = u) + -1 * bit (t = v)) * f t) =
        fun t => bit (t = u) * f t + -1 * (bit (t = v) * f t) := by funext t; ring
    rw [this, Cycle.sum_add, Cycle.sum_mul, one u hu, one v hv]; ring
  obtain ⟨c, hc⟩ := gen (fun t => bit (t = u) + -1 * bit (t = v)) ⟨by
    have := split fun _ => 1
    simpa using this, fun k hk => by
      rw [split fun t => bit (E t k), propext (e k hk), sub_self]⟩
  have c0 : c ≠ 0 := by
    rintro rfl
    have := hc u hu
    rw [bit_true rfl, bit_false ne] at this; omega
  have le : Cycle.sum Y (fun t => bit (0 < w t)) ≤
      Cycle.sum Y (fun t => bit (t = u) * 1 + bit (t = v) * 1) := by
    refine List.sum_le_sum fun t ht => ?_
    have := hc t ht
    rcases bit_cases (0 < w t) with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases bit_cases (t = u) with ⟨_, a⟩ | ⟨_, a⟩ <;>
      rcases bit_cases (t = v) with ⟨_, b⟩ | ⟨_, b⟩ <;> rw [q, a, b] <;> rw [a, b] at this <;>
      norm_num at this ⊢
    rcases this with h | h
    · exact c0 h
    · omega
  rw [pos, Cycle.sum_add, one u hu fun _ => 1, one v hv fun _ => 1] at le
  omega

/-- The lists pass the tests for every invariant class of tables. -/
theorem Seq.tests {d : ℕ} (s : Seq d) {W} (hW : s.Inv W) (k : ℕ) : s.choice.Tests W k := by
  have up : ∀ {i j x}, i ≤ j → s.choice.D i x → s.choice.D j x := fun h => s.choice.tables.mono_le h
  have mem : ∀ {i x}, i ≤ d → s.choice.D i x → s.φ x ∈ (s.S i).D := fun h k => ((s.D_iff h _).1 k).2
  -- a face not passing `c` on its sample is a class not passing `c`
  have low : ∀ {i a c} {Θ : Set (T (d-(i+2)))}, i + 2 ≤ d → s.choice.D i a → s.choice.D i c →
      (∀ x, s.choice.D (i+2) x → s.φ x ∈ X Θ (s.φ a) → x ≤ c) → ∀ x ∈ X Θ (s.φ a), x ≤ s.φ c := by
    intro i a c Θ hi ha hc h x hx
    by_contra n
    obtain ⟨y, hy, my, ly⟩ := (s.good i).far _ (mem (by omega) ha) _ (mem (by omega) hc) Θ
      ⟨x, hx, not_le.1 n⟩
    obtain ⟨y, dy, rfl⟩ := s.label (by omega) hy
    have := h y (up (by omega) dy) my
    have := (s.lt_iff (by omega) (by omega) hc dy).1 ly
    omega
  have row : ∀ {i a} {Θ : Set (T (d-(i+2)))}, i + 2 ≤ d → s.choice.D i a →
      (∀ x, s.choice.D (i+2) x → s.φ x ∈ X Θ (s.φ a) → ∃ c, s.choice.D i c ∧ x ≤ c) →
      ∃ t, s.choice.D (i+1) t ∧ (∀ c, s.choice.D i c → c < t) ∧
        ∀ x, s.choice.D (i+2) x → (s.choice.E t x ↔ s.φ x ∈ X Θ (s.φ a)) := by
    intro i a Θ hi ha h
    obtain ⟨c, hc, tc⟩ := s.choice.exists_top i
    obtain ⟨t, ht, lt, r⟩ := (s.good i).row _ (mem (by omega) ha) _ (mem (by omega) hc) Θ
      (low hi ha hc fun x hx m => by obtain ⟨b, hb, l⟩ := h x hx m; exact l.trans (tc b hb))
    obtain ⟨t, dt, rfl⟩ := s.label (by omega) ht
    refine ⟨t, dt, fun b hb => ?_, fun x hx => (s.E_iff (by omega) hi dt hx).trans (r _)⟩
    exact (tc b hb).trans_lt ((s.lt_iff (by omega) (by omega) hc dt).1 lt)
  refine ⟨fun {i A a} hi ha hA ⟨x, hx⟩ => ?_, fun {i A a} hi ha hA h => ?_, fun {i} hi => ?_,
    fun {i A a} hi ha hA ab K Y nd hK hY six x hx => ?_⟩
  · obtain ⟨Θ, f⟩ := s.face hW hi hA (up (by omega) ha)
    obtain ⟨m, hm, mm, l⟩ := (s.good i).first _ (mem (by omega) ha) Θ ⟨_, ((f x).1 hx).2⟩
    obtain ⟨m, dm, rfl⟩ := s.label (by omega) hm
    exact ⟨m, dm, (f m).2 ⟨up (by omega) dm, mm⟩, fun x hx =>
      (s.le_iff (by omega) hi dm hx.1).1 (l _ ((f x).1 hx).2)⟩
  · obtain ⟨Θ, f⟩ := s.face hW hi hA (up (by omega) ha)
    obtain ⟨t, ht, l, r⟩ := row hi ha fun x hx m => h x ((f x).2 ⟨hx, m⟩)
    exact ⟨t, ht, l, fun x hx => (r x hx).trans ⟨fun m => (f x).2 ⟨hx, m⟩, fun m => ((f x).1 m).2⟩⟩
  · obtain ⟨t, ht, l, r⟩ := row (Θ := ∅) hi (s.choice.one_mem i) fun x _ m => m.elim
    exact ⟨t, ht, l, fun x hx m => (r x hx).1 m⟩
  · obtain ⟨Θ, f⟩ := s.face hW hi hA (up (by omega) ha)
    obtain ⟨c, hc, tc⟩ := s.choice.exists_top i
    rcases (s.good i).twins _ (mem (by omega) ha) _ (mem (by omega) hc) Θ with
      ⟨g, hg, l⟩ | ⟨u, hu, v, hv, mu, mv, ne, e, _⟩
    · obtain ⟨g, dg, rfl⟩ := s.label (by omega) hg
      exact ⟨g, dg, (s.le_iff hi (by omega) hx.1 dg).1 (l _ ((f x).1 hx).2)⟩
    · obtain ⟨u, du, rfl⟩ := s.label (by omega) hu
      obtain ⟨v, dv, rfl⟩ := s.label (by omega) hv
      refine (no_twins six nd ((hY u).2 ⟨du, (f u).2 ⟨up (by omega) du, mu⟩⟩)
        ((hY v).2 ⟨dv, (f v).2 ⟨up (by omega) dv, mv⟩⟩) (fun h => ne (congrArg _ h)) fun k hk => ?_).elim
      obtain ⟨hk, b, hb, l⟩ := (hK k).1 hk
      have dk : s.choice.D d k := by
        have : ∀ {j}, s.choice.D j k → s.choice.D d k := fun {j} h => by
          by_cases q : j ≤ d
          · exact up q h
          · unfold Choice.D at h ⊢
            rw [min_eq_right (by omega : d ≤ j)] at h
            rw [min_eq_left le_rfl]; exact h
        exact this hk
      rw [s.E_iff (by omega) le_rfl du dk, s.E_iff (by omega) le_rfl dv dk]
      exact e _ ((s.le_iff le_rfl (by omega) dk hc).2 (l.trans (tc b hb)))

theorem Seq.passes {d : ℕ} (s : Seq d) (k : ℕ) : s.choice.Passes k := s.tests s.vis_typ k

/-- Each sample has as many upper labels as lower ones. -/
theorem Seq.card {d : ℕ} (s : Seq d) {i} (hi : i ≤ d) :
    {x | s.choice.Up i x}.ncard = s.choice.n i := by
  have e : s.φ '' {x | s.choice.Up i x} = (s.S i).U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx.2.2
    · intro hy
      obtain ⟨x, h1, h2, e⟩ := s.φ_surj (s.U_mono hi hy)
      exact ⟨x, ⟨h1, h2, by rw [e]; exact hy⟩, e⟩
  have inj : InjOn s.φ {x | s.choice.Up i x} := fun x hx y hy e => by
    have a : s.choice.D i x := .inr (by rw [min_eq_left hi]; exact hx)
    have b : s.choice.D i y := .inr (by rw [min_eq_left hi]; exact hy)
    exact s.inj hi hi a b e
  rw [← inj.ncard_image, e, ncard_coe_finset]
  exact (s.S i).card

/-- **Passing lists exist** at every length, for every delay, with sizes in any
unbounded set. Each sample has as many upper labels as lower ones. -/
theorem exists_list {A : ℕ → Prop} (hA : ∀ m, ∃ n ≥ m, A n) (d : ℕ) :
    ∃ C : Choice d, (∀ s, C.Passes s) ∧ ∀ i ≤ d, A (C.n i) ∧ {x | C.Up i x}.ncard = C.n i :=
  let ⟨s, h⟩ := exists_seq hA d
  ⟨s.choice, s.passes, fun i hi => ⟨h i, s.card hi⟩⟩

theorem unbounded (s : ℕ) : Unbounded s := fun m =>
  let ⟨C, h, _⟩ := exists_list (A := fun _ => True) (fun m => ⟨m, le_rfl, trivial⟩) m
  ⟨m, le_rfl, C, h s⟩

end Samples.Existence
