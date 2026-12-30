import Consequences.Basic
import Consequences.Graph

/-!
# Controlled bad sequences of tagged graphs

We assume only the sequence form of the graph minor theorem. To obtain a finite length
bound, thin a hypothetical family of arbitrarily long bad sequences at one position at
a time. At each position the tag, order and all relevant adjacency bits form finite data.
-/

namespace Consequences

/-- The external theorem used in this file, in the untagged sequence formulation. -/
def GraphMinorTheorem : Prop :=
  ∀ f : Nat → Graph, ∃ i j, i < j ∧ (f i).Minor (f j)

abbrev Tagged (t : Nat) := Fin t × Graph

namespace Tagged

variable {t : Nat}

def size (x : Tagged t) := x.2.order

def rel (x y : Tagged t) := x.1 = y.1 ∧ x.2.Minor y.2

theorem order_le (x y : Tagged t) (h : rel x y) : size x ≤ size y :=
  h.2.order_le

def padding (t : Nat) : Padding (size (t := t)) rel where
  pad x n := (x.1, x.2.pad n)
  exactSize _ _ h := Graph.pad_order h
  reflect _ _ _ _ _ _ h := ⟨h.1, Graph.reflect_pad h.2⟩

end Tagged

namespace Compactness

def Often (P : Nat → Prop) : Prop := ∀ k, ∃ n, k ≤ n ∧ P n

variable {P Q : Nat → Prop}

theorem Often.tail (hp : Often P) (k : Nat) : Often (fun n ↦ P n ∧ k < n) := by
  intro b
  obtain ⟨n, hn, h⟩ := hp (max b (k + 1))
  exact ⟨n, by omega, h, by omega⟩

theorem Often.without (hp : Often P) (no : ¬ Often (fun n ↦ P n ∧ Q n)) :
    Often (fun n ↦ P n ∧ ¬ Q n) := by
  obtain ⟨k, hk⟩ := Classical.not_forall.mp no
  intro b
  obtain ⟨n, hn, h⟩ := hp (max b k)
  exact ⟨n, by omega, h, fun q ↦ hk ⟨n, by omega, h, q⟩⟩

theorem Often.color (hp : Often P) (f : Nat → Nat) (b : Nat)
    (bound : ∀ n, P n → f n < b) : ∃ c, Often (fun n ↦ P n ∧ f n = c) := by
  induction b generalizing P with
  | zero =>
    obtain ⟨n, _, hn⟩ := hp 0
    exact False.elim (Nat.not_lt_zero _ (bound n hn))
  | succ b ih =>
    by_cases hb : Often (fun n ↦ P n ∧ f n = b)
    · exact ⟨b, hb⟩
    obtain ⟨c, hc⟩ := ih (hp.without (Q := fun n ↦ f n = b) hb)
      (fun n h ↦ Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (bound n h.1)) h.2)
    refine ⟨c, fun k ↦ ?_⟩
    obtain ⟨n, hn, ⟨h, _⟩, e⟩ := hc k
    exact ⟨n, hn, h, e⟩

/-- Make finitely many pairwise conditions hold on one unbounded set. -/
theorem many (b : Nat) (R : Nat → Nat → Nat → Prop)
    (one : ∀ i P, Often P → ∃ Q, Often Q ∧ (∀ n, Q n → P n) ∧ ∀ m n, Q m → Q n → R i m n)
    (hp : Often P) :
    ∃ Q, Often Q ∧ (∀ n, Q n → P n) ∧ ∀ m n, Q m → Q n → ∀ i, i < b → R i m n := by
  induction b with
  | zero => exact ⟨P, hp, fun _ h ↦ h, fun _ _ _ _ _ h ↦ False.elim (Nat.not_lt_zero _ h)⟩
  | succ b ih =>
    obtain ⟨Q, hq, sub, all⟩ := ih
    obtain ⟨U, hu, sub', last⟩ := one b Q hq
    refine ⟨U, hu, fun n hn ↦ sub n (sub' n hn), fun m n hm hn i hi ↦ ?_⟩
    by_cases he : i = b
    · subst i
      exact last m n hm hn
    · exact all m n (sub' m hm) (sub' n hn) i (by omega)

theorem bit (f : Nat → Prop) (hp : Often P) :
    ∃ Q, Often Q ∧ (∀ n, Q n → P n) ∧ ∀ m n, Q m → Q n → (f m ↔ f n) := by
  by_cases h : Often (fun n ↦ P n ∧ f n)
  · exact ⟨_, h, fun _ v ↦ v.1, fun _ _ a b ↦ ⟨fun _ ↦ b.2, fun _ ↦ a.2⟩⟩
  · exact ⟨_, hp.without h, fun _ v ↦ v.1, fun _ _ a b ↦
      ⟨fun ha ↦ False.elim (a.2 ha), fun hb ↦ False.elim (b.2 hb)⟩⟩

variable {t : Nat}

private theorem graph_eq {G H : Graph} (order : G.order = H.order)
    (bits : ∀ i, i < G.order → ∀ j, j < G.order → (G.adj i j ↔ H.adj i j)) : G = H := by
  have eq : G.adj = H.adj := by
    funext i j
    apply propext
    constructor
    · intro e
      exact (bits i (G.ends e).1 j (G.ends (G.symm e)).1).mp e
    · intro e
      exact (bits i (order.symm ▸ (H.ends e).1) j (order.symm ▸ (H.ends (H.symm e)).1)).mpr e
  cases G
  cases H
  congr

theorem stabilize (f : Nat → Tagged t) (hp : Often P) (b : Nat)
    (bound : ∀ n, P n → (f n).size ≤ b) :
    ∃ Q, Often Q ∧ (∀ n, Q n → P n) ∧ ∀ m n, Q m → Q n → f m = f n := by
  obtain ⟨_, tags⟩ := hp.color (fun n ↦ (f n).1.val) t (fun _ _ ↦ Fin.isLt _)
  obtain ⟨a, orders⟩ := tags.color (fun n ↦ (f n).2.order) (b + 1)
    (fun n h ↦ Nat.lt_succ_of_le (bound n h.1))
  let E (i j m n : Nat) := ((f m).2.adj i j ↔ (f n).2.adj i j)
  obtain ⟨Q, hq, sub, agree⟩ := many a (fun i m n ↦ ∀ j, j < a → E i j m n)
    (fun i _ h ↦ many a (fun j ↦ E i j) (fun j _ h' ↦ bit (fun n ↦ (f n).2.adj i j) h') h)
    orders
  refine ⟨Q, hq, fun n hn ↦ (sub n hn).1.1, fun m n hm hn ↦ ?_⟩
  obtain ⟨⟨_, tm⟩, om⟩ := sub m hm
  obtain ⟨⟨_, tn⟩, on'⟩ := sub n hn
  exact Prod.ext (Fin.ext (tm.trans tn.symm)) (graph_eq (om.trans on'.symm)
    (fun i hi j hj ↦ agree m n hm hn i (om ▸ hi) j (om ▸ hj)))

theorem tagged_pair (rs : GraphMinorTheorem) (f : Nat → Tagged t) :
    ∃ i j, i < j ∧ Tagged.rel (f i) (f j) := by
  have all : Often (fun _ ↦ True) := fun k ↦ ⟨k, Nat.le_refl _, trivial⟩
  obtain ⟨c, hc⟩ := all.color (fun n ↦ (f n).1.val) t (fun _ _ ↦ Fin.isLt _)
  let pick (k : Nat) := Classical.choose (hc k)
  have spec (k) : k ≤ pick k ∧ (f (pick k)).1.val = c :=
    ⟨(Classical.choose_spec (hc k)).1, (Classical.choose_spec (hc k)).2.2⟩
  let seq : Nat → Nat := Nat.rec (pick 0) (fun _ n ↦ pick (n + 1))
  have tag (i) : (f (seq i)).1.val = c := by
    cases i with
    | zero => exact (spec 0).2
    | succ i => exact (spec (seq i + 1)).2
  have inc (i j) (h : i < j) : seq i < seq j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have step : seq j < seq (j + 1) := (spec (seq j + 1)).1
      by_cases eq : i = j
      · subst i; exact step
      · exact Nat.lt_trans (ih (by omega)) step
  obtain ⟨i, j, h, e⟩ := rs (fun i ↦ (f (seq i)).2)
  exact ⟨seq i, seq j, inc i j h, Fin.ext ((tag i).trans (tag j).symm), e⟩

/-- The diagonal argument only needs stabilization on each sufficiently long column. -/
theorem diagonalOf {α : Type} (x : Nat → Nat → α)
    (stable : ∀ i P, Often P → (∀ n, P n → i < n) →
      ∃ Q, Often Q ∧ (∀ n, Q n → P n) ∧ ∀ m n, Q m → Q n → x m i = x n i) :
    ∃ f : Nat → α, ∀ i j, i < j → ∃ n, j < n ∧ f i = x n i ∧ f j = x n j := by
  let U := {P // Often P}
  have extend (i : Nat) (p : U) :
      ∃ q : U, (∀ n, q.val n → p.val n ∧ i < n) ∧
        ∀ m n, q.val m → q.val n → x m i = x n i := by
    obtain ⟨q, hq, sub, eq⟩ := stable i _ (p.property.tail i) (fun _ h ↦ h.2)
    exact ⟨⟨q, hq⟩, sub, eq⟩
  let init : U := ⟨fun _ ↦ True, fun n ↦ ⟨n, Nat.le_refl _, trivial⟩⟩
  let s : Nat → U := Nat.rec init (fun i p ↦ Classical.choose (extend i p))
  have step (i n) (h : (s (i + 1)).val n) : (s i).val n ∧ i < n :=
    (Classical.choose_spec (extend i (s i))).1 n h
  have nested (i j n) (h : i ≤ j) (hn : (s j).val n) : (s i).val n := by
    induction j with
    | zero => have : i = 0 := by omega
              subst i; exact hn
    | succ j ih =>
      by_cases e : i = j + 1
      · subst i; exact hn
      · exact ih (by omega) (step j n hn).1
  let row (i) := Classical.choose ((s (i + 1)).property 0)
  have mem (i) : (s (i + 1)).val (row i) :=
    (Classical.choose_spec ((s (i + 1)).property 0)).2
  refine ⟨fun i ↦ x (row i) i, fun i j hij ↦ ⟨row j, (step j _ (mem j)).2, ?_, rfl⟩⟩
  exact (Classical.choose_spec (extend i (s i))).2 _ _ (mem i)
    (nested (i + 1) (j + 1) _ (by omega) (mem j))

/-- Diagonal extraction. The i-th column of an array of finite rows is bounded
on all rows longer than i. Any pair of chosen values occurs in a common row. -/
theorem diagonal (x : Nat → Nat → Tagged t) (b : Nat → Nat)
    (bound : ∀ n i, i < n → (x n i).size ≤ b i) :
    ∃ f : Nat → Tagged t, ∀ i j, i < j → ∃ n, j < n ∧ f i = x n i ∧ f j = x n j := by
  exact diagonalOf x fun i _ hp big ↦ stabilize (fun n ↦ x n i) hp (b i)
    (fun n h ↦ bound n i (big n h))

end Compactness

open Compactness

/-- The bad length is realized, and every admissible length is at most this one. -/
def Longest (t : Nat) (g : Nat → Nat) (k l : Nat) : Prop :=
  (∃ x : Fin l → Tagged t, Bad Tagged.size Tagged.rel g k l x) ∧
  ∀ n (x : Fin n → Tagged t), Bad Tagged.size Tagged.rel g k n x → n ≤ l

theorem longest_exists (rs : GraphMinorTheorem) (t : Nat) (g : Nat → Nat) (k : Nat) :
    ∃ l, Longest t g k l := by
  let A (n) := ∃ x : Fin n → Tagged t, Bad Tagged.size Tagged.rel g k n x
  have missing : ∃ n, ¬ A n := by
    apply Classical.byContradiction
    intro no
    have all (n) : A n := Classical.byContradiction fun h ↦ no ⟨n, h⟩
    let y (n) := Classical.choose (all n)
    have bad (n) : Bad Tagged.size Tagged.rel g k n (y n) := Classical.choose_spec (all n)
    let x (n i : Nat) := if h : i < n then y n ⟨i, h⟩ else y 1 ⟨0, Nat.zero_lt_one⟩
    obtain ⟨f, shared⟩ := diagonal x (fun i ↦ endpoint g k (i + 1)) (by
      intro n i hi
      simp only [x, dite_eq_left hi]
      exact (bad n).1 ⟨i, hi⟩)
    obtain ⟨i, j, hij, comp⟩ := tagged_pair rs f
    obtain ⟨n, hj, ei, ej⟩ := shared i j hij
    have hi := Nat.lt_trans hij hj
    rw [ei, ej] at comp
    simp only [x, dite_eq_left hi, dite_eq_left hj] at comp
    exact (bad n).2 ⟨i, hi⟩ ⟨j, hj⟩ hij comp
  obtain ⟨m, hm, min⟩ := least missing
  cases m with
  | zero => exact False.elim (hm ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩)
  | succ l =>
    refine ⟨l, Classical.byContradiction (fun h ↦ Nat.not_succ_le_self _ (min l h)), ?_⟩
    intro n x bad
    apply Nat.le_of_not_gt
    intro h
    let cast (i : Fin (l + 1)) : Fin n := ⟨i, by omega⟩
    exact hm ⟨fun i ↦ x (cast i), fun i ↦ bad.1 (cast i), fun i j ↦ bad.2 (cast i) (cast j)⟩

end Consequences
