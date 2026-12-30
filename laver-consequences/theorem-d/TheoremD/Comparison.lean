import TheoremD.Renew

/-! Compare the two numerical proof charges without evaluating them.
At higher types we only need pointwise comparisons on monotone, inflationary inputs. -/

namespace TheoremD.Comparison
open Q5Bounds.Q5.Lower.Hierarchy

structure Domain (α : Type) where
  ok : α → Prop
  rel : α → α → Prop
  refl : ∀ {a}, ok a → rel a a
  trans : ∀ {a b c}, rel a b → rel b c → rel a c

variable {α : Type} (D : Domain α)

def up : Domain (α → α) where
  ok f := (∀ x, D.ok x → D.ok (f x)) ∧
    (∀ x, D.ok x → D.rel x (f x)) ∧
    ∀ x y, D.ok x → D.ok y → D.rel x y → D.rel (f x) (f y)
  rel f g := ∀ x, D.ok x → D.rel (f x) (g x)
  refl h x hx := D.refl (h.1 x hx)
  trans h k x hx := D.trans (h x hx) (k x hx)

def dom : (i : Nat) → Domain (Obj i)
  | 0 => ⟨fun _ => True, Nat.le, fun _ => Nat.le_refl _, Nat.le_trans⟩
  | i+1 => up (dom i)

variable {i : Nat}

theorem constant (i : Nat) (x : Obj (i+1)) : diag i (fun _ => x) = x := by
  induction i with
  | zero => rfl
  | succ i ih => exact funext fun a => ih (x a)

/-- Diagonalization preserves pointwise comparisons. -/
theorem diag_le {e f : Nat → Obj (i+1)}
    (h : ∀ n, (dom (i+1)).rel (e n) (f n)) :
    (dom (i+1)).rel (diag i e) (diag i f) := by
  induction i with
  | zero => exact fun x hx => h x x hx
  | succ i ih => exact fun x hx => ih (fun n => h n x hx)

/-- The input used to choose the diagonal also grows. -/
theorem diag_ok {e : Nat → Obj (i+1)}
    (ok : ∀ n, (dom (i+1)).ok (e n))
    (mono : ∀ a b : Nat, a ≤ b → (dom (i+1)).rel (e a) (e b)) :
    (dom (i+1)).ok (diag i e) := by
  induction i with
  | zero =>
    exact ⟨fun _ _ => trivial, fun x hx => (ok x).2.1 x hx,
      fun x y hx hy h => Nat.le_trans ((ok x).2.2 x y hx hy h) (mono x y h y hy)⟩
  | succ i ih =>
    refine ⟨fun x hx => ih (fun n => (ok n).1 x hx)
      (fun a b h => mono a b h x hx), ?_, ?_⟩
    · intro x hx
      have h := diag_le (i := i) (e := fun _ => x) (f := fun n => e n x)
        (fun n => (ok n).2.1 x hx)
      rw [constant] at h
      exact h
    · exact fun x y hx hy h => diag_le (fun n => (ok n).2.2 x y hx hy h)

theorem iter_ok {f : α → α} (hf : (up D).ok f) (n : Nat) :
    (up D).ok (f^[n]) := by
  induction n with
  | zero => exact ⟨fun _ h => h, fun _ h => D.refl h, fun _ _ _ _ h => h⟩
  | succ n ih =>
    exact ⟨fun x hx => ih.1 _ (hf.1 x hx),
      fun x hx => D.trans (hf.2.1 x hx) (ih.2.1 _ (hf.1 x hx)),
      fun x y hx hy h => ih.2.2 _ _ (hf.1 x hx) (hf.1 y hy) (hf.2.2 x y hx hy h)⟩

theorem iter_le {f g : α → α} (hf : (up D).ok f) (hg : (up D).ok g)
    (h : (up D).rel f g) {a b : Nat} (ab : a ≤ b) : (up D).rel (f^[a]) (g^[b]) := by
  induction ab with
  | refl =>
    induction a with
    | zero => exact fun x hx => D.refl hx
    | succ a ih =>
      exact fun x hx => D.trans (ih _ (hf.1 x hx))
        ((iter_ok D hg a).2.2 _ _ (hf.1 x hx) (hg.1 x hx) (h x hx))
  | @step b _ ih =>
    exact fun x hx => D.trans (ih x hx)
      ((iter_ok D hg b).2.2 _ _ hx (hg.1 x hx) (hg.2.1 x hx))

theorem step_ok (i : Nat) : (dom (i+2)).ok (step i) := by
  refine ⟨fun f hf => diag_ok (fun n => iter_ok (dom i) hf (n+1))
    (fun _ _ h => iter_le (dom i) hf hf ((dom (i+1)).refl hf) (Nat.succ_le_succ h)), ?_, ?_⟩
  · intro f hf
    have h := diag_le (i := i) (e := fun _ => f)
      (f := fun n => (f : Obj i → Obj i)^[n+1])
      (fun n => iter_le (dom i) hf hf ((dom (i+1)).refl hf) (Nat.succ_le_succ (Nat.zero_le n)))
    rw [constant] at h
    exact h
  · exact fun _ _ hf hg h => diag_le (fun n => iter_le (dom i) hf hg h le_rfl (a := n+1))

theorem succ_ok : (dom 1).ok Nat.succ :=
  ⟨fun _ _ => trivial, fun n _ => Nat.le_succ n, fun _ _ _ _ h => Nat.succ_le_succ h⟩

theorem cascade_le {f g : Obj (i+2)} (h : (dom (i+2)).rel f g) :
    (dom 1).rel (cascade i f) (cascade i g) := by
  induction i with
  | zero => exact h Nat.succ succ_ok
  | succ i ih => exact ih (h (step i) (step_ok i))

theorem cascade_ok {f : Obj (i+2)} (h : (dom (i+2)).ok f) :
    (dom 1).ok (cascade i f) := by
  induction i with
  | zero => exact h.1 Nat.succ succ_ok
  | succ i ih => exact ih (h.1 (step i) (step_ok i))

theorem level_le (n : Nat) {a b : Nat} (h : a ≤ b) : level a n ≤ level b n := by
  induction h with
  | refl => exact le_rfl
  | @step b _ ih =>
    exact ih.trans (cascade_le ((step_ok (b+1)).2.1 (step b) (step_ok b)) n trivial)

theorem epsilon_mono {m n : Nat} (h : m ≤ n) : fastEpsilon m ≤ fastEpsilon n := by
  rw [← level_eq, ← level_eq]
  exact (level_le m h).trans ((cascade_ok (step_ok n)).2.2 m n trivial trivial h)

theorem epsilon_gt (n : Nat) : n < fastEpsilon n := by
  rw [← level_eq]
  exact Nat.le_trans ((step_ok 0).2.1 Nat.succ succ_ok n trivial) (level_le n (Nat.zero_le _))

theorem iterate_le {f : Nat → Nat} (h : ∀ n, n < f n) (k x : Nat) : x ≤ f^[k] x := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih => exact (h x).le.trans (ih (f x))

/-- Compare the stated charges, independently of any table or reflection hypothesis. -/
theorem larger {a b : Nat} (h : a ≤ b) (pos : 0 < b) : fastEpsilon a < second b := by
  have grow (n : Nat) : n < first n :=
    (epsilon_gt n).trans_le (iterate_le epsilon_gt n (fastEpsilon n))
  have lower : fastEpsilon a ≤ first b :=
    (epsilon_mono h).trans (iterate_le epsilon_gt b (fastEpsilon b))
  cases b with
  | zero => cases pos
  | succ k => exact lower.trans_lt ((grow _).trans_le (iterate_le grow k _))

end TheoremD.Comparison

open Q5Bounds.Q5.Lower.Hierarchy in
theorem TheoremD.largerCharge : fastEpsilon 120 < TheoremD.second 2047 :=
  TheoremD.Comparison.larger (by decide : 120 ≤ 2047) (by decide)
