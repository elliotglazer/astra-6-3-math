import Clauses

/-! A certificate gives the relation space tested by clause (b). -/

theorem Samples.fin_aux : ∀ i j : Fin 6, (i = j ∨ i = j+1) → (j = i ∨ j = i+1) → i = j := by
  decide

open Classical

namespace Samples.Cycle
variable {U : Type u}

def sum (Y : List U) (f : U → Int) : Int := (Y.map f).sum

theorem sum_cons (a : U) (Y : List U) (f) : sum (a :: Y) f = f a + sum Y f := by simp [sum]
theorem sum_add (Y : List U) (f g : U → Int) : sum Y (fun t => f t + g t) = sum Y f + sum Y g := by
  induction Y with
  | nil => rfl
  | cons a Y ih => rw [sum_cons, sum_cons, sum_cons, ih]; omega
theorem sum_mul (c : Int) (Y : List U) (f : U → Int) : sum Y (fun t => c * f t) = c * sum Y f := by
  induction Y with
  | nil => simp [sum]
  | cons a Y ih => rw [sum_cons, sum_cons, ih, Int.mul_add]
theorem sum_congr {Y : List U} {f g : U → Int} (h : ∀ t, t ∈ Y → f t = g t) :
    sum Y f = sum Y g := by
  induction Y with
  | nil => rfl
  | cons a Y ih =>
    rw [sum_cons, sum_cons, h a (List.mem_cons_self ..), ih fun t ht => h t (List.mem_cons_of_mem _ ht)]
theorem sum_zero {Y : List U} {f : U → Int} (h : ∀ t, t ∈ Y → f t = 0) : sum Y f = 0 := by
  rw [sum_congr h]
  exact (sum_mul 0 Y (fun _ => 0)).trans (Int.zero_mul _)

/-- A sum with one possible nonzero term. -/
theorem sum_one {Y : List U} (nd : Y.Nodup) {a} (ha : a ∈ Y) {f : U → Int}
    (h : ∀ t, t ∈ Y → t ≠ a → f t = 0) : sum Y f = f a := by
  induction Y with
  | nil => cases ha
  | cons b Y ih =>
    obtain ⟨nb, nd⟩ := List.nodup_cons.mp nd
    rw [sum_cons]
    rcases List.mem_cons.mp ha with e | m
    · subst e
      rw [sum_zero fun t ht => h t (List.mem_cons_of_mem _ ht) fun e => nb (e ▸ ht), Int.add_zero]
    · rw [ih nd m fun t ht => h t (List.mem_cons_of_mem _ ht),
        h b (List.mem_cons_self ..) fun e => nb (e ▸ m), Int.zero_add]

/-- A sum supported on six distinct members. -/
theorem sum_six {Y : List U} (nd : Y.Nodup) {y : Fin 6 → U} (hy : ∀ i, y i ∈ Y)
    (inj : ∀ i j, y i = y j → i = j) {f : U → Int} (h : ∀ t, t ∈ Y → (∀ i, t ≠ y i) → f t = 0) :
    sum Y f = f (y 0) + f (y 1) + f (y 2) + f (y 3) + f (y 4) + f (y 5) := by
  let g (i : Fin 6) (t : U) : Int := if t = y i then f t else 0
  have one : ∀ i, sum Y (g i) = f (y i) := fun i => by
    rw [sum_one nd (hy i) fun t _ n => ite_eq_right n]; exact ite_eq_left rfl
  have e : sum Y f = sum Y fun t => g 0 t + g 1 t + g 2 t + g 3 t + g 4 t + g 5 t := by
    refine sum_congr fun t ht => ?_
    by_cases k : ∃ i, t = y i
    · obtain ⟨i, rfl⟩ := k
      have : ∀ j, g j (y i) = if i = j then f (y i) else 0 := fun j => by
        by_cases l : i = j
        · subst l; simp [g]
        · rw [ite_eq_right l]; exact ite_eq_right fun e => l (inj _ _ e)
      simp only [this]
      revert i; intro i ht _
      rcases i with ⟨i, hi⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with e | e | e | e | e | e <;> subst e <;> simp
    · have n : ∀ i, t ≠ y i := fun i e => k ⟨i, e⟩
      rw [h t ht n]
      simp only [g, ite_eq_right (n _)]; rfl
  rw [e, sum_add, sum_add, sum_add, sum_add, sum_add, one, one, one, one, one, one]

/-- Relations among the vectors `(1, 1_{P(t) ∩ K})` for `t ∈ Y`. -/
def Relation (E : U → U → Prop) (K Y : List U) (μ : U → Int) : Prop :=
  sum Y μ = 0 ∧ ∀ k, k ∈ K → sum Y (fun t => μ t * bit (E t k)) = 0

/-- The hypothesis of clause (b): the relations are the multiples of one with
three positive and three negative entries. -/
def SixVertex (E : U → U → Prop) (K Y : List U) : Prop :=
  ∃ v, Relation E K Y v ∧ sum Y (fun t => bit (0 < v t)) = 3 ∧ sum Y (fun t => bit (v t < 0)) = 3 ∧
    ∀ μ, Relation E K Y μ → ∃ c, ∀ t, t ∈ Y → μ t = c * v t

theorem exists_max {R : U → U → Prop} (tr : ∀ a b c, R a b → R b c → R a c) :
    ∀ (Y : List U), Y ≠ [] → (∀ a, a ∈ Y → ∀ b, b ∈ Y → R a b ∨ R b a) →
      ∃ m, m ∈ Y ∧ ∀ a, a ∈ Y → R a m
  | [], h, _ => absurd rfl h
  | [a], _, t => ⟨a, List.mem_cons_self .., fun b hb => by
      rcases List.mem_cons.mp hb with e | e
      · subst e; exact (t b hb b hb).elim id id
      · cases e⟩
  | a :: b :: Y, _, t => by
    obtain ⟨m, hm, h⟩ := exists_max tr (b :: Y) (by simp) fun x hx y hy =>
      t x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have ha := t a (List.mem_cons_self ..) a (List.mem_cons_self ..)
    rcases t a (List.mem_cons_self ..) m (List.mem_cons_of_mem _ hm) with k | k
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with e | e
      · exact e ▸ k
      · exact h x e
    · refine ⟨a, List.mem_cons_self .., fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with e | e
      · subst e; exact ha.elim id id
      · exact tr _ _ _ (h x e) k

/-- Distinct nested rows have only the zero relation. -/
theorem chain_independent {E : U → U → Prop} {Y : List U} (nd : Y.Nodup) {L : U → Prop}
    {μ : U → Int} (s0 : sum Y μ = 0) (sk : ∀ k, L k → sum Y (fun t => μ t * bit (E t k)) = 0)
    (nest : ∀ t t', t ∈ Y → t' ∈ Y → μ t ≠ 0 → μ t' ≠ 0 → t ≠ t' →
      (∃ k, L k ∧ ¬(E t k ↔ E t' k)) ∧ ((∀ k, L k → E t k → E t' k) ∨ ∀ k, L k → E t' k → E t k)) :
    ∀ t, t ∈ Y → μ t = 0 := by
  intro t ht
  apply Classical.byContradiction
  intro n
  let R (a b : U) : Prop := ∀ k, L k → E a k → E b k
  have tr : ∀ a b c, R a b → R b c → R a c := fun a b c h k x hx e => k x hx (h x hx e)
  have tot : ∀ (Z : List U), (∀ a, a ∈ Z → a ∈ Y ∧ μ a ≠ 0) → ∀ a, a ∈ Z → ∀ b, b ∈ Z → R a b ∨ R b a := by
    intro Z hZ a ha b hb
    by_cases e : a = b
    · subst e; exact .inl fun _ _ h => h
    · exact (nest a b (hZ a ha).1 (hZ b hb).1 (hZ a ha).2 (hZ b hb).2 e).2
  let Z := Y.filter fun a => decide (μ a ≠ 0)
  have hZ : ∀ a, a ∈ Z ↔ a ∈ Y ∧ μ a ≠ 0 := fun a => by simp [Z]
  obtain ⟨m, hm, mm⟩ := exists_max tr Z (fun e => by have := (hZ t).2 ⟨ht, n⟩; rw [e] at this; cases this)
    (tot Z fun a => (hZ a).1)
  have hm := (hZ m).1 hm
  let W := Z.filter fun a => decide (a ≠ m)
  have hW : ∀ a, a ∈ W ↔ (a ∈ Y ∧ μ a ≠ 0) ∧ a ≠ m := fun a => by simp only [W, List.mem_filter, hZ, decide_eq_true_eq]
  by_cases w : W = []
  · -- only one row carries a coefficient
    have : sum Y μ = μ m := sum_one nd hm.1 fun a ha k => Classical.byContradiction fun l => by
      have := (hW a).2 ⟨⟨ha, l⟩, k⟩; rw [w] at this; cases this
    exact hm.2 (this ▸ s0)
  · obtain ⟨m', hm', mm'⟩ := exists_max tr W w (tot W fun a h => ((hW a).1 h).1)
    have h' := (hW m').1 hm'
    obtain ⟨⟨k, lk, d⟩, _⟩ := nest m m' hm.1 h'.1.1 hm.2 h'.1.2 (Ne.symm h'.2)
    have em' : ¬E m' k := fun e => d ⟨fun _ => e, fun _ => mm m' ((hZ m').2 h'.1) k lk e⟩
    have em : E m k := Classical.byContradiction fun e => d ⟨fun h => absurd h e, fun h => absurd h em'⟩
    have : sum Y (fun t => μ t * bit (E t k)) = μ m * bit (E m k) := sum_one nd hm.1 fun a ha n => by
      by_cases z : μ a = 0
      · rw [z, Int.zero_mul]
      · rw [bit_false fun e => em' (mm' a ((hW a).2 ⟨⟨ha, z⟩, n⟩) k lk e), Int.mul_zero]
    rw [sk k lk, bit_true em, Int.mul_one] at this
    exact hm.2 this.symm

/-- **The hypothesis of clause (b).** -/
theorem relations {lt E : U → U → Prop} {K Y : List U} (nd : Y.Nodup)
    (h : Certificate lt E (· ∈ K) (· ∈ Y)) : SixVertex E K Y := by
  obtain ⟨z, y, zi, hz, hy, edge, split, h, nest⟩ := h
  have ez : ∀ i j, E (y i) (z j) ↔ j = i ∨ j = i+1 := fun i j =>
    (edge i (z j) (hz j)).trans (or_congr ⟨zi _ _, congrArg z⟩ ⟨zi _ _, congrArg z⟩)
  have yi : ∀ i j, y i = y j → i = j := by
    intro i j e
    have a := (ez j i).1 (e ▸ (ez i i).2 (.inl rfl))
    have b := (ez i j).1 (e ▸ (ez j j).2 (.inl rfl))
    exact fin_aux i j a b
  let sgn : Fin 6 → Int := fun i => if i.val % 2 = 0 then 1 else -1
  have s0 : sgn 0 = 1 := rfl
  have s1 : sgn 1 = -1 := rfl
  have s2 : sgn 2 = 1 := rfl
  have s3 : sgn 3 = -1 := rfl
  have s4 : sgn 4 = 1 := rfl
  have s5 : sgn 5 = -1 := rfl
  let v : U → Int := fun t => if h : ∃ i, t = y i then sgn h.choose else 0
  have vy : ∀ i, v (y i) = sgn i := by
    intro i
    have h : ∃ j, y i = y j := ⟨i, rfl⟩
    have : v (y i) = sgn h.choose := dite_eq_left h
    rw [this, ← yi _ _ h.choose_spec]
  have v0 : ∀ t, (∀ i, t ≠ y i) → v t = 0 := fun t n => dite_eq_right fun ⟨i, e⟩ => n i e
  have col : ∀ k, k ∈ K → ∀ f : U → Int, (∀ t, t ∈ Y → (∀ i, t ≠ y i) → f t * bit (E t k) = 0) →
      sum Y (fun t => f t * bit (E t k)) =
        f (y 0) * bit (k = z 0 ∨ k = z 1) + f (y 1) * bit (k = z 1 ∨ k = z 2) +
        f (y 2) * bit (k = z 2 ∨ k = z 3) + f (y 3) * bit (k = z 3 ∨ k = z 4) +
        f (y 4) * bit (k = z 4 ∨ k = z 5) + f (y 5) * bit (k = z 5 ∨ k = z 0) := by
    intro k hk f hf
    rw [sum_six nd hy yi hf]
    simp only [edge _ k hk]; rfl
  have zz : ∀ i j, (z i = z j) = (i = j) := fun i j => propext ⟨zi i j, congrArg z⟩
  have relv : Relation E K Y v := by
    constructor
    · rw [sum_six nd hy yi fun t _ n => v0 t n]; simp only [vy]; rfl
    · intro k hk
      rw [col k hk v fun t _ n => by rw [v0 t n, Int.zero_mul]]
      simp only [vy]
      by_cases c : ∃ j, k = z j
      · obtain ⟨j, rfl⟩ := c
        simp only [zz]
        rcases j with ⟨j, hj⟩
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
        rcases this with e | e | e | e | e | e <;> subst e <;> simp [bit, s0, s1, s2, s3, s4, s5]
      · have n : ∀ j, ¬k = z j := fun j e => c ⟨j, e⟩
        simp [n, bit]
  refine ⟨v, relv, ?_, ?_, fun μ hμ => ⟨μ (y 0), ?_⟩⟩
  · rw [sum_six nd hy yi fun t _ n => by rw [v0 t n]; exact bit_false (by omega)]
    simp only [vy]; simp [bit, s0, s1, s2, s3, s4, s5]
  · rw [sum_six nd hy yi fun t _ n => by rw [v0 t n]; exact bit_false (by omega)]
    simp only [vy]; simp [bit, s0, s1, s2, s3, s4, s5]
  -- the six columns force the coefficients on the cycle to alternate
  have alt : ∀ i, μ (y i) = μ (y 0) * v (y i) := by
    have c := fun j => (col (z j) (hz j) μ fun t ht n => by
      rcases split t ht with ⟨i, e⟩ | a
      · exact absurd e (n i)
      · rw [bit_false (a j), Int.mul_zero]).symm.trans (hμ.2 (z j) (hz j))
    simp only [zz] at c
    have c1 := c 1; have c2 := c 2; have c3 := c 3; have c4 := c 4; have c5 := c 5
    simp [bit] at c1 c2 c3 c4 c5
    intro i
    rw [vy]
    rcases i with ⟨i, hi⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with e | e | e | e | e | e <;> subst e <;> simp [s0, s1, s2, s3, s4, s5] <;> omega
  -- subtract that multiple and use independence of the other rows
  have rest := chain_independent (E := E) (L := fun k => k ∈ K ∧ ¬lt h k) (μ := fun t => μ t + -μ (y 0) * v t) nd
    (by rw [sum_add, sum_mul, hμ.1, relv.1]; simp) (fun k hk => by
      have : sum Y (fun t => (μ t + -μ (y 0) * v t) * bit (E t k)) =
          sum Y (fun t => μ t * bit (E t k) + -μ (y 0) * (v t * bit (E t k))) :=
        sum_congr fun t _ => by rw [Int.add_mul, Int.mul_assoc]
      rw [this, sum_add, sum_mul, hμ.2 k hk.1, relv.2 k hk.1]; simp) (by
      have av : ∀ t, t ∈ Y → μ t + -μ (y 0) * v t ≠ 0 → ∀ i, ¬E t (z i) := by
        intro t ht n
        rcases split t ht with ⟨i, e⟩ | a
        · refine absurd ?_ n
          subst e; rw [alt i, Int.neg_mul]; omega
        · exact a
      intro t t' ht ht' n n' ne
      obtain ⟨⟨k, hk, lk, d⟩, o⟩ := nest t t' ht ht' (av t ht n) (av t' ht' n') ne
      exact ⟨⟨k, ⟨hk, lk⟩, d⟩, o.imp (fun o k hk => o k hk.1 hk.2) (fun o k hk => o k hk.1 hk.2)⟩)
  intro t ht
  have := rest t ht
  rw [Int.neg_mul] at this; omega

end Samples.Cycle
