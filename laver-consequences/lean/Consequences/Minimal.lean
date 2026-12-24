import Consequences.Compactness

/-! Minimal bad sequences and simultaneous comparison of two coordinates. -/
namespace Consequences.Minimal
open Compactness
variable {α β : Type} {P : α → Prop} {R : α → α → Prop}

def Wqo (P : α → Prop) (R : α → α → Prop) :=
  ∀ f : Nat → α, (∀ i, P (f i)) → ∃ i j, i < j ∧ R (f i) (f j)

def BadSeq (P : α → Prop) (R : α → α → Prop) (f : Nat → α) :=
  (∀ i, P (f i)) ∧ ∀ i j, i < j → ¬ R (f i) (f j)

private theorem minimal (size : α → Nat) (no : ¬ Wqo P R) :
    ∃ f, BadSeq P R f ∧ ∀ k g, BadSeq P R g → (∀ i, i < k → g i = f i) →
      size (f k) ≤ size (g k) := by
  obtain ⟨a,fail⟩ := Classical.not_forall.mp no
  obtain ⟨ok,h⟩ := Classical.not_imp.mp fail
  let B := {f // BadSeq P R f}
  let b : B := ⟨a,ok,fun i j lt e ↦ h ⟨i,j,lt,e⟩⟩
  let same (k : Nat) (x y : B) := ∀ i, i < k → x.val i = y.val i
  have next (k) (x : B) : ∃ y : B, same k y x ∧
      ∀ z : B, same k z x → size (y.val k) ≤ size (z.val k) := by
    obtain ⟨n,⟨y,hy,rfl⟩,min⟩ := least
      (p := fun n ↦ ∃ y : B, same k y x ∧ size (y.val k) = n)
      ⟨_,x,fun _ _ ↦ rfl,rfl⟩
    exact ⟨y,hy,fun z hz ↦ min _ ⟨z,hz,rfl⟩⟩
  let s : Nat → B := Nat.rec b (fun k x ↦ Classical.choose (next k x))
  let f (i) := (s (i+1)).val i
  have before (k i : Nat) (hi : i < k) : (s k).val i = f i := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases e : i = k
      · subst i; rfl
      have lt : i < k := by omega
      exact ((Classical.choose_spec (next k (s k))).1 i lt).trans (ih lt)
  refine ⟨f,⟨fun i ↦ (s (i+1)).property.1 i,?_⟩,?_⟩
  · intro i j ij
    rw [← before (j+1) i (by omega),← before (j+1) j (by omega)]
    exact (s (j+1)).property.2 _ _ ij
  · intro k g hg eq
    exact (Classical.choose_spec (next k (s k))).2 ⟨g,hg⟩
      (fun i hi ↦ (eq i hi).trans (before k i hi).symm)

/-- Splice at the least parent index occurring anywhere in the proposed bad
sequence of parts. No thinning of the sequence of parent indices is needed. -/
theorem parts (size : α → Nat) (part : α → α → Prop)
    (closed : ∀ x y, P y → part x y → P x)
    (smaller : ∀ x y, part x y → size x < size y)
    (lift : ∀ x y z, R x y → part y z → R x z) (no : ¬ Wqo P R) :
    ∃ f, BadSeq P R f ∧ Wqo (fun x ↦ ∃ i, part x (f i)) R := by
  obtain ⟨f,hf,min⟩ := minimal size no
  refine ⟨f,hf,?_⟩
  intro g hg
  apply Classical.byContradiction
  intro bad
  obtain ⟨k,⟨a,hak⟩,low⟩ := least (p := fun k ↦ ∃ a, part (g a) (f k))
    (by obtain ⟨i,hi⟩ := hg 0; exact ⟨i,0,hi⟩)
  let z i := if i < k then f i else g (a + (i-k))
  have eq (i) (hi : i < k) : z i = f i := ite_eq_left hi
  have hz : BadSeq P R z := by
    constructor
    · intro i
      unfold z
      split
      · exact hf.1 _
      · obtain ⟨u,hu⟩ := hg (a+(i-k))
        exact closed _ _ (hf.1 u) hu
    · intro i j lt e
      by_cases h : j < k
      · rw [eq _ (by omega),eq _ h] at e
        exact hf.2 _ _ lt e
      rw [show z j = _ from ite_eq_right h] at e
      by_cases hi : i < k
      · rw [eq _ hi] at e
        obtain ⟨u,hu⟩ := hg (a+(j-k))
        exact hf.2 i u (Nat.lt_of_lt_of_le hi (low u ⟨_,hu⟩)) (lift _ _ _ e hu)
      · rw [show z i = _ from ite_eq_right hi] at e
        exact bad ⟨a+(i-k),a+(j-k),by omega,e⟩
  have := min k z hz eq
  simp only [z,Nat.lt_irrefl,ite_false,Nat.sub_self,Nat.add_zero] at this
  exact Nat.not_le_of_lt (smaller _ _ hak) this

private theorem homogeneous (r : Nat → Nat → Prop) :
    ∃ f : Nat → Nat, (∀ i j, i < j → f i < f j) ∧
      ((∀ i j, i < j → r (f i) (f j)) ∨ (∀ i j, i < j → ¬ r (f i) (f j))) := by
  let U := {p // Often p}
  let first (p : U) := Classical.choose (p.property 0)
  have step (p : U) : ∃ q : U, (∀ n, q.val n → p.val n ∧ first p < n) ∧
      ∀ m n, q.val m → q.val n → (r (first p) m ↔ r (first p) n) := by
    obtain ⟨q,hq,sub,c⟩ := bit (r (first p)) (p.property.tail (first p))
    exact ⟨⟨q,hq⟩,sub,c⟩
  let s : Nat → U := Nat.rec ⟨fun _ ↦ True,fun n ↦ ⟨n,(Nat.le_refl _),trivial⟩⟩
    (fun _ p ↦ Classical.choose (step p))
  let x i := first (s i)
  have mem (j i : Nat) (h : i ≤ j) : (s i).val (x j) := by
    have nested (a b n) (le : a ≤ b) (hn : (s b).val n) : (s a).val n := by
      induction b with
      | zero =>
        have : a = 0 := by omega
        subst a; exact hn
      | succ b ih =>
        by_cases eq : a = b+1
        · subst a; exact hn
        · exact ih (by omega) ((Classical.choose_spec (step (s b))).1 _ hn).1
    exact nested i j _ h (Classical.choose_spec ((s j).property 0)).2
  have inc (i j) (h : i < j) : x i < x j :=
    ((Classical.choose_spec (step (s i))).1 _ (mem j (i+1) h)).2
  let good i := r (x i) (x (i+1))
  have all : Often (fun _ ↦ True) := fun n ↦ ⟨n,(Nat.le_refl _),trivial⟩
  obtain ⟨p,hp,_,color⟩ := bit good all
  let pick n := Classical.choose (hp n)
  let t : Nat → Nat := Nat.rec (pick 0) (fun _ i ↦ pick (i+1))
  have ht (i) : p (t i) := by
    cases i with
    | zero => exact (Classical.choose_spec (hp 0)).2
    | succ i => exact (Classical.choose_spec (hp (t i+1))).2
  have strict (i j) (h : i < j) : t i < t j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have a : t j < t (j+1) := (Classical.choose_spec (hp (t j+1))).1
      by_cases eq : i = j
      · subst i; exact a
      · exact Nat.lt_trans (ih (by omega)) a
  have same (i j) (h : i < j) : r (x (t i)) (x (t j)) ↔ good (t 0) :=
    ((Classical.choose_spec (step (s (t i)))).2 _ _ (mem _ _ (strict i j h))
      (mem (t i+1) (t i+1) (Nat.le_refl _))).trans (color _ _ (ht i) (ht 0))
  refine ⟨fun i ↦ x (t i),fun i j h ↦ inc _ _ (strict _ _ h),?_⟩
  by_cases g : good (t 0)
  · exact Or.inl fun i j h ↦ (same i j h).mpr g
  · exact Or.inr fun i j h e ↦ g ((same i j h).mp e)

theorem both {Q : β → Prop} {S : β → β → Prop} (a : Wqo P R) (b : Wqo Q S)
    (f : Nat → α) (g : Nat → β) (hf : ∀ i, P (f i)) (hg : ∀ i, Q (g i)) :
    ∃ i j, i < j ∧ R (f i) (f j) ∧ S (g i) (g j) := by
  obtain ⟨t,inc,h|h⟩ := homogeneous (fun i j ↦ R (f i) (f j))
  · obtain ⟨i,j,lt,rel⟩ := b (fun i ↦ g (t i)) (fun i ↦ hg _)
    exact ⟨_,_,inc _ _ lt,h _ _ lt,rel⟩
  · obtain ⟨i,j,lt,rel⟩ := a (fun i ↦ f (t i)) (fun i ↦ hf _)
    exact (h i j lt rel).elim

theorem finite (n : Nat) : Wqo (fun _ : Fin n ↦ True) Eq := by
  intro f _
  have all : Often (fun _ ↦ True) := fun k ↦ ⟨k,Nat.le_refl _,trivial⟩
  obtain ⟨c,h⟩ := all.color (fun i ↦ (f i).val) n (fun _ _ ↦ Fin.isLt _)
  obtain ⟨a,_,_,ha⟩ := h 0
  obtain ⟨b,lt,_,hb⟩ := h (a+1)
  exact ⟨a,b,lt,Fin.ext (ha.trans hb.symm)⟩

inductive Sub (R : α → α → Prop) : List α → List α → Prop
  | nil (ys) : Sub R [] ys
  | skip {xs ys y} : Sub R xs ys → Sub R xs (y :: ys)
  | keep {xs ys x y} : R x y → Sub R xs ys → Sub R (x :: xs) (y :: ys)

theorem Sub.matching {xs ys : List α} (h : Sub R xs ys) :
    ∃ σ : Nat → Nat, (∀ i j, σ i = σ j → i = j) ∧
      ∀ i x, xs[i]? = some x → ∃ y, ys[σ i]? = some y ∧ R x y := by
  induction h with
  | nil => exact ⟨id, fun _ _ e ↦ e, fun i x h ↦ by simp at h⟩
  | skip _ ih =>
    obtain ⟨σ,inj,rel⟩ := ih
    exact ⟨fun i ↦ σ i+1,fun i j e ↦ inj i j (Nat.succ.inj e),fun i ↦ rel i⟩
  | @keep xs ys x y r _ ih =>
    obtain ⟨σ,inj,rel⟩ := ih
    let f : Nat → Nat | 0 => 0 | i+1 => σ i+1
    refine ⟨f,?_,?_⟩
    · intro i j
      cases i <;> cases j <;> simp [f]
      exact inj _ _
    · intro i a ha
      cases i with
      | zero =>
        have eq : x = a := Option.some.inj ha
        subst a
        exact ⟨y,rfl,r⟩
      | succ i => exact rel i a ha

theorem words (w : Wqo P R) : Wqo (fun xs ↦ ∀ x ∈ xs, P x) (Sub R) := by
  apply Classical.byContradiction
  intro no
  let tail (xs ys : List α) := ∃ y, ys = y :: xs
  obtain ⟨f,hf,sub⟩ := parts List.length tail
    (by rintro xs _ ok ⟨y,rfl⟩; exact fun x h ↦ ok x (List.mem_cons_of_mem _ h))
    (by rintro xs _ ⟨y,rfl⟩; simp)
    (by rintro _ _ _ h ⟨z,rfl⟩; exact .skip h) no
  have split (i) : ∃ a t, f i = a :: t := by
    cases e : f i with
    | nil =>
      have h := hf.2 i (i+1) (Nat.lt_succ_self _)
      rw [e] at h
      exact (h (.nil _)).elim
    | cons a l => exact ⟨a,l,rfl⟩
  let a i := Classical.choose (split i)
  let t i := Classical.choose (Classical.choose_spec (split i))
  have eq (i) : f i = a i :: t i := Classical.choose_spec (Classical.choose_spec (split i))
  obtain ⟨i,j,lt,r,s⟩ := both w sub a t (fun i ↦ hf.1 i _ (by rw [eq]; simp))
    (fun i ↦ ⟨i,_,eq i⟩)
  have h := hf.2 _ _ lt
  rw [eq i,eq j] at h
  exact h (.keep r s)

end Consequences.Minimal
