import Consequences.Compactness

/-!
# Monochromatic sums and products

We list the terms in decreasing order. Thus the previous terms of the manuscript
are the tail of the list. Nonempty sublists represent nonempty subsets.
-/

namespace Consequences.Hindman

private theorem least {P : Nat → Prop} (ex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hp⟩ := h
      exact ih m hm hp
    · exact ⟨n, hn, fun m hp ↦ Nat.le_of_not_lt fun hm ↦ h ⟨m, hm, hp⟩⟩

private theorem gap_mod {a b m : Nat} (ab : a < b) (eq : a % m = b % m) : a + m ≤ b := by
  have h := Nat.mod_add_div a m
  have k := Nat.mod_add_div b m
  have lt : a / m < b / m := by
    apply Nat.lt_of_not_ge
    intro ge
    have := Nat.mul_le_mul_left m ge
    omega
  have p := Nat.mul_le_mul_left m lt
  rw [Nat.mul_succ] at p
  omega

/-- Integer bins starting at 2, with next boundary B times the ceiling of
the E-th root of B. From any boundary, E more steps at least square it. -/
theorem gapColor (E : Nat) (he : E > 0) :
    ∃ f : Nat → Fin (E + 1), ∀ x y, 2 ≤ x → x ≤ y → f y = f (y * x) → x ^ E < y := by
  have roots (n : Nat) := least (P := fun t ↦ n ≤ t ^ E) ⟨n, Nat.le_pow he⟩
  let r n := Classical.choose (roots n)
  have spec (n) : n ≤ r n ^ E ∧ ∀ t, n ≤ t ^ E → r n ≤ t :=
    Classical.choose_spec (roots n)
  let B : Nat → Nat := Nat.rec 2 (fun _ n ↦ n * r n)
  have step (i) : B (i+1) = B i * r (B i) := rfl
  have big (i) : i + 2 ≤ B i := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      have hr : 2 ≤ r (B i) := by
        apply Nat.le_of_not_lt
        intro h
        have hm := Nat.le_trans (spec (B i)).1 (Nat.pow_le_pow_left (show r (B i) ≤ 1 by omega) E)
        rw [Nat.one_pow] at hm
        omega
      have := Nat.mul_le_mul_left (B i) hr
      rw [step]
      omega
  have mono {i j} (h : i ≤ j) : B i ≤ B j := by
    induction j with
    | zero => have e : i = 0 := by omega
              subst i; exact Nat.le_refl _
    | succ j ih =>
      by_cases e : i = j+1
      · subst i; exact Nat.le_refl _
      have pos : 0 < r (B j) := by
        have h1 := big (j+1)
        rw [step] at h1
        apply Nat.pos_of_ne_zero
        intro hz
        rw [hz, Nat.mul_zero] at h1
        omega
      rw [step]
      exact Nat.le_trans (ih (by omega)) (Nat.le_mul_of_pos_right _ pos)
  have sq (i) : B i * B i ≤ B (i+E) := by
    have aux (k) : B i * r (B i) ^ k ≤ B (i+k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.add_assoc, step]
        exact Nat.mul_le_mul ih ((spec _).2 _ (Nat.le_trans (mono (Nat.le_add_right i k))
          (spec _).1))
    exact Nat.le_trans (Nat.mul_le_mul_left _ (spec _).1) (aux E)
  have bins (n : Nat) := least (P := fun i ↦ n < B (i+1))
    ⟨n, by have := big (n+1); omega⟩
  let idx n := Classical.choose (bins n)
  have upper (n) : n < B (idx n+1) := (Classical.choose_spec (bins n)).1
  have lower (n) (hn : 2 ≤ n) : B (idx n) ≤ n := by
    cases h : idx n with
    | zero => exact hn
    | succ i =>
      apply Nat.le_of_not_lt
      intro lt
      have : idx n ≤ i := (Classical.choose_spec (bins n)).2 i lt
      omega
  refine ⟨fun n ↦ ⟨idx n % (E+1), Nat.mod_lt _ (by omega)⟩, ?_⟩
  intro x y hx xy eq
  apply Nat.lt_of_not_ge
  intro ge
  have lo := lower y (by omega)
  have hi := upper y
  have jump : idx y < idx (y*x) := by
    have le : B (idx y+1) ≤ y*x := by
      rw [step]
      exact Nat.mul_le_mul lo ((spec _).2 _ (Nat.le_trans lo ge))
    apply Nat.lt_of_not_ge
    intro h
    exact Nat.not_lt_of_ge (Nat.le_trans (mono (Nat.succ_le_succ h)) le) (upper _)
  have gap := gap_mod jump (show idx y % (E+1) = idx (y*x) % (E+1) from congrArg Fin.val eq)
  have bound := Nat.le_trans (sq (idx y+1))
    (Nat.le_trans (mono (show idx y+1+E ≤ idx (y*x) by omega))
      (lower (y*x) (by have := Nat.le_mul_of_pos_right y (show 0 < x by omega); omega)))
  exact Nat.not_lt_of_ge bound (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right hi (show 0 < x by omega))
    (Nat.mul_le_mul_left _ (by omega)))

def Mono {α : Type} (c : Nat → α) (l : List Nat) (a : α) : Prop :=
  ∀ s : List Nat, s.Sublist l → s ≠ [] → c s.sum = a ∧ c s.prod = a

/-- Bare finite sums and products assertion, with a finite palette enumerated by a list.
The distinct positive terms are recorded in decreasing order. -/
def Bare : Prop :=
  ∀ (α : Type) (palette : List α) (c : Nat → α), (∀ n, c n ∈ palette) →
    ∀ d : Nat, ∃ l : List Nat, l.length = d ∧ (∀ x ∈ l, 0 < x) ∧
      l.Pairwise (· > ·) ∧ ∃ a, Mono c l a

/-- At the last entry the empty sum is zero and the empty product one, giving x > R. -/
def Separated (b D R : Nat) : List Nat → Prop
  | [] => True
  | x :: t => b ∣ x ∧ R * (t.sum + t.prod) ^ D < x ∧ Separated b D R t

private theorem residue {x y m : Nat} (h : x % m = (x+y) % m) : m ∣ y := by
  have a := Nat.mod_add_div x m
  have b := Nat.mod_add_div (x+y) m
  refine ⟨(x+y)/m - x/m, ?_⟩
  rw [Nat.mul_sub]
  omega

variable {r b D R : Nat}

private theorem separate (hr : 2 ≤ R) (hd : 1 ≤ D) (l : List Nat)
    (big : ∀ x ∈ l, b ∣ x ∧ R < x) (pw : l.Pairwise (fun y x ↦ x ^ (3*D+1) < y)) :
    Separated b D R l ∧
    ∀ y t, l = y :: t → l.sum + l.prod ≤ y ^ 3 := by
  induction l with
  | nil => exact ⟨trivial, by simp⟩
  | cons y t ih =>
    obtain ⟨div, hy⟩ := big y (by simp)
    obtain ⟨gap, tail⟩ := List.pairwise_cons.mp pw
    obtain ⟨sep, bound⟩ := ih (fun x hx ↦ big x (by simp [hx])) tail
    have lt : R * (t.sum + t.prod) ^ D < y := by
      cases t with
      | nil => simpa using hy
      | cons x u =>
        have hx := (big x (by simp)).2
        apply Nat.lt_of_le_of_lt _ (gap x (by simp))
        rw [Nat.pow_succ, Nat.pow_mul, Nat.mul_comm R]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (bound x u rfl) D) (by omega)
    refine ⟨⟨div, lt, sep⟩, ?_⟩
    intro z u eq
    cases eq
    have a := Nat.le_trans (Nat.le_pow (a := t.sum + t.prod) hd)
      (Nat.le_mul_of_pos_left _ (show 0 < R by omega))
    have p := Nat.mul_le_mul_left y (show t.prod ≤ y by omega)
    have q := Nat.mul_le_mul_left y (show 2 ≤ y by omega)
    have s := Nat.mul_le_mul_left (y*y) (show 2 ≤ y by omega)
    simp only [List.sum_cons, List.prod_cons, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    omega

/-- Encode the explicit product palette by a single color. -/
private def pack {p q : Nat} (i : Fin p) (j : Fin q) : Fin (p*q) :=
  ⟨q*i.val+j.val, by
    have h := Nat.mul_le_mul_left q i.isLt
    rw [Nat.mul_succ, Nat.mul_comm q p] at h
    omega⟩

private theorem unpack {p q : Nat} {i i' : Fin p} {j j' : Fin q}
    (e : pack i j = pack i' j') : i = i' ∧ j = j' := by
  have h : q*i.val+j.val = q*i'.val+j'.val := congrArg Fin.val e
  have h₁ := congrArg (fun n ↦ n / q) h
  have h₂ := congrArg (fun n ↦ n % q) h
  have hq : q > 0 := Nat.zero_lt_of_lt j.isLt
  simp only [Nat.mul_add_div hq, Nat.div_eq_of_lt j.isLt, Nat.div_eq_of_lt j'.isLt] at h₁
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt j'.isLt] at h₂
  exact ⟨Fin.ext h₁, Fin.ext h₂⟩

/-- A solution for the refined coloring yields a separated sublist. The sublist relation
keeps any interval bounds on the original sums and products. -/
theorem refinement (hb : 0 < b) (hd : 1 ≤ D) (hr : 2 ≤ R) (d : Nat) (c : Nat → Fin r) :
    ∃ g : Nat → Fin (r * (b * (R+1)) * (3*D+2)), ∀ l : List Nat,
      l.length = max d 2 → (∀ x ∈ l, 0 < x) → l.Pairwise (· > ·) →
      (∃ a, Mono g l a) → ∃ t : List Nat, t.Sublist l ∧ t.length = d ∧
        Separated b D R t ∧ ∃ a, Mono c t a := by
  let m := b * (R+1)
  have hm : R < m := Nat.le_mul_of_pos_left _ hb
  let E := 3*D+1
  obtain ⟨f, gap⟩ := gapColor E (by unfold E; omega)
  let res (n : Nat) : Fin m := ⟨n % m, Nat.mod_lt _ (by omega)⟩
  let col n := (c n, res n, f n)
  let g n := pack (pack (c n) (res n)) (f n)
  refine ⟨g, ?_⟩
  intro l len pos ord sol
  obtain ⟨z, hz⟩ := sol
  have witness : ∃ n, g n = z := by
    cases l with
    | nil => simp at len; omega
    | cons x t => exact ⟨_, (hz [x] (List.singleton_sublist.mpr (by simp)) (by simp)).1⟩
  obtain ⟨n,hn⟩ := witness
  let a := col n
  have decode (x) (h : g x = z) : col x = a := by
    obtain ⟨h₁,h₂⟩ := unpack (h.trans hn.symm)
    obtain ⟨h₃,h₄⟩ := unpack h₁
    exact Prod.ext h₃ (Prod.ext h₄ h₂)
  have mono : Mono col l a := by
    intro s sub ne
    obtain ⟨u,v⟩ := hz s sub ne
    exact ⟨decode _ u, decode _ v⟩
  have single (x) (hx : x ∈ l) : col x = a := by
    simpa using (mono [x] (List.singleton_sublist.mpr hx) (by simp)).1
  have zero : a.2.1.val = 0 := by
    match l with
    | [] | [_] => simp at len; omega
    | x :: y :: t =>
      have h := (mono [x,y] ((List.nil_sublist t).cons_cons y |>.cons_cons x) (by simp)).1
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at h
      have dv := residue (show x % m = (x+y) % m from
        congrArg (fun z ↦ z.2.1.val) ((single x (by simp)).trans h.symm))
      rw [← single y (by simp)]
      exact Nat.mod_eq_zero_of_dvd dv
  have big (x) (hx : x ∈ l) : b ∣ x ∧ R < x := by
    have dv := Nat.dvd_of_mod_eq_zero (show x % m = 0 from
      (congrArg (fun z ↦ z.2.1.val) (single x hx)).trans zero)
    exact ⟨Nat.dvd_trans (Nat.dvd_mul_right _ _) dv, Nat.lt_of_lt_of_le hm
      (Nat.le_of_dvd (pos x hx) dv)⟩
  have pairs (s : List Nat) (sub : s.Sublist l) (o : s.Pairwise (· > ·)) :
      s.Pairwise (fun y x ↦ x ^ E < y) := by
    induction s with
    | nil => simp
    | cons y t ih =>
      obtain ⟨lt, tail⟩ := List.pairwise_cons.mp o
      refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_,
        ih ((List.sublist_cons_self _ _).trans sub) tail⟩
      have h := (mono [y,x] (((List.singleton_sublist.mpr hx).cons_cons y).trans sub) (by simp)).2
      simp only [List.prod_cons, List.prod_nil, Nat.mul_one] at h
      have hx' := (big x (sub.subset (by simp [hx]))).2
      exact gap x y (by omega) (Nat.le_of_lt (lt x hx))
        (congrArg (fun z ↦ z.2.2) ((single y (sub.subset (by simp))).trans h.symm))
  have sub := List.take_sublist d l
  refine ⟨l.take d, sub, by simp [len]; omega, (separate hr hd _ (fun x hx ↦ big x (sub.subset hx))
    ((pairs l (.refl _) ord).sublist sub)).1, a.1, ?_⟩
  intro s hs ne
  obtain ⟨u,v⟩ := mono s (hs.trans sub) ne
  exact ⟨congrArg Prod.fst u, congrArg Prod.fst v⟩

/-- Refine by residue modulo b(R+1) and by the color for exponent 3D+1.
The cube bounds the sum plus product of any nonempty tail in terms of its head. -/
theorem infinite (bare : Bare) (hb : 0 < b) (hd : 1 ≤ D) (hr : 2 ≤ R)
    (d : Nat) (c : Nat → Fin r) :
    ∃ l : List Nat, l.length = d ∧ Separated b D R l ∧ ∃ a, Mono c l a := by
  obtain ⟨g, lift⟩ := refinement hb hd hr d c
  obtain ⟨l,len,pos,ord,sol⟩ := bare _ (List.finRange _) g (fun _ ↦ List.mem_finRange _) (max d 2)
  obtain ⟨t,_,h⟩ := lift l len pos ord sol
  exact ⟨t,h⟩

/-- The bounds include the empty sublist, so cancellation can leave either side empty. -/
private theorem bounds (hr : 2 ≤ R) (hd : 1 ≤ D) {l : List Nat} (sep : Separated b D R l) :
    1 ≤ l.prod ∧ ∀ s : List Nat, s.Sublist l →
      s.sum ≤ l.sum ∧ s.prod ≤ l.prod ∧ 1 ≤ s.prod ∧
      (s ≠ [] → 2 ≤ s.sum ∧ 2 ≤ s.prod) := by
  induction l with
  | nil =>
    refine ⟨by simp, fun s sub ↦ ?_⟩
    simp [List.sublist_nil.mp sub]
  | cons y t ih =>
    obtain ⟨_, lt, st⟩ := sep
    obtain ⟨p, tail⟩ := ih st
    have hy : 2 ≤ y := by
      have h := Nat.le_trans (Nat.le_pow (a := t.sum + t.prod) hd)
        (Nat.le_mul_of_pos_left _ (show 0 < R by omega))
      omega
    simp only [List.prod_cons, List.sum_cons]
    refine ⟨Nat.le_trans p (Nat.le_mul_of_pos_left _ (by omega)), fun s sub ↦ ?_⟩
    rcases List.sublist_cons_iff.mp sub with hs | ⟨u,rfl,hu⟩
    · obtain ⟨a,b',rest⟩ := tail s hs
      exact ⟨by omega, Nat.le_trans b' (Nat.le_mul_of_pos_left _ (by omega)), rest⟩
    · obtain ⟨a,b',c,_⟩ := tail u hu
      simp only [List.sum_cons, List.prod_cons]
      have := Nat.le_mul_of_pos_right y c
      exact ⟨by omega, Nat.mul_le_mul_left _ b', by omega, fun _ ↦ ⟨by omega, by omega⟩⟩

def DistinctValues (l : List Nat) : Prop :=
  ∀ s t : List Nat, s.Sublist l → t.Sublist l →
    (s.sum = t.sum → s = t) ∧ (s.prod = t.prod → s = t) ∧
    (s.sum = t.prod → ∃ x, s = [x] ∧ t = [x])

theorem collisions (hr : 2 ≤ R) (hd : 1 ≤ D) {l : List Nat} (sep : Separated b D R l) :
    DistinctValues l := by
  induction l with
  | nil =>
    intro s t hs ht
    simp [List.sublist_nil.mp hs, List.sublist_nil.mp ht]
  | cons y l ih =>
    obtain ⟨_, lt, st⟩ := sep
    obtain ⟨p, tail⟩ := bounds hr hd st
    have h := Nat.le_trans (Nat.le_pow (a := l.sum + l.prod) hd)
      (Nat.le_mul_of_pos_left _ (show 0 < R by omega))
    intro s t hs ht
    rcases List.sublist_cons_iff.mp hs with a | ⟨u,rfl,a⟩ <;>
      rcases List.sublist_cons_iff.mp ht with z | ⟨v,rfl,z⟩
    · exact ih st s t a z
    · obtain ⟨sa,pa,_⟩ := tail _ a
      obtain ⟨_,_,pv,_⟩ := tail _ z
      have := Nat.le_mul_of_pos_right y pv
      simp only [List.sum_cons, List.prod_cons]
      exact ⟨by omega, by omega, by omega⟩
    · obtain ⟨_,_,pu,_⟩ := tail _ a
      obtain ⟨sz,pz,_⟩ := tail _ z
      have := Nat.le_mul_of_pos_right y pu
      simp only [List.sum_cons, List.prod_cons]
      exact ⟨by omega, by omega, by omega⟩
    · obtain ⟨su,_,_,nu⟩ := tail _ a
      obtain ⟨_,_,_,nv⟩ := tail _ z
      obtain ⟨si,pi,_⟩ := ih st u v a z
      simp only [List.sum_cons, List.prod_cons]
      refine ⟨fun eq ↦ congrArg (List.cons y) (si (by omega)), fun eq ↦
        congrArg (List.cons y) (pi (Nat.eq_of_mul_eq_mul_left (by omega) eq)), ?_⟩
      intro eq
      have ev : v = [] := by
        apply Classical.byContradiction
        intro ne
        have := Nat.mul_le_mul_left y (nv ne).2
        omega
      subst v
      simp only [List.prod_nil, Nat.mul_one] at eq
      have eu : u = [] := by
        apply Classical.byContradiction
        intro ne
        have := (nu ne).1
        omega
      exact ⟨y, by rw [eu], rfl⟩

open Compactness

/-- Extract a pointwise limit whose every prefix occurs on arbitrarily long rows. -/
private theorem limitColor (c : Nat → Nat → Fin r) :
    ∃ f : Nat → Fin r, ∀ k, ∃ n, k ≤ n ∧ ∀ i ≤ k, f i = c n i := by
  let U := {P // Often P}
  have extend (i : Nat) (p : U) :
      ∃ q : U, (∀ n, q.val n → p.val n) ∧
        ∀ m n, q.val m → q.val n → c m i = c n i := by
    obtain ⟨a, h⟩ := p.property.color (fun n ↦ (c n i).val) r (fun _ _ ↦ Fin.isLt _)
    exact ⟨⟨_,h⟩, fun _ v ↦ v.1, fun _ _ v w ↦ Fin.ext (v.2.trans w.2.symm)⟩
  let init : U := ⟨fun _ ↦ True, fun k ↦ ⟨k, Nat.le_refl _, trivial⟩⟩
  let s : Nat → U := Nat.rec init (fun i p ↦ Classical.choose (extend i p))
  let row i := Classical.choose ((s (i+1)).property i)
  have spec (i) : i ≤ row i ∧ (s (i+1)).val (row i) :=
    Classical.choose_spec ((s (i+1)).property i)
  refine ⟨fun i ↦ c (row i) i, fun k ↦ ⟨row k, (spec k).1, fun i h ↦ ?_⟩⟩
  apply (Classical.choose_spec (extend i (s i))).2 _ _ (spec i).2
  have nested (j n) (hj : i ≤ j) (hn : (s (j+1)).val n) : (s (i+1)).val n := by
    induction j with
    | zero => have : i = 0 := by omega
              subst i; exact hn
    | succ j ih =>
      by_cases e : i = j+1
      · subst i; exact hn
      · exact ih (by omega) ((Classical.choose_spec (extend (j+1) (s (j+1)))).1 n hn)
  exact nested k _ h (spec k).2

/-- A coloring is represented by a total function. Only its values in [1,M] are used. -/
def HasWitness (d b D R M : Nat) (c : Nat → Fin r) : Prop :=
  ∃ l : List Nat, l.length = d ∧ Separated b D R l ∧
    DistinctValues l ∧ ∃ a, ∀ s : List Nat, s.Sublist l → s ≠ [] →
      1 ≤ s.sum ∧ s.sum ≤ M ∧ 1 ≤ s.prod ∧ s.prod ≤ M ∧ c s.sum = a ∧ c s.prod = a

def Works (r d b D R M : Nat) : Prop :=
  1 ≤ M ∧ ∀ c : Nat → Fin r, HasWitness d b D R M c

/-- The bare finite assertion for one interval length and one palette size. -/
def BareWorks (r d M : Nat) : Prop :=
  1 ≤ M ∧ ∀ c : Nat → Fin r, ∃ l : List Nat, l.length = d ∧
    (∀ x ∈ l, 0 < x) ∧ l.Pairwise (· > ·) ∧ (∃ a, Mono c l a) ∧
    ∀ s : List Nat, s.Sublist l → s ≠ [] →
      1 ≤ s.sum ∧ s.sum ≤ M ∧ 1 ≤ s.prod ∧ s.prod ≤ M

/-- Direct finite reduction with the same M, using the original color, the residue
modulo b(R+1), and one of 3D+2 bin colors. -/
theorem finiteReduction {d M : Nat} (hb : 0 < b) (hd : 1 ≤ D) (hr : 2 ≤ R)
    (bare : BareWorks (r * (b * (R+1)) * (3*D+2)) (max d 2) M) :
    Works r d b D R M := by
  refine ⟨bare.1, fun c ↦ ?_⟩
  obtain ⟨g,lift⟩ := refinement hb hd hr d c
  obtain ⟨l,len,pos,ord,sol,bound⟩ := bare.2 g
  obtain ⟨t,sub,size,sep,a,mono⟩ := lift l len pos ord sol
  refine ⟨t,size,sep,collisions hr hd sep,a,?_⟩
  intro s hs ne
  obtain ⟨u,v,w,z⟩ := bound s (hs.trans sub) ne
  exact ⟨u,v,w,z,mono s hs ne⟩

/-- Under the bare assertion there is a least interval length for the full conclusion. -/
theorem finiteInterval (bare : Bare) (hb : 0 < b) (hd : 1 ≤ D) (hr : 2 ≤ R)
    (r d : Nat) : ∃ M, Works r d b D R M ∧ ∀ n, Works r d b D R n → M ≤ n := by
  apply least
  apply Classical.byContradiction
  intro no
  have bad (n : Nat) := Classical.not_forall.mp
    (show ¬ (∀ c : Nat → Fin r, HasWitness d b D R (n+1) c)
      from fun h ↦ no ⟨n+1, by omega, h⟩)
  let c n := Classical.choose (bad n)
  obtain ⟨f, approx⟩ := limitColor c
  obtain ⟨l,len,sep,a,mono⟩ := infinite bare hb hd hr d f
  obtain ⟨n,hn,agree⟩ := approx (l.sum + l.prod)
  apply Classical.choose_spec (bad n)
  refine ⟨l,len,sep,collisions hr hd sep,a,?_⟩
  intro s hs ne
  obtain ⟨u,v,p,nonempty⟩ := (bounds hr hd sep).2 s hs
  have := (nonempty ne).1
  obtain ⟨cs,cp⟩ := mono s hs ne
  exact ⟨by omega, by omega, p, by omega, (agree _ (by omega)).symm.trans cs,
    (agree _ (by omega)).symm.trans cp⟩

private theorem sub_bounds {xs : List Nat} (pos : ∀ x ∈ xs, 0 < x)
    (s : List Nat) (sub : s.Sublist xs) :
    s.sum ≤ xs.sum ∧ s.prod ≤ xs.prod ∧ 1 ≤ s.prod ∧ (s ≠ [] → 1 ≤ s.sum) := by
  induction xs generalizing s with
  | nil => simp [List.sublist_nil.mp sub]
  | cons a xs ih =>
    have ha := pos a List.mem_cons_self
    have step := ih (fun x h ↦ pos x (List.mem_cons_of_mem _ h))
    simp only [List.prod_cons,List.sum_cons]
    rcases List.sublist_cons_iff.mp sub with hs | ⟨u,rfl,hu⟩
    · obtain ⟨x,y,z⟩ := step s hs
      exact ⟨by omega,Nat.le_trans y (Nat.le_mul_of_pos_left _ ha),z⟩
    · obtain ⟨x,y,p,_⟩ := step u hu
      simp only [List.sum_cons,List.prod_cons]
      exact ⟨by omega,Nat.mul_le_mul_left a y,Nat.mul_pos ha p,fun _ ↦ by omega⟩

/-- Compactness for the ordinary problem with the original palette and term count. -/
theorem bareFinite (bare : Bare) (r d : Nat) :
    ∃ M, BareWorks r d M ∧ ∀ m, BareWorks r d m → M ≤ m := by
  apply least
  apply Classical.byContradiction
  intro no
  let good (c : Nat → Fin r) (N : Nat) :=
    ∃ l : List Nat, l.length = d ∧ (∀ x ∈ l, 0 < x) ∧ l.Pairwise (· > ·) ∧
      (∃ a, Mono c l a) ∧ ∀ s : List Nat, s.Sublist l → s ≠ [] →
        1 ≤ s.sum ∧ s.sum ≤ N ∧ 1 ≤ s.prod ∧ s.prod ≤ N
  have bad (n : Nat) := Classical.not_forall.mp
    (show ¬ (∀ c, good c (n+1)) from fun h ↦ no ⟨n+1,by omega,h⟩)
  let c n := Classical.choose (bad n)
  obtain ⟨f,approx⟩ := limitColor c
  obtain ⟨l,len,pos,ord,a,h⟩ := bare _ (List.finRange _) f (fun _ ↦ List.mem_finRange _) d
  obtain ⟨n,hn,agree⟩ := approx (l.sum + l.prod)
  apply Classical.choose_spec (bad n)
  refine ⟨l,len,pos,ord,⟨a,?_⟩,?_⟩
  · intro s sub ne
    obtain ⟨u,v,_⟩ := sub_bounds pos s sub
    obtain ⟨cs,cp⟩ := h s sub ne
    exact ⟨(agree _ (by omega)).symm.trans cs,(agree _ (by omega)).symm.trans cp⟩
  · intro s sub ne
    obtain ⟨u,v,p,sum⟩ := sub_bounds pos s sub
    exact ⟨sum ne,by omega,p,by omega⟩

end Consequences.Hindman
