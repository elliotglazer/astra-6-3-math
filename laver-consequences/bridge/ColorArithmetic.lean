import Digits

/-! A bounded coloring trial using tables of suffix sums and products. -/
namespace Consequences.ColorArithmetic
open SearchTrace Digits Hindman

def good (r m c a z : Nat) := 0 < z ∧ z < m+1 ∧ digit c r z = a

def mark (r m c a t i z : Nat) :=
  good r m c a z ∧ digit t 2 (z+(m+1)*i) = 1

def closed (op : Nat → Nat → Nat) (r m c a t d : Nat) (x : Nat → Nat) :=
  ∀ i, i < d → mark r m c a t i (x i) ∧
    ∀ z, z < m+1 → mark r m c a t (i+1) z →
      mark r m c a t i z ∧ mark r m c a t i (op (x i) z)

def allGood (r m c a : Nat) (l : List Nat) (f : List Nat → Nat) :=
  ∀ s : List Nat, s.Sublist l → s ≠ [] → good r m c a (f s)

variable {d r m c a t : Nat} {x : Nat → Nat} {l : List Nat}

theorem closure (op : Nat → Nat → Nat) (f : List Nat → Nat)
    (single : ∀ z, f [z] = z) (cons : ∀ z s, f (z::s) = op z (f s))
    (len : l.length = d) (atX : ∀ i (h : i < l.length), x i = l[i]) :
    (∃ u, u < room 2 ((d+1)*(m+1)) ∧ closed op r m c a u d x) ↔
      allGood r m c a l f := by
  have step (i) (hi : i < d) : l.drop i = x i :: l.drop (i+1) := by
    rw [atX i (by omega),List.drop_eq_getElem_cons (by omega : i < l.length)]
  constructor
  · rintro ⟨u,_,h⟩ s sub ne
    have aux (k i : Nat) (e : i+k = d) (ys : List Nat)
        (hy : ys.Sublist (l.drop i)) (hn : ys ≠ []) : mark r m c a u i (f ys) := by
      induction k generalizing i ys with
      | zero =>
        have eq : i = l.length := by omega
        simp [eq] at hy
        contradiction
      | succ k ih =>
        have lt : i < d := by omega
        obtain ⟨base,next⟩ := h i lt
        rw [step i lt] at hy
        rcases List.sublist_cons_iff.mp hy with b | ⟨zs,rfl,b⟩
        · have g := ih (i+1) (by omega) ys b hn
          exact (next _ g.1.2.1 g).1
        by_cases z : zs = []
        · rw [z,single]; exact base
        have g := ih (i+1) (by omega) zs b z
        rw [cons]
        exact (next _ g.1.2.1 g).2
    exact (aux d 0 (by omega) s (by simpa using sub) ne).1
  intro h
  let P (i z : Nat) := ∃ s : List Nat, s.Sublist (l.drop i) ∧ s ≠ [] ∧ f s = z
  obtain ⟨u,lt,bits⟩ := encodeBits (d+1) (m+1) P
  have put (i) (hi : i < d) (s : List Nat) (hs : s.Sublist (l.drop i)) (hn : s ≠ []) :
      mark r m c a u i (f s) := by
    have ok := h s (hs.trans (List.drop_sublist _ _)) hn
    exact ⟨ok,(bits i (by omega) _ ok.2.1).mpr ⟨s,hs,hn,rfl⟩⟩
  refine ⟨u,lt,fun i hi ↦ ⟨?_,fun z hz hz' ↦ ?_⟩⟩
  · have b := put i hi [x i] (by rw [step i hi]; simp) (by simp)
    rwa [single] at b
  obtain ⟨s,hs,hn,rfl⟩ := (bits (i+1) (by omega) z hz).mp hz'.2
  have b := put i hi (x i :: s) (by rw [step i hi]; exact .cons_cons _ hs) (by simp)
  rw [cons] at b
  exact ⟨put i hi s (by rw [step i hi]; exact .cons _ hs) hn,b⟩

def condition (r m c a w : Nat) :=
  let x := digit w (m+1)
  (∀ i, i < r → ∀ j, j < i → x i < x j) ∧
  (∃ t, t < room 2 ((r+1)*(m+1)) ∧ closed Nat.add r m c a t r x) ∧
  (∃ t, t < room 2 ((r+1)*(m+1)) ∧ closed Nat.mul r m c a t r x)

def trial (r m : Nat) :=
  0 < r → 0 < m ∧ ∀ c, c < room r (m+1) →
    ∃ a, a < r ∧ ∃ w, w < room (m+1) r ∧ condition r m c a w

theorem condition_iff (w : Nat) (len : l.length = r)
    (atX : ∀ i (h : i < l.length), digit w (m+1) i = l[i]) :
    condition r m c a w ↔ l.Pairwise (· > ·) ∧
      allGood r m c a l List.sum ∧ allGood r m c a l List.prod := by
  unfold condition
  dsimp only
  rw [closure Nat.add List.sum (by simp) (by simp) len atX,
    closure Nat.mul List.prod (by simp) (by simp) len atX,List.pairwise_iff_getElem]
  apply and_congr_left
  intro _
  constructor
  · intro h i j hi hj lt
    rw [← atX i hi,← atX j hj]
    exact h j (by omega) i lt
  intro h i hi j hj
  rw [atX i (by omega),atX j (by omega)]
  exact h j i _ _ hj

def found (r m : Nat) (c : Nat → Fin r) :=
  ∃ l : List Nat, l.length = r ∧ (∀ x ∈ l, 0 < x) ∧ l.Pairwise (· > ·) ∧
    (∃ a, Mono c l a) ∧ ∀ s : List Nat, s.Sublist l → s ≠ [] →
      1 ≤ s.sum ∧ s.sum ≤ m ∧ 1 ≤ s.prod ∧ s.prod ≤ m

def restricted (r m : Nat) (A : (Nat → Nat) → Prop) :=
  0 < r → 0 < m ∧ ∀ c, c < room r (m+1) → A (digit c r) →
    ∃ a, a < r ∧ ∃ w, w < room (m+1) r ∧ condition r m c a w

theorem restricted_iff (hr : 0 < r) (A : (Nat → Nat) → Prop)
    (locality : ∀ f g : Nat → Nat, (∀ i, i < m+1 → f i = g i) → A g → A f) :
    restricted r m A ↔ 1 ≤ m ∧ ∀ c : Nat → Fin r, A (fun i ↦ (c i).val) → found r m c := by
  constructor
  · intro trialOk
    obtain ⟨pos,h⟩ := trialOk hr
    refine ⟨pos,fun coloring yes ↦ ?_⟩
    obtain ⟨code,lt,read⟩ := encode (k := m+1) hr (fun z ↦ (coloring z).val)
      (fun _ _ ↦ Fin.isLt _)
    obtain ⟨col,hcol,w,_,ok⟩ := h code lt (locality _ _ read yes)
    let l := List.ofFn fun i : Fin r ↦ digit w (m+1) i.val
    have len : l.length = r := List.length_ofFn
    obtain ⟨ord,sums,prods⟩ := (condition_iff w len (by intros; simp [l])).mp ok
    refine ⟨l,len,?_,ord,⟨⟨col,hcol⟩,?_⟩,?_⟩
    · intro x hx
      simpa using (sums [x] (List.singleton_sublist.mpr hx) (by simp)).1
    · intro s hs ne
      have same (z) (g : good r m code col z) : coloring z = ⟨col,hcol⟩ :=
        Fin.ext ((read z g.2.1).symm.trans g.2.2)
      exact ⟨same _ (sums s hs ne),same _ (prods s hs ne)⟩
    intro s hs ne
    obtain ⟨a,b,_⟩ := sums s hs ne
    obtain ⟨d,e,_⟩ := prods s hs ne
    exact ⟨a,by omega,d,by omega⟩
  rintro ⟨pos,h⟩ _
  refine ⟨pos,fun c _ yes ↦ ?_⟩
  let coloring (z) : Fin r := ⟨digit c r z,Nat.mod_lt _ hr⟩
  obtain ⟨l,len,_,ord,⟨a,mono⟩,bound⟩ := h coloring yes
  let x (i : Nat) := l[i]?.getD 0
  have get (i) (hi : i < l.length) : x i = l[i] := by
    simp [x,List.getElem?_eq_getElem hi]
  obtain ⟨w,lt,read⟩ := encode (k := r) (Nat.succ_pos m) x (by
    intro i hi
    have le : i < l.length := by omega
    rw [get i le]
    have b := (bound [l[i]] (List.singleton_sublist.mpr (List.getElem_mem le)) (by simp)).2.1
    simpa using Nat.lt_succ_of_le b)
  refine ⟨a.val,a.isLt,w,lt,(condition_iff w len
    (fun i hi ↦ (read i (by omega)).trans (get i hi))).mpr ⟨ord,?_,?_⟩⟩
  · intro s hs ne
    obtain ⟨a,b,_⟩ := bound s hs ne
    exact ⟨a,by omega,congrArg Fin.val (mono s hs ne).1⟩
  intro s hs ne
  obtain ⟨_,_,d,e⟩ := bound s hs ne
  exact ⟨d,by omega,congrArg Fin.val (mono s hs ne).2⟩

theorem trial_iff (hr : 0 < r) : trial r m ↔ BareWorks r r m := by
  have e := restricted_iff (m := m) hr (fun _ ↦ True) (by simp)
  simpa only [restricted,true_implies,found,trial,BareWorks] using e

end Consequences.ColorArithmetic
