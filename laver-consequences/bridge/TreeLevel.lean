import TreeMaps

/-! A bounded registry of trees and its use in the exact level predicate. -/
namespace Consequences.TreeRecords
open Forest Digits SearchTrace

def marked (g w : Nat) := digit g 2 w = 1

def registry (n d g : Nat) :=
  ∀ w, w < bound n d → marked g w →
    0 < (get n d w).size ∧
    (Leaf n (get n d w) ∨
      ∃ s, s < bound n d ∧ ∃ t, t < bound n d ∧
        marked g s ∧ marked g t ∧ Fork (get n d s) (get n d t) (get n d w))

def line (n d g v : Nat) :=
  let f := digit v (bound n d)
  ∀ i, i < d → marked g (f i) ∧ (get n d (f i)).size < (i+1)+1 ∧
    ∀ j, j < i → ¬ embeds d (get n d (f j)) (get n d (f i))

def level (n d : Nat) :=
  ∃ g, g < room 2 (bound n d) ∧ registry n d g ∧
    ∃ v, v < room (bound n d) d ∧ line n d g v

variable {n d g w : Nat}

theorem Built.pos (h : Built n d w) : 0 < (get n d w).size := by
  induction h with
  | leaf b => rw [b.1]; decide
  | fork _ _ _ _ f l r => rw [f.1]; omega

theorem exists_registry (n d : Nat) :
    ∃ g, g < room 2 (bound n d) ∧ registry n d g ∧
      ∀ w, w < bound n d → Built n d w → marked g w := by
  classical
  obtain ⟨g,lt,read⟩ := encode (k := bound n d) (by decide : 0 < 2)
    (fun w ↦ if Built n d w then 1 else 0) (by intros; split <;> decide)
  have iff (w) (hw : w < bound n d) : marked g w ↔ Built n d w := by
    simp [marked,read w hw]
  refine ⟨g,lt,fun w hw h ↦ ?_,fun w hw ↦ (iff w hw).mpr⟩
  have b := (iff _ hw).mp h
  refine ⟨b.pos,?_⟩
  cases b with
  | leaf l => exact Or.inl l
  | fork ls lt s t f => exact Or.inr ⟨_,ls,_,lt,(iff _ ls).mpr s,(iff _ lt).mpr t,f⟩

theorem registry.decode (reg : registry n d g) {w : Nat} (lt : w < bound n d) (hw : marked g w) :
    ∃ t : Tree n, Nonempty (Index (get n d w) t) := by
  obtain ⟨_,leaf|⟨s,ls,z,lz,ms,mz,f⟩⟩ := reg w lt hw
  · exact ⟨_,⟨leafIndex leaf⟩⟩
  have smaller := f.1
  have left := (reg s ls ms).1
  have right := (reg z lz mz).1
  obtain ⟨x,⟨a⟩⟩ := reg.decode ls ms
  obtain ⟨y,⟨b⟩⟩ := reg.decode lz mz
  exact ⟨_,⟨forkIndex a b f⟩⟩
termination_by (get n d w).size
decreasing_by all_goals omega

theorem level_iff (n d : Nat) : level n d ↔ Level n d := by
  have pos : 0 < bound n d := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))
  constructor
  · rintro ⟨g,_,reg,v,_,ok⟩
    let f := digit v (bound n d)
    have data (i : Fin d) := reg.decode (w := f i.val) (Nat.mod_lt _ pos) (ok _ i.isLt).1
    let t i := Classical.choose (data i)
    let ix (i) : Index (get n d (f i.val)) (t i) :=
      Classical.choice (Classical.choose_spec (data i))
    have size (i : Fin d) : (get n d (f i.val)).size ≤ i.val+1 :=
      Nat.le_of_lt_succ (ok _ i.isLt).2.1
    refine ⟨t,fun i ↦ (ix i).size ▸ size i,fun i j lt e ↦ ?_⟩
    exact (ok _ j.isLt).2.2 _ lt ((embeds_iff (ix i) (ix j)
      (Nat.le_trans (size i) i.isLt) (Nat.le_trans (size j) j.isLt)).mpr e)
  rintro ⟨t,small,bad⟩
  obtain ⟨g,lt,reg,all⟩ := exists_registry n d
  have data (i : Fin d) := record d (t i) (Nat.le_trans (small i) i.isLt)
  let f i := Classical.choose (data i)
  have spec (i) : f i < bound n d ∧ Built n d (f i) ∧ Nonempty (Index (get n d (f i)) (t i)) :=
    Classical.choose_spec (data i)
  let ix i := Classical.choice (spec i).2.2
  obtain ⟨v,lv,read⟩ := encode (k := d) pos (fun i ↦ if hi : i < d then f ⟨i,hi⟩ else 0)
    (by intro i hi; rw [dite_eq_left hi]; exact (spec _).1)
  have eq (i) (hi : i < d) : digit v (bound n d) i = f ⟨i,hi⟩ :=
    (read i hi).trans (dite_eq_left hi)
  have size (i : Fin d) : (get n d (f i)).size ≤ i.val+1 :=
    Nat.le_trans (Nat.le_of_eq (ix i).size) (small i)
  refine ⟨g,lt,reg,v,lv,fun i hi ↦ ?_⟩
  rw [eq i hi]
  let I : Fin d := ⟨i,hi⟩
  refine ⟨all _ (spec I).1 (spec I).2.1,Nat.lt_succ_of_le (size I),fun j hj ↦ ?_⟩
  let J : Fin d := ⟨j,Nat.lt_trans hj hi⟩
  rw [eq j J.isLt]
  exact fun e ↦ bad J I hj ((embeds_iff (ix J) (ix I) (Nat.le_trans (size J) J.isLt)
    (Nat.le_trans (size I) I.isLt)).mp e)

end Consequences.TreeRecords
