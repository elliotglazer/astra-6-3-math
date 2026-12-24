import Capture

/-! Keep one numerical sample for every ordinary name. The minimum rule
below is B. Hu's Witness.Book.inputInduction, restricted to standard names
and a single sample. In particular the input never varies. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model
open LTF.B.HeadCheck (numCons)
open LTF.DESCENT.Readout
open LTF.DESCENT.Trial (R E)
open LTF.RULES.LongTrial.Number
open LTF.GROWTH.Witness (source limit pick leastName prevName Observed)
variable {M : Type} [Ops M] [IsPA M] {k u x b : M} {V F : M → Prop}
  {p : Laver.Arith.BForm 2}

def src := B.cons 10 0
def cap := B.cons 10 1
def nilName := B.cons 14 0
def nextName (i : Nat) := B.cons 12 i
def low (i : Nat) := B.cons 7 (B.cons 10 i)
def prev (i : Nat) := B.cons 8 (B.cons 10 i)

theorem sampleRoom (h : Infinite k) : ∃ b, Infinite b ∧ lt (DESCENT.Readout.budget b) k := by
  apply spill h (P := fun b ↦ lt (DESCENT.Readout.budget b) k)
  · unfold DESCENT.Readout.budget rim H6.Diagonal.atom block origin pair
    definable
  intro n
  unfold DESCENT.Readout.budget rim H6.Diagonal.atom block origin
  simp only [← numCons]
  exact h _

structure Reading (p : Laver.Arith.BForm 2) (x b : M) (V F : M → Prop) (u : M) : Prop where
  high : Infinite b
  data : Sample b (E V) (R V) (fun c e ↦ F (pair c e)) u
  valid : Witness.valid (pin p x) b (R V) u

theorem readNumbers (h : Infinite k) (o : Observed (pin p x) k V F) :
    ∃ b u, Reading p x b V F u := by
  obtain ⟨b,hb,l⟩ := sampleRoom h
  obtain ⟨u,hu⟩ := o.2.2
  exact ⟨b,u,hb,(hu b l).1,(hu b l).2⟩

namespace Reading
variable (a : Reading p x b V F u) (d : Scored k V)
include a

theorem input : J u (num src) x := by
  obtain ⟨y,_,_,⟨rfl,_⟩,v,_⟩ := a.valid
  rw [src,numCons]
  exact v (by rw [source,pick,← numCons]; exact a.high _)

theorem zero : J u (num nilName) (num 0) := by
  rw [nilName,numCons]
  exact a.data.zero (by rw [origin,← numCons]; exact a.high _)

theorem succ {i : Nat} {n : M} (h : J u (num i) n) : J u (num (nextName i)) (S n) := by
  rw [nextName,numCons]
  exact a.data.succ _ (a.high i) (by rw [nextSlot,← numCons]; exact a.high _) n h

theorem empty : ∀ y, ¬ d.mem y (d.cls nilName) := by
  intro y hit
  obtain ⟨i,rfl⟩ := d.rep y
  obtain ⟨_,_,l⟩ := (a.data.below _ _ (a.high i) (a.high _) _ a.zero).mp hit
  exact not_lt_of_le (zero_le _) l

theorem row {i : Nat} {n : M} (h : J u (num i) n) :
    B.IsSucc d.mem (d.cls i) (d.cls (nextName i)) := by
  intro y
  obtain ⟨j,rfl⟩ := d.rep y
  rw [d.mem_cls,d.mem_cls,d.eq_cls,a.data.below _ _ (a.high _) (a.high _) _ (a.succ h),
    a.data.below _ _ (a.high _) (a.high _) _ h]
  constructor
  · rintro ⟨m,v,l⟩
    rcases lt_succ.mp l with z|z
    · exact .inl ⟨m,v,z⟩
    exact .inr ((a.data.eq _ _ (a.high _) (a.high _) _ _ v h).mpr z)
  rintro (⟨m,v,l⟩|e)
  · exact ⟨m,v,lt_trans l (lt_succ_self _)⟩
  have hit : d.mem (d.cls j) (d.cls (nextName i)) := by
    rw [d.eq_cls.mpr e]
    exact (a.data.below _ _ (a.high i) (a.high _) _ (a.succ h)).mpr ⟨_,h,lt_succ_self _⟩
  exact (a.data.below _ _ (a.high j) (a.high _) _ (a.succ h)).mp hit

theorem minimum {i j : Nat} {n : M} (lab : J u (num i) n) (h : le n x)
    (hit : d.mem (d.cls i) (d.cls j)) :
    d.mem (d.cls (low j)) (d.cls j) ∧ ∃ m z,
      J u (num (low j)) m ∧ J u (num (prev j)) z ∧ Witness.Precedes z m ∧ le m n := by
  obtain ⟨y,_,_,⟨rfl,_⟩,_,_,test⟩ := a.valid
  have h₁ : leastName (num j : M) = num (low j) := by rw [low,numCons,numCons]; rfl
  have h₂ : prevName (num j : M) = num (prev j) := by rw [prev,numCons,numCons]; rfl
  have w := test _ _ _ (a.high j) (a.high i) (h₁.symm ▸ a.high (low j))
    (h₂.symm ▸ a.high (prev j)) lab h hit
  rw [h₁,h₂] at w
  exact w

theorem inductionAt {P : d.World → Prop} (cut : G.Slice d.mem (fun z ↦ ¬ P z))
    (base : P (d.cls nilName))
    (step : ∀ i n, J u (num i) n → P (d.cls i) → P (d.cls (nextName i))) :
    P (d.cls src) := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨y,all⟩ := cut (d.cls (nextName src))
  obtain ⟨j,rfl⟩ := d.rep y
  have row := a.row d a.input
  have hit := (all (d.cls src)).mpr ⟨(row _).mpr (.inr rfl),fail⟩
  obtain ⟨r,m,z,vm,vz,h,sm⟩ := a.minimum d a.input (le_refl _) hit
  have bad := ((all _).mp r).2
  rcases h with ⟨rfl,rfl⟩|rfl
  · have eq := (a.data.eq _ _ (a.high _) (a.high _) _ _ vm a.zero).mpr rfl
    exact bad (by rw [d.eq_cls.mpr eq]; exact base)
  have pred : d.mem (d.cls (prev j)) (d.cls src) :=
    (a.data.below _ _ (a.high _) (a.high _) _ a.input).mpr
      ⟨_,vz,lt_of_lt_of_le (lt_succ_self _) sm⟩
  have ok : P (d.cls (prev j)) := by
    apply Classical.byContradiction
    intro no
    have member := (all _).mpr ⟨(row _).mpr (.inl pred),no⟩
    obtain ⟨_,_,_,v,_,_,l⟩ :=
      a.minimum d vz (le_trans (le_of_lt (lt_succ_self _)) sm) member
    rw [a.data.unique _ (a.high _) _ _ v vm] at l
    exact not_lt_of_le l (lt_succ_self _)
  have eq := (a.data.eq _ _ (a.high _) (a.high _) _ _ vm (a.succ vz)).mpr rfl
  apply bad
  rw [d.eq_cls.mpr eq]
  exact step _ _ vz ok

end Reading
end LTF.GROWTH.LocalTrial.Trace
