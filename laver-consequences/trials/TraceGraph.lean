import TraceShift

/-! Graph and orbit of the elementary motion on the raw structure.
The two inner sets are witnesses for the Kuratowski pair. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model LTF.DESCENT.Trial LTF.B.HeadCheck
open LTF.TOPJOIN
variable {M : Type} [Ops M] [IsPA M] {k D : M} {V : M → Prop}

def start := B.cons 2 0
def cut := B.cons 3 0
def store := B.cons 4 0

theorem start_eq : (num start : M) = TOPJOIN.first := numCons _ _
theorem cut_eq : (num cut : M) = lower := numCons _ _
theorem store_eq : (num store : M) = graph := numCons _ _
theorem move_eq (x : Nat) : (num (move x) : M) = shift (num x) := numCons _ _

def TwoSet {X : Type} (r : X → X → Prop) (x y a : X) := ∀ z, r z a ↔ z = x ∨ z = y
def Ordered {X : Type} (r : X → X → Prop) (x y a : X) :=
  ∃ b c, TwoSet r x x b ∧ TwoSet r x y c ∧ TwoSet r b c a

namespace Scored
variable (d : Scored k V) (m : Marks D k V)

theorem two {x y a : Nat} (t : TwoAt k V (num x) (num y) (num a)) :
    TwoSet d.mem (d.cls x) (d.cls y) (d.cls a) := by
  intro z
  obtain ⟨i,rfl⟩ := d.rep z
  rw [d.mem_cls,d.eq_cls,d.eq_cls]
  exact t _ (addr d.high 1 i a) (addr d.high 0 i x) (addr d.high 0 i y)

theorem ordered {x y a b c : Nat}
    (t : PairObs k V (num x) (num y) (num a) (num b) (num c)) :
    Ordered d.mem (d.cls x) (d.cls y) (d.cls a) :=
  ⟨d.cls b,d.cls c,d.two t.1,d.two t.2.1,d.two t.2.2⟩

theorem total (x : d.World) (hx : d.mem x (d.cls cut)) :
    ∃ a, d.mem a (d.cls store) ∧ Ordered d.mem x (d.jump m.1 x) a := by
  obtain ⟨i,rfl⟩ := d.rep x
  rw [d.mem_cls,cut_eq] at hx
  have lo : lt (forward (num i)) k := by
    unfold forward shift address H6.Diagonal.atom lower
    simp only [← numCons]
    exact d.high _
  have paid := m.2.2.2.2.2.1 _ _ rfl lo (by rw [← cut_eq]; exact addr d.high _ _ _) hx
  obtain ⟨p,q⟩ := paid
  unfold MemberAt at p
  rw [← store_eq] at p
  unfold slotA slotB slotC forward shift address H6.Diagonal.atom lower at q
  unfold slotC forward shift address H6.Diagonal.atom lower at p
  simp only [← numCons] at p q
  rw [d.jump_cls]
  exact ⟨_,(d.mem_cls ..).mpr (p (d.high _)),d.ordered q⟩

theorem exactly (a : d.World) (ha : d.mem a (d.cls store)) :
    ∃ x, d.mem x (d.cls cut) ∧ Ordered d.mem x (d.jump m.1 x) a := by
  obtain ⟨i,rfl⟩ := d.rep a
  rw [d.mem_cls,store_eq] at ha
  have lo : lt (backward (num i)) k := by
    unfold backward address H6.Diagonal.atom graph
    simp only [← numCons]
    exact d.high _
  obtain ⟨p,q⟩ := m.2.2.2.2.2.2 _ _ rfl lo
    (by rw [← store_eq]; exact addr d.high _ _ _) ha (by
      unfold shift slotA backward address H6.Diagonal.atom graph
      simp only [← numCons]
      exact d.high _)
  unfold MemberAt at p
  rw [← cut_eq] at p
  unfold shift slotA slotB slotC backward address H6.Diagonal.atom graph at q
  unfold slotA backward address H6.Diagonal.atom graph at p
  simp only [← numCons] at p q
  exact ⟨_,(d.mem_cls ..).mpr (p (d.high _)),d.ordered q⟩

include m in
theorem grows : d.mem (d.cls cut) (d.jump m.1 (d.cls cut)) := by
  rw [d.jump_cls,d.mem_cls,move_eq,cut_eq]
  apply m.2.2.2.2.1.2.1
  unfold upper shift lower
  simp only [← numCons]
  exact addr d.high _ _ _


def label : Nat → Nat
  | 0 => start
  | n+1 => move (label n)

theorem path (n : Nat) : Track (num n : M) (num (label n)) := by
  induction n with
  | zero => rw [label,start_eq]; exact firstIn
  | succ n ih =>
    rw [label,numeral,move_eq]
    exact ih.next

theorem iterate (n : Nat) :
    Nat.rec (motive := fun _ ↦ d.World) (d.cls start) (fun _ ↦ d.jump m.1) n =
      d.cls (label n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (d.jump m.1) ih

include m in
theorem orbit (high : Infinite D) (n : Nat) : d.mem (d.cls (label n)) (d.cls cut) := by
  rw [d.mem_cls,cut_eq]
  apply m.2.2.2.2.1.2.2 _ _ (le_of_lt (high n)) (path n)
  rw [← cut_eq]
  exact addr d.high _ _ _

#print axioms total
#print axioms exactly
#print axioms orbit
end Scored
end LTF.GROWTH.LocalTrial.Trace
