import PlotSpec
import LTF.DESCENT.ProbeBack

/-! Restrict the three stored operation graphs to the well-founded part. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model LTF.DESCENT.Readout
open LTF.DESCENT.Digit (Forward Back graphSlot couple ordered record event)
open LTF.DESCENT.Trial (address R E)
open LTF.RULES.LongTrial.Number
open LTF.B.HeadCheck (numCons)

private theorem outerDouble {X : Type} {r : X → X → Prop} (b : Regular r)
    {x y p : Inner r} (h : G.Double (edge r) x y p) : G.Double r x.val y.val p.val := by
  intro z
  constructor
  · intro hz
    exact ((h ⟨z,p.property.down hz b.rows⟩).mp hz).imp
      (congrArg Subtype.val) (congrArg Subtype.val)
  rintro (rfl|rfl)
  · exact (h x).mpr (.inl rfl)
  exact (h y).mpr (.inr rfl)

private theorem outerPair {X : Type} {r : X → X → Prop} (b : Regular r)
    {x y p : Inner r} (h : G.OP (edge r) x y p) : G.OP r x.val y.val p.val := by
  obtain ⟨u,v,f,g,w⟩ := h
  exact ⟨u.val,v.val,outerDouble b f,outerDouble b g,outerDouble b w⟩

variable {M : Type} [Ops M] [IsPA M] {k u x b : M} {V F : M → Prop}
  {p : Laver.Arith.BForm 2}

private def two (i j : Nat) := B.cons 18 (B.cons i j)
private def ordName (i j : Nat) := two (two i i) (two i j)
private def valName (t i j : Nat) := B.cons 11 (B.cons t (B.cons i j))
private def entryName (t i j : Nat) := ordName (ordName i j) (valName t i j)
private def slot (t : Nat) := B.cons (15+t) 0

private theorem twoNum (i j : Nat) : (num (two i j) : M) = couple (num i) (num j) := by
  rw [two,numCons,numCons]
  rfl

private theorem ordNum (i j : Nat) :
    (num (ordName i j) : M) = DESCENT.Digit.ordered (num i) (num j) := by
  rw [ordName,twoNum,twoNum,twoNum]
  rfl

private theorem valNum (t i j : Nat) :
    (num (valName t i j) : M) = witness (op (num t) (num i) (num j)) := by
  rw [valName,numCons,numCons,numCons]
  rfl

private theorem slotNum (t : Nat) : (num (slot t) : M) = graphSlot (num t) := by
  rw [slot,numCons,num_add]
  rfl

private theorem standardRecord (t l n : Nat) :
    ∃ i, (num i : M) = record (num t) (num l) (num n) := by
  unfold record probeSlot event address H6.Diagonal.atom graphSlot
  simp only [← num_add,← numCons]
  exact ⟨_,rfl⟩

namespace Reading
variable (a : Reading p x b V F u) (d : Scored k V) (s : Raw d.mem)
  (h : TOPJOIN.MapsAt k V) (fw : Forward k V) (bw : Back k V)
  {t : Nat} (tag : le (num t : M) (num 2)) {f : M → M → M}
  (act : ∀ m n, Act (num t) m n (f m n))

include fw in
private theorem rawPair (i j : Nat) :
    G.OP d.mem (d.cls i) (d.cls j) (d.cls (ordName i j)) := by
  have double (l m : Nat) : G.Double d.mem (d.cls l) (d.cls m) (d.cls (two l m)) := by
    intro z
    obtain ⟨n,rfl⟩ := d.rep z
    have lo := addr d.high 1 n (two l m)
    rw [d.mem_cls,d.eq_cls,d.eq_cls,twoNum]
    rw [twoNum] at lo
    exact fw.1 _ _ _ lo (addr d.high _ _ _) (addr d.high _ _ _)
  exact ⟨_,_,double i i,double i j,double _ _⟩

include a act in
private theorem outLabel {i j : Nat} {m n : M} (v : J u (num i) m) (w : J u (num j) n) :
    J u (num (valName t i j)) (f m n) := by
  have lo := a.high (valName t i j)
  rw [valNum] at lo ⊢
  exact a.data.act _ _ _ (a.high i) (a.high j) lo _ _ _ v w (act m n)

include a fw tag in
private theorem storeEntry {i j : Nat} {m n : M} (v : J u (num i) m) (w : J u (num j) n) :
    d.mem (d.cls (entryName t i j)) (d.cls (slot t)) := by
  have lo := addr d.high 1 (entryName t i j) (slot t)
  rw [d.mem_cls]
  simp only [entryName,ordNum,valNum,slotNum] at lo ⊢
  exact fw.2 _ _ _ _ _ _ tag rfl rfl rfl
    (by unfold block; rw [← numCons]; exact addr d.high _ _ _)
    (by unfold block; rw [← numCons]; exact addr d.high _ _ _) lo
    ((a.data.block _ (a.high i)).mpr ⟨_,v⟩) ((a.data.block _ (a.high j)).mpr ⟨_,w⟩)

include a bw tag in
private theorem readEntry {l : Nat} (hit : d.mem (d.cls l) (d.cls (slot t))) :
    ∃ i j m n, J u (num i) m ∧ J u (num j) n ∧ d.cls l = d.cls (entryName t i j) := by
  obtain ⟨i,hi⟩ := standardRecord (M := M) t l 0
  obtain ⟨j,hj⟩ := standardRecord (M := M) t l 1
  have lo := addr d.high 1 l (slot t)
  rw [d.mem_cls] at hit
  rw [slotNum] at lo hit
  have eq := addr d.high 0 l (entryName t i j)
  simp only [entryName,ordNum,valNum] at eq
  obtain ⟨v,w,e⟩ := bw _ _ _ _ _ _ _ tag hi hj rfl rfl rfl lo
    (by unfold block; rw [← numCons]; exact addr d.high _ _ _)
    (by unfold block; rw [← numCons]; exact addr d.high _ _ _) eq hit
  obtain ⟨m,vm⟩ := (a.data.block _ (a.high i)).mp v
  obtain ⟨n,wn⟩ := (a.data.block _ (a.high j)).mp w
  refine ⟨i,j,m,n,vm,wn,d.eq_cls.mpr ?_⟩
  simp only [entryName,ordNum,valNum]
  exact e

include fw bw tag act in
private theorem plot : Plotted (a.labeling d s h).value f := by
  refine ⟨s.regular.part (s.base.cls (d.cls (slot t))),?_⟩
  intro x y z
  obtain ⟨i,vi,ei⟩ := a.represents d s h x
  obtain ⟨j,vj,ej⟩ := a.represents d s h y
  obtain ⟨l,vl,el⟩ := a.represents d s h z
  constructor
  · rintro ⟨p,hp,q,hq,g⟩
    obtain ⟨w,hw,ew⟩ := s.base.mem_cls.mp ((s.regular.mem _ _).mp hq)
    obtain ⟨r,rfl⟩ := d.rep w
    obtain ⟨i',j',m,n,vm,vn,e⟩ := a.readEntry d bw tag hw
    rw [e] at ew
    have pq := s.base.op (rawPair d fw (ordName i' j') (valName t i' j'))
    change s.base.cls (d.cls (ordName _ _)) = _ at ew
    rw [ew] at pq
    obtain ⟨ep,ez⟩ := G.op_unique pq (outerPair s.regular g)
    have xy := s.base.op (rawPair d fw i' j')
    rw [ep] at xy
    obtain ⟨ex,ey⟩ := G.op_unique xy (outerPair s.regular hp)
    have mx := (a.compare d s vm vi).1.mpr (ex.trans ei.symm)
    have ny := (a.compare d s vn vj).1.mpr (ey.trans ej.symm)
    rw [← mx,← ny]
    exact (a.compare d s vl (a.outLabel act vm vn)).1.mpr (el.trans ez.symm)
  intro value
  have ez := (a.compare d s vl (a.outLabel act vi vj)).1.mp value
  have xy := s.base.op (rawPair d fw i j)
  rw [ei,ej] at xy
  have pq := s.base.op (rawPair d fw (ordName i j) (valName t i j))
  rw [← ez,el] at pq
  have hp := Regular.pair xy x.val.property y.val.property
  have hq := Regular.pair pq hp z.val.property
  refine ⟨⟨_,hp⟩,Regular.restrictPair xy,⟨_,hq⟩,(s.regular.mem ..).mpr ?_,
    Regular.restrictPair pq⟩
  exact s.base.edge (a.storeEntry d fw tag vi vj)

include fw bw in
theorem plots : Plotted (a.labeling d s h).value add ∧
    Plotted (a.labeling d s h).value mul ∧ Plotted (a.labeling d s h).value pow :=
  ⟨a.plot d s h fw bw (t := 0) (zero_le _) (fun _ _ ↦ .inl ⟨rfl,rfl⟩),
   a.plot d s h fw bw (t := 1) (le_of_lt (num_lt.mpr (by decide)))
     (fun _ _ ↦ .inr (.inl ⟨rfl,rfl⟩)),
   a.plot d s h fw bw (t := 2) (le_refl _) (fun _ _ ↦ .inr (.inr ⟨rfl,rfl⟩))⟩

#print axioms plots
end Reading
end LTF.GROWTH.LocalTrial.Trace
