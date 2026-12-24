import TheoremE.Encoding
import TheoremE.Instructions

/-! A syntax in Type for the seven constructors of Mathlib's Nat.Primrec.
Its compiler produces actual bounded formulas, with no choice of representatives. -/

namespace TheoremE
open YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig)

inductive PR where
  | zero | succ | left | right
  | mkPair (f g : PR)
  | comp (f g : PR)
  | prec (f g : PR)

namespace PR

def recVal (f g : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => f a
  | i+1 => g (Nat.pair a (Nat.pair i (recVal f g a i)))

def eval : PR → Nat → Nat
  | .zero, _ => 0
  | .succ, n => n+1
  | .left, n => n.unpair.1
  | .right, n => n.unpair.2
  | .mkPair f g, n => Nat.pair (eval f n) (eval g n)
  | .comp f g, n => eval f (eval g n)
  | .prec f g, n => recVal (eval f) (eval g) n.unpair.1 n.unpair.2

def join : Ternary (fun a b n ↦ Nat.pair a b = n) := by
  intro Γ B s f g h x y n
  let a := (x.lt y).and (((y.mul y).add x).eq n)
  let b := (y.le x).and ((((x.mul x).add x).add y).eq n)
  exact (a.or b).rest fun _ ↦ by dsimp only [Nat.pair]; split <;> omega

abbrev Graph (f : Nat → Nat) := Represents (fun x y ↦ f x = y)

def combine {f g : Nat → Nat} (a : Graph f) (b : Graph g) :
    Graph (fun n ↦ Nat.pair (f n) (g n)) := by
  intro Γ B s u v x y
  let i := here s
  let j := here s.push
  let p := (a x.up.up i.up).and ((b x.up.up j).and (join i.up j y.up.up))
  refine (someVal (someVal p)).rest ?_
  intro z
  change (∃ i j, f (u z) = i ∧ g (u z) = j ∧ Nat.pair i j = v z) ↔ _
  constructor
  · rintro ⟨i,j,rfl,rfl,q⟩
    exact q
  · exact fun h ↦ ⟨_,_,rfl,rfl,h⟩

def compose {f g : Nat → Nat} (a : Graph f) (b : Graph g) :
    Graph (fun n ↦ f (g n)) := by
  intro Γ B s u v x y
  let i := here s
  refine (someVal ((b x.up i).and (a i y.up))).rest ?_
  intro z
  change (∃ i, g (u z) = i ∧ f i = v z) ↔ _
  simp only [exists_eq_left']

open Machine (node pair pair_eq)

def Advance (g : Nat → Nat) (x y : Nat) :=
  ∃ a i t, x = pair a (pair i t) ∧ y = pair a (pair (i+1) (g (Nat.pair a (Nat.pair i t))))

def advance {g : Nat → Nat} (code : Graph g) : Represents (Advance g) := by
  intro Γ B s f h x y
  let a := here s
  let i := here s.push
  let t := here s.push.push
  let src := (node a.up.up (node i.up t)).eq x.up.up.up
  let j := here s.push.push.push
  let k := here s.push.push.push.push
  let z := here s.push.push.push.push.push
  let dst := node a.up.up.up.up.up (node (i.up.up.up.up.add (lit _ 1)) z)
  let result := someVal ((code k.up z).and (dst.eq y.up.up.up.up.up.up))
  let arg := someVal ((join a.up.up.up.up j.up k).and result)
  let step := someVal ((join i.up.up t.up j).and arg)
  refine (someVal (someVal (someVal (src.and step)))).rest ?_
  intro q
  dsimp only [Advance]
  simp only [exists_eq_left']
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr eq_comm eq_comm

theorem path {f g : Nat → Nat} (a n y : Nat) :
    Loop (Advance g) n (pair a (pair 0 (f a))) (pair a (pair n y)) ↔
    recVal f g a n = y := by
  let cfg := fun j ↦ pair a (pair j (recVal f g a j))
  constructor
  · intro run
    obtain ⟨t,first,last,h⟩ := run.trace
    have trace (i) (le : i ≤ n) : t i = cfg i := by
      induction i with
      | zero => exact first
      | succ i ih =>
        obtain ⟨b,j,x,hx,hy⟩ := h i le
        have e := (ih (by omega)).symm.trans hx
        simp only [cfg,pair_eq] at e
        obtain ⟨rfl,rfl,rfl⟩ := e
        exact hy
    exact (pair_eq.mp (pair_eq.mp ((trace n le_rfl).symm.trans last)).2).2
  · rintro rfl
    exact loopOf cfg n (fun i _ ↦ ⟨a,i,recVal f g a i,rfl,rfl⟩)

def recursion {f g : Nat → Nat} (base : Graph f) (step : Graph g) :
    Graph (fun n ↦ recVal f g n.unpair.1 n.unpair.2) := by
  intro Γ B s u v x y
  let a := here s
  let n := here s.push
  let t := here s.push.push
  let src := node a.up.up (node (lit _ 0) t)
  let dst := node a.up.up (node n.up y.up.up.up)
  let run := iterate (advance step) n.up src dst
  let init := someVal ((base a.up.up t).and run)
  refine (someVal (someVal ((join a.up n x.up.up).and init))).rest ?_
  intro z
  dsimp only
  constructor
  · rintro ⟨a,n,eq,t,rfl,h⟩
    rw [← eq, Nat.unpair_pair]
    exact (path ..).mp h
  · exact fun h ↦ ⟨_,_,Nat.pair_unpair _,_,rfl,(path ..).mpr h⟩

def compile : (p : PR) → Graph p.eval
  | .zero => fun _ y ↦ (lit _ 0).eq y
  | .succ => fun x y ↦ (x.add (lit _ 1)).eq y
  | .left => by
    intro x y
    refine (someVal (join y.up (here _) x.up)).rest ?_
    intro z
    dsimp only [eval]
    constructor
    · rintro ⟨i,h⟩
      rw [← h,Nat.unpair_pair]
    · intro h
      rw [← h]
      exact ⟨_,Nat.pair_unpair _⟩
  | .right => by
    intro x y
    refine (someVal (join (here _) y.up x.up)).rest ?_
    intro z
    dsimp only [eval]
    constructor
    · rintro ⟨i,h⟩
      rw [← h,Nat.unpair_pair]
    · intro h
      rw [← h]
      exact ⟨_,Nat.pair_unpair _⟩
  | .mkPair f g => combine (compile f) (compile g)
  | .comp f g => compose (compile f) (compile g)
  | .prec f g => recursion (compile f) (compile g)

end PR
end TheoremE
