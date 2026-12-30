import TheoremE.Machine

/-! Translate the evaluator's polynomial transition patterns to bounded syntax. -/

namespace TheoremE.Machine
open YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig)

variable {Γ : Type} {B : SortContext sig} {s : Scope Γ B}
variable {a b c d : Γ → Nat}

def node (x : Num s a) (y : Num s b) : Num s (fun z ↦ pair (a z) (b z)) :=
  let t := x.add y
  ((t.mul t).add x).add (lit _ 1)

def mkOp (i : Num s a) :
    Num s (fun z ↦ op (a z)) :=
  node (lit _ 0) i

def mkDiagonal (i : Num s a) (e : Num s b) :
    Num s (fun z ↦ diagonal (a z) (b z)) :=
  node (lit _ 1) (node i e)

def mkPower (f : Num s a) :
    Num s (fun z ↦ power (a z)) :=
  node (lit _ 0) f

def mkFeed (e : Num s a) (x : Num s b) :
    Num s (fun z ↦ feed (a z) (b z)) :=
  node (lit _ 1) (node e x)

def mkApplyTo (x : Num s a) (k : Num s b) :
    Num s (fun z ↦ applyTo (a z) (b z)) :=
  node (lit _ 0) (node x k)

def mkRepeatAt (f : Num s a) (n : Num s b) (k : Num s c) :
    Num s (fun z ↦ repeatAt (a z) (b z) (c z)) :=
  node (lit _ 1) (node f (node n k))

def mkCall (f : Num s a) (x : Num s b) (k : Num s c) :
    Num s (fun z ↦ call (a z) (b z) (c z)) :=
  node (lit _ 0) (node f (node x k))

def mkRet (y : Num s a) (k : Num s b) :
    Num s (fun z ↦ ret (a z) (b z)) :=
  node (lit _ 1) (node y k)

def mkSelect (e : Num s a) (n : Num s b) (x : Num s c) (k : Num s d) :
    Num s (fun z ↦ select (a z) (b z) (c z) (d z)) :=
  node (lit _ 2) (node e (node n (node x k)))

def mkTimes (f : Num s a) (n : Num s b) (x : Num s c) (k : Num s d) :
    Num s (fun z ↦ times (a z) (b z) (c z) (d z)) :=
  node (lit _ 3) (node f (node n (node x k)))

def edgeCode : Represents Edge := by
  intro Γ B s m out left right
  let incCase : Check s (fun z ↦ ∃ x k,
      m z = call 0 x k ∧ out z = ret (x+1) k) := by
    let x := (here s).up
    let k := (here s.push)
    let src := mkCall (lit _ 0) x k
    let dst := mkRet (x.add (lit _ 1)) k
    let both := (left.up.up.eq src).and (right.up.up.eq dst)
    exact someVal (someVal both)
  let openOpCase : Check s (fun z ↦ ∃ i f k,
      m z = call (op i) f k ∧ out z = ret (diagonal i (power f)) k) := by
    let i := (here s).up.up
    let f := (here s.push).up
    let k := (here s.push.push)
    let src := mkCall (mkOp i) f k
    let dst := mkRet (mkDiagonal i (mkPower f)) k
    let both := (left.up.up.up.eq src).and (right.up.up.up.eq dst)
    exact someVal (someVal (someVal both))
  let argCase : Check s (fun z ↦ ∃ i e a k,
      m z = call (diagonal (i+1) e) a k ∧ out z = ret (diagonal i (feed e a)) k) := by
    let i := (here s).up.up.up
    let e := (here s.push).up.up
    let a := (here s.push.push).up
    let k := (here s.push.push.push)
    let src := mkCall (mkDiagonal (i.add (lit _ 1)) e) a k
    let dst := mkRet (mkDiagonal i (mkFeed e a)) k
    let both := (left.up.up.up.up.eq src).and (right.up.up.up.up.eq dst)
    exact someVal (someVal (someVal (someVal both)))
  let baseCase : Check s (fun z ↦ ∃ e x k,
      m z = call (diagonal 0 e) x k ∧ out z = select e x x k) := by
    let e := (here s).up.up
    let x := (here s.push).up
    let k := (here s.push.push)
    let src := mkCall (mkDiagonal (lit _ 0) e) x k
    let dst := mkSelect e x x k
    let both := (left.up.up.up.eq src).and (right.up.up.up.eq dst)
    exact someVal (someVal (someVal both))
  let powCase : Check s (fun z ↦ ∃ f n x k,
      m z = select (power f) n x k ∧ out z = times f (n+1) x k) := by
    let f := (here s).up.up.up
    let n := (here s.push).up.up
    let x := (here s.push.push).up
    let k := (here s.push.push.push)
    let src := mkSelect (mkPower f) n x k
    let dst := mkTimes f (n.add (lit _ 1)) x k
    let both := (left.up.up.up.up.eq src).and (right.up.up.up.up.eq dst)
    exact someVal (someVal (someVal (someVal both)))
  let feedArgCase : Check s (fun z ↦ ∃ e a n x k,
      m z = select (feed e a) n x k ∧ out z = select e n a (applyTo x k)) := by
    let e := (here s).up.up.up.up
    let a := (here s.push).up.up.up
    let n := (here s.push.push).up.up
    let x := (here s.push.push.push).up
    let k := (here s.push.push.push.push)
    let src := mkSelect (mkFeed e a) n x k
    let dst := mkSelect e n a (mkApplyTo x k)
    let both := (left.up.up.up.up.up.eq src).and (right.up.up.up.up.up.eq dst)
    exact someVal (someVal (someVal (someVal (someVal both))))
  let doneCase : Check s (fun z ↦ ∃ f x k,
      m z = times f 0 x k ∧ out z = ret x k) := by
    let f := (here s).up.up
    let x := (here s.push).up
    let k := (here s.push.push)
    let src := mkTimes f (lit _ 0) x k
    let dst := mkRet x k
    let both := (left.up.up.up.eq src).and (right.up.up.up.eq dst)
    exact someVal (someVal (someVal both))
  let moreCase : Check s (fun z ↦ ∃ f n x k,
      m z = times f (n+1) x k ∧ out z = call f x (repeatAt f n k)) := by
    let f := (here s).up.up.up
    let n := (here s.push).up.up
    let x := (here s.push.push).up
    let k := (here s.push.push.push)
    let src := mkTimes f (n.add (lit _ 1)) x k
    let dst := mkCall f x (mkRepeatAt f n k)
    let both := (left.up.up.up.up.eq src).and (right.up.up.up.up.eq dst)
    exact someVal (someVal (someVal (someVal both)))
  let resumeCase : Check s (fun z ↦ ∃ g x k,
      m z = ret g (applyTo x k) ∧ out z = call g x k) := by
    let g := (here s).up.up
    let x := (here s.push).up
    let k := (here s.push.push)
    let src := mkRet g (mkApplyTo x k)
    let dst := mkCall g x k
    let both := (left.up.up.up.eq src).and (right.up.up.up.eq dst)
    exact someVal (someVal (someVal both))
  let countCase : Check s (fun z ↦ ∃ y f n k,
      m z = ret y (repeatAt f n k) ∧ out z = times f n y k) := by
    let y := (here s).up.up.up
    let f := (here s.push).up.up
    let n := (here s.push.push).up
    let k := (here s.push.push.push)
    let src := mkRet y (mkRepeatAt f n k)
    let dst := mkTimes f n y k
    let both := (left.up.up.up.up.eq src).and (right.up.up.up.up.eq dst)
    exact someVal (someVal (someVal (someVal both)))
  let rules := incCase.or
    (openOpCase.or
    (argCase.or
    (baseCase.or
    (powCase.or
    (feedArgCase.or
    (doneCase.or
    (moreCase.or
    (resumeCase.or countCase))))))))
  refine rules.rest ?_
  intro z
  constructor
  · intro h
    generalize m z = l, out z = r at h ⊢
    rcases h with ⟨_, _, rfl, rfl⟩ |
      ⟨_, _, _, rfl, rfl⟩ |
      ⟨_, _, _, _, rfl, rfl⟩ |
      ⟨_, _, _, rfl, rfl⟩ |
      ⟨_, _, _, _, rfl, rfl⟩ |
      ⟨_, _, _, _, _, rfl, rfl⟩ |
      ⟨_, _, _, rfl, rfl⟩ |
      ⟨_, _, _, _, rfl, rfl⟩ |
      ⟨_, _, _, rfl, rfl⟩ |
      ⟨_, _, _, _, rfl, rfl⟩
    · exact .inc ..
    · exact .openOp ..
    · exact .arg ..
    · exact .base ..
    · exact .pow ..
    · exact .feedArg ..
    · exact .done ..
    · exact .more ..
    · exact .resume ..
    · exact .count ..
  · intro h
    generalize m z = l, out z = r at h ⊢
    cases h with
    | inc x k =>
      left
      exact ⟨x, k, rfl, rfl⟩
    | openOp i f k =>
      iterate 1 right
      left
      exact ⟨i, f, k, rfl, rfl⟩
    | arg i e a k =>
      iterate 2 right
      left
      exact ⟨i, e, a, k, rfl, rfl⟩
    | base e x k =>
      iterate 3 right
      left
      exact ⟨e, x, k, rfl, rfl⟩
    | pow f n x k =>
      iterate 4 right
      left
      exact ⟨f, n, x, k, rfl, rfl⟩
    | feedArg e a n x k =>
      iterate 5 right
      left
      exact ⟨e, a, n, x, k, rfl, rfl⟩
    | done f x k =>
      iterate 6 right
      left
      exact ⟨f, x, k, rfl, rfl⟩
    | more f n x k =>
      iterate 7 right
      left
      exact ⟨f, n, x, k, rfl, rfl⟩
    | resume g x k =>
      iterate 8 right
      left
      exact ⟨g, x, k, rfl, rfl⟩
    | count y f n k =>
      iterate 9 right
      exact ⟨y, f, n, k, rfl, rfl⟩

end TheoremE.Machine
