import Period32.Table
import TheoremE.Certificate

/-! One fixed bounded matrix in the arithmetic language of Goucher's Request.
There is no function symbol for the Laver operation or for exponentiation. -/
namespace Period32
open TheoremE Q5Bounds Q5.Lower MatrixEval LaverWA0
open YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)

variable {Γ : Type} {B : SortContext sig} {s : Scope Γ B}
variable {m a b i j k : Γ → Nat}

structure ArrayCode (s : Scope Γ B) (m a b : Γ → Nat) where
  size : Num s m
  first : Num s a
  second : Num s b

namespace ArrayCode
variable (c : ArrayCode s m a b)

def up : ArrayCode s.push (fun z ↦ m z.1) (fun z ↦ a z.1) (fun z ↦ b z.1) :=
  ⟨c.size.up,c.first.up,c.second.up⟩

/-- Bind the entry at (x,y) and verify the rest of the formula in the extended scope. -/
def get (x : Num s i) (y : Num s j) {P : Γ × Nat → Prop} (body : Check s.push P) :
    Check s (fun z ↦ P (z,entry (m z) (a z) (b z) (i z) (j z))) := by
  let idx := (c.size.mul x).add y
  let read := readDigit c.first.up c.second.up idx.up (here s)
  refine (someVal (read.and body)).rest ?_
  intro z
  change (∃ v, entry (m z) (a z) (b z) (i z) (j z) = v ∧ P (z,v)) ↔ _
  simp only [exists_eq_left']

def succTest (x : Num s i) :
    Check s (fun z ↦
      let v := entry (m z) (a z) (b z) (i z) 1
      (i z+1 < m z ∧ v = i z+1) ∨ (i z+1 = m z ∧ v = 0)) := by
  let t := x.add (lit _ 1)
  let v := here s
  exact c.get x (lit _ 1) (((t.up.lt c.size.up).and (v.eq t.up)).or
    ((t.up.eq c.size.up).and (v.eq (lit _ 0))))

def distribute (x : Num s i) (y : Num s j) (z : Num s k) :
    Check s (fun g ↦
      let f := entry (m g) (a g) (b g)
      f (i g) (f (j g) (k g)) = f (f (i g) (j g)) (f (i g) (k g))) := by
  let u := here s
  let v := here s.push
  let w := here s.push.push
  let r := here s.push.push.push
  let t := here s.push.push.push.push
  let rhs := c.up.up.up.up.get v.up.up w.up (r.up.eq t)
  let lhs := c.up.up.up.get x.up.up.up u.up.up rhs
  exact c.get y z (c.up.get x.up y.up (c.up.up.get x.up.up z.up.up lhs))

def pass : Check s (fun g ↦ Pass (m g) (entry (m g) (a g) (b g))) := by
  let x := here s
  let y := here s.push
  let z := here s.push.push
  let range := allBelow c.size (allBelow c.size.up
    (c.up.up.get x.up y (z.lt c.size.up.up.up)))
  let one := allBelow c.size (c.up.succTest x)
  let law := allBelow c.size (allBelow c.size.up (allBelow c.size.up.up
    (c.up.up.up.distribute x.up.up y.up z)))
  let test := c.get (lit _ 1) (lit _ 16) ((lit _ 0).lt x)
  refine (((lit _ 16).lt c.size).and ((range.and (one.and law)).and test)).rest ?_
  exact fun _ ↦ ⟨fun ⟨h,⟨p,q,r⟩,t⟩ ↦ ⟨h,⟨p,q,r⟩,t⟩,
    fun ⟨h,⟨p,q,r⟩,t⟩ ↦ ⟨h,⟨p,q,r⟩,t⟩⟩

end ArrayCode

/-- Guess the size and the two beta parameters. No exponentiation,
period computation or external condition on the size is needed. -/
def test : Check root.push (fun z ↦ ∃ a b, Pass z.2 (entry z.2 a b)) := by
  let size := here root
  let u := here root.push
  let v := here root.push.push
  let t := ArrayCode.mk size.up.up u.up v
  exact someVal (someVal t.pass)

def matrix : Matrix := (someVal test).form

theorem bounded : RawEndpoint.Bounded matrix := (someVal test).bounded

theorem read {w : Nat} (hw : witnessed matrix w) :
    ∃ d, 2^d ≤ w ∧ 32 ≤ period d 1 := by
  obtain ⟨s,lt,h⟩ := hw
  have bound : s < w+1 := (limit_iff ..).mp lt
  obtain ⟨_,_,ok⟩ := test.sound ((),s) w h
  obtain ⟨d,_,eq,hit⟩ := decode ok
  exact ⟨d,eq ▸ Nat.le_of_lt_succ bound,hit⟩

theorem exact_iff : (∃ w, witnessed matrix w) ↔ ∃ d, 32 ≤ period d 1 := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨d,_,hit⟩ := read h
    exact ⟨d,hit⟩
  · rintro ⟨d,h⟩
    obtain ⟨w,ok⟩ := (someVal test).complete () ⟨2^d,encode h⟩
    exact ⟨w,ok w le_rfl⟩

end Period32
