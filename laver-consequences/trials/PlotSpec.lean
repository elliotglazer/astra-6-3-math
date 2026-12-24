import BoundedSearch

/-! A coded graph on all internal naturals. Entries with nonnumeric
coordinates are irrelevant. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.B.ArithGraph

def Draw {X : Type} (r : X → X → Prop) (g x y z : X) :=
  ∃ p, Pair r p x y ∧ Entry r g p z

def Plotted {X M : Type} {r : X → X → Prop} (f : Numbers r → M) (op : M → M → M) :=
  ∃ g, ∀ i j z : Numbers r, Draw r g i.val j.val z.val ↔ f z = op (f i) (f j)

def Computes {X M : Type} {r : X → X → Prop} (f : Numbers r → M) (op : M → M → M)
    (G : X → X → X → Prop) :=
  ∀ x y : Numbers r, ∃ z : Numbers r, f z = op (f x) (f y) ∧ ∀ v, G x.val y.val v ↔ v = z.val

end LTF.GROWTH.LocalTrial.Trace
