import Consequences.Scaling
import Consequences.Columns

namespace Consequences.Rows

structure Cutoff (T : Rows) where
  eqv : Nat → T.Row → T.Row → Prop
  refl : ∀ {s P}, eqv s P P
  symm : ∀ {s P Q}, eqv s P Q → eqv s Q P
  trans : ∀ {s P Q R}, eqv s P Q → eqv s Q R → eqv s P R
  weaken : ∀ {s t P Q}, t ≤ s → eqv s P Q → eqv t P Q
  lift : ∀ R {s P Q}, eqv s P Q → eqv (T.act R s) (T.app R P) (T.app R Q)
  right : ∀ R {s P Q}, eqv s P Q → eqv s (T.app P R) (T.app Q R)
  read : ∀ {s P Q x}, eqv s P Q → T.act P x < s → T.act P x = T.act Q x
  agree : ∀ P Q, eqv (T.crit P) (T.app P Q) Q
  ld : ∀ P Q R, T.app P (T.app Q R) = T.app (T.app P Q) (T.app P R)
  comp_app : ∀ P Q R, T.app (T.comp P Q) R = T.app P (T.app Q R)
  app_comp : ∀ P Q R, T.app P (T.comp Q R) = T.comp (T.app P Q) (T.app P R)
  inflation : ∀ P x, x ≤ T.act P x

  crit_comp : ∀ P Q, T.crit (T.comp P Q) = min (T.crit P) (T.crit Q)
  crit_unit : T.crit T.unit = T.cap

variable {T : Rows}

structure Config (C : Cutoff T) where
  a : Nat
  b : Nat
  u : Nat
  δ : Nat
  K : T.Row
  z : T.Row
  g : T.Row
  h : T.Row
  one : 1 < a
  ad : a < δ
  db : δ < b
  bu : b < u
  g0 : T.act g 0 = 1
  g1 : T.act g 1 = a
  ch : T.crit h = 1
  h1 : T.act h 1 = a
  z_eq : z = T.app h g
  z0 : T.act z 0 = a
  z1 : T.act z 1 = δ
  za : T.act z a = b
  zd : T.act z δ < u
  k0 : T.act K 0 = a
  k1 : T.act K 1 = b
  ka : T.act K a = u
  kz : C.eqv δ K z

variable {C : Cutoff T}

structure Headroom (L : Config C) (x y : Nat) where
  R : T.Row
  A : T.Row
  cr : T.crit R = L.a
  ra : T.act R L.a = x
  a0 : T.act A 0 = 0
  a1 : T.act A 1 = x
  ax : T.act A x ≤ y
  ag : T.act (T.app A L.g) 1 = T.act R L.b
  bound : T.act R (T.act L.z L.δ) < T.act A L.a
  eqv : C.eqv (T.act R L.δ) (T.app A L.g) (T.app R L.z)

def Room (L : Config C) : Prop :=
  ∀ {x y}, L.u ≤ x → T.Step L.a x y → Nonempty (Headroom L x y)

/-- The remaining low calculations in (5), beyond those used for the line. -/
structure Supplement (C : Cutoff T) {j : T.Row} (L : Low T j) where
  δ : Nat
  S : T.Row
  ad : L.a < δ
  db : δ < L.b
  cs : T.crit S = 1
  s1 : T.act S 1 = L.a
  sa : T.act S L.a = L.u
  k_eq : L.k = T.app S L.g
  z1 : T.act (T.app (T.app L.g L.g) L.g) 1 = δ
  zd : T.act (T.app (T.app L.g L.g) L.g) δ < L.u
  zlt : T.act (T.app (T.app L.g L.g) L.g) δ < T.act L.g δ
  k1 : T.act L.k 1 = L.b
  kz : C.eqv δ L.k (T.app (T.app L.g L.g) L.g)
  kgg : C.eqv L.u L.k (T.comp L.g L.g)

end Consequences.Rows
