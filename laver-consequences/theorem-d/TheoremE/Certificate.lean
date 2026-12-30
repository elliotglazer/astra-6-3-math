import TheoremE.Encoding

/-! The numerical matrix says that the full sweep succeeds and that its result
plus two fits in the outer witness. Its syntax does not refer to a Laver table. -/

namespace TheoremE
open Q5Bounds.Q5.Lower MatrixEval LaverWA0
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)

variable {b : Book} {M w : Nat}

/-- A description of the starting number, so its unary numeral need not appear. -/
abbrev Start (M : Nat) :=
  ∀ {Γ : Type} {B : SortContext sig} {s : Scope Γ B} {u : Γ → Nat},
    Num s u → Check s (fun g ↦ u g = M)

def root : Scope Unit [N] where
  env _ w := bind (Env.empty (M := fullModel)) w
  cap := .bvar .here
  value _ _ := rfl

def finish (e : b.Encoding) (start : Start M) :
    Check root.push (fun z ↦ ∃ r s v, b.Sweep M r s v ∧ v+2 = z.2) := by
  let u := here root
  let m := here root.push
  let r := here root.push.push
  let s := here root.push.push.push
  let v := here root.push.push.push.push
  let pre := iterate (Book.scan e.cell) m.up m.up r
  let middle := Book.scan e.cell r.up s
  let count := ((lit _ 3).mul s).add (lit _ 3)
  let last := iterate (Book.scan e.cell) count.up s.up v
  let pad := (v.add (lit _ 2)).eq u.up.up.up.up
  let endScan := someVal (last.and pad)
  let phases := someVal (pre.and (someVal (middle.and endScan)))
  refine (someVal ((start m).and phases)).rest ?_
  intro z
  constructor
  · rintro ⟨i,eq,r,h,s,k,v,l,p⟩
    change i = M at eq
    subst i
    exact ⟨r,s,v,⟨h,k,l⟩,p⟩
  · rintro ⟨r,s,v,⟨h,k,l⟩,p⟩
    exact ⟨M,rfl,r,h,s,k,v,l,p⟩

def certificate (e : b.Encoding) (start : Start M) : Matrix :=
  (someVal (s := root) (finish e start)).form

theorem bounded (e : b.Encoding) (start : Start M) :
    RawEndpoint.Bounded (certificate e start) :=
  (someVal (s := root) (finish e start)).bounded

theorem decode (e : b.Encoding) (start : Start M) (h : witnessed (certificate e start) w) :
    ∃ r s v, b.Sweep M r s v ∧ v+2 ≤ w := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨r,s,v,run,pad⟩ := (finish e start).sound ((),u) w h
  have bound : u < w+1 := (limit_iff ..).mp hu
  change v+2 = u at pad
  exact ⟨r,s,v,run,pad.trans_le (Nat.le_of_lt_succ bound)⟩

theorem encode (e : b.Encoding) (start : Start M) {r s v} (run : b.Sweep M r s v) :
    ∃ k, ∀ w ≥ k, witnessed (certificate e start) w :=
  (someVal (s := root) (finish e start)).complete () ⟨v+2,r,s,v,run,rfl⟩

/-- The certificate has precisely the intended existence condition. -/
theorem certificate_iff (e : b.Encoding) (start : Start M) :
    (∃ w, witnessed (certificate e start) w) ↔ ∃ r s v, b.Sweep M r s v := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨r,s,v,run,_⟩ := decode e start h
    exact ⟨r,s,v,run⟩
  · rintro ⟨r,s,v,run⟩
    obtain ⟨k,h⟩ := encode e start run
    exact ⟨k,h k le_rfl⟩

end TheoremE
