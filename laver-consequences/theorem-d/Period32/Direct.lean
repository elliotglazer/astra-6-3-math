import Period32.Spectrum
import Period32.Consistency

/-! Directly code a finite operation with an injective right translation
that violates the seven-leaf equation. No table indexing convention. -/
namespace Period32.Direct
open Power Q5Bounds Q5 Q5.Lower LDTerm TheoremD
open LaverWA0 RawEndpoint WholenessProof YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1IntrinsicQuantified (N)

def Pass (m x : Nat) (f : Nat → Nat → Nat) : Prop :=
  x < m ∧
  (∀ i < m, ∀ j < m, f i j < m) ∧
  (∀ i < m, ∀ j < m, ∀ k < m, f i (f j k) = f (f i j) (f i k)) ∧
  (∀ i < m, ∀ j < m, f i x = f j x → i = j) ∧
  f (f x (f x (f x (f x x)))) x ≠ x

theorem decode {m x : Nat} {f : Nat → Nat → Nat} (ok : Pass m x f) : Fits 7 m := by
  obtain ⟨hx,closed,ld,inj,ne⟩ := ok
  let op := fun a b : Fin m ↦ (⟨f a b,closed a a.isLt b b.isLt⟩ : Fin m)
  let a : Fin m := ⟨x,hx⟩
  have dist : LD op := fun i j k ↦ Fin.ext (ld i i.isLt j j.isLt k k.isLt)
  have cancel : Function.Injective (fun i ↦ op i a) :=
    fun i j e ↦ Fin.ext (inj i i.isLt j j.isLt (congrArg Fin.val e))
  exact ⟨op,a,dist,cancel,(detects dist cancel).mpr (fun e ↦ ne (congrArg Fin.val e))⟩

theorem encode {m : Nat} (ok : Fits 7 m) :
    ∃ a b x, Pass m x (entry m a b) := by
  obtain ⟨op,x,ld,inj,test⟩ := ok
  let f := fun i j ↦ if hi : i < m then
    if hj : j < m then (op ⟨i,hi⟩ ⟨j,hj⟩).val else 0 else 0
  obtain ⟨a,b,h⟩ := store m f
  have e (i j : Fin m) : entry m a b i j = (op i j).val := by
    rw [h i i.isLt j j.isLt]
    simp only [f,dif_pos i.isLt,dif_pos j.isLt]
  refine ⟨a,b,x,x.isLt,?_,?_,?_,?_⟩
  · intro i hi j hj
    exact (e ⟨i,hi⟩ ⟨j,hj⟩).trans_lt (op _ _).isLt
  · intro i hi j hj k hk
    let u : Fin m := ⟨i,hi⟩
    let v : Fin m := ⟨j,hj⟩
    let w : Fin m := ⟨k,hk⟩
    rw [e v w,e u v,e u w,e u (op v w),e (op u v) (op u w),ld]
  · intro i hi j hj he
    rw [e ⟨i,hi⟩ x,e ⟨j,hj⟩ x] at he
    exact congrArg Fin.val (inj (Fin.ext he))
  · rw [e x x,e x (op x x),e x (op x (op x x)),e x (op x (op x (op x x))),
      e (op x (op x (op x (op x x)))) x]
    exact fun bad ↦ (detects ld inj).mp test (Fin.ext bad)

open TheoremE MatrixEval
open Item1SchemaChallenge (sig)

variable {Γ : Type} {B : SortContext sig} {s : Scope Γ B}
  {m a b i j x : Γ → Nat}

def different (u : Num s i) (v : Num s j) : TheoremE.Check s (fun z ↦ i z ≠ j z) :=
  ((u.lt v).or (v.lt u)).rest fun _ ↦ by omega

def injective (c : ArrayCode s m a b) (u : Num s i) (v : Num s j) (p : Num s x) :
    TheoremE.Check s (fun z ↦
      entry (m z) (a z) (b z) (i z) (x z) = entry (m z) (a z) (b z) (j z) (x z) →
      i z = j z) := by
  let body := (different (here s).up (here s.push)).or (u.up.up.eq v.up.up)
  refine (c.get u p (c.up.get v.up p.up body)).rest ?_
  exact fun _ ↦ or_iff_not_imp_left.trans (by simp)

def violation (c : ArrayCode s m a b) (p : Num s x) :
    TheoremE.Check s (fun z ↦
      let f := entry (m z) (a z) (b z)
      f (f (x z) (f (x z) (f (x z) (f (x z) (x z))))) (x z) ≠ x z) := by
  let r := c.up.up.up.up.get (here s.push.push.push) p.up.up.up.up
    (different (here s.push.push.push.push) p.up.up.up.up.up)
  let q := c.up.up.up.get p.up.up.up (here s.push.push) r
  let t := c.up.up.get p.up.up (here s.push) q
  exact c.get p p (c.up.get p.up (here s) t)

def verify (c : ArrayCode s m a b) (p : Num s x) :
    TheoremE.Check s (fun z ↦ Pass (m z) (x z) (entry (m z) (a z) (b z))) := by
  let u := here s
  let v := here s.push
  let w := here s.push.push
  let range := allBelow c.size (allBelow c.size.up
    (c.up.up.get u.up v (w.lt c.size.up.up.up)))
  let law := allBelow c.size (allBelow c.size.up (allBelow c.size.up.up
    (c.up.up.up.distribute u.up.up v.up w)))
  let cancel := allBelow c.size (allBelow c.size.up (injective c.up.up u.up v p.up.up))
  exact (p.lt c.size).and (range.and (law.and (cancel.and (violation c p))))

def test : TheoremE.Check root.push (fun z ↦ ∃ a b x, Pass z.2 x (entry z.2 a b)) := by
  let size := here root
  let u := here root.push
  let v := here root.push.push
  let t := ArrayCode.mk size.up.up u.up v
  exact someVal (someVal (someVal (verify t.up (here root.push.push.push))))

def matrix : Matrix := (someVal test).form

theorem bounded : Bounded matrix := (someVal test).bounded

theorem read {w : Nat} (hw : witnessed matrix w) : ∃ m ≤ w, Fits 7 m := by
  obtain ⟨m,lt,h⟩ := hw
  have bound : m < w+1 := (limit_iff ..).mp lt
  obtain ⟨_,_,_,ok⟩ := test.sound ((),m) w h
  exact ⟨m,Nat.le_of_lt_succ bound,decode ok⟩

theorem exact_iff : (∃ w, witnessed matrix w) ↔ ∃ m, Fits 7 m := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨m,_,ok⟩ := read h
    exact ⟨m,ok⟩
  · rintro ⟨m,ok⟩
    obtain ⟨w,hw⟩ := (someVal test).complete () ⟨m,encode ok⟩
    exact ⟨w,hw w le_rfl⟩

end Period32.Direct
