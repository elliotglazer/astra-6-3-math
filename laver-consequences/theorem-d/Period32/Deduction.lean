import Period32.Closed

/-! A quantitative deduction theorem in the Hilbert calculus used for Theorem D. -/
namespace Period32.Deduction
open Period32.Closed Q5Bounds.Q5.Lower LaverWA0 WholenessProof
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

def plus (T : Theory lang) (a : Sentence lang) : Theory lang := fun s ↦ T s ∨ s = a

variable {T : Theory lang} {a : Sentence lang} {F : SortContext lang}
  {p q b : OpenFormula lang F} {S : Nat}

private def liftImp (b : OpenFormula lang F) (d : HilbertDerivation T F p) :
    HilbertDerivation T F (b.imp p) :=
  .modus_ponens d (.logical_axiom (.weakening p b))

private def dist (d : HilbertDerivation T F (b.imp p))
    (e : HilbertDerivation T F (b.imp (p.imp q))) : HilbertDerivation T F (b.imp q) :=
  .modus_ponens d (.modus_ponens e (.logical_axiom (.implication_distribution b p q)))

private def ident (b : OpenFormula lang F) : HilbertDerivation T F (b.imp b) :=
  dist (.logical_axiom (.weakening b b)) (.logical_axiom (.weakening b (b.imp b)))

private theorem liftSize (ha : formulaSize a ≤ S) (d : HilbertDerivation T F p)
    (hd : proofSize d ≤ S) :
    proofSize (liftImp (put a F) d) ≤ proofSize d * (128*(S+1)) := by
  have := conclusionCost d
  have := Nat.le_mul_of_pos_left (128*(S+1)) (show 0 < proofSize d by omega)
  simp only [liftImp,proofSize,annotationSize,formulaSize,size]
  omega

private theorem gen {r : lang.SortSymbol} {p : OpenFormula lang (r::F)}
    (ha : formulaSize a ≤ S) (hc : F.length + formulaSize (p.forallFreeTop r) + 1 ≤ S)
    (d : HilbertDerivation T (r::F) ((put a (r::F)).imp p)) :
    ∃ e : HilbertDerivation T F ((put a F).imp (p.forallFreeTop r)),
      proofSize e ≤ proofSize d + 128*(S+1) := by
  have vac : ∃ u : HilbertDerivation T F
      ((put a F).imp ((put a (r::F)).forallFreeTop r)),
      proofSize u = F.length +
        formulaSize ((put a F).imp ((put a (r::F)).forallFreeTop r)) + 1 := by
    rw [← weak]
    exact ⟨.logical_axiom (.vacuous_forall r (put a F)), rfl⟩
  obtain ⟨u,hu⟩ := vac
  refine ⟨dist u (liftImp (put a F) (.modus_ponens (.forall_generalization d)
    (.logical_axiom (.forall_distribution r (put a (r::F)) p)))),?_⟩
  have hq := quantified (F:=F) (r:=r) a
  have eq : formulaSize (((put a (r::F)).imp p).forallFreeTop r) =
      formulaSize ((put a (r::F)).forallFreeTop r) + formulaSize (p.forallFreeTop r) := by
    change formulaSize ((put a (r::F)).abstractFreeTop) +
      formulaSize (p.abstractFreeTop) + 1 + 1 =
      formulaSize ((put a (r::F)).abstractFreeTop) + 1 + (formulaSize (p.abstractFreeTop) + 1)
    omega
  simp only [dist,liftImp,proofSize,annotationSize,hu,formulaSize,size,eq]
  omega

private theorem unary {s f g x y z : Nat} (ha : s ≤ S) (hd : f+g+1+(x+y) ≤ S)
    (hu : z ≤ y * (128*(S+1))) :
    f+(s+g+1)+1+(x+z) ≤ (f+g+1+(x+y)) * (128*(S+1)) := by
  simp only [Nat.add_mul,Nat.one_mul]
  omega

theorem deduct (ha : formulaSize a ≤ S) (d : HilbertDerivation (plus T a) F p)
    (hd : proofSize d ≤ S) :
    ∃ e : HilbertDerivation T F ((put a F).imp p),
      proofSize e ≤ proofSize d * (128*(S+1)) := by
  induction d with
  | logical_axiom ax =>
    exact ⟨_,liftSize ha (.logical_axiom ax) hd⟩
  | @theory_axiom F s h =>
    rcases h with h|rfl
    · exact ⟨_,liftSize ha (.theory_axiom h) hd⟩
    · refine ⟨ident (put s F),?_⟩
      simp only [ident,dist,proofSize,annotationSize,formulaSize,Nat.add_zero] at hd ⊢
      change F.length + formulaSize (put s F) + 1 ≤ S at hd
      have := Nat.le_mul_of_pos_left (128*(S+1))
        (show 0 < F.length + formulaSize (put s F) + 1 by omega)
      unfold put at *
      omega
  | @modus_ponens F p q d e ih jh =>
    have cp := conclusionCost d
    have cq := conclusionCost e
    simp only [formulaSize] at cq
    rw [proofSize] at hd ⊢
    obtain ⟨u,hu⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := jh (by omega)
    refine ⟨dist u v,?_⟩
    simp only [dist,proofSize,annotationSize,formulaSize,size,Nat.add_mul,Nat.one_mul]
    omega
  | forall_generalization d ih =>
    rw [proofSize] at hd ⊢
    obtain ⟨u,hu⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := gen ha (by omega) u
    refine ⟨v,?_⟩
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  | @free_strengthening F r p d ih =>
    rw [proofSize] at hd ⊢
    have step := ih (by omega)
    rw [← weak] at step
    obtain ⟨u,hu⟩ := step
    refine ⟨.free_strengthening (formula := (put a F).imp p) u,?_⟩
    simp only [proofSize,formulaSize,size]
    simpa only [Nat.zero_add] using! unary (y:=proofSize d) (x:=0) (g:=formulaSize p)
      (f:=F.length) ha (by simpa only [Nat.zero_add] using hd) hu
  | @free_substitution F G θ p d ih =>
    rw [proofSize] at hd ⊢
    obtain ⟨u,hu⟩ := ih (by omega)
    have eq : ((put a F).imp p).substituteFree θ =
        (put a G).imp (p.substituteFree θ) :=
      congrArg (fun x ↦ Formula.imp x (p.substituteFree θ)) (sub a θ)
    rw [← eq]
    refine ⟨.free_substitution θ u,?_⟩
    rw [proofSize,eq]
    rw [formulaSize,size]
    exact unary ha hd hu

/-- If the assumption itself would exceed the charge, every theory leaf
must already be available in the original theory. -/
theorem erase (d : HilbertDerivation (plus T a) F p) (lt : proofSize d < formulaSize a) :
    ∃ e : HilbertDerivation T F p, proofSize e = proofSize d := by
  induction d with
  | logical_axiom ax => exact ⟨.logical_axiom ax,rfl⟩
  | @theory_axiom F s h =>
    rcases h with h|rfl
    · exact ⟨.theory_axiom h,rfl⟩
    · change F.length + formulaSize (put s F) + 1 + 0 < formulaSize s at lt
      rw [size] at lt
      omega
  | modus_ponens d e ih jh =>
    rw [proofSize] at lt
    obtain ⟨u,hu⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := jh (by omega)
    exact ⟨.modus_ponens u v,by simp only [proofSize,hu,hv]⟩
  | forall_generalization d ih =>
    rw [proofSize] at lt
    obtain ⟨u,hu⟩ := ih (by omega)
    exact ⟨.forall_generalization u,by simp only [proofSize,hu]⟩
  | free_strengthening d ih =>
    rw [proofSize] at lt
    obtain ⟨u,hu⟩ := ih (by omega)
    exact ⟨.free_strengthening u,by simp only [proofSize,hu]⟩
  | free_substitution θ d ih =>
    rw [proofSize] at lt
    obtain ⟨u,hu⟩ := ih (by omega)
    exact ⟨.free_substitution θ u,by simp only [proofSize,hu]⟩

end Period32.Deduction
