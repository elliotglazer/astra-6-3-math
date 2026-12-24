import Q5Bounds.Q5.Lower.Request

/-! Context changes on a closed assumption and the cost of quantifying it. -/
namespace Period32.Closed
open Q5Bounds.Q5.Lower LaverWA0 WholenessProof
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

variable {F G B C : SortContext lang} {r : lang.SortSymbol}

abbrev put (a : Sentence lang) (F : SortContext lang) : OpenFormula lang F :=
  Formula.fromSentence a

theorem asSub (a : Sentence lang) :
    put a F = a.substituteMapped VariableSubstitution.boundId VariableSubstitution.empty := by
  cases F with
  | nil =>
    have e : @VariableSubstitution.empty lang [] [] = @VariableSubstitution.freeId lang [] [] := by
      funext _ v; cases v
    rw [e,Formula.substituteMapped_id]
    rfl
  | cons r F =>
    change a.renameMapped VariableRenaming.id VariableRenaming.empty = _
    rw [← Formula.substituteMapped_of_renaming]
    congr 1
    funext _ v; cases v

theorem empty (a : Sentence lang) : put a [] = a := rfl

theorem sub (a : Sentence lang) (θ : VariableSubstitution lang F [] G) :
    (put a F).substituteFree θ = put a G := by
  change (put a F).substituteMapped VariableSubstitution.boundId θ = _
  rw [asSub,asSub,Formula.substituteMapped_comp]
  congr 1
  funext _ v; cases v

theorem weak (a : Sentence lang) (r : lang.SortSymbol) :
    (put a F).weakenFree r = put a (r::F) := by
  change (put a F).renameMapped VariableRenaming.id (VariableRenaming.weaken r) = _
  rw [← Formula.substituteMapped_of_renaming]
  exact sub (F := F) a (VariableSubstitution.of_renaming (VariableRenaming.weaken r))

mutual
private theorem trm {r : lang.SortSymbol} (t : Term lang B [] r) :
    termSize (t.renameMapped VariableRenaming.id (VariableRenaming.empty (Γ := F))) =
      termSize t := by
  cases t with
  | bvar => rfl
  | fvar v => cases v
  | app _ a => exact congrArg (· + 1) (arg a)

private theorem arg {R} (a : Arguments lang B [] R) :
    argsSize (a.renameMapped VariableRenaming.id (VariableRenaming.empty (Γ := F))) =
      argsSize a := by
  cases a with
  | nil => rfl
  | cons t u => exact congrArg₂ Nat.add (trm t) (arg u)
end

private theorem sizeAux {B : SortContext lang} (p : Formula lang B []) :
    formulaSize (p.renameMapped VariableRenaming.id (VariableRenaming.empty (Γ := F))) =
      formulaSize p := by
  cases p with
  | truth | falsum => rfl
  | rel _ a => exact congrArg (· + 1) (arg a)
  | equal t u => exact congrArg (· + 1) (congrArg₂ Nat.add (trm t) (trm u))
  | neg p => exact congrArg (· + 1) (sizeAux p)
  | conj p q | disj p q | imp p q | iff p q =>
    exact congrArg (· + 1) (congrArg₂ Nat.add (sizeAux p) (sizeAux q))
  | forallE _ p | existsE _ p =>
    simp only [Formula.renameMapped,VariableRenaming.lift_id,formulaSize]
    exact congrArg (· + 1) (sizeAux p)

termination_by formulaSize p
decreasing_by
  all_goals subst_vars; simp only [formulaSize]; omega

theorem size (a : Sentence lang) : formulaSize (put a F) = formulaSize a := by
  cases F with
  | nil => rfl
  | cons r F => exact sizeAux (F := r::F) a

private def Good (ρ : VariableSubstitution lang B C F) : Prop :=
  ∀ {r} (i : Variable B r), ∃ j : Variable C r, ρ i = .bvar j ∧ j.index ≤ i.index + 1

private theorem lift {ρ : VariableSubstitution lang B C F} (ok : Good ρ)
    (r : lang.SortSymbol) : Good (VariableSubstitution.liftBound r ρ) := by
  intro _ i
  cases i with
  | here => exact ⟨.here,rfl,Nat.le_succ _⟩
  | there v =>
    obtain ⟨w,eq,le⟩ := ok v
    refine ⟨.there w,?_,Nat.succ_le_succ le⟩
    simp only [VariableSubstitution.liftBound,eq,Term.weakenBound_bvar]

variable {ρ : VariableSubstitution lang B C F}

private theorem sum {a b c d : Nat} (h : a ≤ 2*b) (g : c ≤ 2*d) :
    a+c ≤ 2*(b+d) := by omega
private theorem plus {a b : Nat} (h : a ≤ 2*b) : a+1 ≤ 2*(b+1) := by omega

mutual
private theorem trmLe {r : lang.SortSymbol}
    (θ : VariableSubstitution lang [] C F) (h : Good ρ) (t : Term lang B [] r) :
    termSize (t.substituteMapped ρ θ) ≤ 2 * termSize t := by
  cases t with
  | bvar v =>
    obtain ⟨w,eq,le⟩ := h v
    simp only [Term.substituteMapped,eq,termSize]
    omega
  | fvar v => cases v
  | app _ a =>
    exact plus (argLe θ h a)

private theorem argLe (θ : VariableSubstitution lang [] C F) (h : Good ρ) {R} (a : Arguments lang B [] R) :
    argsSize (a.substituteMapped ρ θ) ≤ 2 * argsSize a := by
  cases a with
  | nil => exact Nat.le_refl _
  | cons t u =>
    exact sum (trmLe θ h t) (argLe θ h u)
end

private theorem formulaLe {B C : SortContext lang} {ρ : VariableSubstitution lang B C F}
    (θ : VariableSubstitution lang [] C F) (h : Good ρ) (p : Formula lang B []) :
    formulaSize (p.substituteMapped ρ θ) ≤ 2 * formulaSize p := by
  cases p with
  | rel _ a => exact plus (argLe θ h a)
  | equal t u => exact plus (sum (trmLe θ h t) (trmLe θ h u))
  | forallE r a | existsE r a =>
    exact plus (formulaLe (VariableSubstitution.weakenBound r θ) (lift h r) a)
  | neg a => exact plus (formulaLe θ h a)
  | conj a b | disj a b | imp a b | iff a b =>
    exact plus (sum (formulaLe θ h a) (formulaLe θ h b))
  | truth | falsum => exact Nat.le_succ 1

theorem quantified (a : Sentence lang) :
    formulaSize ((put a (r::F)).forallFreeTop r) ≤ 2 * formulaSize a + 1 := by
  rw [Formula.forallFreeTop,formulaSize]
  apply Nat.add_le_add_right
  change formulaSize ((put a (r::F)).substituteMapped (VariableSubstitution.abstractBound r)
    VariableSubstitution.abstractFreeTop) ≤ _
  rw [asSub,Formula.substituteMapped_comp]
  apply formulaLe
  intro _ i
  cases i

end Period32.Closed
