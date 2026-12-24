import Transfer

/-! A metered fragment of the upstream tableau. Every rule charges the
whole conclusion sequent, including the repeated context. -/
namespace Consequences.Transfer
open ZOmega FiniteTypes.Lev
open FiniteTypes (Ctx lift wk)
open TraceFormula

def weight {g : Ctx} : Hyps g → Nat
  | [] => 3
  | a :: rest => nodes a + 1 + weight rest

inductive Frame : {g : Ctx} → Hyps g → Nat → Prop
  | clash {g : Ctx} {Γ : Hyps g} (a : Form g) :
      a ∈ Γ → a.neg ∈ Γ → Frame Γ (weight Γ)
  | dn {g : Ctx} {Γ : Hyps g} {a : Form g} {k} :
      a.neg.neg ∈ Γ → Frame (a::Γ) k → Frame Γ (weight Γ + k)
  | pair {g : Ctx} {Γ : Hyps g} {a b : Form g} {k} :
      a.conj b ∈ Γ → Frame (a::b::Γ) k → Frame Γ (weight Γ + k)
  | branch {g : Ctx} {Γ : Hyps g} {a b : Form g} {k j} :
      (a.conj b).neg ∈ Γ → Frame (a.neg::Γ) k → Frame (b.neg::Γ) j →
        Frame Γ (weight Γ + k + j)
  | fresh {g : Ctx} {Γ : Hyps g} {a : Form (n::g)} {k} :
      Form.ex n a ∈ Γ → Frame (a::more n Γ) k → Frame Γ (weight Γ + k)
  | useAt {g : Ctx} {Γ : Hyps g} {a : Form (n::g)} {k} (x : FiniteTypes.VN g) :
      (Form.ex n a).neg ∈ Γ → Frame ((a.atV x).neg::Γ) k → Frame Γ (weight Γ + k)

  | cut {g : Ctx} {Γ : Hyps g} (a : Form g) {k j} :
      Frame (a::Γ) k → Frame (a.neg::Γ) j → Frame Γ (weight Γ + nodes a + k + j)
  | eval {g : Ctx} {Γ : Hyps g} (t : Tm g) {k} :
      Frame (value t::more n Γ) k → Frame Γ (weight Γ + terms t + k)
  | induction {g : Ctx} {Γ : Hyps g} (a : Form (n::g)) (x : FiniteTypes.VN g) {k j} :
      (a.atV x).neg ∈ Γ → Frame (zeroF .z::a.neg::more n Γ) k →
      Frame (succF (.s .z) .z::a.up n::(a.ren (FiniteTypes.keepArg n n)).neg::
        more n (more n Γ)) j → Frame Γ (weight Γ + nodes a + k + j)

  | collect {g : Ctx} {Γ : Hyps g} (a : Form (n::g)) {k} :
      Frame (setDef a::more (pwr n) Γ) k → Frame Γ (weight Γ + nodes a + k)
  | useSet {g : Ctx} {Γ : Hyps g} {a : Form (pwr n::g)} {k}
      (x : FiniteTypes.V g (pwr n)) :
      (Form.ex (pwr n) a).neg ∈ Γ → Frame ((a.atV x).neg::Γ) k → Frame Γ (weight Γ + k)

  | thin {g : Ctx} {Γ Δ : Hyps g} {k} :
      (∀ a, a ∈ Δ → a ∈ Γ) → Frame Δ k → Frame Γ (weight Γ + k)

  | freshSet {g : Ctx} {Γ : Hyps g} {a : Form (pwr n::g)} {k} :
      Form.ex (pwr n) a ∈ Γ → Frame (a::more (pwr n) Γ) k → Frame Γ (weight Γ + k)

theorem Frame.refute {g : Ctx} {Γ : Hyps g} {k} (h : Frame Γ k) : Refute Γ := by
  induction h with
  | clash a u v => exact .clash a u v
  | dn a _ h => exact .dn a h
  | pair a _ h => exact .pair a h
  | branch a _ _ h j => exact .branch a h j
  | fresh a _ h => exact .fresh a h
  | useAt x a _ h => exact .useAt x a h
  | cut a _ _ u v => exact .cut a u v
  | eval t _ h => exact .eval t h
  | induction a x i _ _ u v => exact .induction a x i u v
  | collect a _ h => exact .collect a h
  | useSet x i _ h => exact .useAt x i h
  | thin e _ h => exact .thin e h
  | freshSet i _ h => exact .fresh i h

variable {g : Ctx} {Γ : Hyps g} {k : Nat}

/-- Instantiate a universal formula at the variable just introduced. -/
theorem Frame.specialize {a : Form (n::g)} {Δ : Hyps (n::g)}
    (i : (Form.all n a).up n ∈ Δ) (h : Frame (a::a.neg.neg::Δ) k) :
    Frame Δ (weight Δ + (weight (a.neg.neg::Δ) + k)) := by
  apply Frame.useAt (a := a.neg.ren (lift n (wk n))) .z i
  rw [show (a.neg.ren (lift n (wk n))).atV .z = a.neg from Form.pop _]
  exact .dn List.mem_cons_self h

theorem Frame.deny {a : Form (n::g)} {Δ : Hyps (n::g)}
    (i : (Form.ex n a).neg.up n ∈ Δ) (h : Frame (a.neg::Δ) k) :
    Frame Δ (weight Δ + k) := by
  apply Frame.useAt (a := a.ren (lift n (wk n))) .z i
  rw [show (a.ren (lift n (wk n))).atV .z = a from Form.pop _]
  exact h

def assumptions (p : Trial) : Hyps [] := [simple p,extra p,(statement p).neg]

set_option maxHeartbeats 3000000 in
theorem frame (p : Trial) : ∃ k, Frame (assumptions p) k ∧ k = 452*nodes p + 14978 := by
  apply Exists.intro
  apply And.intro
  · unfold assumptions simple extra statement
    apply Frame.dn (a := .ex n (.neg (.ex n (.ex n (matrix p))))) (by simp [Form.all])
    apply Frame.fresh (a := .neg (.ex n (.ex n (matrix p)))) List.mem_cons_self
    apply Frame.specialize (a := .all n (body p)) (by simp [more])
    apply Frame.specialize (a := .ex n p) (by simp [more])
    apply Frame.fresh (a := p) List.mem_cons_self
    apply Frame.specialize (a := body p) (by simp [more])
    apply Frame.branch (a := p)
      (b := (LT.someLt (.succ (.v .z)) (LT.someLt cap
        ((matrix p).ren (lift n (lift n (wk n)))))).neg) List.mem_cons_self
    · exact .clash p (by simp) List.mem_cons_self
    apply Frame.dn List.mem_cons_self
    apply Frame.fresh List.mem_cons_self
    apply Frame.pair List.mem_cons_self
    apply Frame.deny (a := .ex n ((matrix p).ren (lift n (lift n (wk n))))) (by simp [more,Form.up,Form.ren])
    apply Frame.fresh (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    apply Frame.pair List.mem_cons_self
    apply Frame.deny (a := (matrix p).ren (lift n (lift n (wk n)))) (by simp [more])
    exact .clash _ (by simp) List.mem_cons_self
  simp only [weight,more,List.map_cons,List.map_nil,Form.up,nodes,nodes_ren,Form.all,
    body,Form.imp,LT.someLt,atom,terms,Tm.ren,cap,Digits.roomT,TraceFormula.radix,
    LT.two,LT.one,matrix_size]
  omega

/-- The existing proof of simple p is reused on the negative branch by
thinning. Charge both conclusions, and the cut formula once more. -/
def overhead (p : Trial) (k : Nat) :=
  let Γ := [extra p,(statement p).neg]
  weight Γ + nodes (simple p) + k + weight ((simple p).neg::Γ)

theorem assemble (p : Trial) {k} (f : Frame (assumptions p) k) (h : Proves (simple p)) :
    Refute [extra p,(statement p).neg] := by
  apply Refute.cut (simple p)
  · exact f.refute
  exact Refute.thin (Δ := [(simple p).neg]) (fun a ha ↦ by simp at ha; simp [ha]) h

def Extension (p : Trial) (cost : Nat) :=
  Bounded (body p) ∧ S.sat (extra p) S.empty ∧
  ∃ k, Frame (assumptions p) k ∧ overhead p k = cost ∧
    (Proves (simple p) → Refute [extra p,(statement p).neg])

theorem extend_trial {p op} (b : Bounded p) (h : Represents p op) :
    Extension p (464*nodes p + 15360) := by
  obtain ⟨k,f,eq⟩ := frame p
  refine ⟨body_bounded b,extra_true h,k,f,?_,assemble p f⟩
  simp only [overhead,weight,nodes,extra_size,statement_size,simple_size]
  omega

theorem color_cost : Extension ColorFormula.formula 293760 := by
  have h := extend_trial ColorFormula.formula_bounded ColorFormula.represents
  rw [ColorFormula.size] at h
  exact h

theorem tree_cost : Extension TreeFormula.formula 695584 := by
  have h := extend_trial TreeFormula.formula_bounded TreeFormula.represents
  rw [TreeFormula.size] at h
  exact h

theorem pure (p : Trial) (h : Proves (simple p)) (e : Proves (extra p)) :
    Proves (statement p) := by
  obtain ⟨_,f,_⟩ := frame p
  apply Refute.cut (extra p)
  · exact assemble _ f h
  exact Refute.thin (Δ := [(extra p).neg]) (fun a ha ↦ by simp at ha; simp [ha]) e

open TreeColor

def trial : Call → Trial
  | .tree => TreeFormula.formula
  | .colors => ColorFormula.formula

theorem represents (op) : Represents (trial op) op := by
  cases op
  · exact TreeFormula.represents
  · exact ColorFormula.represents

theorem request_bounded (op) : Bounded (matrix (trial op)) := by
  cases op
  · exact TreeFormula.matrix_bounded
  · exact ColorFormula.matrix_bounded

def arithmetic : Traces where
  check op x y c := S.sat (matrix (trial op)) (env x y c)
  sound op x y c h := checked.sound op x y c ((correct (represents op) x y c).mp h)

theorem arithmetic_eq : arithmetic = checked := by
  have e : (fun op x y c ↦ S.sat (matrix (trial op)) (env x y c)) = checked.check :=
    funext fun op ↦ funext fun x ↦ funext fun y ↦ funext fun c ↦
      propext (correct (represents op) x y c)
  have ext (s t : Traces) (eq : s.check = t.check) : s = t := by
    cases s; cases t; cases eq; rfl
  exact ext _ _ e

open Budget in
theorem five {a b x j : Nat} (ha : a ≤ tower 249) (hb : b ≤ tower 249)
    (low : max x (3*j) ≤ tower 250) :
    K (max (a+695584) (b+293760)) x j = 5 := by
  have small : 4096 ≤ tower 249 :=
    Nat.le_trans (show 4096 ≤ tower 4 from by decide) (tower_mono (by decide))
  have large := Budget.square (n := tower 249) (by omega)
  have gap := Nat.mul_le_mul_left (tower 249) small
  rw [Nat.pow_two] at large
  rw [← tower_succ] at large
  change 3 * (tower 249 * tower 249) < tower 250 at large
  apply K_five
  exact Nat.max_le.mpr ⟨by omega,low⟩

#print axioms body_true
#print axioms extra_true
#print axioms frame
#print axioms assemble
#print axioms extend_trial
#print axioms color_cost
#print axioms tree_cost
#print axioms pure
#print axioms request_bounded
#print axioms arithmetic_eq
#print axioms five

end Consequences.Transfer
