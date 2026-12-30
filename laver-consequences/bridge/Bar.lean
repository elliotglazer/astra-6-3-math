import Wrapper

/-! Binary bar induction as a source of uniform finite bounds.
The set supplied to the bar theorem is defined by comprehension over
all trial lengths, with no numerical bound assumed. -/
namespace Consequences.Bar
open ZOmega FiniteTypes.Lev
open FiniteTypes (Ctx VN V Ren wk lift plug keepArg)
open TraceFormula Transfer

variable {g u : Ctx}
def pick (a b c : VN g) : Ren [n,n,n] g
  | _,.z => a
  | _,.s .z => b
  | _,.s (.s .z) => c

def two (a b : VN g) : Ren [n,n] g
  | _,.z => a
  | _,.s .z => b

def test (D : Matrix) (x p d : VN g) := D.ren (pick d p x)
def hit (P : Trial) (x d : VN g) := P.ren (two d x)
def finite (D : Matrix) (x p : VN g) := Form.ex n (test D (.s x) (.s p) .z)

theorem ren_test (D x p d) (ρ : Ren g u) :
    (test D x p d).ren ρ = test D (ρ x) (ρ p) (ρ d) := by
  apply Form.comp
  intro i v
  match v with
  | .z | .s .z | .s (.s .z) => rfl

theorem ren_hit (P x d) (ρ : Ren g u) :
    (hit P x d).ren ρ = hit P (ρ x) (ρ d) := by
  apply Form.comp
  intro i v
  match v with
  | .z | .s .z => rfl

def root (p : VN g) : Form g := .ar (.eq (.v p) LT.one)
def split (p l r : VN g) : Form g :=
  .conj (.ar (.eq (.v l) (.bin .mul LT.two (.v p)))) (succF l r)

def atRoot (S : V g (pwr n)) :=
  Form.ex n ((root .z).conj (.mem (.s S) .z))

def leaf (D : Matrix) (x : VN g) (S : V g (pwr n)) :=
  Form.ex n ((test D (.s x) .z .z).conj (Form.mem (.s S) .z).neg)

def fork (S : V g (pwr n)) : Form g :=
  .ex n (.ex n (.ex n ((split (.s (.s .z)) (.s .z) .z).conj
    (.conj (.mem (.s (.s (.s S))) (.s .z)) (.conj (.mem (.s (.s (.s S))) .z)
      (Form.mem (.s (.s (.s S))) (.s (.s .z))).neg)))))

def eitherF (a b : Form g) := (a.neg.conj b.neg).neg

def conclusion (D : Matrix) : Form [pwr n,n] :=
  eitherF (atRoot .z) (eitherF (leaf D (.s .z) .z) (fork .z))

def bar (D : Matrix) : Form [] := .all n (.all (pwr n) (conclusion D))

def link (P : Trial) (D : Matrix) (x p d : VN g) :=
  ((root p).conj (test D x p d)).imp (hit P x d)

def merge (D : Matrix) (x p l r d e : VN g) :=
  ((split p l r).conj ((test D x l d).conj (test D x r e))).imp
    (eitherF (test D x p d) (test D x p e))

def first (P : Trial) (D : Matrix) : Form [] :=
  .all n (.all n (.all n (link P D (.s (.s .z)) (.s .z) .z)))

def join (D : Matrix) : Form [] :=
  .all n (.all n (.all n (.all n (.all n (.all n
    (merge D (.s (.s (.s (.s (.s .z))))) (.s (.s (.s (.s .z))))
      (.s (.s (.s .z))) (.s (.s .z)) (.s .z) .z))))))

variable {Γ : Hyps g} {k j : Nat} {a b : Form g}

theorem casesF (i : eitherF a b ∈ Γ) (l : Frame (a::a.neg.neg::Γ) k)
    (r : Frame (b::b.neg.neg::Γ) j) :
    Frame Γ (weight Γ + (weight (a.neg.neg::Γ) + k) + (weight (b.neg.neg::Γ) + j)) :=
  .branch i (.dn List.mem_cons_self l) (.dn List.mem_cons_self r)

theorem inst {A : Form (n::g)} (x : VN g) (i : Form.all n A ∈ Γ)
    (h : Frame (A.atV x::(A.atV x).neg.neg::Γ) k) :
    Frame Γ (weight Γ + (weight ((A.atV x).neg.neg::Γ) + k)) :=
  .useAt x i (.dn (a := A.atV x) List.mem_cons_self h)

theorem mp (i : a.imp b ∈ Γ) (m : a ∈ Γ) (h : Frame (b::b.neg.neg::Γ) k) :
    Frame Γ (weight Γ + weight (a.neg::Γ) + (weight (b.neg.neg::Γ) + k)) :=
  .branch i (.clash a (List.mem_cons_of_mem _ m) List.mem_cons_self) (.dn List.mem_cons_self h)

def defn (D : Matrix) (x : VN g) (S : V g (pwr n)) :=
  Form.all n ((Form.mem (.s S) .z).iffF (finite D (.s x) .z))

theorem ren_defn (D x S) (ρ : Ren g u) :
    (defn D x S).ren ρ = defn D (ρ x) (ρ S) := by
  simp only [defn,Form.all,Form.iffF,Form.imp,finite,Form.ren,ren_test]
  rfl

theorem more_weight (Γ : Hyps g) (i) : weight (more i Γ) = weight Γ := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    change weight (a.up i :: more i Γ) = _
    rw [weight,ih,Form.up,nodes_ren,weight]

theorem mapped (Γ : Hyps g) (i) : weight (Γ.map (Form.up i)) = weight Γ := more_weight Γ i

local macro "price" : tactic => `(tactic|
  simp only [weight,mapped,more_weight,Form.up,Form.atV,nodes,nodes_ren,Form.all,Form.iffF,
    Form.imp,finite,test,hit,eitherF,root,split,link,merge,atom,terms,succF,LT.two,LT.one])

theorem read (D) (x p : VN g) (S)
    (m : defn D x S ∈ Γ) (i : Form.mem S p ∈ Γ)
    (h : Frame (test D (.s x) (.s p) .z::more n Γ) k) :
    Frame Γ (k + 8*weight Γ + 42*nodes D + 324) := by
  suffices ∃ j, Frame Γ j ∧ j = k + 8*weight Γ + 42*nodes D + 324 by
    obtain ⟨_,u,rfl⟩ := this
    exact u
  apply Exists.intro
  apply And.intro
  · unfold defn at m
    apply inst p m
    simp only [Form.atV,Form.iffF,Form.imp,finite,Form.ren,ren_test,plug,lift]
    apply Frame.pair List.mem_cons_self
    apply mp List.mem_cons_self (by simp [i])
    apply Frame.fresh List.mem_cons_self
    exact .thin (by simp [more]; grind) h
  price
  omega

theorem exclude (D) (x p d : VN g) (S)
    (m : defn D x S ∈ Γ) (i : (Form.mem S p).neg ∈ Γ)
    (h : Frame ((test D x p d).neg::Γ) k) :
    Frame Γ (k + 8*weight Γ + 39*nodes D + 326) := by
  suffices ∃ j, Frame Γ j ∧ j = k + 8*weight Γ + 39*nodes D + 326 by
    obtain ⟨_,u,rfl⟩ := this
    exact u
  apply Exists.intro
  apply And.intro
  · unfold defn at m
    apply inst p m
    simp only [Form.atV,Form.iffF,Form.imp,finite,Form.ren,ren_test,plug,lift]
    apply Frame.pair List.mem_cons_self
    apply Frame.branch (List.mem_cons_of_mem _ List.mem_cons_self)
    · apply Frame.useAt d List.mem_cons_self
      simp only [Form.atV,ren_test,plug]
      exact .thin (by simp; grind) h
    apply Frame.dn List.mem_cons_self
    exact .clash (Form.mem S p) List.mem_cons_self (by simp [i])
  price
  omega


def baseLaw (P D) (x : VN g) :=
  Form.all n (.all n (link P D (.s (.s x)) (.s .z) .z))

def branchLaw (D) (x : VN g) :=
  Form.all n (.all n (.all n (.all n (.all n
    (merge D (.s (.s (.s (.s (.s x))))) (.s (.s (.s (.s .z))))
      (.s (.s (.s .z))) (.s (.s .z)) (.s .z) .z)))))

def none (P) (x : VN g) := (Form.ex n (hit P (.s x) .z)).neg

theorem base_ren (P D x) (ρ : Ren g u) :
    (baseLaw P D x).ren ρ = baseLaw P D (ρ x) := by
  simp only [baseLaw,link,root,Form.imp,Form.all,Form.ren,ren_hit,ren_test,Test.ren,Tm.ren,
    LT.one]
  rfl

theorem none_ren (P x) (ρ : Ren g u) : (none P x).ren ρ = none P (ρ x) := by
  simp only [none,Form.ren,ren_hit]
  rfl

theorem branch_ren (D x) (ρ : Ren g u) :
    (branchLaw D x).ren ρ = branchLaw D (ρ x) := by
  simp only [branchLaw,merge,split,succF,Form.imp,Form.all,Form.ren,ren_test,Test.ren,Tm.ren,
    LT.two,LT.one,eitherF]
  rfl

local macro "shiftCtx" : tactic => `(tactic|
  simp only [more,List.map_cons,List.map_nil,Form.up,ren_defn,base_ren,branch_ren,
    none_ren,ren_test,Form.ren,wk])

local macro "sub" : tactic => `(tactic|
  simp only [Form.atV,Form.ren,Form.all,Form.imp,root,split,succF,link,merge,eitherF,
    Test.ren,Tm.ren,LT.two,LT.one,ren_hit,ren_test,plug,lift])

set_option maxHeartbeats 3000000 in
theorem root_case (P D x S)
    (m : defn D x S ∈ Γ) (law : baseLaw P D x ∈ Γ) (bad : none P x ∈ Γ)
    (i : atRoot S ∈ Γ) :
    ∃ k, Frame Γ k ∧ k = 21*weight Γ + 91*nodes D + 40*nodes P + 1127 := by
  apply Exists.intro
  apply And.intro
  · apply Frame.fresh i
    apply Frame.pair List.mem_cons_self
    apply read D (.s x) .z (.s S)
      (by simp [more]; right; right; right; exact ⟨_,m,ren_defn ..⟩) (by simp)
    have lifted {a : Form g} (ha : a ∈ Γ) :
        ((a.up n).up n) ∈ more n (more n Γ) :=
      List.mem_map_of_mem (List.mem_map_of_mem ha)
    have rule := lifted law
    have neg := lifted bad
    simp only [Form.up,base_ren,none_ren,wk] at rule neg
    shiftCtx
    unfold baseLaw at rule
    apply inst (.s .z) (by simp only [List.mem_cons]; exact .inr (.inr (.inr (.inr rule))))
    sub
    apply inst .z List.mem_cons_self
    sub
    apply Frame.branch List.mem_cons_self
    · apply Frame.branch List.mem_cons_self
      · refine .clash _ ?_ List.mem_cons_self
        simp [wk]
      refine .clash _ ?_ List.mem_cons_self
      simp
    apply Frame.dn List.mem_cons_self
    unfold none at neg
    apply Frame.useAt (a := hit P (.s (.s (.s x))) .z) .z
      (by simp only [List.mem_cons]; repeat' first | exact Or.inr neg | right)
    sub
    exact .clash _ (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  price
  omega

local macro "inList" : tactic => `(tactic|
  repeat' first | exact List.mem_cons_self | assumption | apply List.mem_cons_of_mem)

theorem leaf_case (D x S)
    (m : defn D x S ∈ Γ) (i : leaf D x S ∈ Γ) :
    ∃ k, Frame Γ k ∧ k = 11*weight Γ + 59*nodes D + 442 := by
  apply Exists.intro
  apply And.intro
  · apply Frame.fresh i
    apply Frame.pair List.mem_cons_self
    have l : (defn D x S).up n ∈ more n Γ := List.mem_map_of_mem m
    rw [Form.up,ren_defn] at l
    apply exclude D (.s x) .z .z (.s S) (by inList) (by inList)
    exact .clash _ (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  price
  omega

set_option maxHeartbeats 4000000 in
theorem conflict (D x p l r d e S)
    (m : defn D x S ∈ Γ) (law : branchLaw D x ∈ Γ) (sp : split p l r ∈ Γ)
    (no : (Form.mem S p).neg ∈ Γ) (left : test D x l d ∈ Γ) (right : test D x r e ∈ Γ) :
    ∃ k, Frame Γ k ∧ k = 36*weight Γ + 740*nodes D + 5234 := by
  apply Exists.intro
  apply And.intro
  · apply exclude D x p d S m no
    apply exclude D x p e S (by inList) (by inList)
    unfold branchLaw at law
    apply inst p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ law))
    sub
    apply inst l List.mem_cons_self
    sub
    apply inst r List.mem_cons_self
    sub
    apply inst d List.mem_cons_self
    sub
    apply inst e List.mem_cons_self
    sub
    apply Frame.branch List.mem_cons_self
    · apply Frame.branch List.mem_cons_self
      · refine .clash _ ?_ List.mem_cons_self
        inList
      apply Frame.branch List.mem_cons_self
      · refine .clash _ ?_ List.mem_cons_self
        inList
      refine .clash _ ?_ List.mem_cons_self
      inList
    apply Frame.dn List.mem_cons_self
    apply Frame.branch List.mem_cons_self
    · refine .clash _ ?_ List.mem_cons_self
      inList
    refine .clash _ ?_ List.mem_cons_self
    inList
  price
  omega

end Consequences.Bar
