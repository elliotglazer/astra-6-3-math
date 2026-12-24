import Period32.Polish

/-! A sufficient comparison test. Use projection, right cancellation,
absorption and bounded right Polish comparison. Failure of the search makes no assertion. -/
namespace Period32.Power.Search
open Q5Bounds LDTerm FiniteTable
open private same same_iff from Period32.Seven
open private atlasEntry from Period32.Power
open private correct from Q5Bounds.Q5.Lower.AtlasProducts

private def product (i j : Nat) := atlasEntry (i%512) j

private theorem precalc (i j : Nat) : (tables 9).mul i j = product i j := by
  rw [← (tables 9).mul_mod_left i j]
  exact correct _ _ (Nat.mod_lt i (by decide)) _

def sample (a : LDTerm) := a.eval product 1

theorem sample_eq (a : LDTerm) : val 9 a = sample a := by
  induction a with
  | gen => rfl
  | app a b ia ib =>
    change (tables 9).mul (val 9 a) (val 9 b) = _
    rw [precalc,ia,ib]; rfl

variable {a b : LDTerm} {d n : Nat}

/-- Absorption gives u₄ = t * u₃ = (t * x) * (t * u₂) whenever
t has depth at most three. This exposes an extra common left factor. -/
private def absorbed (n : Nat) (a : LDTerm) : LDTerm → Bool
  | app (app t gen) b =>
    same a (comb 4) && decide (t.depth ≤ 3) && decide ((app t gen).depth ≤ n) &&
      decide (leaves (app t (comb 2)) + leaves b ≤ n+3)
  | _ => false

private theorem absorbed_eq {X : Type} {op : X → X → X} (ld : LD op) (x : X)
    (t : LDTerm) (h : t.depth ≤ 3) :
    (comb 4).eval op x = (app (app t gen) (app t (comb 2))).eval op x :=
  (absorb ld x t 3 h).symm.trans (ld ..)

private theorem absorption (prev : Stage n) (live : Live (n+1) d)
    (ok : absorbed n a b = true) (eq : val d a = val d b) : Valid a b := by
  match b with
  | app (app t gen) v =>
    simp only [absorbed,Bool.and_eq_true,same_iff,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨ha,h⟩,small⟩,fit⟩ := ok
    subst a
    have e := (absorbed_eq (tables d).mul_distrib _ t h).symm.trans eq
    have vld := shared prev live (a:=app t gen) (b:=app t (comb 2)) (c:=v) small fit e
    exact fun X op ld x ↦ (absorbed_eq ld x t h).trans (vld X op ld x)
  | gen | app gen _ | app (app _ (app _ _)) _ => cases ok

private def successors : LDTerm → LDTerm → Bool
  | app _ gen, app _ gen => true
  | _, _ => false

private theorem succCase (prev : Stage n) (live : Live (n+1) d)
    (fit : leaves a + leaves b ≤ n+1+3)
    (ok : successors a b = true) (eq : val d a = val d b) : Valid a b := by
  cases a with
  | gen => cases b <;> cases ok
  | app u a =>
    cases b with
    | gen => cases a <;> cases ok
    | app v b =>
      cases a <;> cases b <;> cases ok
      exact cancelGen prev live fit eq

def comparePair (n : Nat) (a b : LDTerm) :=
  (sample a != sample b) || successors a b || absorbed n a b || Polish.check (n+1) 32 a b

theorem sound (prev : Stage n) (live : Live (n+1) d) (big : 9 ≤ d)
    (fit : leaves a + leaves b ≤ n+1+3)
    (ok : comparePair n a b = true) (eq : val d a = val d b) : Valid a b := by
  have e := liftEquality big eq
  change val 9 a = val 9 b at e
  rw [sample_eq,sample_eq] at e
  simp only [comparePair,e,bne_self_eq_false,Bool.false_or,Bool.or_eq_true] at ok
  rcases ok with (s|h)|p
  · exact succCase prev live fit s eq
  · exact absorption prev live h eq
  · exact Polish.sound live p eq

end Period32.Power.Search
