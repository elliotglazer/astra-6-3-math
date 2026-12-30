import ColorFormula
import TreeFormula

/-! A universal bounded premise for turning any successful trial into
a first success with a complete numeric history. No totality hypothesis. -/
namespace Consequences.Transfer
open ZOmega FiniteTypes.Lev
open FiniteTypes (Ctx lift wk)
open TraceFormula Digits SearchTrace

def simple (p : Trial) : Form [] := Form.all n (.ex n p)

def cap : Tm [n,n,n] :=
  roomT (TraceFormula.radix (.v .z)) (.succ (.v .z))

/-- In context z,x, retain z as an unused variable under c,y. -/
def body (p : Trial) : Trial :=
  .imp p (LT.someLt (.succ (.v .z)) (LT.someLt cap
    ((matrix p).ren (lift n (lift n (wk n))))))

def extra (p : Trial) : Form [] := .all n (.all n (body p))

theorem body_bounded {p : Trial} (h : Bounded p) : Bounded (body p) :=
  .imp h (.quant _ (.quant _ ((bounded h).ren _)))

theorem first_below (f : Nat → Bool) {z} (hz : f z = true) :
    ∃ y, y < z+1 ∧ ∃ c, c < room (base y) (y+1) ∧ check f y c = true := by
  obtain ⟨y,ok,min⟩ := least (p := fun k ↦ f k = true) ⟨z,hz⟩
  exact ⟨y,Nat.lt_succ_of_le (min z hz),_,(code_bounds f y).2,
    check_iff.mpr ⟨⟨ok,fun i lt ↦ Bool.eq_false_iff.mpr
      (fun h ↦ Nat.not_le_of_lt lt (min i h))⟩,rfl⟩⟩

theorem body_true {p op} (h : Represents p op) (x z : Nat) :
    S.sat (body p) (S.push (k := n) (S.push (k := n) S.empty x) z) := by
  rw [body,Model.sat_imp,ex_iff]
  intro hz
  obtain ⟨y,le,c,lt,ok⟩ := first_below _ ((h x z).mp hz)
  refine ⟨y,le,?_⟩
  rw [ex_iff]
  refine ⟨c,lt,?_⟩
  rw [Model.sat_ren]
  have eq : (fun {i} (v : FiniteTypes.V [n,n,n] i) ↦
      S.push (k := n) (env x z y) c (lift n (lift n (wk n)) v)) =
      @env x y c := by
    funext i v
    match v with
    | .z | .s .z | .s (.s .z) => rfl
  unfold env at eq
  rw [eq]
  exact (correct h x y c).mpr ok

theorem extra_true {p op} (h : Represents p op) : S.sat (extra p) S.empty := by
  change ¬∃ x : Nat, ¬¬∃ z : Nat,
    ¬S.sat (body p) (S.push (k := n) (S.push (k := n) S.empty x) z)
  exact fun ⟨x,hz⟩ ↦ hz fun ⟨z,no⟩ ↦ no (body_true h x z)

theorem simple_size (p) : nodes (simple p) = nodes p + 4 := by
  simp only [simple,Form.all,nodes]

theorem extra_size (p) : nodes (extra p) = 3*nodes p + 104 := by
  simp only [extra,Form.all,body,Form.imp,LT.someLt,nodes,atom,terms,nodes_ren,matrix_size,
    cap,roomT,TraceFormula.radix,LT.one,LT.two,Tm.ren]
  omega

end Consequences.Transfer
