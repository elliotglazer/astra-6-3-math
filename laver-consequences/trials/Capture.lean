import TraceBase
import LTF.GROWTH.Witness.Model

/-! Localize B. Hu's Witness.cofinal (commit 90b46bfe40481994ea73a3d79de9dd3b9ff8423b).
We use one common nonstandard budget in one particular trial. Hu's scoring,
ground and charging lemmas are unchanged. No internal cofinality is assumed. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model
open LTF.TOP3.Command
open LTF.GROWTH.Witness (Obstruction Observed decode ramp scored)
open LTF.DESCENT.Trial (supportCost fresh)
open Laver.Arith (BForm)
variable {M : Type} [Ops M] [IsPA M] {l k D x : M} {p : BForm 2}

def pin (p : BForm 2) (x : M) : Obstruction M where
  fails u t := u = x ∧ ¬ ∃ y, lt y t ∧ result p u y
  defined := by
    have d : Definable₂ (result (M := M) p) := by
      apply Cutoff.dp_sat p.toForm (fun e : Fin 2 → M ↦ ext (e 1) (ext (e 0) Fin.elim0))
      intro i
      match i with
      | 0 => exact dt_var 1
      | 1 => exact dt_var 0
    definable
  lower h f := ⟨f.1,fun ⟨y,b,v⟩ ↦ f.2 ⟨y,lt_trans b h,v⟩⟩

def size (n : M) := pair (pair n (num 1)) (num supportCost)
def reserve (k : M) := pair (fresh k) (pair (num 20) k)
def charge (n : M) := pair (S (reserve (size n))) (TOPJOIN.cost n (size n) (size n))

theorem afford (hi : Infinite l) : ∃ n, Infinite n ∧ lt (charge n) l := by
  apply spill hi (P := fun n ↦ lt (charge n) l)
  · unfold charge reserve size DESCENT.Trial.fresh TOPJOIN.cost pair S
    definable
  intro n
  unfold charge reserve size DESCENT.Trial.fresh TOPJOIN.cost pair S
  simp only [← num_add,← num_mul,← num_pow]
  exact hi _

theorem capture {η : Fin 33 → M} (hi : Infinite l) (ok : Trial.Realizes η l)
    (fit : Trial.Fits η x) (no : ¬ Reaches p x η) :
    ∃ D k u f : M, Infinite D ∧ Infinite k ∧
      TOPQUOT.Joint D (Observed (pin p x)) k (bit u) (bit f) := by
  obtain ⟨n,large,paid⟩ := afford hi
  let k := size n
  let d := reserve k
  have left : lt (S d) l := lt_trans (fst_lt_pair ..) paid
  have len : le (TOPJOIN.cost n k k) l := le_of_lt (lt_trans (snd_lt_pair ..) paid)
  have sk : lt (pair n (num 1)) k := fst_lt_pair ..
  have lk := lt_trans (snd_lt_pair ..) sk
  have width : lt (pair (num 20) k) d := snd_lt_pair ..
  have room : le (fresh k) d := le_of_lt (fst_lt_pair ..)
  have base : le (num 20) d := le_of_lt (lt_trans (fst_lt_pair ..) width)
  obtain ⟨T⟩ := decode ok
  obtain ⟨W⟩ := ramp ok fit T
  have more := lt_of_lt_of_le left T.high
  have h := lt_trans (lt_succ_self _) more
  have bound := lt_trans (lt_trans (snd_lt_pair ..) width) (lt_trans h T.budget)
  have pos := lt_trans lk bound
  obtain ⟨z,P,raw,rank,b,g⟩ := Heredity.LayerCode.build T.T (lt_trans zero_lt_one pos) (η 26)
  obtain ⟨v,tbl,logic⟩ := Heredity.Expiry.written T.sync.toChain g b h
  obtain ⟨A,take⟩ := DESCENT.Digit.chargeInput (e := pin p x) (D := n) (x := x)
    T.sync.toChain g b tbl h pos (hi 3) (lt_trans zero_lt_one lk) room (le_of_lt width) ⟨rfl,no⟩
  obtain ⟨u,w,o,last,sc,marks,init,post,record⟩ :=
    scored T.sync W tbl h pos base more lk room (le_of_lt width) len A
  obtain ⟨f,out⟩ := take (w := w) (o := o) (last := last) sc init post record
  exact ⟨n,k,u,f,large,fun i ↦ lt_trans (large i) (lt_trans (fst_lt_pair ..) sk),
    TOPQUOT.scoredGround tbl logic pos bound (le_of_lt (snd_lt_pair ..)) base sc,marks,out⟩

theorem ground {V : M → Prop} (d : Scored k V) (g : TOPQUOT.Ground k V) : Raw d.mem :=
  d.raw g.2.1 g.2.2.1 g.2.2.2

#print axioms afford
#print axioms capture
#print axioms ground
end LTF.GROWTH.LocalTrial.Trace
