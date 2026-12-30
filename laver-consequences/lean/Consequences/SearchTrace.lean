import Std

/-! A numeric history for least search. The low digits record trials from
zero through the proposed answer. The high digit 1 delimits the record. -/
namespace Consequences.SearchTrace

def pack (b : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k+1 => f 0 + b * pack b (fun i ↦ f (i+1)) k

def digit (c b i : Nat) := c / b^i % b

theorem pack_iff {b k c} (hb : 0 < b) {f : Nat → Nat} (small : ∀ i, i < k → f i < b) :
    (c / b^k = 1 ∧ ∀ i, i < k → digit c b i = f i) ↔ c = pack b f k := by
  induction k generalizing c f with
  | zero => simp [pack]
  | succ k ih =>
    have next := ih (c := c / b) (f := fun i ↦ f (i+1))
      (fun i hi ↦ small _ (Nat.succ_lt_succ hi))
    have step (i) : digit c b (i+1) = digit (c/b) b i := by
      rw [digit,digit,Nat.div_div_eq_div_mul,Nat.pow_succ']
    have zero : digit c b 0 = c % b := by simp [digit]
    rw [Nat.pow_succ',← Nat.div_div_eq_div_mul,pack]
    constructor
    · rintro ⟨endmark,h⟩
      have q := next.mp ⟨endmark,fun i hi ↦ (step i).symm.trans (h _ (Nat.succ_lt_succ hi))⟩
      have r := zero.symm.trans (h 0 (Nat.succ_pos _))
      rw [← q,← r,Nat.mod_add_div]
    intro e
    have lt := small 0 (Nat.succ_pos k)
    have q : c/b = pack b (fun i ↦ f (i+1)) k := by
      rw [e,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt lt,Nat.zero_add]
    obtain ⟨top,tail⟩ := next.mpr q
    refine ⟨top,fun i hi ↦ ?_⟩
    cases i with
    | zero => rw [zero,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
    | succ i => exact (step i).trans (tail _ (Nat.lt_of_succ_lt_succ hi))

def base (y : Nat) := 2*(y+2)
def row (f : Nat → Bool) (i : Nat) := 2*(i+1) + (f i).toNat
def code (f : Nat → Bool) (y : Nat) := pack (base y) (row f) (y+1)

def First (f : Nat → Bool) (y : Nat) := f y = true ∧ ∀ i, i < y → f i = false

def check (f : Nat → Bool) (y c : Nat) : Bool :=
  decide (c / (base y)^(y+1) = 1) && (List.range (y+1)).all fun i ↦
    decide (digit c (base y) i = row f i ∧ f i = decide (i = y))

theorem check_iff {f y c} : check f y c = true ↔ First f y ∧ c = code f y := by
  have small (i) (hi : i < y+1) : row f i < base y := by
    unfold row base
    have := Bool.toNat_le (f i)
    omega
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,code]
  rw [← pack_iff (by unfold base; omega) small]
  constructor
  · rintro ⟨top,h⟩
    refine ⟨⟨by simpa using (h y (by omega)).2,fun i hi ↦ ?_⟩,
      top,fun i hi ↦ (h i hi).1⟩
    simpa [Nat.ne_of_lt hi] using (h i (by omega)).2
  rintro ⟨⟨yes,no⟩,top,h⟩
  refine ⟨top,fun i hi ↦ ⟨h i hi,?_⟩⟩
  by_cases e : i = y
  · simp [e,yes]
  simp [e,no i (by omega)]

theorem code_bounds (f : Nat → Bool) (y : Nat) :
    (base y)^(y+1) ≤ code f y ∧ code f y < 2*(base y)^(y+1) := by
  have a : 0 < base y := by unfold base; omega
  have small (i) (hi : i < y+1) : row f i < base y := by
    unfold row base
    have := Bool.toNat_le (f i)
    omega
  have q := ((pack_iff a small (c := code f y)).mpr rfl).1
  have h := Nat.div_mul_le_self (code f y) ((base y)^(y+1))
  rw [q,Nat.one_mul] at h
  exact ⟨h,Nat.lt_mul_of_div_lt (by rw [q]; decide) (Nat.pow_pos a)⟩

/-- The existence proof is erased. Only successive Boolean tests affect
the execution, starting at zero. -/
private def scan (f : Nat → Bool) (halts : ∃ i, f i = true) (x : Nat)
    (before : ∀ i, i < x → f i = false) : {y // First f y} :=
  if h : f x = true then ⟨x,h,before⟩ else
    scan f halts (x+1) fun i hi ↦ by
      by_cases e : i = x
      · subst i; exact Bool.eq_false_iff.mpr h
      exact before i (by omega)
termination_by (Classical.choose halts) - x
decreasing_by
  have pos := Classical.choose_spec halts
  have lo : x ≤ Classical.choose halts := Nat.le_of_not_lt fun lt ↦ by
    rw [before _ lt] at pos
    contradiction
  have ne : x ≠ Classical.choose halts := fun e ↦ h (e.symm ▸ pos)
  omega

def run (f : Nat → Bool) (halts : ∃ i, f i = true) : Nat × Nat :=
  let y := (scan f halts 0 (fun _ h ↦ by omega)).val
  (y,code f y)

theorem run_ok (f) (halts) :
    check f (run f halts).1 (run f halts).2 = true :=
  check_iff.mpr ⟨(scan f halts 0 (fun _ h ↦ by omega)).property,rfl⟩

end Consequences.SearchTrace
