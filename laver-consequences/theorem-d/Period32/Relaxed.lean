import Period32.Iterations

/-! Certificates for test algebras without the injectivity assumption. -/
namespace Period32.Power.Relaxed
open Q5Bounds LDTerm
open private same same_iff from Period32.Seven

def Single {X : Type} (op : X → X → X) (x : X) :=
  ∃ a b, a ≠ b ∧ op a x = op b x ∧ ∀ i j, i ≠ j → op i x = op j x →
    (i = a ∧ j = b) ∨ (i = b ∧ j = a)

def OneCollision (k m : Nat) :=
  ∃ (op : Fin m → Fin m → Fin m) (x : Fin m), LD op ∧ Single op x ∧ Tests op x k

def FreeSize (k m : Nat) :=
  ∃ (op : Fin m → Fin m → Fin m) (x : Fin m), LD op ∧ Tests op x k

/-- Compare the values in the example, allowing reflexivity and the
two orientations of the smallest instance of left distributivity. -/
private def pair (f : Nat → Nat → Nat) (a b : LDTerm) :=
  (a.eval f 0 != b.eval f 0) || same a b ||
    (same a (comb 2) && same b (app (comb 1) (comb 1))) ||
    (same b (comb 2) && same a (app (comb 1) (comb 1)))

def check (k : Nat) (f : Nat → Nat → Nat) :=
  (List.range k).all (fun i ↦ (List.range (k-1-i)).all (fun j ↦
    (Check.trees k i).all (fun a ↦ (Check.trees k j).all (pair f a))))

variable {f : Nat → Nat → Nat} {m k : Nat}
  {op : Fin m → Fin m → Fin m} {x : Fin m}

theorem tests (ok : check k f = true) (base : x.val = 0)
    (entry : ∀ a b, (op a b).val = f a.val b.val) : Tests op x k := by
  have values (t : LDTerm) : (t.eval op x).val = t.eval f 0 := by
    induction t with
    | gen => exact base
    | app a b ha hb =>
      simp only [eval,entry,ha,hb]
  intro a b fit eq X mul ld p
  have ev := (values a).symm.trans ((congrArg Fin.val eq).trans (values b))
  unfold leaves at fit
  have g := List.all_eq_true.mp ok (nodes a) (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp g (nodes b) (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp (List.all_eq_true.mp h a (Check.mem _ _ (by omega)))
    b (Check.mem _ _ (by omega))
  simp only [pair,ev,bne_self_eq_false,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,same_iff] at v
  rcases v with (rfl|⟨rfl,rfl⟩)|⟨rfl,rfl⟩
  · rfl
  · exact ld p p p
  · exact (ld p p p).symm

def collision (m i j : Nat) (f : Nat → Nat → Nat) :=
  (List.range m).all fun a ↦ (List.range m).all fun b ↦
    (a == b) || (f a 0 != f b 0) || (a == i && b == j) || (a == j && b == i)

theorem single {i j : Fin m} (ne : i ≠ j) (equal : f i 0 = f j 0)
    (ok : collision m i j f = true) (base : x.val = 0)
    (entry : ∀ a b, (op a b).val = f a.val b.val) : Single op x := by
  refine ⟨i,j,ne,Fin.ext (by rw [entry,entry,base,equal]),?_⟩
  intro a b different same
  have val := congrArg Fin.val same
  rw [entry,entry,base] at val
  have v := List.all_eq_true.mp (List.all_eq_true.mp ok a (List.mem_range.mpr a.isLt))
    b (List.mem_range.mpr b.isLt)
  simp only [val,bne_self_eq_false,Bool.or_false,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,Fin.val_inj,different,false_or] at v
  exact v

/-- Four bits per entry, least significant entry first. -/
def ten (i j : Nat) : Nat :=
  (0x7333959538733593933473359393347335939334753393935673359393327533939356733593933473359393327333959531
    >>> (4*(10*i+j))) % 16

def tableCheck (m : Nat) (f : Nat → Nat → Nat) :=
  (List.range m).all fun a ↦ (List.range m).all fun b ↦
    decide (f a b < m) && (List.range m).all fun c ↦
      f a (f b c) == f (f a b) (f a c)

theorem unrestricted : FreeSize 7 10 := by
  have good : tableCheck 10 ten = true := by decide +kernel
  have cells (a b : Fin 10) := List.all_eq_true.mp
    (List.all_eq_true.mp good a (List.mem_range.mpr a.isLt)) b (List.mem_range.mpr b.isLt)
  let op := fun a b : Fin 10 ↦
    (⟨ten a b, of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (cells a b)).1⟩ : Fin 10)
  refine ⟨op,0,?_,tests (f:=ten) (by decide +kernel) rfl (fun _ _ ↦ rfl)⟩
  intro a b c
  exact Fin.ext (eq_of_beq (List.all_eq_true.mp
    (Bool.and_eq_true _ _ |>.mp (cells a b)).2 c (List.mem_range.mpr c.isLt)))

end Period32.Power.Relaxed
