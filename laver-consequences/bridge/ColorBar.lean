import ColorArithmetic

/-! Bit i asks whether the color of i/r is i%r. A positive
node has a leading one followed by the answers in order. -/
namespace Consequences.ColorBar
open ColorArithmetic SearchTrace Hindman

def depth (p k : Nat) := 2^k ≤ p ∧ p < 2^(k+1)
def agrees (r m p : Nat) (f : Nat → Nat) :=
  ∃ k, k < p+1 ∧ depth p k ∧ ∀ i, i < k → i/r < m+1 →
    (digit p 2 (k-(i+1)) = 1 ↔ f (i/r) = i%r)

def covered (r p m : Nat) := restricted r m (agrees r m p)
variable {r p k m d e : Nat}

theorem spec (hr : 0 < r) :
    covered r p m ↔ 1 ≤ m ∧ ∀ c : Nat → Fin r, agrees r m p (fun i ↦ (c i).val) →
      found r m c := by
  apply restricted_iff hr
  rintro f g eq ⟨k,lt,bits,h⟩
  exact ⟨k,lt,bits,fun i hi hm ↦ by rw [eq _ hm]; exact h i hi hm⟩

theorem root (h : covered r 1 m) : trial r m := by
  intro hr
  have e := h hr
  exact ⟨e.1,fun c lt ↦ e.2 c lt ⟨0,by decide,by unfold depth; decide,by simp⟩⟩

theorem extend (h : covered r p d) (le : d ≤ e) : covered r p e := by
  by_cases hr : 0 < r
  · obtain ⟨pos,u⟩ := (spec hr).mp h
    apply (spec hr).mpr
    refine ⟨by omega,?_⟩
    rintro c ⟨k,lt,bits,ok⟩
    obtain ⟨l,len,a,b,w,t⟩ := u c ⟨k,lt,bits,fun i hi hm ↦ ok i hi (by omega)⟩
    refine ⟨l,len,a,b,w,fun s sub ne ↦ ?_⟩
    have := t s sub ne
    omega
  exact fun a ↦ False.elim (hr a)

theorem deeper (h : depth p k) {b} (hb : b < 2) : depth (2*p+b) (k+1) := by
  unfold depth at *
  rw [Nat.pow_succ 2 (k+1),Nat.pow_succ] at *
  omega

theorem bit (p j b : Nat) (hb : b < 2) :
    digit (2*p+b) 2 (j+1) = digit p 2 j := by
  rw [digit,digit,Nat.pow_succ',← Nat.div_div_eq_div_mul,Nat.add_comm,
    Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hb,Nat.zero_add]

theorem child {f} (a : agrees r m p f) :
    agrees r m (2*p) f ∨ agrees r m (2*p+1) f := by
  obtain ⟨k,lt,bits,h⟩ := a
  let b := if f (k/r) = k%r then 1 else 0
  have hb : b < 2 := by unfold b; split <;> decide
  have u := deeper bits hb
  have t : agrees r m (2*p+b) f := by
    refine ⟨k+1,by have := Nat.lt_two_pow_self (n:=k+1); unfold depth at u; omega,u,?_⟩
    intro i hi hm
    by_cases e : i = k
    · subst i
      simp only [Nat.sub_self,digit,Nat.pow_zero,Nat.div_one,Nat.add_comm (2*p),
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
      simp [b]
    rw [show k+1-(i+1) = k-(i+1)+1 by omega,bit _ _ _ hb]
    exact h _ (by omega) hm
  rcases (show b = 0 ∨ b = 1 by omega) with e|e
  · left; rwa [e,Nat.add_zero] at t
  right; rwa [e] at t

theorem merge (a : covered r (2*p) d) (b : covered r (2*p+1) d) : covered r p d := by
  intro hr
  refine ⟨(a hr).1,fun c lt h ↦ ?_⟩
  exact (child h).elim ((a hr).2 c lt) ((b hr).2 c lt)

theorem combine (a : covered r (2*p) d) (b : covered r (2*p+1) e) :
    covered r p d ∨ covered r p e := by
  rcases Nat.le_total d e with h|h
  · exact .inr (merge (extend a h) b)
  exact .inl (merge a (extend b h))

end Consequences.ColorBar
