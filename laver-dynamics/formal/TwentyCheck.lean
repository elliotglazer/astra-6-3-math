import TwentyData

namespace Laver.Dynamics.Cert.Twenty
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

-- Split the reduction into independent kernel checks.
private def Part (i n : Nat) := all (fun j ↦ data.check (i+j)) n = true

private theorem combine {i n : Nat} (p : ∀ j, j < i → data.check j = true)
    (q : Part i n) : ∀ j, j < i+n → data.check j = true := by
  intro j hj
  by_cases h : j < i
  · exact p j h
  have step : data.check (i+(j-i)) = true :=
    at_all (f := fun u ↦ data.check (i+u)) (n := n) q (show j-i < n by omega)
  rw [Nat.add_sub_of_le (by omega : i ≤ j)] at step
  exact step

private theorem finish (n : Nat) (h : ∀ j, j < n → data.check j = true) :
    all data.check n = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact Bool.and_eq_true_iff.mpr ⟨ih fun j hj ↦ h j (by omega), h n (by omega)⟩

private theorem c0 : Part 0 512 := by unfold Part; decide +kernel
private theorem c1 : Part 512 512 := by unfold Part; decide +kernel
private theorem c2 : Part 1024 512 := by unfold Part; decide +kernel
private theorem c3 : Part 1536 512 := by unfold Part; decide +kernel
private theorem c4 : Part 2048 512 := by unfold Part; decide +kernel
private theorem c5 : Part 2560 512 := by unfold Part; decide +kernel
private theorem c6 : Part 3072 512 := by unfold Part; decide +kernel
private theorem c7 : Part 3584 512 := by unfold Part; decide +kernel
private theorem c8 : Part 4096 512 := by unfold Part; decide +kernel
private theorem c9 : Part 4608 512 := by unfold Part; decide +kernel
private theorem c10 : Part 5120 403 := by unfold Part; decide +kernel

theorem valid : all data.check data.size = true := by
  apply finish
  have h0 := combine (fun j (h : j < 0) ↦ by omega) c0
  have h1 := combine h0 c1
  have h2 := combine h1 c2
  have h3 := combine h2 c3
  have h4 := combine h3 c4
  have h5 := combine h4 c5
  have h6 := combine h5 c6
  have h7 := combine h6 c7
  have h8 := combine h7 c8
  have h9 := combine h8 c9
  have h10 := combine h9 c10
  exact h10

end Laver.Dynamics.Cert.Twenty
