import Cycle

/-!
Compare a final block of a generator cycle with a standard Laver table.
If 2^s divides the length N and is smaller, the last 2^(s+1) positions fit.
The row just before those positions forces 2^(s+1) to divide N as well.
-/
namespace Laver.Dynamics
namespace Cycle

variable {n : Nat} {S : Shelf n} (c : Cycle S)

theorem injective : Function.Injective (fun i : Fin c.N ↦ c.x i.val) := by
  have aux (i j : Nat) (lt : i < j) (hj : j < c.N) (h : c.x i = c.x j) : False := by
    induction i generalizing j with
    | zero => exact c.unique j lt hj h.symm
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j =>
        rw [c.next i, c.next j] at h
        exact ih j (by omega) (by omega) (c.cancel h)
  intro i j h
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | lt
  · exact False.elim (aux _ _ lt j.isLt h)
  · exact eq
  · exact False.elim (aux _ _ lt i.isLt h.symm)

/-- Zero is the last entry of the block. -/
def entry (k i : Nat) : Fin n := if i = 0 then c.x 0 else c.x (k+i)

theorem last_block {s k : Nat} (len : c.N = k + 2^s)
    (shift : ∀ a, 0 < a → a < 2^s → rowPeriod s a ∣ k)
    (a : Nat) (ha : a < 2^s) (b : Nat) (hb : 0 < b) :
    S.mul (c.x (k+a)) (c.x b) = c.entry k (table s a b) := by
  revert b
  revert ha
  generalize he : 2^s - a = t
  induction t using Nat.strongRecOn generalizing a with
  | ind t ih =>
    intro hi
    have first : S.mul (c.x (k+a)) (c.x 1) = c.entry k (table s a 1) := by
      rw [← c.next, Nat.add_assoc, table_one]
      by_cases eq : a+1 = 2^s
      · rw [eq, Nat.mod_self, ← len, c.closes]
        rfl
      · rw [Nat.mod_eq_of_lt (by omega : a+1 < 2^s)]
        simp [entry]
    intro b hb
    induction b with
    | zero => omega
    | succ b prev =>
      by_cases bz : b = 0
      · subst b
        exact first
      rw [c.next b, S.ld, prev (by omega), ← c.next, Nat.add_assoc, table_step]
      rcases table_rise hi b with hz | gt
      · rw [hz, table_zero]
        change S.mul (c.x 0) _ = _
        rw [c.id]
        rw [← c.next (k+a), Nat.add_assoc] at first
        rwa [table_one] at first
      · have ht := table_lt s a b
        have hp : 0 < table s a b := by omega
        rw [entry, ite_eq_right (Nat.ne_of_gt hp)]
        rw [ih _ (by omega : 2^s - table s a b < t) _ rfl ht _ (by omega)]
        rw [Nat.add_comm k, (shift_iff s _ k).mpr (shift _ hp ht) _ (by omega)]

theorem double_dvd {s : Nat} (dvd : 2^s ∣ c.N) (ne : c.N ≠ 2^s) : 2^(s+1) ∣ c.N := by
  have p := c.pos
  have d := Nat.two_pow_pos s
  have room : 2^(s+1) ≤ c.N := by
    obtain ⟨k, hk⟩ := dvd
    have lower : 2 ≤ k := by
      cases k with
      | zero => simp at hk; omega
      | succ k =>
        cases k with
        | zero => simp at hk; contradiction
        | succ k => omega
    rw [hk, Nat.pow_succ]
    exact Nat.mul_le_mul_left _ lower
  let k := c.N - 2^(s+1)
  have len : c.N = k + 2^(s+1) := (Nat.sub_add_cancel room).symm
  have dk : 2^s ∣ k := Nat.dvd_sub dvd (Nat.pow_dvd_pow _ (Nat.le_succ _))
  have div (a : Nat) (hp : 0 < a) (ha : a < 2^(s+1)) : rowPeriod (s+1) a ∣ 2^s := by
    have lt := rowPeriod_lt (s := s+1) (a := a) (by
      rw [Nat.mod_eq_of_lt ha]; omega)
    obtain ⟨r, _, hr⟩ := rowPeriod_power (s+1) a
    rw [hr, Nat.pow_lt_pow_iff_right (by decide)] at lt
    rw [hr]
    exact Nat.pow_dvd_pow _ (by omega)
  have block := c.last_block len (fun a h l ↦ Nat.dvd_trans (div a h l) dk)
  have test := block 0 (Nat.two_pow_pos _) c.N p
  rw [Nat.add_zero, table_zero, c.closes] at test
  have small : c.N % 2^(s+1) < 2^s * 2 := by
    rw [← Nat.pow_succ]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have mod : c.N % 2^(s+1) % 2^s = 0 := by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (Nat.le_succ _)), Nat.mod_eq_zero_of_dvd dvd]
  rcases residue_twice small mod with hz | half
  · exact Nat.dvd_iff_mod_eq_zero.mpr hz
  -- The half-block case would give a nonzero idempotent.
  rw [half, entry, ite_eq_right (Nat.ne_of_gt d)] at test
  have idem : S.mul (c.x (k + 2^s)) (c.x (k + 2^s)) = c.x (k + 2^s) := by
    rw [← test, ← S.ld, c.id]
  have fit : 2^s < 2^(s+1) := by rw [Nat.pow_succ]; omega
  have hz := (zero_iff (s+1) (2^s) (k+2^s)).mpr
    (Nat.dvd_trans (div _ d fit) (Nat.dvd_add dk (Nat.dvd_refl _)))
  rw [block _ fit _ (by omega), hz] at idem
  exact False.elim (c.unique _ (by omega) (by omega) idem.symm)

theorem power_of_two : ∃ s, c.N = 2^s := by
  apply Classical.byContradiction
  intro bad
  have dvd (s : Nat) : 2^s ∣ c.N := by
    induction s with
    | zero => simp
    | succ s ih => exact c.double_dvd ih (fun e ↦ bad ⟨s, e⟩)
  exact Nat.not_le.mpr Nat.lt_two_pow_self (Nat.le_of_dvd c.pos (dvd c.N))

end Cycle

/-- A bijective homomorphism from the actual level-s table to the given shelf. -/
structure Presentation (S : Shelf n) (s : Nat) where
  e : A s → Fin n
  inj : Function.Injective e
  onto : Function.Surjective e
  mul : ∀ i j, S.mul (e i) (e j) = e (row i j)

theorem classify (S : Shelf n) (hf : S.Faithful) (hm : S.Monogenic) :
    ∃ s, n = 2^s ∧ Nonempty (Presentation S s) := by
  obtain ⟨c⟩ := cycle_exists hf hm
  obtain ⟨s, hs⟩ := c.power_of_two
  let e := fun i : A s ↦ c.x i.val
  have inj : Function.Injective e := by
    intro i j eq
    have ie : i.val < c.N := hs.symm ▸ i.isLt
    have je : j.val < c.N := hs.symm ▸ j.isLt
    have h : (⟨i.val, ie⟩ : Fin c.N) = ⟨j.val, je⟩ := c.injective eq
    exact Fin.ext (congrArg (Fin.val (n := c.N)) h)
  have mul (i j : A s) : S.mul (e i) (e j) = e (row i j) := by
    change S.mul (c.x i.val) (c.x j.val) = c.x (table s i.val j.val)
    have hlen : c.N = 0 + 2^s := by omega
    have block (b : Nat) (hb : 0 < b) :
        S.mul (c.x i.val) (c.x b) = c.x (table s i.val b) := by
      have eq := c.last_block hlen (fun _ _ _ ↦ Nat.dvd_zero _) _ i.isLt b hb
      rw [Nat.zero_add, Cycle.entry, Nat.zero_add] at eq
      rw [eq]
      split
      · rename_i h
        rw [h]
      · rfl
    by_cases hj : j.val = 0
    · have eq := block c.N c.pos
      rw [c.closes, hs, ← table_mod_right s i.val (2^s), Nat.mod_self] at eq
      rw [hj]
      exact eq
    exact block _ (Nat.pos_of_ne_zero hj)
  have one : ∃ i, e i = c.x 1 := by
    by_cases h : 1 < 2^s
    · exact ⟨⟨1, h⟩, rfl⟩
    have hn : c.N = 1 := by have := c.pos; omega
    exact ⟨⟨0, Nat.two_pow_pos _⟩, (hn ▸ c.closes : c.x 1 = c.x 0).symm⟩
  have onto : Function.Surjective e := by
    apply c.gen (fun y ↦ ∃ i, e i = y) one
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨_, (mul i j).symm⟩
  have rev : Function.Injective (fun y ↦ Classical.choose (onto y)) := by
    intro y z h
    exact (Classical.choose_spec (onto y)).symm.trans
      ((congrArg e h).trans (Classical.choose_spec (onto z)))
  exact ⟨s, Nat.le_antisymm (size_bound rev) (size_bound inj), ⟨e, inj, onto, mul⟩⟩

end Laver.Dynamics
