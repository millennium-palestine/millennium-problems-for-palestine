import Mathlib

namespace MPP.Solutions.Pnp350

theorem main : ∀ i j i' j' : ℕ, i ≤ j → i' ≤ j' →
    j * (j + 1) / 2 + (j - i) = j' * (j' + 1) / 2 + (j' - i') → i = i' ∧ j = j' := by
  have step : ∀ j : ℕ, (j + 1) * (j + 1 + 1) / 2 = j * (j + 1) / 2 + (j + 1) := by
    intro j
    have h1 : (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) := by ring
    rw [h1]
    exact Nat.add_mul_div_left _ _ (by norm_num : (0 : ℕ) < 2)
  have mono : Monotone (fun j : ℕ => j * (j + 1) / 2) := by
    apply monotone_nat_of_le_succ
    intro n
    show n * (n + 1) / 2 ≤ (n + 1) * (n + 1 + 1) / 2
    rw [step n]
    omega
  intro i j i' j' hij hi'j' heq
  rcases lt_trichotomy j j' with hlt | heq' | hgt
  · exfalso
    have h1 : (j + 1) * (j + 1 + 1) / 2 ≤ j' * (j' + 1) / 2 := mono (Nat.succ_le_of_lt hlt)
    rw [step j] at h1
    omega
  · subst heq'
    exact ⟨by omega, rfl⟩
  · exfalso
    have h1 : (j' + 1) * (j' + 1 + 1) / 2 ≤ j * (j + 1) / 2 := mono (Nat.succ_le_of_lt hgt)
    rw [step j'] at h1
    omega

end MPP.Solutions.Pnp350
