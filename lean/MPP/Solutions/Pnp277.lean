import Mathlib

namespace MPP.Solutions.Pnp277

theorem main : ∀ i j i' j' : ℕ, i ≤ j → i' ≤ j' →
    j * (j + 1) / 2 + i = j' * (j' + 1) / 2 + i' → i = i' ∧ j = j' := by
  intro i j i' j' hij hij' heq
  rcases lt_trichotomy j j' with h | h | h
  · exfalso
    have h1 : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self j)
    have h2 : 2 * (j' * (j' + 1) / 2) = j' * (j' + 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self j')
    have h3 : (j + 1) * (j + 2) ≤ j' * (j' + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h4 : (j + 1) * (j + 2) = j * (j + 1) + 2 * j + 2 := by ring
    rw [h4] at h3
    omega
  · subst h
    exact ⟨by omega, rfl⟩
  · exfalso
    have h1 : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self j)
    have h2 : 2 * (j' * (j' + 1) / 2) = j' * (j' + 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self j')
    have h3 : (j' + 1) * (j' + 2) ≤ j * (j + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h4 : (j' + 1) * (j' + 2) = j' * (j' + 1) + 2 * j' + 2 := by ring
    rw [h4] at h3
    omega

end MPP.Solutions.Pnp277
