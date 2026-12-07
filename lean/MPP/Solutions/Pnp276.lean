import Mathlib

namespace MPP.Solutions.Pnp276

theorem main : ∀ n i j : ℕ, i ≤ j → j < n → j * (j + 1) / 2 + i < n * (n + 1) / 2 := by
  intro n i j hij hjn
  have h1 : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self j)
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have h3 : (j + 1) * (j + 2) ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h4 : (j + 1) * (j + 2) = j * (j + 1) + 2 * j + 2 := by ring
  rw [h4] at h3
  omega

end MPP.Solutions.Pnp276
