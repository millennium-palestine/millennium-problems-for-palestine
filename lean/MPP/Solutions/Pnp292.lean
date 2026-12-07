import Mathlib

namespace MPP.Solutions.Pnp292

theorem main : ∀ i j k : ℕ, i < k → k < j →
    k * (k + 1) / 2 + (k - i) < j * (j + 1) / 2 + (j - i) ∧
    j * (j + 1) / 2 + (j - k) < j * (j + 1) / 2 + (j - i) := by
  intro i j k hik hkj
  have h1 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
  have h2 : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self j)
  have h3 : (k + 1) * (k + 2) ≤ j * (j + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h4 : (k + 1) * (k + 2) = k * (k + 1) + 2 * k + 2 := by ring
  rw [h4] at h3
  constructor <;> omega

end MPP.Solutions.Pnp292
