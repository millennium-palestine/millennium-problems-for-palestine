import Mathlib

namespace MPP.Solutions.Pnp279

theorem main : ∀ i k j m : ℕ, i ≤ k → k < j → m ≤ j →
    k * (k + 1) / 2 + (k - i) < j * (j + 1) / 2 + (j - m) := by
  intro i k j m hik hkj hmj
  have h1 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
  have h2 : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self j)
  have h3 : (k + 1) * (k + 2) ≤ j * (j + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h4 : (k + 1) * (k + 2) = k * (k + 1) + 2 * k + 2 := by ring
  rw [h4] at h3
  omega

end MPP.Solutions.Pnp279
