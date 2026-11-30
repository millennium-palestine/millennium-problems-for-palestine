import Mathlib

namespace MPP.Solutions.Pnp351

theorem main : ∀ i j k : ℕ, i ≤ j → j ≤ k →
    j * (j + 1) / 2 + (j - i) ≤ k * (k + 1) / 2 + (k - i) := by
  intro i j k hij hjk
  have hmul : j * (j + 1) ≤ k * (k + 1) := Nat.mul_le_mul hjk (Nat.succ_le_succ hjk)
  have hhalf : j * (j + 1) / 2 ≤ k * (k + 1) / 2 := Nat.div_le_div_right hmul
  omega

end MPP.Solutions.Pnp351
