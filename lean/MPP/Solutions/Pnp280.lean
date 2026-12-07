import Mathlib

namespace MPP.Solutions.Pnp280

theorem main : ∀ i i' j : ℕ, i < i' → i' ≤ j →
    j * (j + 1) / 2 + (j - i') < j * (j + 1) / 2 + (j - i) := by
  intro i i' j hii' hi'j
  omega

end MPP.Solutions.Pnp280
