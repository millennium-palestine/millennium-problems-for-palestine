import Mathlib

namespace MPP.Solutions.Pnp431

theorem main : ∀ b : ℕ, ([] : List Bool) ++ true :: List.replicate (b - ([] : List Bool).length) false =
    true :: List.replicate b false := by
  intro b
  simp

end MPP.Solutions.Pnp431
