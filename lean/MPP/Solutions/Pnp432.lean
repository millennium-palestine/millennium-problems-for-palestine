import Mathlib

namespace MPP.Solutions.Pnp432

theorem main : ∀ (b : ℕ) (x : Bool) (u : List Bool), (x :: u).length ≤ b →
    ((x :: u) ++ true :: List.replicate (b - (x :: u).length) false).head? = some x := by
  intro b x u _
  simp

end MPP.Solutions.Pnp432
