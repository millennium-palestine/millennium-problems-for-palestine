import Mathlib

namespace MPP.Solutions.Pnp434

theorem main : ∀ (b : ℕ) (u : List Bool), u.length ≤ b →
    (u ++ true :: List.replicate (b - u.length) false)[u.length]? = some true := by
  intro b u _
  simp [List.getElem?_append_right]

end MPP.Solutions.Pnp434
