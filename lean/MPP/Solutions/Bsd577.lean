import Mathlib

namespace MPP.Solutions.Bsd577

theorem main : ∀ (m n t s : ℤ), (m - n * t) * (m - n * s) = m ^ 2 - (t + s) * m * n + t * s * n ^ 2 := by
  intro m n t s
  ring

end MPP.Solutions.Bsd577
