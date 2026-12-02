import Mathlib

namespace MPP.Solutions.Bsd578

theorem main : ∀ (p N : ℤ), (1 : ℤ) ^ 2 - (p + 1 - N) * 1 * 1 + p * 1 ^ 2 = N := by
  intro p N
  ring

end MPP.Solutions.Bsd578
