import Mathlib
import MPP.Defs.PvsNP

namespace MPP.Solutions.Pnp397

open MPP.PvsNP Turing

theorem main : ∀ x w w' : List Bool, pair x w = pair x w' → w = w' := by
  intro x w w' h
  simp only [pair, List.append_assoc] at h
  exact List.append_cancel_left (List.append_cancel_left h)

end MPP.Solutions.Pnp397
