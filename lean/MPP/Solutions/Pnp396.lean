import Mathlib
import MPP.Defs.PvsNP

namespace MPP.Solutions.Pnp396

open MPP.PvsNP Turing

/-- Doubling each bit doubles the length. -/
theorem dbl_len : ∀ x : List Bool, (x.flatMap fun b => [b, b]).length = 2 * x.length
  | [] => rfl
  | b :: xs => by
    simp only [List.flatMap_cons, List.length_append, dbl_len xs, List.length_cons,
      List.length_nil]
    omega

theorem main : ∀ x w : List Bool, (pair x w).length = 2 * x.length + 2 + w.length := by
  intro x w
  simp only [pair, List.length_append, dbl_len, List.length_cons, List.length_nil]

end MPP.Solutions.Pnp396
