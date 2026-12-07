import Mathlib

namespace MPP.Solutions.Pnp428

theorem main : ∀ (b : ℕ) (u rest : List Bool), u.length ≤ b →
    ((u ++ true :: List.replicate (b - u.length) false) ++ rest).take (b + 1) = u ++ true :: List.replicate (b - u.length) false ∧
    ((u ++ true :: List.replicate (b - u.length) false) ++ rest).drop (b + 1) = rest := by
  intro b u rest hu
  have hl : (u ++ true :: List.replicate (b - u.length) false).length = b + 1 := by
    simp only [List.length_append, List.length_cons, List.length_replicate]
    omega
  constructor
  · exact List.take_left' hl
  · exact List.drop_left' hl

end MPP.Solutions.Pnp428
