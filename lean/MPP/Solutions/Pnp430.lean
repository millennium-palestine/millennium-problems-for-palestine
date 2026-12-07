import Mathlib

namespace MPP.Solutions.Pnp430

theorem main : ∀ (b : ℕ) (x : Bool) (u : List Bool), (x :: u).length ≤ b →
    ((x :: u) ++ true :: List.replicate (b - (x :: u).length) false).tail =
      u ++ true :: List.replicate (b - 1 - u.length) false := by
  intro b x u _
  have e : b - (u.length + 1) = b - 1 - u.length := by omega
  simp only [List.cons_append, List.tail_cons, List.length_cons, e]

end MPP.Solutions.Pnp430
