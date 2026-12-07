import Mathlib

namespace MPP.Solutions.Pnp433

theorem main : ∀ (b : ℕ) (x : Bool) (u : List Bool) (i : ℕ), (x :: u).length ≤ b →
    ((x :: u) ++ true :: List.replicate (b - (x :: u).length) false)[i + 1]? =
      (u ++ true :: List.replicate (b - 1 - u.length) false)[i]? := by
  intro b x u i _
  have e : b - (u.length + 1) = b - 1 - u.length := by omega
  simp only [List.cons_append, List.length_cons, e, List.getElem?_cons_succ]

end MPP.Solutions.Pnp433
