import Mathlib

namespace MPP.Solutions.Pnp436

theorem main : ∀ (K : Type) [DecidableEq K] (S : K → List Bool) (k : K) (x : Bool) (u : List Bool) (b : ℕ),
    S k = x :: u → (x :: u).length ≤ b →
    (S k ++ true :: List.replicate (b - (S k).length) false).tail =
      (Function.update S k u) k ++ true :: List.replicate (b - 1 - ((Function.update S k u) k).length) false := by
  intro K _ S k x u b hS _
  have e : b - (x :: u).length = b - 1 - u.length := by
    rw [List.length_cons]
    omega
  rw [hS, Function.update_self, e, List.cons_append, List.tail_cons]

end MPP.Solutions.Pnp436
