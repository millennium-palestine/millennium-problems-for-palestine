import Mathlib

namespace MPP.Solutions.Pnp435

theorem main : ∀ (K : Type) [DecidableEq K] (S : K → List Bool) (k : K) (x : Bool) (b : ℕ),
    (x :: S k).length ≤ b →
    (Function.update S k (x :: S k)) k ++ true :: List.replicate (b - (x :: S k).length) false =
      x :: (S k ++ true :: List.replicate (b - 1 - (S k).length) false) := by
  intro K _ S k x b _
  have e : b - (x :: S k).length = b - 1 - (S k).length := by
    rw [List.length_cons]
    omega
  rw [Function.update_self, e, List.cons_append]

end MPP.Solutions.Pnp435
