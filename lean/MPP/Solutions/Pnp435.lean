import Mathlib

namespace MPP.Solutions.Pnp435

theorem main : ∀ (K : Type) [DecidableEq K] (S : K → List Bool) (k : K) (x : Bool) (b : ℕ),
    (x :: S k).length ≤ b →
    (Function.update S k (x :: S k)) k ++ true :: List.replicate (b - (x :: S k).length) false =
      x :: (S k ++ true :: List.replicate (b - 1 - (S k).length) false) := by
  intro K _ S k x b _
  have e : b - ((S k).length + 1) = b - 1 - (S k).length := by omega
  rw [Function.update_self]
  simp only [List.cons_append, List.length_cons, e]

end MPP.Solutions.Pnp435
