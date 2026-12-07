import Mathlib

namespace MPP.Solutions.Pnp289

theorem main : ∀ (q : List (Bool × Bool)) (i k j : ℕ), i ≤ k → k ≤ j →
  (q.drop i).take (j - i) = (q.drop i).take (k - i) ++ (q.drop k).take (j - k)
  := by
  intro q i k j hik hkj
  have e : j - i = (k - i) + (j - k) := by omega
  have h2 : (q.drop i).drop (k - i) = q.drop k := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [e, List.take_add, h2]

end MPP.Solutions.Pnp289
