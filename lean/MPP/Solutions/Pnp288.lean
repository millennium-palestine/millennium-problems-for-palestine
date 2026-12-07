import Mathlib

namespace MPP.Solutions.Pnp288

theorem main : ∀ (q : List (Bool × Bool)) (i j : ℕ), i + 2 ≤ j → j ≤ q.length →
  (q.drop i).take (j - i) = (q.drop i).take 1 ++ (q.drop (i + 1)).take (j - i - 2) ++ (q.drop (j - 1)).take 1
  := by
  intro q i j hij hjq
  have split : ∀ a k b : ℕ, a ≤ k → k ≤ b →
      (q.drop a).take (b - a) = (q.drop a).take (k - a) ++ (q.drop k).take (b - k) := by
    intro a k b hak hkb
    have e : b - a = (k - a) + (b - k) := by omega
    have h2 : (q.drop a).drop (k - a) = q.drop k := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [e, List.take_add, h2]
  have A := split i (i + 1) j (by omega) (by omega)
  have B := split (i + 1) (j - 1) j (by omega) (by omega)
  have e1 : i + 1 - i = 1 := by omega
  have e2 : j - 1 - (i + 1) = j - i - 2 := by omega
  have e3 : j - (j - 1) = 1 := by omega
  rw [A, B, e1, e2, e3, List.append_assoc]

end MPP.Solutions.Pnp288
