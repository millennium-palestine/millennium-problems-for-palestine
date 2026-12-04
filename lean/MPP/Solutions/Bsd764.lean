import Mathlib

namespace MPP.Solutions.Bsd764

theorem main : ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (k m : ℤ),
    W.ψ (m + k + 2) * W.ψ (m - k - 2) * (W.ψ (k + 2) * W.ψ k) +
        W.ψ (m + 1) * W.ψ (m - 1) * W.ψ (2 * k + 3) =
      W.ψ (m + k + 1) * W.ψ (m - k - 1) * (W.ψ (k + 3) * W.ψ (k + 1)) →
    W.ψ (m + k + 1) * W.ψ (m - k - 1) =
      W.ψ (m + 1) * W.ψ (m - 1) * W.ψ (k + 1) ^ 2 - W.ψ (k + 2) * W.ψ k * W.ψ m ^ 2 →
    (W.ψ (m + k + 2) * W.ψ (m - k - 2) -
        (W.ψ (m + 1) * W.ψ (m - 1) * W.ψ (k + 2) ^ 2 - W.ψ (k + 3) * W.ψ (k + 1) * W.ψ m ^ 2)) *
      (W.ψ (k + 2) * W.ψ k) = 0 := by
  intro K _ W k m H1 H2
  have hodd : W.ψ (2 * k + 3) =
      W.ψ (k + 3) * W.ψ (k + 1) ^ 3 - W.ψ (k + 2) ^ 3 * W.ψ k := by
    have h := W.ψ_odd (k + 1)
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, show k + 1 + 2 = k + 3 by ring,
      show k + 1 - 1 = k by ring, show k + 1 + 1 = k + 2 by ring] at h
    rw [h]
    ring
  linear_combination H1 + W.ψ (k + 3) * W.ψ (k + 1) * H2 - W.ψ (m + 1) * W.ψ (m - 1) * hodd

end MPP.Solutions.Bsd764
