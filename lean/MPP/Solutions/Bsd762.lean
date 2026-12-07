import Mathlib
import MPP.Solutions.Bsd288

namespace MPP.Solutions.Bsd762

theorem main : ∀ (K : Type) [Field K] (W : WeierstrassCurve K) [W.IsElliptic], (5 : K) ≠ 0 → W.a₁ = 0 → W.a₂ = 0 → W.a₃ = 0 →
    IsCoprime (W.preΨ' 5) (Polynomial.derivative (W.preΨ' 5)) := by
  intro K _ W _ h5 h1 h2 h3
  obtain ⟨A, B, hAB⟩ := MPP.Solutions.Bsd288.main K W h1 h2 h3
  have hne : (5 : K) ^ 12 * W.Δ ^ 22 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h5) (pow_ne_zero _ W.isUnit_Δ.ne_zero)
  refine ⟨Polynomial.C ((5 : K) ^ 12 * W.Δ ^ 22)⁻¹ * A,
    Polynomial.C ((5 : K) ^ 12 * W.Δ ^ 22)⁻¹ * B, ?_⟩
  have key : Polynomial.C ((5 : K) ^ 12 * W.Δ ^ 22)⁻¹ * A * W.preΨ' 5 +
      Polynomial.C ((5 : K) ^ 12 * W.Δ ^ 22)⁻¹ * B * Polynomial.derivative (W.preΨ' 5) =
      Polynomial.C ((5 : K) ^ 12 * W.Δ ^ 22)⁻¹ *
        (A * W.preΨ' 5 + B * Polynomial.derivative (W.preΨ' 5)) := by
    ring
  rw [key, hAB, ← Polynomial.C_mul, inv_mul_cancel₀ hne, Polynomial.C_1]

end MPP.Solutions.Bsd762
