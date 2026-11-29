import Mathlib

namespace MPP.Solutions.Bsd415

theorem main : ∀ (K : Type) [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] (x y x2 y2 : K)
    (h : W.toAffine.Nonsingular x y) (h2 : W.toAffine.Nonsingular x2 y2),
    (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) =
      WeierstrassCurve.Affine.Point.some x2 y2 h2 →
    x2 * (W.Ψ₂Sq).eval x = (W.Φ 2).eval x := by
  intro K _ _ W _ x y x2 y2 h h2 hP
  have hE : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
    (WeierstrassCurve.Affine.equation_iff x y).mp
      ((WeierstrassCurve.Affine.nonsingular_iff x y).mp h).1
  by_cases hd : y = W.toAffine.negY x y
  · rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_eq hd] at hP
    exact absurd hP.symm (WeierstrassCurve.Affine.Point.some_ne_zero h2)
  rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hd] at hP
  have hx2 : x2 = W.toAffine.addX x x (W.toAffine.slope x x y y) :=
    (WeierstrassCurve.Affine.Point.some.inj hP).1.symm
  have hd0 : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    intro h0
    apply hd
    rw [WeierstrassCurve.Affine.negY]
    linear_combination h0
  have hslope : W.toAffine.slope x x y y = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) /
      (2 * y + W.a₁ * x + W.a₃) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hd]
    congr 1
    rw [WeierstrassCurve.Affine.negY]
    ring
  rw [hx2, hslope, WeierstrassCurve.Φ_two]
  generalize hℓ : (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) /
      (2 * y + W.a₁ * x + W.a₃) = ℓ
  have hℓd : ℓ * (2 * y + W.a₁ * x + W.a₃) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [← hℓ]
    exact div_mul_cancel₀ _ hd0
  have key : ((3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ^ 2 +
      W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) * (2 * y + W.a₁ * x + W.a₃) -
      (W.a₂ + 2 * x) * (2 * y + W.a₁ * x + W.a₃) ^ 2) *
      (4 * x ^ 3 + (W.a₁ ^ 2 + 4 * W.a₂) * x ^ 2 + 2 * (2 * W.a₄ + W.a₁ * W.a₃) * x +
        (W.a₃ ^ 2 + 4 * W.a₆)) =
      (x ^ 4 - (2 * W.a₄ + W.a₁ * W.a₃) * x ^ 2 - 2 * (W.a₃ ^ 2 + 4 * W.a₆) * x -
        (W.a₁ ^ 2 * W.a₆ + 4 * W.a₂ * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * W.a₃ ^ 2 - W.a₄ ^ 2)) *
        (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
    linear_combination (-((W.a₁ ^ 2 + 4 * W.a₂) * x + (2 * W.a₄ + W.a₁ * W.a₃) + 6 * x ^ 2) ^ 2) * hE
  simp only [WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
    WeierstrassCurve.Affine.addX]
  apply mul_right_cancel₀ (pow_ne_zero 2 hd0)
  linear_combination (((4 * x ^ 3 + (W.a₁ ^ 2 + 4 * W.a₂) * x ^ 2 + 2 * (2 * W.a₄ + W.a₁ * W.a₃) * x +
        (W.a₃ ^ 2 + 4 * W.a₆))) * (ℓ * (2 * y + W.a₁ * x + W.a₃) + (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y)) +
      W.a₁ * (2 * y + W.a₁ * x + W.a₃) * (4 * x ^ 3 + (W.a₁ ^ 2 + 4 * W.a₂) * x ^ 2 + 2 * (2 * W.a₄ + W.a₁ * W.a₃) * x +
        (W.a₃ ^ 2 + 4 * W.a₆))) * hℓd + key

end MPP.Solutions.Bsd415
