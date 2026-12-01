import Mathlib

namespace MPP.Solutions.Bsd517

theorem main : ∀ (K : Type) [Field K] [DecidableEq K] (W : WeierstrassCurve K) (x y : K) (h : W.toAffine.Nonsingular x y),
    2 * y + W.a₁ * x + W.a₃ ≠ 0 →
    ∃ (x' y' : K) (h' : W.toAffine.Nonsingular x' y'),
      (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) + WeierstrassCurve.Affine.Point.some x y h =
        WeierstrassCurve.Affine.Point.some x' y' h' ∧
      x' = ((3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (2 * y + W.a₁ * x + W.a₃)) ^ 2
        + W.a₁ * ((3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (2 * y + W.a₁ * x + W.a₃))
        - W.a₂ - 2 * x := by
  intro K _ _ W x y h hy
  have hne : y ≠ W.toAffine.negY x y := by
    intro e
    apply hy
    rw [WeierstrassCurve.Affine.negY] at e
    linear_combination e
  refine ⟨W.toAffine.addX x x (W.toAffine.slope x x y y), W.toAffine.addY x x y (W.toAffine.slope x x y y),
    WeierstrassCurve.Affine.nonsingular_add h h (fun hxy => hne hxy.right),
    WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne, ?_⟩
  have hd : y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ := by
    rw [WeierstrassCurve.Affine.negY]
    ring
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne, hd]
  simp only [WeierstrassCurve.Affine.addX]
  ring

end MPP.Solutions.Bsd517
