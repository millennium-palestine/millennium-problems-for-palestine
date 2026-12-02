import Mathlib

namespace MPP.Solutions.Bsd627

open WeierstrassCurve

theorem main : ∀ (K : Type) [Field K] [DecidableEq K] (W : WeierstrassCurve K) (x y : K)
    (h : W.toAffine.Nonsingular x y),
    (2 : ℤ) • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = 0 →
    2 * y + W.a₁ * x + W.a₃ = 0 := by
  intro K _ _ W x y h h2
  rw [two_zsmul] at h2
  have hneg := eq_neg_of_add_eq_zero_left h2
  rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq] at hneg
  have hy := hneg.2
  unfold WeierstrassCurve.Affine.negY at hy
  linear_combination hy

end MPP.Solutions.Bsd627
