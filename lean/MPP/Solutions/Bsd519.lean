import Mathlib

namespace MPP.Solutions.Bsd519

theorem main : ∀ (K : Type) [Field K] [DecidableEq K] (W : WeierstrassCurve K), W.a₁ = 0 → W.a₂ = 0 → W.a₃ = 0 →
    ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
      (3 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = 0 →
        (W.preΨ' 3).eval x = 0 := by
  intro K _ _ W ha1 ha2 ha3 x y h hP
  have ha1' : W.toAffine.a₁ = 0 := ha1
  have ha2' : W.toAffine.a₂ = 0 := ha2
  have ha3' : W.toAffine.a₃ = 0 := ha3
  have hP2 : (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) +
      WeierstrassCurve.Affine.Point.some x y h = -WeierstrassCurve.Affine.Point.some x y h := by
    rw [three_nsmul] at hP
    exact eq_neg_of_add_eq_zero_right hP
  by_cases hne : y = W.toAffine.negY x y
  · exfalso
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hne] at hP2
    exact WeierstrassCurve.Affine.Point.some_ne_zero h (neg_eq_zero.mp hP2.symm)
  · rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne, WeierstrassCurve.Affine.Point.neg_some] at hP2
    injection hP2 with hx _
    have hden : 2 * y ≠ 0 := by
      intro e
      apply hne
      rw [WeierstrassCurve.Affine.negY, ha1, ha3]
      linear_combination e
    have hE : y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := by
      have := h.1
      rw [WeierstrassCurve.Affine.equation_iff, ha1, ha2, ha3] at this
      linear_combination this
    have hd : y - W.toAffine.negY x y = 2 * y := by
      rw [WeierstrassCurve.Affine.negY, ha1', ha3']
      ring
    have hL : W.toAffine.slope x x y y = (3 * x ^ 2 + W.a₄) / (2 * y) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne, hd, ha1', ha2']
      ring
    rw [WeierstrassCurve.Affine.addX, hL, ha1', ha2'] at hx
    have hlam : ((3 * x ^ 2 + W.a₄) / (2 * y)) ^ 2 = 3 * x := by
      linear_combination hx
    have hE1 : (3 * x ^ 2 + W.a₄) ^ 2 = 12 * x * y ^ 2 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hden)] at hlam
      linear_combination hlam
    have key : 3 * x ^ 4 + 6 * W.a₄ * x ^ 2 + 12 * W.a₆ * x - W.a₄ ^ 2 = 0 := by
      linear_combination (-1 : K) * hE1 + (-12 * x) * hE
    rw [WeierstrassCurve.preΨ'_three, WeierstrassCurve.Ψ₃]
    simp [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha1, ha2, ha3]
    linear_combination key

end MPP.Solutions.Bsd519
