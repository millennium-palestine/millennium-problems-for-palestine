import Mathlib

namespace MPP.Solutions.Bsd617

theorem main : ∀ (K : Type) [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] (x y : K)
    (h : W.toAffine.Nonsingular x y),
    (3 : ℤ) • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = 0 →
    (W.preΨ' 3).eval x = 0 := by
  intro K _ _ W _ x y h h3
  have hW : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
    (WeierstrassCurve.Affine.equation_iff x y).1 h.1
  -- the point P = (x, y) is not zero, and 2y + a₁x + a₃ ≠ 0 since P is not 2-torsion
  have hP0 : (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) ≠ 0 :=
    WeierstrassCurve.Affine.Point.some_ne_zero h
  have hD : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    intro hD0
    have hyy : y = W.toAffine.negY x y := by
      rw [WeierstrassCurve.Affine.negY]
      linear_combination hD0
    have h2 := WeierstrassCurve.Affine.Point.add_self_of_Y_eq (h₁ := h) hyy
    have e : (3 : ℤ) • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point)
        = WeierstrassCurve.Affine.Point.some x y h := by
      rw [show (3 : ℤ) = 2 + 1 by norm_num, add_zsmul, one_zsmul, two_zsmul, h2, zero_add]
    rw [h3] at e
    exact hP0 e.symm
  have hne : y ≠ W.toAffine.negY x y := fun e => hD (by
    rw [WeierstrassCurve.Affine.negY] at e
    linear_combination e)
  -- 2P = -P, because 3P = 0
  have h2P : (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point)
      + WeierstrassCurve.Affine.Point.some x y h
      = -WeierstrassCurve.Affine.Point.some x y h := by
    have e : (3 : ℤ) • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point)
        = (WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some x y h)
          + WeierstrassCurve.Affine.Point.some x y h := by
      rw [show (3 : ℤ) = 2 + 1 by norm_num, add_zsmul, one_zsmul, two_zsmul]
    rw [e] at h3
    exact eq_neg_of_add_eq_zero_left h3
  -- compare x-coordinates of 2P and -P
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne, WeierstrassCurve.Affine.Point.neg_some] at h2P
  have hx := (WeierstrassCurve.Affine.Point.some.inj h2P).1
  have hd : y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ := by
    rw [WeierstrassCurve.Affine.negY]
    ring
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne, hd] at hx
  simp only [WeierstrassCurve.Affine.addX] at hx
  -- clear the denominator 2y + a₁x + a₃ in the slope
  generalize hL : (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (2 * y + W.a₁ * x + W.a₃) = L at hx
  have hLD : L * (2 * y + W.a₁ * x + W.a₃) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [← hL]
    exact div_mul_cancel₀ _ hD
  have hE : (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ^ 2
      + W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) * (2 * y + W.a₁ * x + W.a₃)
      - (W.a₂ + 3 * x) * (2 * y + W.a₁ * x + W.a₃) ^ 2 = 0 := by
    linear_combination (2 * y + W.a₁ * x + W.a₃) ^ 2 * hx
      - ((3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) + L * (2 * y + W.a₁ * x + W.a₃)
        + W.a₁ * (2 * y + W.a₁ * x + W.a₃)) * hLD
  rw [WeierstrassCurve.preΨ'_three]
  simp only [WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
  linear_combination (-1 : K) * hE + (-W.a₁ ^ 2 - 4 * W.a₂ - 12 * x) * hW

end MPP.Solutions.Bsd617
