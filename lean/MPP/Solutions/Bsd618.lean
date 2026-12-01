import Mathlib

namespace MPP.Solutions.Bsd618

theorem main : ∀ (K : Type) [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] (x y : K)
    (h : W.toAffine.Nonsingular x y),
    2 * y + W.a₁ * x + W.a₃ ≠ 0 →
    (W.preΨ' 3).eval x = 0 →
    (3 : ℤ) • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = 0 := by
  intro K _ _ W _ x y h hD hψ
  have hW : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
    (WeierstrassCurve.Affine.equation_iff x y).1 h.1
  have hne : y ≠ W.toAffine.negY x y := fun e => hD (by
    rw [WeierstrassCurve.Affine.negY] at e
    linear_combination e)
  have hd : y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ := by
    rw [WeierstrassCurve.Affine.negY]
    ring
  rw [WeierstrassCurve.preΨ'_three] at hψ
  simp only [WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat] at hψ
  have hE : (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ^ 2
      + W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) * (2 * y + W.a₁ * x + W.a₃)
      - (W.a₂ + 3 * x) * (2 * y + W.a₁ * x + W.a₃) ^ 2 = 0 := by
    linear_combination (-W.a₁ ^ 2 - 4 * W.a₂ - 12 * x) * hW - hψ
  -- the doubling x-coordinate equals x
  have hX : W.toAffine.addX x x (W.toAffine.slope x x y y) = x := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne, hd]
    simp only [WeierstrassCurve.Affine.addX]
    generalize hL : (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (2 * y + W.a₁ * x + W.a₃) = L
    have hLD : L * (2 * y + W.a₁ * x + W.a₃) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
      rw [← hL]
      exact div_mul_cancel₀ _ hD
    have hq : (2 * y + W.a₁ * x + W.a₃) ^ 2 * (L ^ 2 + W.a₁ * L - W.a₂ - 3 * x) = 0 := by
      linear_combination hE + (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y
        + L * (2 * y + W.a₁ * x + W.a₃) + W.a₁ * (2 * y + W.a₁ * x + W.a₃)) * hLD
    have hQ := (mul_eq_zero.mp hq).resolve_left (pow_ne_zero 2 hD)
    linear_combination hQ
  -- so 2P = P or 2P = -P, and 2P = P is impossible for P ≠ 0
  have hP0 : (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) ≠ 0 :=
    WeierstrassCurve.Affine.Point.some_ne_zero h
  have hPP : (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point)
      + WeierstrassCurve.Affine.Point.some x y h
      = WeierstrassCurve.Affine.Point.some x y h
      ∨ (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point)
      + WeierstrassCurve.Affine.Point.some x y h
      = -WeierstrassCurve.Affine.Point.some x y h := by
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne]
    exact WeierstrassCurve.Affine.Point.X_eq_iff.mp hX
  rcases hPP with e | e
  · exfalso
    apply hP0
    have := congrArg (fun z => z - WeierstrassCurve.Affine.Point.some x y h) e
    simp at this
  · rw [show (3 : ℤ) = 2 + 1 by norm_num, add_zsmul, one_zsmul, two_zsmul, e, neg_add_cancel]

end MPP.Solutions.Bsd618
