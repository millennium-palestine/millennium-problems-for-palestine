import Mathlib
import MPP.Solutions.Bsd221
import MPP.Solutions.Bsd587

namespace MPP.Solutions.Bsd588

open WeierstrassCurve Polynomial

theorem main : ∀ (K : Type) [Field K] [DecidableEq K] [IsAlgClosed K] (W : WeierstrassCurve K) [W.IsElliptic]
    (P : W.toAffine.Point), ∃ Q : W.toAffine.Point, (2 : ℕ) • Q = P := by
  intro K _ _ _ W _ P
  cases P with
  | zero => exact ⟨0, nsmul_zero _⟩
  | @some x0 y0 h0 =>
    -- the quartic N(t) - x0 Ψ(t), monic of degree 4
    set f : K[X] := X ^ 4 - C W.b₄ * X ^ 2 - C (2 * W.b₆) * X - C W.b₈ -
      C x0 * (C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆) with hfdef
    have hfdeg : f.natDegree = 4 := by
      rw [hfdef]
      compute_degree!
    have hfeval : ∀ t : K, f.eval t = t ^ 4 - W.b₄ * t ^ 2 - 2 * W.b₆ * t - W.b₈ -
        x0 * (4 * t ^ 3 + W.b₂ * t ^ 2 + 2 * W.b₄ * t + W.b₆) := by
      intro t
      rw [hfdef]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_add]
    have hfdeg0 : f.degree ≠ 0 := by
      intro h
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h.le
      omega
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f hfdeg0
    have hr' : r ^ 4 - W.b₄ * r ^ 2 - 2 * W.b₆ * r - W.b₈ -
        x0 * (4 * r ^ 3 + W.b₂ * r ^ 2 + 2 * W.b₄ * r + W.b₆) = 0 := by
      rw [← hfeval]
      exact hr
    -- Ψ(r) ≠ 0 by bsd-587
    have hΨ : 4 * r ^ 3 + W.b₂ * r ^ 2 + 2 * W.b₄ * r + W.b₆ ≠ 0 := by
      intro hΨ0
      exact MPP.Solutions.Bsd587.main K W r (by linear_combination hr' + x0 * hΨ0) hΨ0
    -- a root y over r
    have hqdeg : (X ^ 2 + C (W.a₁ * r + W.a₃) * X - C (r ^ 3 + W.a₂ * r ^ 2 + W.a₄ * r + W.a₆) : K[X]).degree ≠ 0 := by
      intro h
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h.le
      have h2: (X ^ 2 + C (W.a₁ * r + W.a₃) * X - C (r ^ 3 + W.a₂ * r ^ 2 + W.a₄ * r + W.a₆) : K[X]).natDegree = 2 := by
        compute_degree!
      omega
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hqdeg
    have hy' : y ^ 2 + (W.a₁ * r + W.a₃) * y - (r ^ 3 + W.a₂ * r ^ 2 + W.a₄ * r + W.a₆) = 0 := by
      simpa [Polynomial.IsRoot.def] using hy
    have hcurve : W.toAffine.Equation r y :=
      (WeierstrassCurve.Affine.equation_iff r y).mpr (by linear_combination hy')
    have hns : W.toAffine.Nonsingular r y := WeierstrassCurve.Affine.equation_iff_nonsingular.mp hcurve
    have hψ2 : (2 * y + W.a₁ * r + W.a₃) ^ 2 = 4 * r ^ 3 + W.b₂ * r ^ 2 + 2 * W.b₄ * r + W.b₆ := by
      unfold WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
      linear_combination 4 * hy'
    have hψ : 2 * y + W.a₁ * r + W.a₃ ≠ 0 := by
      intro h0
      apply hΨ
      rw [← hψ2, h0]
      ring
    have hne : y ≠ W.toAffine.negY r y := by
      unfold WeierstrassCurve.Affine.negY
      intro h0
      exact hψ (by linear_combination h0)
    obtain ⟨x', y', h', hsum, hx'⟩ := MPP.Solutions.Bsd221.main K W r y hns hne
    have hx0 : x' = x0 := by
      have hmul : x' * (2 * y + W.a₁ * r + W.a₃) ^ 2 = x0 * (2 * y + W.a₁ * r + W.a₃) ^ 2 := by
        linear_combination hx' + hr' - x0 * hψ2
      exact mul_right_cancel₀ (pow_ne_zero 2 hψ) hmul
    have hcurve' : y' ^ 2 + W.a₁ * x0 * y' + W.a₃ * y' = x0 ^ 3 + W.a₂ * x0 ^ 2 + W.a₄ * x0 + W.a₆ := by
      have := (WeierstrassCurve.Affine.equation_iff x' y').mp h'.1
      rw [hx0] at this
      exact this
    have hcurve0 : y0 ^ 2 + W.a₁ * x0 * y0 + W.a₃ * y0 = x0 ^ 3 + W.a₂ * x0 ^ 2 + W.a₄ * x0 + W.a₆ :=
      (WeierstrassCurve.Affine.equation_iff x0 y0).mp h0.1
    have hyy : (y' - y0) * (y' + y0 + W.a₁ * x0 + W.a₃) = 0 := by
      linear_combination hcurve' - hcurve0
    rcases mul_eq_zero.mp hyy with h1 | h1
    · refine ⟨WeierstrassCurve.Affine.Point.some r y hns, ?_⟩
      rw [two_nsmul, hsum, WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hx0, by linear_combination h1⟩
    · refine ⟨-WeierstrassCurve.Affine.Point.some r y hns, ?_⟩
      have hQQ : WeierstrassCurve.Affine.Point.some r y hns + WeierstrassCurve.Affine.Point.some r y hns =
          -WeierstrassCurve.Affine.Point.some x0 y0 h0 := by
        rw [hsum, WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
        refine ⟨hx0, ?_⟩
        unfold WeierstrassCurve.Affine.negY
        linear_combination h1
      rw [two_nsmul, ← neg_add, hQQ, neg_neg]

end MPP.Solutions.Bsd588
