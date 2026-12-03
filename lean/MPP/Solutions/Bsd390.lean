import Mathlib

namespace MPP.Solutions.Bsd390

theorem curve_rel (E : WeierstrassCurve ℚ) (e1 e2 e3 x y : ℚ)
    (h : E.toAffine.Nonsingular x y)
    (ha1 : E.a₁ = 0) (ha3 : E.a₃ = 0) (ha2 : E.a₂ = -(e1 + e2 + e3))
    (ha4 : E.a₄ = e1 * e2 + e1 * e3 + e2 * e3) (ha6 : E.a₆ = -(e1 * e2 * e3)) :
    y ^ 2 = (x - e1) * (x - e2) * (x - e3) := by
  have hE := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at hE
  have ha1' : E.toAffine.a₁ = 0 := ha1
  have ha3' : E.toAffine.a₃ = 0 := ha3
  have ha2' : E.toAffine.a₂ = -(e1 + e2 + e3) := ha2
  have ha4' : E.toAffine.a₄ = e1 * e2 + e1 * e3 + e2 * e3 := ha4
  have ha6' : E.toAffine.a₆ = -(e1 * e2 * e3) := ha6
  rw [ha1', ha3', ha2', ha4', ha6'] at hE
  linear_combination hE

theorem main : ∀ (E : WeierstrassCurve ℚ) (e1 e2 e3 x1 y1 x2 y2 x3 y3 : ℚ)
    (h1 : E.toAffine.Nonsingular x1 y1) (h2 : E.toAffine.Nonsingular x2 y2)
    (h3 : E.toAffine.Nonsingular x3 y3),
    E.a₁ = 0 → E.a₃ = 0 → E.a₂ = -(e1 + e2 + e3) → E.a₄ = e1 * e2 + e1 * e3 + e2 * e3 →
    E.a₆ = -(e1 * e2 * e3) →
    WeierstrassCurve.Affine.Point.some x1 y1 h1 + WeierstrassCurve.Affine.Point.some x2 y2 h2
      = WeierstrassCurve.Affine.Point.some x3 y3 h3 →
    x1 ≠ e1 → x2 ≠ e1 → x3 ≠ e1 →
    ∃ w : ℚ, (x3 - e1) * (x1 - e1) * (x2 - e1) = w ^ 2 := by
  intro E e1 e2 e3 x1 y1 x2 y2 x3 y3 h1 h2 h3 ha1 ha3 ha2 ha4 ha6 hsum hx1 hx2 hx3
  have hc1 := curve_rel E e1 e2 e3 x1 y1 h1 ha1 ha3 ha2 ha4 ha6
  have hc2 := curve_rel E e1 e2 e3 x2 y2 h2 ha1 ha3 ha2 ha4 ha6
  have ha1' : E.toAffine.a₁ = 0 := ha1
  have ha3' : E.toAffine.a₃ = 0 := ha3
  have ha2' : E.toAffine.a₂ = -(e1 + e2 + e3) := ha2
  have ha4' : E.toAffine.a₄ = e1 * e2 + e1 * e3 + e2 * e3 := ha4
  by_cases hx12 : x1 = x2
  · subst x2
    have hq : (y2 - y1) * (y2 + y1) = 0 := by linear_combination hc2 - hc1
    have hy : y2 = y1 := by
      rcases mul_eq_zero.mp hq with hh | hh
      · linarith
      · exfalso
        have hyy : y1 = E.toAffine.negY x1 y2 := by
          simp only [WeierstrassCurve.Affine.negY, ha1', ha3']
          linarith
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hyy] at hsum
        simp at hsum
    subst y2
    have hyne : y1 ≠ E.toAffine.negY x1 y1 := by
      intro hh
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq (h₁ := h1) hh] at hsum
      simp at hsum
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := h1) hyne] at hsum
    simp only [WeierstrassCurve.Affine.Point.some.injEq] at hsum
    obtain ⟨hX, -⟩ := hsum
    have hL : E.toAffine.slope x1 x1 y1 y1
        = (3 * x1 ^ 2 + 2 * (-(e1 + e2 + e3)) * x1 + (e1 * e2 + e1 * e3 + e2 * e3)) / (2 * y1) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne, ha2', ha4', ha1']
      simp only [WeierstrassCurve.Affine.negY, ha1', ha3']
      congr 1 <;> ring
    obtain ⟨T, hT⟩ : ∃ T : ℚ, T = (3 * x1 ^ 2 + 2 * (-(e1 + e2 + e3)) * x1
        + (e1 * e2 + e1 * e3 + e2 * e3)) / (2 * y1) := ⟨_, rfl⟩
    have hdenom : 2 * y1 ≠ 0 := by
      intro h0
      apply hyne
      simp only [WeierstrassCurve.Affine.negY, ha1', ha3']
      linarith
    have ht : 2 * y1 * T = 3 * x1 ^ 2 + 2 * (-(e1 + e2 + e3)) * x1
        + (e1 * e2 + e1 * e3 + e2 * e3) := by
      have hy1 : y1 ≠ 0 := right_ne_zero_of_mul hdenom
      rw [hT]
      field_simp
    have hX' : x3 = T ^ 2 + (e1 + e2 + e3) - 2 * x1 := by
      rw [← hX, hL, hT, WeierstrassCurve.Affine.addX]
      simp only [ha1', ha2']
      ring
    refine ⟨y1 - T * (x1 - e1), ?_⟩
    rw [hX']
    linear_combination (-1 : ℚ) * hc1 + (x1 - e1) * ht
  · have hxy : ¬(x1 = x2 ∧ y1 = E.toAffine.negY x2 y2) := fun hh => hx12 hh.1
    rw [WeierstrassCurve.Affine.Point.add_some hxy] at hsum
    simp only [WeierstrassCurve.Affine.Point.some.injEq] at hsum
    obtain ⟨hX, -⟩ := hsum
    have hL : E.toAffine.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) :=
      WeierstrassCurve.Affine.slope_of_X_ne hx12
    have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx12
    have hd2 : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx12)
    obtain ⟨S, hS⟩ : ∃ S : ℚ, S = (y1 - y2) / (x1 - x2) := ⟨_, rfl⟩
    have hS' : S * (x1 - x2) = y1 - y2 := by
      rw [hS]
      field_simp
    have hX' : x3 = S ^ 2 + (e1 + e2 + e3) - x1 - x2 := by
      rw [← hX, hL, hS, WeierstrassCurve.Affine.addX]
      simp only [ha1', ha2']
      ring
    have key : ((y1 - y2) ^ 2 + (e2 + e3 - x1 - x2) * (x1 - x2) ^ 2) * ((x1 - e1) * (x2 - e1))
        = (y1 * (x2 - e1) - y2 * (x1 - e1)) ^ 2 := by
      linear_combination ((x2 - e1) * (x1 - x2)) * hc1 + (-((x1 - e1) * (x1 - x2))) * hc2
    refine ⟨(y1 * (x2 - e1) - y2 * (x1 - e1)) / (x2 - x1), ?_⟩
    rw [hX', div_pow, eq_div_iff (pow_ne_zero 2 hd2)]
    linear_combination key + (S * (x1 - x2) + (y1 - y2)) * ((x1 - e1) * (x2 - e1)) * hS'

end MPP.Solutions.Bsd390
