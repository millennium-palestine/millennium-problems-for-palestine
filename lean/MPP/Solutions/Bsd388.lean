import Mathlib

namespace MPP.Solutions.Bsd388

theorem main : ∀ (E : WeierstrassCurve ℚ) (x y u v : ℚ)
    (h : E.toAffine.Nonsingular x y) (hR : E.toAffine.Nonsingular u v),
    E.a₁ = 0 → E.a₃ = 0 → v ≠ 0 →
    ((3 * u ^ 2 + 2 * E.a₂ * u + E.a₄) / (2 * v)) ^ 2 - E.a₂ - 2 * u = x →
    ∃ R : E.toAffine.Point, WeierstrassCurve.Affine.Point.some x y h = 2 • R := by
  intro E x y u v h hR ha1 ha3 hv hx
  have ha1' : E.toAffine.a₁ = 0 := ha1
  have ha3' : E.toAffine.a₃ = 0 := ha3
  have hx' : ((3 * u ^ 2 + 2 * E.toAffine.a₂ * u + E.toAffine.a₄) / (2 * v)) ^ 2
      - E.toAffine.a₂ - 2 * u = x := hx
  have hden : v - E.toAffine.negY u v = 2 * v := by
    simp only [WeierstrassCurve.Affine.negY, ha1', ha3']
    ring
  have hnum : 3 * u ^ 2 + 2 * E.toAffine.a₂ * u + E.toAffine.a₄ - E.toAffine.a₁ * v
      = 3 * u ^ 2 + 2 * E.toAffine.a₂ * u + E.toAffine.a₄ := by
    rw [ha1']
    ring
  have hy : v ≠ E.toAffine.negY u v := by
    simp only [WeierstrassCurve.Affine.negY, ha1', ha3']
    intro hh
    apply hv
    linarith
  have hxy : ¬(u = u ∧ v = E.toAffine.negY u v) := fun hh => hy hh.2
  have hxeq : E.toAffine.addX u u (E.toAffine.slope u u v v) = x := by
    rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, hnum, hden,
      ha1', ← hx']
    ring
  have hRR := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := hR) hy
  have hXeq := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h)
    (h₂ := WeierstrassCurve.Affine.nonsingular_add hR hR hxy)).mp hxeq.symm
  rcases hXeq with heq | heq
  · refine ⟨WeierstrassCurve.Affine.Point.some u v hR, ?_⟩
    rw [two_nsmul, hRR]
    exact heq
  · refine ⟨-WeierstrassCurve.Affine.Point.some u v hR, ?_⟩
    rw [two_nsmul, ← neg_add, hRR]
    exact heq

end MPP.Solutions.Bsd388
