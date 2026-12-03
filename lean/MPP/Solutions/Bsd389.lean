import Mathlib

namespace MPP.Solutions.Bsd389

theorem key (x s1 s2 s3 : ℚ) (h12 : s1 + s2 ≠ 0) (h13 : s1 + s3 ≠ 0) (h23 : s2 + s3 ≠ 0) :
    ∃ u v : ℚ, v ≠ 0 ∧ v ^ 2 = (u - (x - s1 ^ 2)) * (u - (x - s2 ^ 2)) * (u - (x - s3 ^ 2)) ∧
      ((3 * u ^ 2 + 2 * (-((x - s1 ^ 2) + (x - s2 ^ 2) + (x - s3 ^ 2))) * u
          + ((x - s1 ^ 2) * (x - s2 ^ 2) + (x - s1 ^ 2) * (x - s3 ^ 2) + (x - s2 ^ 2) * (x - s3 ^ 2))) /
          (2 * v)) ^ 2 - (-((x - s1 ^ 2) + (x - s2 ^ 2) + (x - s3 ^ 2))) - 2 * u = x := by
  refine ⟨x + s1 * s2 + s1 * s3 + s2 * s3, (s1 + s2) * (s1 + s3) * (s2 + s3), ?_, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero h12 h13) h23
  · ring
  · have hv : 2 * ((s1 + s2) * (s1 + s3) * (s2 + s3)) ≠ 0 :=
      mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero h12 h13) h23)
    field_simp
    ring

theorem halve (e1 e2 e3 x s1 s2 s3 : ℚ)
    (h1 : x - e1 = s1 ^ 2) (h2 : x - e2 = s2 ^ 2) (h3 : x - e3 = s3 ^ 2)
    (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) (hs3 : s3 ≠ 0) :
    ∃ u v : ℚ, v ≠ 0 ∧ v ^ 2 = (u - e1) * (u - e2) * (u - e3) ∧
      ((3 * u ^ 2 + 2 * (-(e1 + e2 + e3)) * u + (e1 * e2 + e1 * e3 + e2 * e3)) / (2 * v)) ^ 2
        - (-(e1 + e2 + e3)) - 2 * u = x := by
  obtain rfl : e1 = x - s1 ^ 2 := by linarith
  obtain rfl : e2 = x - s2 ^ 2 := by linarith
  obtain rfl : e3 = x - s3 ^ 2 := by linarith
  by_cases a : s1 + s2 = 0
  · by_cases b : s1 + s3 = 0
    · have := key x s1 (-s2) (-s3) (by intro h; apply hs1; linarith)
        (by intro h; apply hs1; linarith) (by intro h; apply hs1; linarith)
      simpa only [neg_sq] using this
    · have := key x (-s1) s2 (-s3) (by intro h; apply hs1; linarith)
        (by intro h; exact b (by linarith)) (by intro h; exact b (by linarith))
      simpa only [neg_sq] using this
  · by_cases b : s1 + s3 = 0
    · have := key x (-s1) (-s2) s3 (by intro h; exact a (by linarith))
        (by intro h; apply hs3; linarith) (by intro h; exact a (by linarith))
      simpa only [neg_sq] using this
    · by_cases c : s2 + s3 = 0
      · have := key x (-s1) (-s2) s3 (by intro h; exact a (by linarith))
          (by intro h; exact a (by linarith)) (by intro h; apply hs2; linarith)
        simpa only [neg_sq] using this
      · exact key x s1 s2 s3 a b c

theorem double (E : WeierstrassCurve ℚ) (x y u v : ℚ)
    (h : E.toAffine.Nonsingular x y) (hR : E.toAffine.Nonsingular u v)
    (ha1 : E.a₁ = 0) (ha3 : E.a₃ = 0) (hv : v ≠ 0)
    (hx : ((3 * u ^ 2 + 2 * E.a₂ * u + E.a₄) / (2 * v)) ^ 2 - E.a₂ - 2 * u = x) :
    ∃ R : E.toAffine.Point, WeierstrassCurve.Affine.Point.some x y h = 2 • R := by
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

theorem main : ∀ (E : WeierstrassCurve ℚ) (e1 e2 e3 x y s1 s2 s3 : ℚ)
    (h : E.toAffine.Nonsingular x y),
    E.a₁ = 0 → E.a₃ = 0 → E.a₂ = -(e1 + e2 + e3) → E.a₄ = e1 * e2 + e1 * e3 + e2 * e3 →
    E.a₆ = -(e1 * e2 * e3) →
    x - e1 = s1 ^ 2 → x - e2 = s2 ^ 2 → x - e3 = s3 ^ 2 →
    s1 ≠ 0 → s2 ≠ 0 → s3 ≠ 0 →
    ∃ R : E.toAffine.Point, WeierstrassCurve.Affine.Point.some x y h = 2 • R := by
  intro E e1 e2 e3 x y s1 s2 s3 h ha1 ha3 ha2 ha4 ha6 h1 h2 h3 hs1 hs2 hs3
  obtain ⟨u, v, hv, hcurve, hdbl⟩ := halve e1 e2 e3 x s1 s2 s3 h1 h2 h3 hs1 hs2 hs3
  have ha1' : E.toAffine.a₁ = 0 := ha1
  have ha3' : E.toAffine.a₃ = 0 := ha3
  have ha2' : E.toAffine.a₂ = -(e1 + e2 + e3) := ha2
  have ha4' : E.toAffine.a₄ = e1 * e2 + e1 * e3 + e2 * e3 := ha4
  have ha6' : E.toAffine.a₆ = -(e1 * e2 * e3) := ha6
  have hR : E.toAffine.Nonsingular u v := by
    refine (WeierstrassCurve.Affine.nonsingular_iff' u v).mpr ⟨?_, Or.inr ?_⟩
    · rw [WeierstrassCurve.Affine.equation_iff', ha1', ha3', ha2', ha4', ha6']
      linear_combination hcurve
    · rw [ha1', ha3']
      intro h0
      apply hv
      linarith
  have hdbl' : ((3 * u ^ 2 + 2 * E.a₂ * u + E.a₄) / (2 * v)) ^ 2 - E.a₂ - 2 * u = x := by
    rw [ha2, ha4]
    exact hdbl
  exact double E x y u v h hR ha1 ha3 hv hdbl'

end MPP.Solutions.Bsd389
