import Mathlib

namespace MPP.Solutions.Bsd387

/-- The halving point for sign pattern `(s1, s2, s3)` with all pairwise sums nonzero. -/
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

theorem main : ∀ (e1 e2 e3 x s1 s2 s3 : ℚ),
    x - e1 = s1 ^ 2 → x - e2 = s2 ^ 2 → x - e3 = s3 ^ 2 →
    s1 ≠ 0 → s2 ≠ 0 → s3 ≠ 0 →
    ∃ u v : ℚ, v ≠ 0 ∧ v ^ 2 = (u - e1) * (u - e2) * (u - e3) ∧
      ((3 * u ^ 2 + 2 * (-(e1 + e2 + e3)) * u + (e1 * e2 + e1 * e3 + e2 * e3)) / (2 * v)) ^ 2
        - (-(e1 + e2 + e3)) - 2 * u = x := by
  intro e1 e2 e3 x s1 s2 s3 h1 h2 h3 hs1 hs2 hs3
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

end MPP.Solutions.Bsd387
