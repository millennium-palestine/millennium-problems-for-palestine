import Mathlib
import MPP.Solutions.Bsd024b

namespace MPP.Solutions.Bsd089a

theorem main : ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] (m n : ℤ),
    p ≤ 3 →
    0 ≤ m ^ 2 - ((p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) * m * n + (p : ℤ) * n ^ 2 := by
  intro p _ W _ m n hp3
  have hb := MPP.Solutions.Bsd024b.main p W hp3
  -- squaring the real Hasse interval gives (N - (p + 1))^2 ≤ 4p
  have hx2 : (((Nat.card W.toAffine.Point : ℕ) : ℝ) - ((p : ℝ) + 1)) ^ 2 ≤ 4 * (p : ℝ) := by
    have h := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)] at h
    nlinarith [h]
  -- the same inequality in the integers
  have hint : ((p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 ≤ 4 * (p : ℤ) := by
    have h : ((((p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 : ℤ) : ℝ) ≤
        ((4 * (p : ℤ) : ℤ) : ℝ) := by
      push_cast
      have e : ((p : ℝ) + 1 - ((Nat.card W.toAffine.Point : ℕ) : ℝ)) ^ 2 =
          (((Nat.card W.toAffine.Point : ℕ) : ℝ) - ((p : ℝ) + 1)) ^ 2 := by ring
      rw [e]
      exact hx2
    exact_mod_cast h
  -- 4 (m^2 - a m n + p n^2) = (2m - a n)^2 + (4p - a^2) n^2
  have key : 0 ≤ 4 * (m ^ 2 - ((p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) * m * n
      + (p : ℤ) * n ^ 2) := by
    nlinarith [sq_nonneg (2 * m - ((p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) * n),
      mul_nonneg (sub_nonneg.mpr hint) (sq_nonneg n)]
  linarith

end MPP.Solutions.Bsd089a
