import Mathlib

namespace MPP.Solutions.Bsd628

open WeierstrassCurve

theorem main : ∀ (K : Type) [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] (m : ℕ) (x y : K)
    (h : W.toAffine.Nonsingular x y),
    Odd m → (m : ℤ) • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = 0 →
    2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
  intro K _ _ W _ m x y h hodd hm hz
  obtain ⟨k, rfl⟩ := hodd
  set P : W.toAffine.Point := WeierstrassCurve.Affine.Point.some x y h with hP
  have hy : y = W.toAffine.negY x y := by
    unfold WeierstrassCurve.Affine.negY
    linear_combination hz
  have h2P : (2 : ℤ) • P = 0 := by
    rw [two_zsmul]
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy
  have hP0 : P = 0 := by
    have key : P = ((2 * (k : ℤ) + 1) • P) - (k : ℤ) • ((2 : ℤ) • P) := by
      module
    rw [key, h2P, smul_zero, sub_zero]
    push_cast at hm
    exact hm
  exact WeierstrassCurve.Affine.Point.some_ne_zero h hP0

end MPP.Solutions.Bsd628
