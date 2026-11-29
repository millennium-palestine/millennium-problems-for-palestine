import Mathlib

namespace MPP.Solutions.Bsd423

theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] (W : WeierstrassCurve K) (x : K),
    ∃ y : K, W.toAffine.Equation x y := by
  intro K _ _ W x
  let f : Polynomial K := Polynomial.X ^ 2 + Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X
    - Polynomial.C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hf : f.degree ≠ 0 := by
    have hdeg : f.natDegree = 2 := by
      simp only [f]
      compute_degree!
    have hne : f ≠ 0 := fun h => by simp [h] at hdeg
    rw [Polynomial.degree_eq_natDegree hne, hdeg]
    decide
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root f hf
  refine ⟨y, ?_⟩
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [f, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] at hy
  linear_combination hy

end MPP.Solutions.Bsd423
