import Mathlib
import MPP.Solutions.Bsd411

namespace MPP.Solutions.Bsd576

theorem main : ∀ (K : Type) [Field K] [DecidableEq K] (W : WeierstrassCurve K) (m : ℤ) (f : Polynomial K), f ≠ 0 →
    (∀ (x y : K) (h : W.toAffine.Nonsingular x y),
      m • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = 0 → f.eval x = 0) →
    Nat.card {P : W.toAffine.Point // m • P = 0} ≤ 2 * f.natDegree + 1 := by
  intro K _ _ W m f hf hroot
  classical
  -- the affine points of the curve over the roots of f, as coordinate pairs
  set A : Set (K × K) := {Q : K × K | Q.2 ^ 2 + W.a₁ * Q.1 * Q.2 + W.a₃ * Q.2 =
    Q.1 ^ 3 + W.a₂ * Q.1 ^ 2 + W.a₄ * Q.1 + W.a₆ ∧ f.eval Q.1 = 0}
  -- A is finite: each x-coordinate is a root of f, and each fibre is a root set of a monic quadratic
  have hAfin : A.Finite := by
    -- for a fixed x, the fibre is the image of the roots of a nonzero monic quadratic in y
    have fib : ∀ x : K, ((fun y : K => (x, y)) '' {y : K | y ^ 2 + (W.a₁ * x + W.a₃) * y -
        (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0}).Finite := by
      intro x
      have hq : (Polynomial.X ^ 2 + Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X -
          Polynomial.C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) : Polynomial K) ≠ 0 := by
        intro h
        have h2 : (Polynomial.X ^ 2 + Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X -
            Polynomial.C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) : Polynomial K).coeff 2 = 0 := by
          rw [h, Polynomial.coeff_zero]
        rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at h2
        norm_num at h2
      refine Set.Finite.image _ ((Polynomial.finite_setOf_isRoot hq).subset ?_)
      intro y hy
      simp only [Set.mem_setOf_eq] at hy ⊢
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at ⊢
      linear_combination hy
    refine ((Polynomial.finite_setOf_isRoot hf).biUnion (fun x _ => fib x)).subset ?_
    rintro Q ⟨hE, hx⟩
    exact Set.mem_biUnion (show Q.1 ∈ {x : K | f.IsRoot x} from hx)
      ⟨Q.2, by simp only [Set.mem_setOf_eq]; linear_combination hE, rfl⟩
  -- the bound on A from bsd-411
  have hA : A.ncard ≤ 2 * f.natDegree := MPP.Solutions.Bsd411.main K W f hf
  -- the map sending a point to its coordinates, with the zero point to none
  let φ : W.toAffine.Point → Option (K × K) := fun P => match P with
    | .zero => none
    | .some x y _ => some (x, y)
  let B : Set W.toAffine.Point := {P | m • P = 0}
  have hinj : Set.InjOn φ B := by
    intro P _ Q _ hPQ
    match P, Q, hPQ with
    | .zero, .zero, _ => rfl
    | .zero, .some _ _ _, h => exact absurd h (by simp [φ])
    | .some _ _ _, .zero, h => exact absurd h (by simp [φ])
    | .some x y hP, .some x' y' hQ, h =>
      simp only [φ, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  have hsub : φ '' B ⊆ insert none (Option.some '' A) := by
    rintro _ ⟨P, hP, rfl⟩
    match P with
    | .zero => exact Or.inl rfl
    | .some x y h =>
      refine Or.inr ⟨(x, y), ⟨?_, ?_⟩, rfl⟩
      · exact (WeierstrassCurve.Affine.equation_iff x y).1 h.1
      · exact hroot x y h hP
  have hfinIns : (insert none (Option.some '' A) : Set (Option (K × K))).Finite :=
    (hAfin.image _).insert _
  calc Nat.card {P : W.toAffine.Point // m • P = 0}
      = B.ncard := by rw [← Nat.card_coe_set_eq]; rfl
    _ = (φ '' B).ncard := hinj.ncard_image.symm
    _ ≤ (insert none (Option.some '' A) : Set (Option (K × K))).ncard :=
        Set.ncard_le_ncard hsub hfinIns
    _ ≤ (Option.some '' A).ncard + 1 := Set.ncard_insert_le _ _
    _ = A.ncard + 1 := by rw [Set.ncard_image_of_injective _ (Option.some_injective _)]
    _ ≤ 2 * f.natDegree + 1 := by omega

end MPP.Solutions.Bsd576
