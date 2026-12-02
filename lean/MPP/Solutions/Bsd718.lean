import Mathlib
import MPP.Solutions.Bsd411

namespace MPP.Solutions.Bsd718

theorem main : ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (f : Polynomial K), f ≠ 0 →
    Nat.card {P : W.toAffine.Point // ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
      P = WeierstrassCurve.Affine.Point.some x y h → f.eval x = 0} ≤ 1 + 2 * f.natDegree := by
  intro K _ W f hf
  classical
  -- the pairs (x, y) on the curve with f x = 0 form a finite set
  have hS : Set.Finite {P : K × K | P.2 ^ 2 + W.a₁ * P.1 * P.2 + W.a₃ * P.2 = P.1 ^ 3 + W.a₂ * P.1 ^ 2 + W.a₄ * P.1 + W.a₆ ∧
      f.eval P.1 = 0} := by
    have hR : {x : K | f.IsRoot x}.Finite := Polynomial.finite_setOf_isRoot hf
    -- for fixed x, the y-coordinates are the roots of a monic quadratic
    have hq : ∀ x : K, (Polynomial.X ^ 2 + Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X -
        Polynomial.C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) ≠ 0 := by
      intro x h
      have := congrArg (fun p : Polynomial K => p.coeff 2) h
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
      norm_num at this
    refine Set.Finite.subset (hR.biUnion fun x _ =>
      (Polynomial.finite_setOf_isRoot (hq x)).image (fun y : K => (x, y))) ?_
    rintro ⟨x, y⟩ ⟨h1, h2⟩
    refine Set.mem_iUnion₂.2 ⟨x, h2, y, ?_, rfl⟩
    show Polynomial.IsRoot _ y
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination h1
  -- the count of pairs from bsd-411
  have hcount := MPP.Solutions.Bsd411.main K W f hf
  -- the affine points with root x-coordinate, and the map to the pairs with the point at infinity
  let T : Set W.toAffine.Point := {P | ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
    P = WeierstrassCurve.Affine.Point.some x y h → f.eval x = 0}
  let φ : W.toAffine.Point → Option (K × K) := fun P => match P with
    | .zero => none
    | .some x y _ => some (x, y)
  have hmaps : ∀ P ∈ T, φ P ∈ insert none (Option.some '' {P : K × K | P.2 ^ 2 + W.a₁ * P.1 * P.2 + W.a₃ * P.2 = P.1 ^ 3 + W.a₂ * P.1 ^ 2 + W.a₄ * P.1 + W.a₆ ∧
      f.eval P.1 = 0}) := by
    intro P hP
    cases P with
    | zero => exact Set.mem_insert _ _
    | some x y h =>
      refine Set.mem_insert_of_mem _ ⟨(x, y), ⟨(WeierstrassCurve.Affine.equation_iff ..).mp h.left, ?_⟩, rfl⟩
      exact hP x y h rfl
  have hinj : Set.InjOn φ T := by
    intro P _ Q _ hPQ
    cases P with
    | zero => cases Q with
      | zero => rfl
      | some x y h => simp [φ] at hPQ
    | some x y h => cases Q with
      | zero => simp [φ] at hPQ
      | some x' y' h' =>
        simp only [φ, Option.some.injEq, Prod.mk.injEq] at hPQ
        obtain ⟨rfl, rfl⟩ := hPQ
        rfl
  have hfin : Set.Finite (insert none (Option.some '' {P : K × K | P.2 ^ 2 + W.a₁ * P.1 * P.2 + W.a₃ * P.2 = P.1 ^ 3 + W.a₂ * P.1 ^ 2 + W.a₄ * P.1 + W.a₆ ∧
      f.eval P.1 = 0})) :=
    (hS.image _).insert _
  have key := Set.ncard_le_ncard_of_injOn φ hmaps hinj hfin
  calc Nat.card {P : W.toAffine.Point // ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
        P = WeierstrassCurve.Affine.Point.some x y h → f.eval x = 0}
      = T.ncard := Nat.card_coe_set_eq T
    _ ≤ (insert none (Option.some '' {P : K × K | P.2 ^ 2 + W.a₁ * P.1 * P.2 + W.a₃ * P.2 = P.1 ^ 3 + W.a₂ * P.1 ^ 2 + W.a₄ * P.1 + W.a₆ ∧
        f.eval P.1 = 0})).ncard := key
    _ ≤ (Option.some '' {P : K × K | P.2 ^ 2 + W.a₁ * P.1 * P.2 + W.a₃ * P.2 = P.1 ^ 3 + W.a₂ * P.1 ^ 2 + W.a₄ * P.1 + W.a₆ ∧
        f.eval P.1 = 0}).ncard + 1 := Set.ncard_insert_le _ _
    _ = {P : K × K | P.2 ^ 2 + W.a₁ * P.1 * P.2 + W.a₃ * P.2 = P.1 ^ 3 + W.a₂ * P.1 ^ 2 + W.a₄ * P.1 + W.a₆ ∧
        f.eval P.1 = 0}.ncard + 1 := by
      rw [Set.ncard_image_of_injective _ (Option.some_injective _)]
    _ ≤ 1 + 2 * f.natDegree := by omega

end MPP.Solutions.Bsd718
