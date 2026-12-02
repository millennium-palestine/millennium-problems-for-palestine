import Mathlib

namespace MPP.Solutions.Bsd720

open WeierstrassCurve Polynomial

theorem main : ∀ (K : Type) [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic], (2 : K) ≠ 0 →
    Nat.card {P : W.toAffine.Point // (2 : ℤ) • P = 0} ≤ 4 := by
  intro K _ _ W _ h2
  -- two-torsion of an affine point forces 2y + a₁x + a₃ = 0 (as in bsd-627)
  have key : ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
      (2 : ℤ) • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = 0 →
      2 * y + W.a₁ * x + W.a₃ = 0 := by
    intro x y h hP
    rw [two_zsmul] at hP
    have hneg := eq_neg_of_add_eq_zero_left hP
    rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq] at hneg
    have hy := hneg.2
    unfold WeierstrassCurve.Affine.negY at hy
    linear_combination hy
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  -- the cubic whose roots contain the x-coordinates of the affine two-torsion points
  set c : K[X] := C 4 * X ^ 3 + C (W.a₁ ^ 2 + 4 * W.a₂) * X ^ 2 + C (4 * W.a₄ + 2 * W.a₁ * W.a₃) * X +
    C (W.a₃ ^ 2 + 4 * W.a₆) with hcdef
  have hcd : c.natDegree = 3 := by
    rw [hcdef]
    compute_degree!
  have hc : c ≠ 0 := by
    intro h0
    rw [h0] at hcd
    simp at hcd
  set R : Finset K := c.roots.toFinset with hRdef
  have hRcard : R.card ≤ 3 := by
    calc R.card ≤ Multiset.card c.roots := Multiset.toFinset_card_le _
      _ ≤ c.natDegree := Polynomial.card_roots' _
      _ = 3 := hcd
  set T : Set W.toAffine.Point := {P | (2 : ℤ) • P = 0} with hTdef
  let φ : W.toAffine.Point → Option K := fun P =>
    match P with
    | WeierstrassCurve.Affine.Point.zero => none
    | @WeierstrassCurve.Affine.Point.some _ _ _ x _ _ => some x
  have hmaps : ∀ P ∈ T, φ P ∈ insert none (Option.some '' (R : Set K)) := by
    intro P hP
    cases P with
    | zero => exact Set.mem_insert _ _
    | @some x y h =>
      have h2y := key x y h hP
      have hcx : c.eval x = 0 := by
        rw [hcdef]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C]
        have hE : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
          (WeierstrassCurve.Affine.equation_iff x y).mp h.1
        linear_combination (2 * y + W.a₁ * x + W.a₃) * h2y - 4 * hE
      refine Set.mem_insert_of_mem _ ⟨x, ?_, rfl⟩
      rw [Finset.mem_coe, hRdef, Multiset.mem_toFinset, Polynomial.mem_roots hc]
      exact hcx
  have hinj : Set.InjOn φ T := by
    intro P hP Q hQ hPQ
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | @some x y h => exact absurd hPQ (by simp [φ])
    | @some x y h =>
      cases Q with
      | zero => exact absurd hPQ (by simp [φ])
      | @some x' y' h' =>
        simp only [φ, Option.some.injEq] at hPQ
        subst hPQ
        have hy := key x y h hP
        have hy' := key x y' h' hQ
        have hyy : y = y' := mul_left_cancel₀ h2 (by linear_combination hy - hy')
        subst hyy
        rfl
  have hfinT : (insert none (Option.some '' (R : Set K))).Finite :=
    (R.finite_toSet.image _).insert _
  have h1 := Set.ncard_le_ncard_of_injOn φ hmaps hinj hfinT
  have h2' : (Option.some '' (R : Set K)).ncard ≤ (R : Set K).ncard := Set.ncard_image_le R.finite_toSet
  have h3 : (insert none (Option.some '' (R : Set K))).ncard ≤ (Option.some '' (R : Set K)).ncard + 1 :=
    Set.ncard_insert_le _ _
  have h4' : (R : Set K).ncard = R.card := Set.ncard_coe_finset R
  have h5 : Nat.card T = T.ncard := Nat.card_coe_set_eq T
  change Nat.card T ≤ _
  omega

end MPP.Solutions.Bsd720
