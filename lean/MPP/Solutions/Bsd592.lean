import Mathlib

namespace MPP.Solutions.Bsd592

open WeierstrassCurve Polynomial

theorem main : ∀ (p : ℕ) [Fact p.Prime] [DecidableEq (AlgebraicClosure (ZMod p))] (W : WeierstrassCurve (ZMod p))
    (f : AlgebraicClosure (ZMod p) →ₐ[ZMod p] AlgebraicClosure (ZMod p)),
    (∀ z : AlgebraicClosure (ZMod p), f z = z ^ p) →
    ∀ (x y : AlgebraicClosure (ZMod p)) (h : (W.baseChange (AlgebraicClosure (ZMod p))).toAffine.Nonsingular x y),
      WeierstrassCurve.Affine.Point.map f
          (WeierstrassCurve.Affine.Point.some x y h : (W.baseChange (AlgebraicClosure (ZMod p))).toAffine.Point) =
        WeierstrassCurve.Affine.Point.some x y h →
      ∃ a b : ZMod p, x = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a ∧
        y = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b := by
  intro p _ _ W f hf x y h hfix
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have key : ∀ z : AlgebraicClosure (ZMod p), z ^ p = z →
      ∃ a : ZMod p, algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a = z := by
    intro z hz
    have hP : (X ^ p - X : (AlgebraicClosure (ZMod p))[X]) ≠ 0 :=
      FiniteField.X_pow_card_sub_X_ne_zero _ hp1
    set S : Finset (AlgebraicClosure (ZMod p)) :=
      Finset.univ.image (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) with hSdef
    have hS : S.card = p := by
      rw [hSdef, Finset.card_image_of_injective _ (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective,
        Finset.card_univ, ZMod.card]
    have hroots : S ⊆ (X ^ p - X : (AlgebraicClosure (ZMod p))[X]).roots.toFinset := by
      intro s hs
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
      simp [Polynomial.IsRoot, ← map_pow, ZMod.pow_card]
    have hcard : (X ^ p - X : (AlgebraicClosure (ZMod p))[X]).roots.toFinset.card ≤ p := by
      calc (X ^ p - X : (AlgebraicClosure (ZMod p))[X]).roots.toFinset.card
          ≤ Multiset.card (X ^ p - X : (AlgebraicClosure (ZMod p))[X]).roots := Multiset.toFinset_card_le _
        _ ≤ (X ^ p - X : (AlgebraicClosure (ZMod p))[X]).natDegree := Polynomial.card_roots' _
        _ = p := FiniteField.X_pow_card_sub_X_natDegree_eq _ hp1
    have heq : S = (X ^ p - X : (AlgebraicClosure (ZMod p))[X]).roots.toFinset :=
      Finset.eq_of_subset_of_card_le hroots (by rw [hS]; exact hcard)
    have hzroot : z ∈ (X ^ p - X : (AlgebraicClosure (ZMod p))[X]).roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
      simp [Polynomial.IsRoot, hz]
    rw [← heq] at hzroot
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hzroot
    exact ⟨a, ha⟩
  have hfix' := hfix
  rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.some.injEq] at hfix'
  obtain ⟨a, ha⟩ := key x (by rw [← hf x]; exact hfix'.1)
  obtain ⟨b, hb⟩ := key y (by rw [← hf y]; exact hfix'.2)
  exact ⟨a, b, ha.symm, hb.symm⟩

end MPP.Solutions.Bsd592
