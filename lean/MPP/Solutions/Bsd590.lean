import Mathlib

namespace MPP.Solutions.Bsd590

open WeierstrassCurve

theorem main : ∀ (p : ℕ) [Fact p.Prime] [DecidableEq (AlgebraicClosure (ZMod p))] (W : WeierstrassCurve (ZMod p))
    (f : AlgebraicClosure (ZMod p) →ₐ[ZMod p] AlgebraicClosure (ZMod p)),
    (∀ z : AlgebraicClosure (ZMod p), f z = z ^ p) →
    ∀ (x y : AlgebraicClosure (ZMod p)) (h : (W.baseChange (AlgebraicClosure (ZMod p))).toAffine.Nonsingular x y),
      ∃ h' : (W.baseChange (AlgebraicClosure (ZMod p))).toAffine.Nonsingular (x ^ p) (y ^ p),
        WeierstrassCurve.Affine.Point.map f
            (WeierstrassCurve.Affine.Point.some x y h : (W.baseChange (AlgebraicClosure (ZMod p))).toAffine.Point) =
          WeierstrassCurve.Affine.Point.some (x ^ p) (y ^ p) h' := by
  intro p _ _ W f hf x y h
  have h' : (W.baseChange (AlgebraicClosure (ZMod p))).toAffine.Nonsingular (x ^ p) (y ^ p) := by
    rw [← hf x, ← hf y]
    exact (W.toAffine.baseChange_nonsingular f.injective ..).mpr h
  refine ⟨h', ?_⟩
  rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hf x, hf y⟩

end MPP.Solutions.Bsd590
