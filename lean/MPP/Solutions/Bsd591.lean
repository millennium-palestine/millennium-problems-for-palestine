import Mathlib

namespace MPP.Solutions.Bsd591

open WeierstrassCurve

theorem main : ∀ (p : ℕ) [Fact p.Prime] [DecidableEq (AlgebraicClosure (ZMod p))] (W : WeierstrassCurve (ZMod p))
    (f : AlgebraicClosure (ZMod p) →ₐ[ZMod p] AlgebraicClosure (ZMod p)),
    (∀ z : AlgebraicClosure (ZMod p), f z = z ^ p) →
    ∀ (a b : ZMod p) (h : (W.baseChange (AlgebraicClosure (ZMod p))).toAffine.Nonsingular
        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a) (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b)),
      WeierstrassCurve.Affine.Point.map f
          (WeierstrassCurve.Affine.Point.some _ _ h : (W.baseChange (AlgebraicClosure (ZMod p))).toAffine.Point) =
        WeierstrassCurve.Affine.Point.some _ _ h := by
  intro p _ _ W f hf a b h
  have ha : f (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a) = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a := by
    rw [hf, ← map_pow, ZMod.pow_card]
  have hb : f (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b) = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b := by
    rw [hf, ← map_pow, ZMod.pow_card]
  rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨ha, hb⟩

end MPP.Solutions.Bsd591
