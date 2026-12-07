import Mathlib

namespace MPP.Solutions.Bsd531

theorem main : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K]
    (W : WeierstrassCurve (ZMod p)) (x y : K),
    WeierstrassCurve.Affine.Nonsingular (W.map (algebraMap (ZMod p) K)) x y →
      WeierstrassCurve.Affine.Nonsingular (W.map (algebraMap (ZMod p) K)) (x ^ p) (y ^ p) := by
  intro p _ K _ _ W x y h
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hc : ∀ c : ZMod p, frobenius K p (algebraMap (ZMod p) K c) = algebraMap (ZMod p) K c := by
    intro c
    rw [frobenius_def, ← map_pow, ZMod.pow_card]
  have hinj : Function.Injective (frobenius K p) := (frobenius K p).injective
  rw [WeierstrassCurve.Affine.nonsingular_iff'] at h ⊢
  obtain ⟨heq, hd⟩ := h
  rw [WeierstrassCurve.Affine.equation_iff'] at heq ⊢
  simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at heq hd ⊢
  refine ⟨?_, ?_⟩
  · have h2 := congrArg (frobenius K p) heq
    simp only [map_sub, map_add, map_mul, map_pow, map_zero, hc, frobenius_def] at h2
    linear_combination h2
  · rcases hd with hd | hd
    · left
      intro h0
      apply hd
      apply hinj
      simp only [map_sub, map_add, map_mul, map_pow, map_zero, map_ofNat, hc, frobenius_def]
      linear_combination h0
    · right
      intro h0
      apply hd
      apply hinj
      simp only [map_sub, map_add, map_mul, map_pow, map_zero, map_ofNat, hc, frobenius_def]
      linear_combination h0

end MPP.Solutions.Bsd531
