import Mathlib

namespace MPP.Solutions.Bsd726

theorem main : ∀ (p : ℕ) [Fact p.Prime] (a b u : ZMod p), u ≠ 0 →
    (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (u ^ 4 * a) * x + u ^ 6 * b)) =
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b) := by
  intro p _ a b u hu
  have h3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  have h6 : ∀ y : ZMod p, quadraticChar (ZMod p) (u ^ 6 * y) = quadraticChar (ZMod p) y := by
    intro y
    have e : u ^ 6 = (u ^ 3) ^ 2 := by ring
    rw [map_mul, e, quadraticChar_sq_one' h3, one_mul]
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  -- reindex the left sum by x ↦ u² x
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (u ^ 2) hu2)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  change quadraticChar (ZMod p) ((u ^ 2 * x) ^ 3 + (u ^ 4 * a) * (u ^ 2 * x) + u ^ 6 * b) = _
  rw [← h6 (x ^ 3 + a * x + b)]
  congr 1
  ring

end MPP.Solutions.Bsd726
