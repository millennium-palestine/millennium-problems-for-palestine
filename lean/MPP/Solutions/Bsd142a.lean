import Mathlib

namespace MPP.Solutions.Bsd142a

theorem main : ∀ (p : ℕ) [Fact p.Prime] (u a b : ZMod p), u ≠ 0 →
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (u ^ 4 * a) * x + u ^ 6 * b) =
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b) := by
  intro p _ u a b hu
  have hs : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have h6 : quadraticChar (ZMod p) (u ^ 6) = 1 := by
    have e : u ^ 6 = (u ^ 3) ^ 2 := by ring
    rw [e, quadraticChar_sq_one' (pow_ne_zero 3 hu)]
  have key : ∀ y : ZMod p,
      quadraticChar (ZMod p) ((u ^ 2 * y) ^ 3 + (u ^ 4 * a) * (u ^ 2 * y) + u ^ 6 * b) =
        quadraticChar (ZMod p) (y ^ 3 + a * y + b) := by
    intro y
    have e : (u ^ 2 * y) ^ 3 + (u ^ 4 * a) * (u ^ 2 * y) + u ^ 6 * b =
        u ^ 6 * (y ^ 3 + a * y + b) := by ring
    rw [e, map_mul, h6, one_mul]
  calc ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (u ^ 4 * a) * x + u ^ 6 * b)
      = ∑ y : ZMod p, quadraticChar (ZMod p)
          ((u ^ 2 * y) ^ 3 + (u ^ 4 * a) * (u ^ 2 * y) + u ^ 6 * b) :=
        (Equiv.sum_comp (Equiv.mulLeft₀ (u ^ 2) hs)
          (fun x => quadraticChar (ZMod p) (x ^ 3 + (u ^ 4 * a) * x + u ^ 6 * b))).symm
    _ = ∑ y : ZMod p, quadraticChar (ZMod p) (y ^ 3 + a * y + b) :=
        Finset.sum_congr rfl (fun y _ => key y)

end MPP.Solutions.Bsd142a
