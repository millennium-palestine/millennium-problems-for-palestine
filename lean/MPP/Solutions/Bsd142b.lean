import Mathlib

namespace MPP.Solutions.Bsd142b

theorem main : ∀ (p : ℕ) [Fact p.Prime] (a b : ZMod p),
    (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + -b)) ^ 2 =
      (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b)) ^ 2 := by
  intro p _ a b
  have hneg : quadraticChar (ZMod p) (-1) ^ 2 = 1 :=
    quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
  have key : ∀ y : ZMod p,
      quadraticChar (ZMod p) ((-y) ^ 3 + a * (-y) + -b) =
        quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) (y ^ 3 + a * y + b) := by
    intro y
    rw [← map_mul]
    congr 1
    ring
  have hsum : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + -b) =
      quadraticChar (ZMod p) (-1) * ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b) := by
    rw [Finset.mul_sum]
    calc ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + -b)
        = ∑ y : ZMod p, quadraticChar (ZMod p) ((-y) ^ 3 + a * (-y) + -b) :=
          (Equiv.sum_comp (Equiv.neg (ZMod p))
            (fun x => quadraticChar (ZMod p) (x ^ 3 + a * x + -b))).symm
      _ = ∑ y : ZMod p, quadraticChar (ZMod p) (-1) *
            quadraticChar (ZMod p) (y ^ 3 + a * y + b) :=
          Finset.sum_congr rfl (fun y _ => key y)
  rw [hsum, mul_pow, hneg, one_mul]

end MPP.Solutions.Bsd142b
