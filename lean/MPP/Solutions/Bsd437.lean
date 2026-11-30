import Mathlib

namespace MPP.Solutions.Bsd437

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem main : letI : Fact (Nat.Prime 41) := ⟨by norm_num⟩
    ∀ a b : ZMod 41, (∑ x : ZMod 41, quadraticChar (ZMod 41) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (41 : ℤ) := by
  decide +kernel

end MPP.Solutions.Bsd437
