import Mathlib

namespace MPP.Solutions.Bsd436

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem main : letI : Fact (Nat.Prime 37) := ⟨by norm_num⟩
    ∀ a b : ZMod 37, (∑ x : ZMod 37, quadraticChar (ZMod 37) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (37 : ℤ) := by
  decide +kernel

end MPP.Solutions.Bsd436
