import Mathlib
import MPP.Defs.PvsNP

namespace MPP.Solutions.Pnp348

open MPP.PvsNP Turing

theorem main : ∀ s : List Bool → List Bool,
  (∀ w u : List Bool, s (pair w u) = pair w (u ++ [decide (u.length * (u.length + 1) ≤ 2 * w.length)])) →
  ∀ (w : List Bool) (k : ℕ), s^[k] (pair w []) =
    pair w ((List.range k).map fun t => decide (t * (t + 1) ≤ 2 * w.length))
  := by
  intro s hs w k
  induction k with
  | zero => simp [pair]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, hs]
    simp [List.range_succ, List.length_map, List.length_range]

end MPP.Solutions.Pnp348
