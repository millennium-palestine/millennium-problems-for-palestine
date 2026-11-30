import Mathlib
import MPP.Defs.PvsNP
import MPP.Solutions.Pnp240
import MPP.Solutions.Pnp241

namespace MPP.Solutions.Pnp381

open MPP.PvsNP Turing

theorem main : ∀ a b : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) a) →
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) b) →
    ∀ p : Polynomial ℕ, ∃ s T : List Bool → List Bool,
      Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) s) ∧
      (∀ x w : List Bool, s (pair x w) = pair x (w ++ [(List.range ((pair x (List.replicate w.length false)).length + 1)).any
          (fun m =>
            w.getD (a (pair (pair x (List.replicate w.length false)) (List.replicate m true))).length false &&
              w.getD (b (pair (pair x (List.replicate w.length false)) (List.replicate m true))).length false)])) ∧
      Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) T) ∧
      ∀ x w : List Bool, T (pair x w) = s^[p.eval (pair x w).length] (pair x w) := by
  intro a b ha hb p
  obtain ⟨s, hs, hcell⟩ := MPP.Solutions.Pnp240.main a b ha hb
  obtain ⟨T, hT, hTeq⟩ := MPP.Solutions.Pnp241.main a b s ha hb hs hcell p
  exact ⟨s, T, hs, hcell, hT, hTeq⟩

end MPP.Solutions.Pnp381
