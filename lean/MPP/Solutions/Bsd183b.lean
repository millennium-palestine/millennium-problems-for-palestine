import Mathlib

namespace MPP.Solutions.Bsd183b

theorem main : ∀ (p : ℕ) [Fact p.Prime] (a b : ZMod p),
    Polynomial.Monic ((Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) ^ ((p - 1) / 2) : Polynomial (ZMod p)) ∧
    Polynomial.natDegree ((Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) ^ ((p - 1) / 2) : Polynomial (ZMod p)) =
      3 * ((p - 1) / 2) := by
  intro p _ a b
  have hdeg : Polynomial.natDegree (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial (ZMod p)) = 3 := by
    compute_degree!
  have hmon : Polynomial.Monic (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial (ZMod p)) := by
    monicity!
  refine ⟨hmon.pow _, ?_⟩
  rw [Polynomial.natDegree_pow, hdeg]
  ring

end MPP.Solutions.Bsd183b
