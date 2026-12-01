import Mathlib

namespace MPP.Solutions.Bsd637

theorem main : ∀ (p : ℕ) [Fact p.Prime] (a b : ZMod p) (r₀ r₁ : Polynomial (ZMod p)),
    r₀.natDegree < (p - 1) / 2 → r₁.natDegree < (p - 1) / 2 →
      r₀ + r₁ * (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) ^ ((p - 1) / 2) = 0 →
      r₀ = 0 ∧ r₁ = 0 := by
  intro p _ a b r₀ r₁ h₀ h₁ h
  set f : Polynomial (ZMod p) := Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b with hf_def
  have hf : f.Monic := by
    rw [hf_def]
    monicity!
  have hfd : f.natDegree = 3 := by
    rw [hf_def]
    compute_degree!
  have hg : (f ^ ((p - 1) / 2)).Monic := hf.pow _
  have hgd : (f ^ ((p - 1) / 2)).natDegree = 3 * ((p - 1) / 2) := by
    rw [hf.natDegree_pow, hfd]
    ring
  have hr₁ : r₁ = 0 := by
    by_contra hne
    have hr₀ : r₀ = -(r₁ * f ^ ((p - 1) / 2)) := eq_neg_of_add_eq_zero_left h
    have hdeg : (r₁ * f ^ ((p - 1) / 2)).natDegree = r₁.natDegree + 3 * ((p - 1) / 2) := by
      rw [Polynomial.natDegree_mul hne hg.ne_zero, hgd]
    have hr₀deg : r₀.natDegree = (r₁ * f ^ ((p - 1) / 2)).natDegree := by
      rw [hr₀, Polynomial.natDegree_neg]
    omega
  refine ⟨?_, hr₁⟩
  rw [hr₁, zero_mul, add_zero] at h
  exact h

end MPP.Solutions.Bsd637
