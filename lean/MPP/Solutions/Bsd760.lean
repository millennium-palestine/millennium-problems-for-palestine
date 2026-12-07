import Mathlib

namespace MPP.Solutions.Bsd760

theorem main : ∀ (p : ℕ) [Fact p.Prime] (a b : ZMod p),
    (Finset.univ.filter (fun x : ZMod p => x ^ 3 + a * x + b = 0)).card ≤ 3 := by
  intro p _ a b
  set F : Polynomial (ZMod p) := Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b
    with hF_def
  have hF0 : F ≠ 0 := by
    intro h
    have h3 := congrArg (fun q => Polynomial.coeff q 3) h
    simp [hF_def, Polynomial.coeff_X_pow] at h3
  have hdeg : F.natDegree ≤ 3 := by
    rw [hF_def]
    compute_degree!
  have hsub : Finset.univ.filter (fun x : ZMod p => x ^ 3 + a * x + b = 0) ⊆ F.roots.toFinset := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF0, Polynomial.IsRoot.def, hF_def]
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow] using hx.2
  calc (Finset.univ.filter (fun x : ZMod p => x ^ 3 + a * x + b = 0)).card
      ≤ F.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card F.roots := Multiset.toFinset_card_le _
    _ ≤ F.natDegree := Polynomial.card_roots' F
    _ ≤ 3 := hdeg

end MPP.Solutions.Bsd760
