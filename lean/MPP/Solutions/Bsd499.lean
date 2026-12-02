import Mathlib

namespace MPP.Solutions.Bsd499

theorem main : ∀ (K : Type) [Field K] (f : Polynomial K) (S : Finset K),
    f.natDegree < S.card → (∀ x ∈ S, f.eval x = 0) → f = 0 := by
  intro K _ f S h1 h2
  exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' f S h2 h1

end MPP.Solutions.Bsd499
