import Mathlib

namespace MPP.Solutions.Bsd719

theorem main : ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (m : ℕ), Odd m → (m : K) ≠ 0 →
    W.preΨ' m ≠ 0 ∧ 2 * (W.preΨ' m).natDegree = m ^ 2 - 1 := by
  intro K _ W m hodd hm
  have hne : ¬ Even m := Nat.not_even_iff_odd.2 hodd
  refine ⟨fun h => ?_, ?_⟩
  · have hlc := W.leadingCoeff_preΨ' hm
    rw [h, if_neg hne, Polynomial.leadingCoeff_zero] at hlc
    exact hm hlc.symm
  · obtain ⟨k, rfl⟩ := hodd
    rw [W.natDegree_preΨ' hm, if_neg hne]
    rw [Nat.sub_eq_of_eq_add (show (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 by ring)]
    exact Nat.mul_div_cancel' (dvd_mul_right 2 _)

end MPP.Solutions.Bsd719
