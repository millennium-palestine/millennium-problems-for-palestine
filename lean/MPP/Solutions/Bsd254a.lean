import Mathlib

namespace MPP.Solutions.Bsd254a

theorem main :
    ∀ (p K : ℕ) (b : ZMod p) (n : ℕ),
      ((Polynomial.X ^ 3 + Polynomial.C b : Polynomial (ZMod p)) ^ K).coeff n =
        if 3 ∣ n then ((Nat.choose K (n / 3) : ℕ) : ZMod p) * b ^ (K - n / 3) else 0 := by
  intro p K b n
  have hexp : (Polynomial.X ^ 3 + Polynomial.C b : Polynomial (ZMod p)) ^ K =
      ∑ m ∈ Finset.range (K + 1),
        Polynomial.C (b ^ (K - m) * ((Nat.choose K m : ℕ) : ZMod p)) * Polynomial.X ^ (3 * m) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [← pow_mul, ← map_pow, ← map_natCast Polynomial.C, map_mul]
    ring
  rw [hexp, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h3 : 3 ∣ n
  · have key : ∀ m : ℕ, (n = 3 * m ↔ n / 3 = m) := fun m =>
      ⟨fun h => by omega, fun h => by omega⟩
    rw [if_pos h3]
    simp only [key]
    rw [Finset.sum_ite_eq]
    by_cases hK : n / 3 < K + 1
    · rw [if_pos (Finset.mem_range.mpr hK), mul_comm]
    · rw [if_neg (fun h => hK (Finset.mem_range.mp h)),
        Nat.choose_eq_zero_of_lt (show K < n / 3 by omega), Nat.cast_zero, zero_mul]
  · rw [if_neg h3]
    apply Finset.sum_eq_zero
    intro m _
    exact if_neg (show ¬ (n = 3 * m) by omega)

end MPP.Solutions.Bsd254a
