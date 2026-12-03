import Mathlib

namespace MPP.Solutions.Bsd999x

open Polynomial

-- the coefficient of X^(3m) in the m-th binomial term
theorem term_coeff (b : ZMod 29) (n m : ℕ) :
    ((X ^ 3) ^ m * (C b) ^ (14 - m) * ((Nat.choose 14 m : ℕ) : Polynomial (ZMod 29))).coeff n =
      if n = 3 * m then ((Nat.choose 14 m : ℕ) : ZMod 29) * b ^ (14 - m) else 0 := by
  have h : (X ^ 3 : Polynomial (ZMod 29)) ^ m * (C b) ^ (14 - m) *
      ((Nat.choose 14 m : ℕ) : Polynomial (ZMod 29)) =
      C (((Nat.choose 14 m : ℕ) : ZMod 29) * b ^ (14 - m)) * X ^ (3 * m) := by
    rw [← pow_mul, map_mul, map_pow, map_natCast]
    ring
  rw [h, coeff_C_mul_X_pow]

-- the finite sum of the binomial terms, read off at the coefficient n
theorem sum_coeff (b : ZMod 29) (n : ℕ) :
    (∑ m ∈ Finset.range (14 + 1),
        if n = 3 * m then ((Nat.choose 14 m : ℕ) : ZMod 29) * b ^ (14 - m) else 0) =
      if 3 ∣ n then ((Nat.choose 14 (n / 3) : ℕ) : ZMod 29) * b ^ (14 - n / 3) else 0 := by
  by_cases h3 : 3 ∣ n
  · obtain ⟨k, rfl⟩ := h3
    have hdiv : 3 * k / 3 = k := by omega
    rw [hdiv, if_pos (dvd_mul_right 3 k)]
    by_cases hk : k < 14 + 1
    · rw [Finset.sum_eq_single k]
      · rw [if_pos rfl]
      · intro m _ hm
        rw [if_neg]
        omega
      · intro hk'
        exact absurd (Finset.mem_range.2 hk) hk'
    · rw [Finset.sum_eq_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
      · intro m hm
        rw [Finset.mem_range] at hm
        rw [if_neg]
        omega
  · rw [if_neg h3]
    apply Finset.sum_eq_zero
    intro m _
    rw [if_neg]
    intro hn
    exact h3 ⟨m, by omega⟩

-- the coefficients of (X^3 + b)^14, with the zero-coefficient case split
theorem main : ∀ (b : ZMod 29) (n : ℕ),
    ((X ^ 3 + C b : Polynomial (ZMod 29)) ^ 14).coeff n =
      if 3 ∣ n then ((Nat.choose 14 (n / 3) : ℕ) : ZMod 29) * b ^ (14 - n / 3) else 0 := by
  intro b n
  rw [add_pow, finsetSum_coeff]
  simp only [term_coeff]
  exact sum_coeff b n

end MPP.Solutions.Bsd999x
