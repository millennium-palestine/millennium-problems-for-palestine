import Mathlib

namespace MPP.Solutions.Pnp278

theorem main : ∀ n k : ℕ, k < n * (n + 1) / 2 → ∃ i j : ℕ, i ≤ j ∧ j < n ∧ j * (j + 1) / 2 + i = k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    simp at hk
  | succ n ih =>
    intro k hk
    by_cases hlt : k < n * (n + 1) / 2
    · obtain ⟨i, j, hij, hjn, hk'⟩ := ih k hlt
      exact ⟨i, j, hij, by omega, hk'⟩
    · have h1 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
        Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
      have h3 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
      refine ⟨k - n * (n + 1) / 2, n, by omega, by omega, by omega⟩

end MPP.Solutions.Pnp278
