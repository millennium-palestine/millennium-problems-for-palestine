import Mathlib

namespace MPP.Solutions.Pnp286

theorem main : ∀ (P : ℕ → ℕ → Bool → Bool → Prop) (X : ℕ → ℕ → Bool × Bool → Prop) (c : ℕ → ℕ → Bool × Bool → Bool) (a b : ℕ) (q : Bool × Bool),
    (∀ i' j' : ℕ, ∀ r : Bool × Bool, i' ≤ j' → j' - i' < b - a → (c i' j' r = true ↔ X i' j' r)) →
    (∀ i j : ℕ, ∀ r : Bool × Bool, i + 2 ≤ j → (X i j r ↔
      ((∃ u : Bool, P i j u r.1 ∧ ∃ g' : Bool, X (i + 1) (j - 1) (u, g') ∧ r.2 = !(g' && r.1)) ∨
       (∃ k : ℕ, i < k ∧ k < j ∧ ∃ g1 : Bool, X i k (r.1, g1) ∧ X k j (g1, r.2))))) →
    a + 2 ≤ b → (X a b q ↔
      ((∃ u : Bool, P a b u q.1 ∧ ∃ g' : Bool, c (a + 1) (b - 1) (u, g') = true ∧ q.2 = !(g' && q.1)) ∨
       (∃ k : ℕ, a < k ∧ k < b ∧ ∃ g1 : Bool, c a k (q.1, g1) = true ∧ c k b (g1, q.2) = true))) := by
  intro P X c a b q hag hrec hab
  rw [hrec a b q hab]
  have h1 : ∀ u g', X (a + 1) (b - 1) (u, g') ↔ c (a + 1) (b - 1) (u, g') = true :=
    fun u g' => (hag (a + 1) (b - 1) (u, g') (by omega) (by omega)).symm
  have h2 : ∀ k, a < k → k < b → ∀ g1 : Bool, X a k (q.1, g1) ↔ c a k (q.1, g1) = true :=
    fun k hk1 hk2 g1 => (hag a k (q.1, g1) (by omega) (by omega)).symm
  have h3 : ∀ k, a < k → k < b → ∀ g1 : Bool, X k b (g1, q.2) ↔ c k b (g1, q.2) = true :=
    fun k hk1 hk2 g1 => (hag k b (g1, q.2) (by omega) (by omega)).symm
  constructor
  · rintro (⟨u, hP, g', hX, hr⟩ | ⟨k, hk1, hk2, g1, hX1, hX2⟩)
    · exact Or.inl ⟨u, hP, g', (h1 u g').mp hX, hr⟩
    · exact Or.inr ⟨k, hk1, hk2, g1, (h2 k hk1 hk2 g1).mp hX1, (h3 k hk1 hk2 g1).mp hX2⟩
  · rintro (⟨u, hP, g', hc, hr⟩ | ⟨k, hk1, hk2, g1, hc1, hc2⟩)
    · exact Or.inl ⟨u, hP, g', (h1 u g').mpr hc, hr⟩
    · exact Or.inr ⟨k, hk1, hk2, g1, (h2 k hk1 hk2 g1).mpr hc1, (h3 k hk1 hk2 g1).mpr hc2⟩

end MPP.Solutions.Pnp286
