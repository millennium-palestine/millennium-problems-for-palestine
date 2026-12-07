import Mathlib

namespace MPP.Solutions.Pnp338

theorem main : ∀ (N : ℕ) (P : ℕ → ℕ → Bool → Bool → Prop) (X : ℕ → ℕ → Bool × Bool → Prop) (c : ℕ → ℕ → Bool × Bool → Bool),
  (∀ i : ℕ, i ≤ N → ∀ r : Bool × Bool, X i i r ↔ r.1 = r.2) →
  (∀ i : ℕ, i ≤ N → ∀ r : Bool × Bool, c i i r = true ↔ r.1 = r.2) →
  (∀ i : ℕ, i + 1 ≤ N → ∀ r : Bool × Bool, c i (i + 1) r = true ↔ X i (i + 1) r) →
  (∀ i j : ℕ, j ≤ N → ∀ r : Bool × Bool, i + 2 ≤ j → (X i j r ↔
    ((∃ u : Bool, P i j u r.1 ∧ ∃ g' : Bool, X (i + 1) (j - 1) (u, g') ∧ r.2 = !(g' && r.1)) ∨
     (∃ k : ℕ, i < k ∧ k < j ∧ ∃ g1 : Bool, X i k (r.1, g1) ∧ X k j (g1, r.2))))) →
  (∀ i j : ℕ, j ≤ N → ∀ r : Bool × Bool, i + 2 ≤ j → (c i j r = true ↔
    ((∃ u : Bool, P i j u r.1 ∧ ∃ g' : Bool, c (i + 1) (j - 1) (u, g') = true ∧ r.2 = !(g' && r.1)) ∨
     (∃ k : ℕ, i < k ∧ k < j ∧ ∃ g1 : Bool, c i k (r.1, g1) = true ∧ c k j (g1, r.2) = true)))) →
  ∀ i j : ℕ, j ≤ N → ∀ r : Bool × Bool, i ≤ j → (c i j r = true ↔ X i j r)
  := by
  intro N P X c h1 h2 h3 hX hc
  have key : ∀ d i j r, j - i = d → j ≤ N → i ≤ j → (c i j r = true ↔ X i j r) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i j r hd hjN hij
      rcases Nat.lt_or_ge (j - i) 2 with hlt | hge
      · obtain h | h : j = i ∨ j = i + 1 := by omega
        · rw [h, h2 i (by omega) r, h1 i (by omega) r]
        · rw [h]
          exact h3 i (by omega) r
      · have ihA : ∀ u g', c (i + 1) (j - 1) (u, g') = true ↔ X (i + 1) (j - 1) (u, g') :=
          fun u g' => ih (j - 1 - (i + 1)) (by omega) (i + 1) (j - 1) (u, g') rfl (by omega) (by omega)
        have ihB : ∀ k, i < k → k < j → ∀ g1 : Bool, c i k (r.1, g1) = true ↔ X i k (r.1, g1) :=
          fun k hk1 hk2 g1 => ih (k - i) (by omega) i k (r.1, g1) rfl (by omega) (by omega)
        have ihC : ∀ k, i < k → k < j → ∀ g1 : Bool, c k j (g1, r.2) = true ↔ X k j (g1, r.2) :=
          fun k hk1 hk2 g1 => ih (j - k) (by omega) k j (g1, r.2) rfl hjN (by omega)
        rw [hc i j hjN r (by omega), hX i j hjN r (by omega)]
        constructor
        · rintro (⟨u, hP, g', hc1, hr⟩ | ⟨k, hk1, hk2, g1, hc2, hc3⟩)
          · exact Or.inl ⟨u, hP, g', (ihA u g').mp hc1, hr⟩
          · exact Or.inr ⟨k, hk1, hk2, g1, (ihB k hk1 hk2 g1).mp hc2, (ihC k hk1 hk2 g1).mp hc3⟩
        · rintro (⟨u, hP, g', hX1, hr⟩ | ⟨k, hk1, hk2, g1, hX2, hX3⟩)
          · exact Or.inl ⟨u, hP, g', (ihA u g').mpr hX1, hr⟩
          · exact Or.inr ⟨k, hk1, hk2, g1, (ihB k hk1 hk2 g1).mpr hX2, (ihC k hk1 hk2 g1).mpr hX3⟩
  intro i j hjN r hij
  exact key (j - i) i j r rfl hjN hij

end MPP.Solutions.Pnp338
