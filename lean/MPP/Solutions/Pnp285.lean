import Mathlib

namespace MPP.Solutions.Pnp285

theorem main : ∀ (c : ℕ → ℕ → Bool × Bool → Bool) (i j : ℕ) (p : Bool × Bool),
    (∃ k : ℕ, i < k ∧ k < j ∧ ∃ g1 : Bool, c i k (p.1, g1) = true ∧ c k j (g1, p.2) = true) ↔
    (List.range j).any (fun k => decide (i < k ∧ k < j) &&
      (c i k (p.1, false) && c k j (false, p.2) || c i k (p.1, true) && c k j (true, p.2))) = true := by
  intro c i j p
  constructor
  · rintro ⟨k, hik, hkj, g1, h1, h2⟩
    rw [List.any_eq_true]
    refine ⟨k, List.mem_range.mpr hkj, ?_⟩
    cases g1 <;> simp [hik, hkj, h1, h2]
  · intro h
    rw [List.any_eq_true] at h
    obtain ⟨k, hk, hd⟩ := h
    have hkj : k < j := List.mem_range.mp hk
    simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true] at hd
    obtain ⟨⟨hik, -⟩, h1⟩ := hd
    rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨k, hik, hkj, false, h1, h2⟩
    · exact ⟨k, hik, hkj, true, h1, h2⟩

end MPP.Solutions.Pnp285
