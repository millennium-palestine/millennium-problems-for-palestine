import Mathlib

namespace MPP.Solutions.Pnp301

theorem main : ∀ (k : ℕ) (g : (Fin k → Bool) → Bool), ∃ C : List (List (Fin k × Bool)),
    (∀ a : Fin k → Bool, g a = true ↔ ∀ c ∈ C, ∃ l ∈ c, a l.1 = l.2) ∧
    C.length ≤ 2 ^ k ∧ ∀ c ∈ C, c.length = k := by
  intro k g
  classical
  have key1 : ∀ x y : Bool, x ≠ y → x = !y := by decide
  have key2 : ∀ x : Bool, x ≠ !x := by decide
  refine ⟨(Finset.univ.filter (fun b : Fin k → Bool => g b = false)).toList.map
    (fun b => (List.finRange k).map (fun i => (i, !b i))), ?_, ?_, ?_⟩
  · intro a
    constructor
    · intro ha c hc
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      rw [Finset.mem_toList, Finset.mem_filter] at hb
      have hne : a ≠ b := by
        intro h
        subst h
        simp [ha] at hb
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
        by_contra hcon
        push_neg at hcon
        exact hne (funext hcon)
      refine ⟨(i, !b i), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
      exact key1 _ _ hi
    · intro h
      by_contra hg
      have hg' : g a = false := by simpa using hg
      obtain ⟨l, hl, hal⟩ := h _ (List.mem_map.mpr
        ⟨a, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hg'⟩), rfl⟩)
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      exact key2 _ hal
  · rw [List.length_map, Finset.length_toList]
    exact (Finset.card_filter_le _ _).trans (by simp)
  · intro c hc
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
    simp

end MPP.Solutions.Pnp301
