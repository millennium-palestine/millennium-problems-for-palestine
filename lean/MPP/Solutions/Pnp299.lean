import Mathlib

namespace MPP.Solutions.Pnp299

theorem main : ∀ (n k m : ℕ) (σ : Fin n → Fin k → Fin m) (C : Fin n → List (List (Fin k × Bool))),
    ∃ D : List (List (Fin m × Bool)), ∀ a : Fin m → Bool,
      (∀ i : Fin n, ∀ c ∈ C i, ∃ l ∈ c, a (σ i l.1) = l.2) ↔ ∀ d ∈ D, ∃ l ∈ d, a l.1 = l.2 := by
  intro n k m σ C
  refine ⟨(List.finRange n).flatMap
    (fun i => (C i).map (fun c => c.map (fun l => (σ i l.1, l.2)))), ?_⟩
  intro a
  constructor
  · intro h d hd
    obtain ⟨i, _, hd'⟩ := List.mem_flatMap.mp hd
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd'
    obtain ⟨l, hl, hal⟩ := h i c hc
    exact ⟨(σ i l.1, l.2), List.mem_map.mpr ⟨l, hl, rfl⟩, hal⟩
  · intro h i c hc
    have hmem : c.map (fun l => (σ i l.1, l.2)) ∈
        (List.finRange n).flatMap (fun i => (C i).map (fun c => c.map (fun l => (σ i l.1, l.2)))) :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
    obtain ⟨l', hl', hal⟩ := h _ hmem
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    exact ⟨l, hl, hal⟩

end MPP.Solutions.Pnp299
