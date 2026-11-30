import Mathlib

namespace MPP.Solutions.Pnp356

theorem dipping : ∀ (q : List (Bool × Bool)) (B : ℕ → ℕ → Prop),
    (∀ a b : ℕ, B a b ↔ ((∀ l, l ≤ b - a → 0 ≤ ((((q.drop a).take (b - a)).map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take l).sum) ∧ (((q.drop a).take (b - a)).map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0)) →
    ∀ (P : ℕ → ℕ → Bool → Bool → Prop) (X : ℕ → ℕ → Bool × Bool → Prop),
    (∀ i j : ℕ, ∀ r : Bool × Bool, i < j → X i j r → B i j) →
    (∀ i j : ℕ, ∀ u v : Bool, P i j u v → (∃ b : Bool, (q.drop i).take 1 = [(false, b)]) ∧ (q.drop (j - 1)).take 1 = [(true, true)]) →
    ∀ i j : ℕ, ∀ r : Bool × Bool, i + 2 ≤ j → ¬ B i j →
      ¬ ((∃ u : Bool, P i j u r.1 ∧ ∃ g' : Bool, X (i + 1) (j - 1) (u, g') ∧ r.2 = !(g' && r.1)) ∨
         (∃ k : ℕ, i < k ∧ k < j ∧ ∃ g1 : Bool, X i k (r.1, g1) ∧ X k j (g1, r.2))) := by
  intro q B hB P X hX hP i j r hij hnB
  obtain ⟨F, hF⟩ : ∃ F : Bool × Bool → ℤ,
      F = (fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1) := ⟨_, rfl⟩
  simp only [← hF] at hB
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ, ∀ k, g k = ((q.take k).map F).sum := ⟨_, fun k => rfl⟩
  have S1 : ∀ a l : ℕ, g (a + l) = g a + (((q.drop a).take l).map F).sum := by
    intro a l
    rw [hg, hg, List.take_add, List.map_append, List.sum_append]
  have S2 : ∀ a b l : ℕ, l ≤ b - a →
      ((((q.drop a).take (b - a)).map F).take l).sum = (((q.drop a).take l).map F).sum := by
    intro a b l hl
    rw [← List.map_take, List.take_take, min_eq_left hl]
  have L1 : ∀ a b : ℕ, a ≤ b → (B a b ↔ (∀ m, a ≤ m → m ≤ b → g a ≤ g m) ∧ g b = g a) := by
    intro a b hab
    rw [hB a b]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun m hm1 hm2 => ?_, ?_⟩
      · have h3 := h1 (m - a) (by omega)
        rw [S2 a b _ (by omega)] at h3
        have h4 := S1 a (m - a)
        rw [show a + (m - a) = m by omega] at h4
        linarith
      · have h4 := S1 a (b - a)
        rw [show a + (b - a) = b by omega, h2] at h4
        linarith
    · rintro ⟨h1, h2⟩
      refine ⟨fun l hl => ?_, ?_⟩
      · rw [S2 a b l hl]
        have h3 := h1 (a + l) (by omega) (by omega)
        have h4 := S1 a l
        linarith
      · have h4 := S1 a (b - a)
        rw [show a + (b - a) = b by omega, h2] at h4
        linarith
  rintro (⟨u, hPu, g', hX1, hr2⟩ | ⟨k, hik, hkj, g1, hXa, hXb⟩)
  · obtain ⟨⟨b, hb⟩, hlast⟩ := hP i j u r.1 hPu
    have e1 : g (i + 1) = g i + 1 := by
      have h := S1 i 1
      rw [hb] at h
      simp [hF] at h
      linarith
    have e2 : g j = g (j - 1) - 1 := by
      have h := S1 (j - 1) 1
      rw [hlast, show j - 1 + 1 = j by omega] at h
      simp [hF] at h
      linarith
    have hmid : ∀ m, i + 1 ≤ m → m ≤ j - 1 → g (i + 1) ≤ g m ∧ g (j - 1) = g (i + 1) := by
      by_cases hlt : i + 1 < j - 1
      · obtain ⟨h1, h2⟩ := (L1 (i + 1) (j - 1) (by omega)).mp (hX (i + 1) (j - 1) (u, g') hlt hX1)
        intro m hm1 hm2
        exact ⟨h1 m hm1 hm2, h2⟩
      · intro m hm1 hm2
        have h0 : j - 1 = i + 1 := by omega
        have hm : m = i + 1 := by omega
        refine ⟨?_, by rw [h0]⟩
        rw [hm]
    apply hnB
    rw [L1 i j (by omega)]
    have hjg : g j = g i := by
      have h := (hmid (j - 1) (by omega) le_rfl).2
      linarith
    refine ⟨fun m hm1 hm2 => ?_, hjg⟩
    by_cases hmj : m = j
    · rw [hmj, hjg]
    · by_cases hmi : m = i
      · rw [hmi]
      · have h := (hmid m (by omega) (by omega)).1
        linarith
  · have h1 := (L1 i k (by omega)).mp (hX i k (r.1, g1) hik hXa)
    have h2 := (L1 k j (by omega)).mp (hX k j (g1, r.2) hkj hXb)
    apply hnB
    rw [L1 i j (by omega)]
    refine ⟨fun m hm1 hm2 => ?_, by linarith [h1.2, h2.2]⟩
    by_cases hmk : m ≤ k
    · exact h1.1 m hm1 hmk
    · have h := h2.1 m (by omega) hm2
      linarith [h1.2]

theorem main : ∀ (q : List (Bool × Bool)) (B : ℕ → ℕ → Prop),
    (∀ a b : ℕ, B a b ↔ ((∀ l, l ≤ b - a → 0 ≤ ((((q.drop a).take (b - a)).map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take l).sum) ∧ (((q.drop a).take (b - a)).map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0)) →
    ∀ (P : ℕ → ℕ → Bool → Bool → Prop) (X : ℕ → ℕ → Bool × Bool → Prop),
    (∀ i j : ℕ, ∀ r : Bool × Bool, i < j → X i j r → B i j) →
    (∀ i j : ℕ, ∀ u v : Bool, P i j u v → (∃ b : Bool, (q.drop i).take 1 = [(false, b)]) ∧ (q.drop (j - 1)).take 1 = [(true, true)]) →
    (∀ i j : ℕ, ∀ r : Bool × Bool, i + 2 ≤ j → B i j → (X i j r ↔
      ((∃ u : Bool, P i j u r.1 ∧ ∃ g' : Bool, X (i + 1) (j - 1) (u, g') ∧ r.2 = !(g' && r.1)) ∨
       (∃ k : ℕ, i < k ∧ k < j ∧ ∃ g1 : Bool, X i k (r.1, g1) ∧ X k j (g1, r.2))))) →
    ∀ i j : ℕ, ∀ r : Bool × Bool, i + 2 ≤ j → (X i j r ↔
      ((∃ u : Bool, P i j u r.1 ∧ ∃ g' : Bool, X (i + 1) (j - 1) (u, g') ∧ r.2 = !(g' && r.1)) ∨
       (∃ k : ℕ, i < k ∧ k < j ∧ ∃ g1 : Bool, X i k (r.1, g1) ∧ X k j (g1, r.2)))) := by
  intro q B hB P X hX hP hbal i j r hij
  by_cases hBij : B i j
  · exact hbal i j r hij hBij
  · constructor
    · intro hx
      exact absurd (hX i j r (by omega) hx) hBij
    · intro hrhs
      exact absurd hrhs (dipping q B hB P X hX hP i j r hij hBij)

end MPP.Solutions.Pnp356

