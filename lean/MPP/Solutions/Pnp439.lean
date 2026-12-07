import Mathlib

namespace MPP.Solutions.Pnp439

theorem main : ∀ (b i B m : ℕ) (L S T : List Bool), m ≤ b → (∀ j, j ≤ b + i → S[j]? = T[j]?) →
  ((L ++ S.drop m) ++ true :: List.replicate (B - (L ++ S.drop m).length) false)[i]? =
    ((L ++ T.drop m) ++ true :: List.replicate (B - (L ++ T.drop m).length) false)[i]?
  := by
  intro b i B m L S T hm hST
  have key : ∀ (X Y : List Bool) (C j : ℕ), (∀ k, k ≤ j → X[k]? = Y[k]?) →
      (X ++ true :: List.replicate (C - X.length) false)[j]? =
        (Y ++ true :: List.replicate (C - Y.length) false)[j]? := by
    intro X Y C j h
    by_cases hj : j < X.length
    · have hXj : X[j]? = some X[j] := List.getElem?_eq_getElem (by omega)
      have hY : j < Y.length := by
        by_contra hc
        have hn : Y[j]? = none := List.getElem?_eq_none (by omega)
        have hh := h j (le_refl _)
        rw [hn, hXj] at hh
        simp at hh
      rw [List.getElem?_append_left hj, List.getElem?_append_left hY, h j (le_refl _)]
    · have hT1 : Y.length ≤ X.length := by
        by_contra hc
        have hh := h X.length (by omega)
        have hX1 : X[X.length]? = none := List.getElem?_eq_none (le_refl _)
        have hY2 : Y[X.length]? = some Y[X.length] := List.getElem?_eq_getElem (by omega)
        rw [hX1, hY2] at hh
        simp at hh
      have hT2 : X.length ≤ Y.length := by
        by_contra hc
        have hh := h Y.length (by omega)
        have hY3 : Y[Y.length]? = none := List.getElem?_eq_none (le_refl _)
        have hX3 : X[Y.length]? = some X[Y.length] := List.getElem?_eq_getElem (by omega)
        rw [hY3, hX3] at hh
        simp at hh
      have hTS : Y.length = X.length := le_antisymm hT1 hT2
      have hXle : X.length ≤ j := by omega
      have hYle : Y.length ≤ j := by omega
      rw [List.getElem?_append_right hXle, List.getElem?_append_right hYle, hTS]
  have h' : ∀ k, k ≤ i → (L ++ S.drop m)[k]? = (L ++ T.drop m)[k]? := by
    intro k hk
    by_cases hkL : k < L.length
    · rw [List.getElem?_append_left hkL, List.getElem?_append_left hkL]
    · rw [List.getElem?_append_right (show L.length ≤ k by omega),
        List.getElem?_append_right (show L.length ≤ k by omega)]
      rw [List.getElem?_drop, List.getElem?_drop]
      exact hST (m + (k - L.length)) (by omega)
  exact key (L ++ S.drop m) (L ++ T.drop m) B i h'

end MPP.Solutions.Pnp439
