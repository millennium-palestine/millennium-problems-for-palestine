import Mathlib

namespace MPP.Solutions.Pnp438

theorem main : ∀ (b i : ℕ) (S T : List Bool), S.take (i + 1) = T.take (i + 1) →
  (S ++ true :: List.replicate (b - S.length) false)[i]? =
    (T ++ true :: List.replicate (b - T.length) false)[i]?
  := by
  intro b i S T hsame
  have h : ∀ j, j ≤ i → S[j]? = T[j]? := by
    intro j hj
    have hc := congrArg (fun L : List Bool => L[j]?) hsame
    simpa [List.getElem?_take, show j < i + 1 by omega] using hc
  by_cases hi : i < S.length
  · have hSi : S[i]? = some S[i] := List.getElem?_eq_getElem (by omega)
    have hT : i < T.length := by
      by_contra hc
      have hn : T[i]? = none := List.getElem?_eq_none (by omega)
      have hh := h i (by omega)
      rw [hn, hSi] at hh
      simp at hh
    rw [List.getElem?_append_left hi, List.getElem?_append_left hT, h i (by omega)]
  · have hT1 : T.length ≤ S.length := by
      by_contra hc
      have hh := h S.length (by omega)
      have hS1 : S[S.length]? = none := List.getElem?_eq_none (le_refl _)
      have hT2 : T[S.length]? = some T[S.length] := List.getElem?_eq_getElem (by omega)
      rw [hS1, hT2] at hh
      simp at hh
    have hT2 : S.length ≤ T.length := by
      by_contra hc
      have hh := h T.length (by omega)
      have hT3 : T[T.length]? = none := List.getElem?_eq_none (le_refl _)
      have hS3 : S[T.length]? = some S[T.length] := List.getElem?_eq_getElem (by omega)
      rw [hT3, hS3] at hh
      simp at hh
    have hTS : T.length = S.length := le_antisymm hT1 hT2
    have hSle : S.length ≤ i := by omega
    have hTle : T.length ≤ i := by omega
    rw [List.getElem?_append_right hSle, List.getElem?_append_right hTle, hTS]

end MPP.Solutions.Pnp438
