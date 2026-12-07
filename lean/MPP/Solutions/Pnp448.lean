import Mathlib

namespace MPP.Solutions.Pnp448

theorem main : ∀ (A C : List (Bool × Bool)),
  (A.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0 →
  (∀ j, j ≤ A.length → 0 ≤ ((A.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) →
  (C.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0 →
  (∀ j, j ≤ C.length → 0 ≤ ((C.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) →
  ((A ++ C).map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0 ∧
  ∀ j, j ≤ (A ++ C).length →
    0 ≤ (((A ++ C).map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum
  := by
  intro A C hA0 hAn hC0 hCn
  set H : Bool × Bool → ℤ := (fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1) with hH
  have hsum : ((A ++ C).map H).sum = 0 := by
    rw [List.map_append, List.sum_append, hA0, hC0, add_zero]
  refine ⟨hsum, fun j hj => ?_⟩
  have hlA : (A.map H).length = A.length := by simp
  have hj2 : j ≤ A.length + C.length := by simpa [List.length_append] using hj
  rw [List.map_append, List.take_append, List.sum_append]
  by_cases hjA : j ≤ A.length
  · have h0 : j - (A.map H).length = 0 := by omega
    rw [h0, List.take_zero, List.sum_nil, add_zero]
    exact hAn j hjA
  · have hjA' : (A.map H).length ≤ j := by omega
    rw [List.take_of_length_le hjA', hA0, zero_add]
    exact hCn _ (by omega)

end MPP.Solutions.Pnp448
