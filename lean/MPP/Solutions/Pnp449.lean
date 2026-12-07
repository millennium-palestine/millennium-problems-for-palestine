import Mathlib

namespace MPP.Solutions.Pnp449

theorem main : ∀ (a c : Bool × Bool) (mid : List (Bool × Bool)), a.1 = false → c = (true, true) →
  (mid.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0 →
  (∀ j, j ≤ mid.length → 0 ≤ ((mid.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) →
  ((a :: (mid ++ [c])).map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0 ∧
  ∀ j, j ≤ (a :: (mid ++ [c])).length →
    0 ≤ (((a :: (mid ++ [c])).map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum
  := by
  intro a c mid ha hc hsum hnn
  set H : Bool × Bool → ℤ := (fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1) with hH
  have hHa : H a = 1 := by
    obtain ⟨a1, a2⟩ := a
    simp at ha
    simp [hH, ha]
  have hHc : H c = -1 := by
    rw [hc]
    simp [hH]
  have hnnq : ∀ j, j ≤ (a :: (mid ++ [c])).length → 0 ≤ (((a :: (mid ++ [c])).map H).take j).sum := by
    intro j hj
    rcases j with _ | k
    · simp
    · rw [List.map_cons, List.take_succ_cons, List.sum_cons, hHa]
      simp only [List.map_append, List.map_cons, List.map_nil]
      by_cases hk : k ≤ mid.length
      · have hk2 : k ≤ (List.map H mid).length := by simpa using hk
        rw [List.take_append_of_le_length hk2]
        have := hnn k hk
        linarith
      · have hk' : k = mid.length + 1 := by
          simp at hj
          omega
        rw [hk', List.take_of_length_le (by simp)]
        simp [hsum, hHc]
  have hsumq : ((a :: (mid ++ [c])).map H).sum = 0 := by
    simp only [List.map_cons, List.map_append, List.map_nil, List.sum_cons, List.sum_append, hHa, hHc, hsum]
    norm_num
  exact ⟨hsumq, hnnq⟩

end MPP.Solutions.Pnp449
