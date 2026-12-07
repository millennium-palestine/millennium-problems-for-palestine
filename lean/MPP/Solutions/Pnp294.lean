import Mathlib

namespace MPP.Solutions.Pnp294

theorem main : ∀ (H : Bool × Bool → ℤ), (∀ r : Bool × Bool, H r = if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1) →
    ∀ q : List (Bool × Bool), (∀ j, j ≤ q.length → 0 ≤ ((q.map H).take j).sum) → 0 < (q.map H).sum →
    ∃ p s : List (Bool × Bool), ∃ r : Bool × Bool, q = p ++ r :: s ∧ H r = 1 ∧ (p.map H).sum = 0 ∧
      (∀ j, j ≤ p.length → 0 ≤ ((p.map H).take j).sum) ∧ (∀ j, j ≤ s.length → 0 ≤ ((s.map H).take j).sum) := by
  intro H hH q hnn hpos
  have hval : ∀ r, H r = -1 ∨ H r = 0 ∨ H r = 1 := by
    intro r
    rw [hH r]
    split_ifs <;> simp
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.findGreatest (fun i => ((q.map H).take i).sum = 0) q.length := ⟨_, rfl⟩
  have h0 : ((q.map H).take 0).sum = 0 := by simp
  have hPk : ((q.map H).take k).sum = 0 := by
    rw [hk]
    exact Nat.findGreatest_spec (P := fun i => ((q.map H).take i).sum = 0) (Nat.zero_le _) h0
  have hmax : ∀ i, k < i → i ≤ q.length → ((q.map H).take i).sum ≠ 0 := by
    intro i hi hin
    rw [hk] at hi
    exact Nat.findGreatest_is_greatest hi hin
  have take_split : ∀ (L : List ℤ) (a b : ℕ), (L.take (a + b)).sum = (L.take a).sum + ((L.drop a).take b).sum := by
    intro L a b
    rw [List.take_add, List.sum_append]
  have hkle : k ≤ q.length := by
    rw [hk]
    exact Nat.findGreatest_le _
  have hkn : k < q.length := by
    rcases Nat.lt_or_ge k q.length with h | h
    · exact h
    · exfalso
      have hEq : k = q.length := le_antisymm hkle h
      have hfull : (q.map H).take q.length = q.map H := by simp
      rw [hEq, hfull] at hPk
      omega
  have hsplit : q = q.take k ++ q[k] :: q.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k q]
    rw [List.drop_eq_getElem_cons hkn]
  have hk1 : ((q.map H).take (k + 1)).sum = H q[k] := by
    rw [List.sum_take_succ (q.map H) k (by simpa using hkn), hPk, zero_add, List.getElem_map]
  have hHr : H q[k] = 1 := by
    have h1 := hnn (k + 1) (by omega)
    rw [hk1] at h1
    have h2 := hmax (k + 1) (by omega) (by omega)
    rw [hk1] at h2
    rcases hval q[k] with h | h | h <;> omega
  have hk1' : ((q.map H).take (k + 1)).sum = 1 := by
    rw [hk1, hHr]
  have hpm : (q.take k).map H = (q.map H).take k := by simp
  have hmap : (q.drop (k + 1)).map H = (q.map H).drop (k + 1) := by simp
  refine ⟨q.take k, q.drop (k + 1), q[k], hsplit, hHr, ?_, ?_, ?_⟩
  · rw [hpm]
    exact hPk
  · intro j hj
    have hj' : j ≤ k := by
      simp only [List.length_take] at hj
      omega
    rw [hpm, List.take_take, min_eq_left hj']
    exact hnn j (by omega)
  · intro j hj
    simp only [List.length_drop] at hj
    have hjle : k + 1 + j ≤ q.length := by omega
    have key := take_split (q.map H) (k + 1) j
    have hA := hnn (k + 1 + j) hjle
    have hB := hmax (k + 1 + j) (by omega) hjle
    rw [hmap]
    omega

end MPP.Solutions.Pnp294
