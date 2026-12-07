import Mathlib

namespace MPP.Solutions.Bsd761

theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ a b : ZMod p,
    (((Finset.univ.filter (fun x : ZMod p => (x ^ 3 + a * x + b) ^ ((p - 1) / 2) = 1)).card : ℤ)
      - ((Finset.univ.filter (fun x : ZMod p => (x ^ 3 + a * x + b) ^ ((p - 1) / 2) = -1)).card : ℤ) : ZMod p)
      = ∑ x : ZMod p, (x ^ 3 + a * x + b) ^ ((p - 1) / 2) := by
  intro p hp hp2 a b
  have hodd : (p - 1) / 2 = p / 2 := by
    have := hp.out.eq_two_or_odd
    have := hp.out.two_le
    omega
  have hpos : (p - 1) / 2 ≠ 0 := by
    have := hp.out.two_le
    omega
  haveI : Fact (2 < p) := ⟨by have := hp.out.two_le; omega⟩
  have hne : (1 : ZMod p) ≠ -1 := fun h => ZMod.neg_one_ne_one h.symm
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hy : x ^ 3 + a * x + b = 0
  · simp [hy, zero_pow hpos]
  · rcases ZMod.pow_div_two_eq_neg_one_or_one (p := p) hy with h | h
    · simp [hodd, h, hne]
    · simp [hodd, h, hne.symm]

end MPP.Solutions.Bsd761
