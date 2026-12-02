import Mathlib

namespace MPP.Solutions.Bsd759

theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ a b : ZMod p,
    (Finset.univ.filter (fun x : ZMod p => (x ^ 3 + a * x + b) ^ ((p - 1) / 2) = 1)).card
      + (Finset.univ.filter (fun x : ZMod p => (x ^ 3 + a * x + b) ^ ((p - 1) / 2) = -1)).card
      + (Finset.univ.filter (fun x : ZMod p => x ^ 3 + a * x + b = 0)).card = p := by
  intro p hp hp2 a b
  have hodd : (p - 1) / 2 = p / 2 := by
    have := hp.out.eq_two_or_odd
    have := hp.out.two_le
    omega
  have hpos : (p - 1) / 2 ≠ 0 := by
    have := hp.out.two_le
    omega
  haveI : Fact (2 < p) := ⟨by have := hp.out.two_le; omega⟩
  have key : ∀ x : ZMod p,
      (if (x ^ 3 + a * x + b) ^ ((p - 1) / 2) = 1 then 1 else 0)
        + (if (x ^ 3 + a * x + b) ^ ((p - 1) / 2) = -1 then 1 else 0)
        + (if x ^ 3 + a * x + b = 0 then 1 else 0) = (1 : ℕ) := by
    intro x
    by_cases hy : x ^ 3 + a * x + b = 0
    · have h0 : (x ^ 3 + a * x + b) ^ ((p - 1) / 2) = 0 := by
        rw [hy]
        exact zero_pow hpos
      have hne1 : (0 : ZMod p) ≠ 1 := zero_ne_one
      have hne2 : (0 : ZMod p) ≠ -1 := (neg_ne_zero.mpr one_ne_zero).symm
      simp [hy, zero_pow hpos, hne1, hne2]
    · have hne : (1 : ZMod p) ≠ -1 := fun h => ZMod.neg_one_ne_one h.symm
      rcases ZMod.pow_div_two_eq_neg_one_or_one (p := p) hy with h | h
      · simp [hodd, h, hy, hne]
      · simp [hodd, h, hy, hne.symm]
  calc (Finset.univ.filter (fun x : ZMod p => (x ^ 3 + a * x + b) ^ ((p - 1) / 2) = 1)).card
      + (Finset.univ.filter (fun x : ZMod p => (x ^ 3 + a * x + b) ^ ((p - 1) / 2) = -1)).card
      + (Finset.univ.filter (fun x : ZMod p => x ^ 3 + a * x + b = 0)).card
        = ∑ x : ZMod p, ((if (x ^ 3 + a * x + b) ^ ((p - 1) / 2) = 1 then 1 else 0)
          + (if (x ^ 3 + a * x + b) ^ ((p - 1) / 2) = -1 then 1 else 0)
          + (if x ^ 3 + a * x + b = 0 then 1 else 0)) := by
          simp only [Finset.card_filter, Finset.sum_add_distrib]
    _ = ∑ _x : ZMod p, (1 : ℕ) := Finset.sum_congr rfl (fun x _ => key x)
    _ = p := by simp [ZMod.card]

end MPP.Solutions.Bsd759
