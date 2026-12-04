import Mathlib

namespace MPP.Solutions.Bsd301

theorem main (p : ℕ) [Fact p.Prime] (b : ZMod p) (hp : 2 < p) (h3 : p % 3 = 2) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + b) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, p = 3 * k + 2 := ⟨p / 3, by omega⟩
  have hfer : ∀ z : ZMod p, z ^ (3 * k + 2) = z := fun z => by
    rw [← hk]; exact ZMod.pow_card z
  have key : ∀ z : ZMod p, z ≠ 0 → (z ^ 3) ^ k * z ^ 2 = z → (z ^ 3) ^ k * z = 1 := by
    intro z hz h
    have h' : z * ((z ^ 3) ^ k * z - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hz
    · linear_combination h0
  have hinj : Function.Injective (fun x : ZMod p => x ^ 3) := by
    intro x y hxy
    simp only at hxy
    have hx : (x ^ 3) ^ k * x ^ 2 = x := by
      have e : x ^ (3 * k + 2) = (x ^ 3) ^ k * x ^ 2 := by ring
      rw [← e]; exact hfer x
    have hy : (y ^ 3) ^ k * y ^ 2 = y := by
      have e : y ^ (3 * k + 2) = (y ^ 3) ^ k * y ^ 2 := by ring
      rw [← e]; exact hfer y
    by_cases hx0 : x = 0
    · subst hx0
      have : y ^ 3 = 0 := by rw [← hxy]; ring
      exact ((pow_eq_zero_iff (by norm_num)).mp this).symm
    · have hy0 : y ≠ 0 := by
        intro h
        apply hx0
        have : x ^ 3 = 0 := by rw [hxy, h]; ring
        exact (pow_eq_zero_iff (by norm_num)).mp this
      have h1 := key x hx0 hx
      have h2 := key y hy0 hy
      rw [hxy] at h1
      linear_combination y * h1 - x * h2
  have hbij : Function.Bijective (fun x : ZMod p => x ^ 3) :=
    Finite.injective_iff_bijective.mp hinj
  let e := Equiv.ofBijective (fun x : ZMod p => x ^ 3) hbij
  have h1 : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + b) =
      ∑ y : ZMod p, quadraticChar (ZMod p) (y + b) :=
    Equiv.sum_comp e (fun y => quadraticChar (ZMod p) (y + b))
  have h2 : ∑ y : ZMod p, quadraticChar (ZMod p) (y + b) =
      ∑ y : ZMod p, quadraticChar (ZMod p) y :=
    Equiv.sum_comp (Equiv.addRight b) (fun y => quadraticChar (ZMod p) y)
  rw [h1, h2]
  exact quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega)

end MPP.Solutions.Bsd301
