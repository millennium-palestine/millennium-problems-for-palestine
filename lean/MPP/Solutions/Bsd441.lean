import Mathlib

namespace MPP.Solutions.Bsd441

open Polynomial

theorem main : ∀ a b : ZMod 3, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    ∀ g : Polynomial (ZMod 3),
      g = (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) ^ 1 →
      (Matrix.of (fun (i t : Fin 1) =>
        Polynomial.C (g.coeff (1 + (i : ℕ) - (t : ℕ))) +
          Polynomial.C (g.coeff (1 + (i : ℕ) - (t : ℕ) + 3)) * (Polynomial.X : Polynomial (ZMod 3)))).det ≠ 0 := by
  intro a b h g hg
  have h27 : (27 : ZMod 3) = 0 := by decide
  have ha : a ≠ 0 := by
    rintro rfl
    apply h
    simp [h27]
  rw [pow_one] at hg
  have c1 : g.coeff 1 = a := by
    subst hg
    simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
  have c4 : g.coeff 4 = 0 := by
    subst hg
    simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
  rw [Matrix.det_unique]
  simp [c1, c4, ha]

end MPP.Solutions.Bsd441
