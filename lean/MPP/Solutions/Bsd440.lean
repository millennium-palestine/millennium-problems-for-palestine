import Mathlib

namespace MPP.Solutions.Bsd440

open Polynomial

theorem main : ∀ a b : ZMod 5, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    ∀ g : Polynomial (ZMod 5),
      g = (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) ^ 2 →
      (Matrix.of (fun (i t : Fin 2) =>
        Polynomial.C (g.coeff (2 + (i : ℕ) - (t : ℕ))) +
          Polynomial.C (g.coeff (2 + (i : ℕ) - (t : ℕ) + 5)) * (Polynomial.X : Polynomial (ZMod 5)))).det ≠ 0 := by
  intro a b h g hg
  have key : ∀ a b : ZMod 5, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      a ^ 2 * a ^ 2 - (2 * a * b + 0) * (2 * b) = 0 →
      a ^ 2 * a ^ 2 - (2 * a * b + 1) * (2 * b) = 0 → False := by
    decide
  have hg' : g = X ^ 6 + C (2 * a) * X ^ 4 + C (2 * b) * X ^ 3 + C (a ^ 2) * X ^ 2 +
      C (2 * a * b) * X + C (b ^ 2) := by
    rw [hg]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  have k1 : g.coeff 1 = 2 * a * b := by
    rw [hg']
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C]
    norm_num
  have k2 : g.coeff 2 = a ^ 2 := by
    rw [hg']
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C]
    norm_num
  have k3 : g.coeff 3 = 2 * b := by
    rw [hg']
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C]
    norm_num
  have k6 : g.coeff 6 = 1 := by
    rw [hg']
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C]
    norm_num
  have k7 : g.coeff 7 = 0 := by
    rw [hg']
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C]
    norm_num
  have k8 : g.coeff 8 = 0 := by
    rw [hg']
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C]
    norm_num
  rw [Matrix.det_fin_two]
  simp [Matrix.of_apply, k1, k2, k3, k6, k7, k8]
  intro hz
  have e0 := congrArg (Polynomial.eval 0) hz
  have e1 := congrArg (Polynomial.eval 1) hz
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_zero] at e0 e1
  exact key a b h (by linear_combination e0) (by linear_combination e1)

end MPP.Solutions.Bsd440
