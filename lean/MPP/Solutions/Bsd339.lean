import Mathlib

namespace MPP.Solutions.Bsd339

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem fin13_det : ∀ a b : ZMod 13, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∃ y : ZMod 13,
    Matrix.det !![    (a ^ 6 + 60 * a ^ 3 * b ^ 2 + 15 * b ^ 4) + (0) * y, (6 * a ^ 5 * b + 60 * a ^ 2 * b ^ 3) + (1) * y, (15 * a ^ 4 * b ^ 2 + 30 * a * b ^ 4) + (0) * y, (20 * a ^ 3 * b ^ 3 + 6 * b ^ 5) + (6 * a) * y, (15 * a ^ 2 * b ^ 4) + (6 * b) * y, (6 * a * b ^ 5) + (15 * a ^ 2) * y;
    (30 * a ^ 4 * b + 60 * a * b ^ 3) + (0) * y, (a ^ 6 + 60 * a ^ 3 * b ^ 2 + 15 * b ^ 4) + (0) * y, (6 * a ^ 5 * b + 60 * a ^ 2 * b ^ 3) + (1) * y, (15 * a ^ 4 * b ^ 2 + 30 * a * b ^ 4) + (0) * y, (20 * a ^ 3 * b ^ 3 + 6 * b ^ 5) + (6 * a) * y, (15 * a ^ 2 * b ^ 4) + (6 * b) * y;
    (6 * a ^ 5 + 90 * a ^ 2 * b ^ 2) + (0) * y, (30 * a ^ 4 * b + 60 * a * b ^ 3) + (0) * y, (a ^ 6 + 60 * a ^ 3 * b ^ 2 + 15 * b ^ 4) + (0) * y, (6 * a ^ 5 * b + 60 * a ^ 2 * b ^ 3) + (1) * y, (15 * a ^ 4 * b ^ 2 + 30 * a * b ^ 4) + (0) * y, (20 * a ^ 3 * b ^ 3 + 6 * b ^ 5) + (6 * a) * y;
    (60 * a ^ 3 * b + 20 * b ^ 3) + (0) * y, (6 * a ^ 5 + 90 * a ^ 2 * b ^ 2) + (0) * y, (30 * a ^ 4 * b + 60 * a * b ^ 3) + (0) * y, (a ^ 6 + 60 * a ^ 3 * b ^ 2 + 15 * b ^ 4) + (0) * y, (6 * a ^ 5 * b + 60 * a ^ 2 * b ^ 3) + (1) * y, (15 * a ^ 4 * b ^ 2 + 30 * a * b ^ 4) + (0) * y;
    (15 * a ^ 4 + 60 * a * b ^ 2) + (0) * y, (60 * a ^ 3 * b + 20 * b ^ 3) + (0) * y, (6 * a ^ 5 + 90 * a ^ 2 * b ^ 2) + (0) * y, (30 * a ^ 4 * b + 60 * a * b ^ 3) + (0) * y, (a ^ 6 + 60 * a ^ 3 * b ^ 2 + 15 * b ^ 4) + (0) * y, (6 * a ^ 5 * b + 60 * a ^ 2 * b ^ 3) + (1) * y;
    (60 * a ^ 2 * b) + (0) * y, (15 * a ^ 4 + 60 * a * b ^ 2) + (0) * y, (60 * a ^ 3 * b + 20 * b ^ 3) + (0) * y, (6 * a ^ 5 + 90 * a ^ 2 * b ^ 2) + (0) * y, (30 * a ^ 4 * b + 60 * a * b ^ 3) + (0) * y, (a ^ 6 + 60 * a ^ 3 * b ^ 2 + 15 * b ^ 4) + (0) * y] ≠ 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem main : ∀ (a b : ZMod 13), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    ∀ g : Polynomial (ZMod 13),
      g = (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) ^ ((13 - 1) / 2) →
      (Matrix.of (fun (i t : Fin ((13 - 1) / 2)) =>
        Polynomial.C (g.coeff ((13 - 1) / 2 + (i : ℕ) - (t : ℕ))) +
          Polynomial.C (g.coeff ((13 - 1) / 2 + (i : ℕ) - (t : ℕ) + 13)) * (Polynomial.X : Polynomial (ZMod 13)))).det ≠ 0 := by
  intro a b h g hg
  have hg' : g = Polynomial.C (b ^ 6) * Polynomial.X ^ 0 +
      Polynomial.C (6 * a * b ^ 5) * Polynomial.X ^ 1 +
      Polynomial.C (15 * a ^ 2 * b ^ 4) * Polynomial.X ^ 2 +
      Polynomial.C (20 * a ^ 3 * b ^ 3 + 6 * b ^ 5) * Polynomial.X ^ 3 +
      Polynomial.C (15 * a ^ 4 * b ^ 2 + 30 * a * b ^ 4) * Polynomial.X ^ 4 +
      Polynomial.C (6 * a ^ 5 * b + 60 * a ^ 2 * b ^ 3) * Polynomial.X ^ 5 +
      Polynomial.C (a ^ 6 + 60 * a ^ 3 * b ^ 2 + 15 * b ^ 4) * Polynomial.X ^ 6 +
      Polynomial.C (30 * a ^ 4 * b + 60 * a * b ^ 3) * Polynomial.X ^ 7 +
      Polynomial.C (6 * a ^ 5 + 90 * a ^ 2 * b ^ 2) * Polynomial.X ^ 8 +
      Polynomial.C (60 * a ^ 3 * b + 20 * b ^ 3) * Polynomial.X ^ 9 +
      Polynomial.C (15 * a ^ 4 + 60 * a * b ^ 2) * Polynomial.X ^ 10 +
      Polynomial.C (60 * a ^ 2 * b) * Polynomial.X ^ 11 +
      Polynomial.C (20 * a ^ 3 + 15 * b ^ 2) * Polynomial.X ^ 12 +
      Polynomial.C (30 * a * b) * Polynomial.X ^ 13 +
      Polynomial.C (15 * a ^ 2) * Polynomial.X ^ 14 +
      Polynomial.C (6 * b) * Polynomial.X ^ 15 +
      Polynomial.C (6 * a) * Polynomial.X ^ 16 +
      Polynomial.C (1) * Polynomial.X ^ 18 := by
    rw [hg]
    norm_num
    simp only [map_add, map_mul, map_pow, map_ofNat, map_one]
    ring
  have hdeg : g.natDegree ≤ 18 := by
    have hK : (13 - 1) / 2 = 6 := by norm_num
    rw [hg, hK]
    have h3 : (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial (ZMod 13)).natDegree ≤ 3 := by
      compute_degree!
    have h6 := Polynomial.natDegree_pow_le (p := (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial (ZMod 13))) (n := 6)
    omega
  have hz : ∀ m : ℕ, 18 < m → g.coeff m = 0 := fun m hm =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have c1 : g.coeff 1 = 6 * a * b ^ 5 := by
    rw [hg']; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    norm_num
  have c2 : g.coeff 2 = 15 * a ^ 2 * b ^ 4 := by
    rw [hg']; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    norm_num
  have c3 : g.coeff 3 = 20 * a ^ 3 * b ^ 3 + 6 * b ^ 5 := by
    rw [hg']; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    norm_num
  have c4 : g.coeff 4 = 15 * a ^ 4 * b ^ 2 + 30 * a * b ^ 4 := by
    rw [hg']; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    norm_num
  have c5 : g.coeff 5 = 6 * a ^ 5 * b + 60 * a ^ 2 * b ^ 3 := by
    rw [hg']; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    norm_num
  have c6 : g.coeff 6 = a ^ 6 + 60 * a ^ 3 * b ^ 2 + 15 * b ^ 4 := by
    rw [hg']; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    norm_num
  have c7 : g.coeff 7 = 30 * a ^ 4 * b + 60 * a * b ^ 3 := by
    rw [hg']; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    norm_num
  have c8 : g.coeff 8 = 6 * a ^ 5 + 90 * a ^ 2 * b ^ 2 := by
    rw [hg']; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    norm_num
  have c9 : g.coeff 9 = 60 * a ^ 3 * b + 20 * b ^ 3 := by
    rw [hg']; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    norm_num
  have c10 : g.coeff 10 = 15 * a ^ 4 + 60 * a * b ^ 2 := by
    rw [hg']; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    norm_num
  have c11 : g.coeff 11 = 60 * a ^ 2 * b := by
    rw [hg']; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    norm_num
  have c14 : g.coeff 14 = 15 * a ^ 2 := by
    rw [hg']; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    norm_num
  have c15 : g.coeff 15 = 6 * b := by
    rw [hg']; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    norm_num
  have c16 : g.coeff 16 = 6 * a := by
    rw [hg']; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    norm_num
  have c17 : g.coeff 17 = 0 := by
    rw [hg']; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    norm_num
  have c18 : g.coeff 18 = 1 := by
    rw [hg']; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    norm_num
  obtain ⟨y0, hy0⟩ := fin13_det a b h
  intro hdet
  have hev := congrArg (Polynomial.eval y0) hdet
  rw [Polynomial.eval_zero] at hev
  have h2 := RingHom.map_det (Polynomial.evalRingHom y0) (Matrix.of fun (i t : Fin ((13 - 1) / 2)) =>
        Polynomial.C (g.coeff ((13 - 1) / 2 + (i : ℕ) - (t : ℕ))) +
          Polynomial.C (g.coeff ((13 - 1) / 2 + (i : ℕ) - (t : ℕ) + 13)) * (Polynomial.X : Polynomial (ZMod 13)))
  change Polynomial.eval y0 _ = _ at h2
  rw [h2] at hev
  apply hy0
  convert hev using 2
  ext i t
  fin_cases i <;> fin_cases t <;> simp [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c14, c15, c16, c17, c18, hz]

end MPP.Solutions.Bsd339
