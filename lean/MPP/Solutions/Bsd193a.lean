import Mathlib

namespace MPP.Solutions.Bsd193a

theorem main : ∀ (A : Type) [AddCommGroup A] (m n : ℤ), IsCoprime m n →
    Nat.card {P : A // (m * n) • P = 0} = Nat.card {P : A // m • P = 0} * Nat.card {P : A // n • P = 0} := by
  intro A _ m n hmn
  obtain ⟨a, b, hab⟩ := hmn
  let f : {P : A // m • P = 0} × {P : A // n • P = 0} → {P : A // (m * n) • P = 0} :=
    fun pq => ⟨pq.1.1 + pq.2.1, by
      have h1 : (m * n) • pq.1.1 = 0 := by rw [mul_comm, mul_smul, pq.1.2, smul_zero]
      have h2 : (m * n) • pq.2.1 = 0 := by rw [mul_smul, pq.2.2, smul_zero]
      rw [smul_add, h1, h2, add_zero]⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩ ⟨⟨P', hP'⟩, ⟨Q', hQ'⟩⟩ h
    have h' : P + Q = P' + Q' := congrArg Subtype.val h
    have hT : P - P' = Q' - Q := by rw [sub_eq_sub_iff_add_eq_add, h', add_comm]
    have hmT : m • (P - P') = 0 := by rw [smul_sub, hP, hP', sub_zero]
    have hnT : n • (P - P') = 0 := by rw [hT, smul_sub, hQ', hQ, sub_zero]
    have hT0 : P - P' = 0 := by
      calc P - P' = (a * m + b * n) • (P - P') := by rw [hab, one_smul]
        _ = a • (m • (P - P')) + b • (n • (P - P')) := by rw [add_smul, mul_smul, mul_smul]
        _ = 0 := by rw [hmT, hnT, smul_zero, smul_zero, add_zero]
    have hPP : P = P' := sub_eq_zero.mp hT0
    have hQQ : Q = Q' := (sub_eq_zero.mp (hT.symm.trans hT0)).symm
    subst hPP
    subst hQQ
    rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨R, hR⟩
    have h1 : m • ((b * n) • R) = 0 := by
      rw [← mul_smul, show m * (b * n) = b * (m * n) by ring, mul_smul, hR, smul_zero]
    have h2 : n • ((a * m) • R) = 0 := by
      rw [← mul_smul, show n * (a * m) = a * (m * n) by ring, mul_smul, hR, smul_zero]
    refine ⟨(⟨(b * n) • R, h1⟩, ⟨(a * m) • R, h2⟩), ?_⟩
    apply Subtype.ext
    show (b * n) • R + (a * m) • R = R
    rw [← add_smul, show b * n + a * m = 1 by linarith, one_smul]
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm

end MPP.Solutions.Bsd193a
