import Mathlib

namespace MPP.Solutions.Bsd392

theorem main : ∀ (t : ℚ) (S : Finset ℕ), t ≠ 0 →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ S → Even (padicValRat ℓ t)) →
    ∃ c : ℚ, c.num ∣ ∏ ℓ ∈ S, (ℓ : ℤ) ∧ (c.den : ℤ) ∣ ∏ ℓ ∈ S, (ℓ : ℤ) ∧ ∃ w : ℚ, t = c * w ^ 2 := by
  intro t S ht hev
  have hnum : t.num ≠ 0 := Rat.num_ne_zero.mpr ht
  have hden : t.den ≠ 0 := t.den_nz
  obtain ⟨a, b, hab, hsq⟩ := Nat.sq_mul_squarefree (t.num * t.den).natAbs
  have hn0 : t.num * t.den ≠ 0 := mul_ne_zero hnum (by exact_mod_cast hden)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hsq.ne_zero rfl
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hn0
    have : (t.num * t.den).natAbs = 0 := by simpa using hab.symm
    exact Int.natAbs_eq_zero.mp this
  have hnabs : (t.num * t.den).natAbs = t.num.natAbs * t.den := by
    rw [Int.natAbs_mul]
    simp
  have hsub : a.primeFactors ⊆ S := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_contra hpS
    have hE := hev p hpp hpS
    have hpd : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    haveI := Fact.mk hpp
    have hapos : 0 < a.factorization p := hpp.factorization_pos_of_dvd ha0 hpd
    have ha1 : a.factorization p = 1 :=
      le_antisymm (hsq.natFactorization_le_one p) hapos
    have hvab : padicValNat p a = 1 := by
      rw [← Nat.factorization_def a hpp]
      exact ha1
    have hvn : padicValNat p (t.num * t.den).natAbs = 2 * padicValNat p b + 1 := by
      rw [← hab, padicValNat.mul (pow_ne_zero 2 hb0) ha0, padicValNat.pow b 2, hvab]
    have hvn2 : padicValNat p (t.num * t.den).natAbs
        = padicValNat p t.num.natAbs + padicValNat p t.den := by
      rw [hnabs, padicValNat.mul (Int.natAbs_ne_zero.mpr hnum) hden]
    have hvt : padicValRat p t
        = (padicValNat p t.num.natAbs : ℤ) - (padicValNat p t.den : ℤ) := by
      conv_lhs => rw [← Rat.num_div_den t]
      rw [padicValRat.div (by exact_mod_cast hnum) (by exact_mod_cast hden),
        padicValRat.of_int, padicValRat.of_nat]
      simp [padicValInt]
    obtain ⟨k, hk⟩ := hE
    rw [hvt] at hk
    omega
  have hdivN : a ∣ ∏ ℓ ∈ S, ℓ := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hdivZ : (a : ℤ) ∣ ∏ ℓ ∈ S, (ℓ : ℤ) := by
    have := Int.natCast_dvd_natCast.mpr hdivN
    push_cast at this
    exact this
  have hsgnDvd : Int.sign (t.num * t.den) * (a : ℤ) ∣ ∏ ℓ ∈ S, (ℓ : ℤ) := by
    rcases lt_or_gt_of_ne hn0 with h | h
    · rw [Int.sign_eq_neg_one_of_neg h]
      simpa using hdivZ
    · rw [Int.sign_eq_one_of_pos h]
      simpa using hdivZ
  have hz : Int.sign (t.num * t.den) * ((b ^ 2 * a : ℕ) : ℤ) = t.num * t.den := by
    rw [hab]
    exact Int.sign_mul_natAbs _
  have hq : (Int.sign (t.num * t.den) : ℚ) * (a : ℚ) * (b : ℚ) ^ 2
      = (t.num : ℚ) * (t.den : ℚ) := by
    have h' := congrArg (fun z : ℤ => (z : ℚ)) hz
    push_cast at h'
    linear_combination h'
  have hD : (t.den : ℚ) ≠ 0 := by exact_mod_cast hden
  have hmul : t * (t.den : ℚ) = (t.num : ℚ) := Rat.mul_den_eq_num t
  refine ⟨((Int.sign (t.num * t.den) * (a : ℤ) : ℤ) : ℚ), ?_, ?_, (b : ℚ) / (t.den : ℚ), ?_⟩
  · rw [Rat.num_intCast]
    exact hsgnDvd
  · rw [Rat.den_intCast]
    exact one_dvd _
  · push_cast
    rw [div_pow]
    field_simp
    linear_combination (t.den : ℚ) * hmul - hq

end MPP.Solutions.Bsd392
