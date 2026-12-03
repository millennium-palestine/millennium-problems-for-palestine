import Mathlib

namespace MPP.Solutions.Bsd391

theorem curve_rel (E : WeierstrassCurve ℚ) (e1 e2 e3 x y : ℚ)
    (h : E.toAffine.Nonsingular x y)
    (ha1 : E.a₁ = 0) (ha3 : E.a₃ = 0) (ha2 : E.a₂ = -(e1 + e2 + e3))
    (ha4 : E.a₄ = e1 * e2 + e1 * e3 + e2 * e3) (ha6 : E.a₆ = -(e1 * e2 * e3)) :
    y ^ 2 = (x - e1) * (x - e2) * (x - e3) := by
  have hE := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at hE
  have ha1' : E.toAffine.a₁ = 0 := ha1
  have ha3' : E.toAffine.a₃ = 0 := ha3
  have ha2' : E.toAffine.a₂ = -(e1 + e2 + e3) := ha2
  have ha4' : E.toAffine.a₄ = e1 * e2 + e1 * e3 + e2 * e3 := ha4
  have ha6' : E.toAffine.a₆ = -(e1 * e2 * e3) := ha6
  rw [ha1', ha3', ha2', ha4', ha6'] at hE
  linear_combination hE

theorem val_nonneg {ℓ : ℕ} [Fact ℓ.Prime] (q : ℚ) (hd : ¬ ℓ ∣ q.den) :
    0 ≤ padicValRat ℓ q := by
  have h2 : padicValNat ℓ q.den = 0 := padicValNat.eq_zero_of_not_dvd hd
  unfold padicValRat
  rw [h2]
  omega

theorem val_zero {ℓ : ℕ} [Fact ℓ.Prime] (q : ℚ) (hn : ¬ ℓ ∣ q.num.natAbs) (hd : ¬ ℓ ∣ q.den) :
    padicValRat ℓ q = 0 := by
  have h1 : padicValInt ℓ q.num = 0 := by
    unfold padicValInt
    exact padicValNat.eq_zero_of_not_dvd hn
  have h2 : padicValNat ℓ q.den = 0 := padicValNat.eq_zero_of_not_dvd hd
  unfold padicValRat
  rw [h1, h2]
  simp

theorem val_sub_of_lt {ℓ : ℕ} [Fact ℓ.Prime] (x e : ℚ) (hx : x ≠ 0)
    (hlt : padicValRat ℓ x < padicValRat ℓ e) :
    padicValRat ℓ (x - e) = padicValRat ℓ x := by
  by_cases he0 : e = 0
  · simp [he0]
  · have hxe : x - e ≠ 0 := by
      intro h0
      have : x = e := by linarith
      rw [this] at hlt
      exact lt_irrefl _ hlt
    rw [sub_eq_add_neg, padicValRat.add_eq_of_lt (by rwa [← sub_eq_add_neg]) hx (neg_ne_zero.mpr he0)]
    rw [padicValRat.neg]
    exact hlt

theorem core {ℓ : ℕ} [Fact ℓ.Prime] (e1 e2 e3 x y : ℚ) (hy : y ≠ 0)
    (hcurve : y ^ 2 = (x - e1) * (x - e2) * (x - e3))
    (he1 : 0 ≤ padicValRat ℓ e1) (he2 : 0 ≤ padicValRat ℓ e2) (he3 : 0 ≤ padicValRat ℓ e3)
    (h12 : padicValRat ℓ (e1 - e2) = 0) (h13 : padicValRat ℓ (e1 - e3) = 0)
    (h23 : padicValRat ℓ (e2 - e3) = 0)
    (d12 : e1 - e2 ≠ 0) (d13 : e1 - e3 ≠ 0) (d23 : e2 - e3 ≠ 0) :
    Even (padicValRat ℓ (x - e1)) := by
  have hx1 : x - e1 ≠ 0 := by
    intro h0
    rw [h0] at hcurve
    simp at hcurve
    exact hy hcurve
  have hx2 : x - e2 ≠ 0 := by
    intro h0
    rw [h0] at hcurve
    simp at hcurve
    exact hy hcurve
  have hx3 : x - e3 ≠ 0 := by
    intro h0
    rw [h0] at hcurve
    simp at hcurve
    exact hy hcurve
  have hsum : 2 * padicValRat ℓ y
      = padicValRat ℓ (x - e1) + padicValRat ℓ (x - e2) + padicValRat ℓ (x - e3) := by
    have h := congrArg (padicValRat ℓ) hcurve
    rw [padicValRat.mul (mul_ne_zero hx1 hx2) hx3, padicValRat.mul hx1 hx2,
      padicValRat.pow (p := ℓ)] at h
    push_cast at h
    linarith
  by_cases hneg : padicValRat ℓ x < 0
  · have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, padicValRat.zero] at hneg
      exact lt_irrefl _ hneg
    have k1 := val_sub_of_lt (ℓ := ℓ) x e1 hx0 (by linarith)
    have k2 := val_sub_of_lt (ℓ := ℓ) x e2 hx0 (by linarith)
    have k3 := val_sub_of_lt (ℓ := ℓ) x e3 hx0 (by linarith)
    rw [k1, k2, k3] at hsum
    rw [k1, Int.even_iff]
    omega
  · push_neg at hneg
    have ge : ∀ e : ℚ, x - e ≠ 0 → 0 ≤ padicValRat ℓ e → 0 ≤ padicValRat ℓ (x - e) := by
      intro e hxe he
      have key := padicValRat.min_le_padicValRat_add (p := ℓ) (q := x) (r := -e)
        (by rw [← sub_eq_add_neg]; exact hxe)
      rw [padicValRat.neg, ← sub_eq_add_neg] at key
      exact le_trans (le_min hneg he) key
    have pair : ∀ e e' : ℚ, e - e' ≠ 0 → x - e ≠ 0 → x - e' ≠ 0 →
        0 ≤ padicValRat ℓ e → 0 ≤ padicValRat ℓ e' → padicValRat ℓ (e - e') = 0 →
        0 = padicValRat ℓ (x - e) ∨ 0 = padicValRat ℓ (x - e') := by
      intro e e' hne hxe hxe' he he' hv
      by_contra hc
      push_neg at hc
      have pa : 0 < padicValRat ℓ (x - e) := lt_of_le_of_ne (ge e hxe he) hc.1
      have pa' : 0 < padicValRat ℓ (x - e') := lt_of_le_of_ne (ge e' hxe' he') hc.2
      have key := padicValRat.min_le_padicValRat_add (p := ℓ) (q := x - e') (r := -(x - e))
        (by rw [show x - e' + -(x - e) = e - e' by ring]; exact hne)
      rw [padicValRat.neg, show x - e' + -(x - e) = e - e' by ring, hv] at key
      have := lt_min pa' pa
      omega
    have p12 := pair e1 e2 d12 hx1 hx2 he1 he2 h12
    have p13 := pair e1 e3 d13 hx1 hx3 he1 he3 h13
    have p23 := pair e2 e3 d23 hx2 hx3 he2 he3 h23
    have n1 := ge e1 hx1 he1
    have n2 := ge e2 hx2 he2
    have n3 := ge e3 hx3 he3
    rw [Int.even_iff]
    omega

theorem main393 : ∀ (E : WeierstrassCurve ℚ) (e1 e2 e3 : ℚ),
    e1 ≠ e2 → e1 ≠ e3 → e2 ≠ e3 →
    E.a₁ = 0 → E.a₃ = 0 → E.a₂ = -(e1 + e2 + e3) → E.a₄ = e1 * e2 + e1 * e3 + e2 * e3 →
    E.a₆ = -(e1 * e2 * e3) →
    ∃ N : ℕ, 0 < N ∧ ∀ (x y : ℚ) (h : E.toAffine.Nonsingular x y), x ≠ e1 →
      ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ N → Even (padicValRat ℓ (x - e1)) := by
  intro E e1 e2 e3 h12 h13 h23 ha1 ha3 ha2 ha4 ha6
  have d12 : e1 - e2 ≠ 0 := sub_ne_zero.mpr h12
  have d13 : e1 - e3 ≠ 0 := sub_ne_zero.mpr h13
  have d23 : e2 - e3 ≠ 0 := sub_ne_zero.mpr h23
  have n12 : (e1 - e2).num.natAbs ≠ 0 := by simpa using Rat.num_ne_zero.mpr d12
  have n13 : (e1 - e3).num.natAbs ≠ 0 := by simpa using Rat.num_ne_zero.mpr d13
  have n23 : (e2 - e3).num.natAbs ≠ 0 := by simpa using Rat.num_ne_zero.mpr d23
  refine ⟨(e1.den * e2.den * e3.den) * ((e1 - e2).num.natAbs * (e1 - e2).den)
    * ((e1 - e3).num.natAbs * (e1 - e3).den) * ((e2 - e3).num.natAbs * (e2 - e3).den), ?_, ?_⟩
  · apply Nat.pos_of_ne_zero
    simp [n12, n13, n23]
  · intro x y h hx ℓ hℓ hN
    haveI := Fact.mk hℓ
    have hd1 : ¬ ℓ ∣ e1.den := fun h' => hN (by simp [Nat.Prime.dvd_mul hℓ, h'])
    have hd2 : ¬ ℓ ∣ e2.den := fun h' => hN (by simp [Nat.Prime.dvd_mul hℓ, h'])
    have hd3 : ¬ ℓ ∣ e3.den := fun h' => hN (by simp [Nat.Prime.dvd_mul hℓ, h'])
    have hn12 : ¬ ℓ ∣ (e1 - e2).num.natAbs := fun h' => hN (by simp [Nat.Prime.dvd_mul hℓ, h'])
    have hn13 : ¬ ℓ ∣ (e1 - e3).num.natAbs := fun h' => hN (by simp [Nat.Prime.dvd_mul hℓ, h'])
    have hn23 : ¬ ℓ ∣ (e2 - e3).num.natAbs := fun h' => hN (by simp [Nat.Prime.dvd_mul hℓ, h'])
    have hdd12 : ¬ ℓ ∣ (e1 - e2).den := fun h' => hN (by simp [Nat.Prime.dvd_mul hℓ, h'])
    have hdd13 : ¬ ℓ ∣ (e1 - e3).den := fun h' => hN (by simp [Nat.Prime.dvd_mul hℓ, h'])
    have hdd23 : ¬ ℓ ∣ (e2 - e3).den := fun h' => hN (by simp [Nat.Prime.dvd_mul hℓ, h'])
    have he1 : 0 ≤ padicValRat ℓ e1 := val_nonneg e1 hd1
    have he2 : 0 ≤ padicValRat ℓ e2 := val_nonneg e2 hd2
    have he3 : 0 ≤ padicValRat ℓ e3 := val_nonneg e3 hd3
    have h12v : padicValRat ℓ (e1 - e2) = 0 := val_zero _ hn12 hdd12
    have h13v : padicValRat ℓ (e1 - e3) = 0 := val_zero _ hn13 hdd13
    have h23v : padicValRat ℓ (e2 - e3) = 0 := val_zero _ hn23 hdd23
    have hc := curve_rel E e1 e2 e3 x y h ha1 ha3 ha2 ha4 ha6
    by_cases hy : y = 0
    · rw [hy] at hc
      have h0 : (x - e1) * (x - e2) * (x - e3) = 0 := by
        rw [← hc]
        ring
      rcases mul_eq_zero.mp h0 with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd (sub_eq_zero.mp h'') hx
        · have hh : x - e1 = -(e1 - e2) := by linarith
          rw [hh, padicValRat.neg, h12v]
          exact ⟨0, rfl⟩
      · have hh : x - e1 = -(e1 - e3) := by linarith
        rw [hh, padicValRat.neg, h13v]
        exact ⟨0, rfl⟩
    · exact core (ℓ := ℓ) e1 e2 e3 x y hy hc he1 he2 he3 h12v h13v h23v d12 d13 d23



theorem main392 : ∀ (t : ℚ) (S : Finset ℕ), t ≠ 0 →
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


theorem main : ∀ (E : WeierstrassCurve ℚ) (e1 e2 e3 : ℚ),
    e1 ≠ e2 → e1 ≠ e3 → e2 ≠ e3 →
    E.a₁ = 0 → E.a₃ = 0 → E.a₂ = -(e1 + e2 + e3) → E.a₄ = e1 * e2 + e1 * e3 + e2 * e3 →
    E.a₆ = -(e1 * e2 * e3) →
    ∃ T : Finset ℚ, ∀ (x y : ℚ) (h : E.toAffine.Nonsingular x y), x ≠ e1 →
      ∃ c ∈ T, ∃ w : ℚ, x - e1 = c * w ^ 2 := by
  intro E e1 e2 e3 h12 h13 h23 ha1 ha3 ha2 ha4 ha6
  obtain ⟨N, hN0, hval⟩ := main393 E e1 e2 e3 h12 h13 h23 ha1 ha3 ha2 ha4 ha6
  refine ⟨((((∏ ℓ ∈ N.primeFactors, ℓ)).divisors ×ˢ ((∏ ℓ ∈ N.primeFactors, ℓ)).divisors).image
      (fun p : ℕ × ℕ => (p.1 : ℚ) / p.2)) ∪
    ((((∏ ℓ ∈ N.primeFactors, ℓ)).divisors ×ˢ ((∏ ℓ ∈ N.primeFactors, ℓ)).divisors).image
      (fun p : ℕ × ℕ => -((p.1 : ℚ) / p.2))), ?_⟩
  intro x y h hx
  have hPne : (∏ ℓ ∈ N.primeFactors, ℓ) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro ℓ hℓ
    exact (Nat.prime_of_mem_primeFactors hℓ).ne_zero
  have hev : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ N.primeFactors → Even (padicValRat ℓ (x - e1)) := by
    intro ℓ hℓ hnot
    apply hval x y h hx ℓ hℓ
    intro hdvd
    exact hnot (Nat.mem_primeFactors.mpr ⟨hℓ, hdvd, hN0.ne'⟩)
  obtain ⟨c, hc1, hc2, w, hw⟩ := main392 (x - e1) N.primeFactors (sub_ne_zero.mpr hx) hev
  refine ⟨c, ?_, w, hw⟩
  have hcn : c.num.natAbs ∣ ∏ ℓ ∈ N.primeFactors, ℓ := by
    have h1 : c.num ∣ ((∏ ℓ ∈ N.primeFactors, ℓ : ℕ) : ℤ) := by
      push_cast
      exact hc1
    exact Int.natAbs_dvd_natAbs.mpr h1
  have hcd : c.den ∣ ∏ ℓ ∈ N.primeFactors, ℓ := by
    have h1 : (c.den : ℤ) ∣ ((∏ ℓ ∈ N.primeFactors, ℓ : ℕ) : ℤ) := by
      push_cast
      exact hc2
    exact Int.natCast_dvd_natCast.mp h1
  have hcdiv : c = (c.num : ℚ) / (c.den : ℚ) := (Rat.num_div_den c).symm
  have hq : ((c.num : ℤ) : ℚ) = ((c.num.natAbs : ℕ) : ℚ) ∨ ((c.num : ℤ) : ℚ) = -((c.num.natAbs : ℕ) : ℚ) := by
    rcases Int.natAbs_eq c.num with hpos | hneg
    · left
      have h := congrArg (fun z : ℤ => (z : ℚ)) hpos
      simpa using h
    · right
      have h := congrArg (fun z : ℤ => (z : ℚ)) hneg
      simpa using h
  rcases hq with hq | hq
  · apply Finset.mem_union_left
    rw [Finset.mem_image]
    refine ⟨(c.num.natAbs, c.den), ?_, ?_⟩
    · rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
      exact ⟨⟨hcn, hPne⟩, ⟨hcd, hPne⟩⟩
    · show ((c.num.natAbs : ℕ) : ℚ) / ((c.den : ℕ) : ℚ) = c
      conv_rhs => rw [hcdiv]
      rw [hq]
  · apply Finset.mem_union_right
    rw [Finset.mem_image]
    refine ⟨(c.num.natAbs, c.den), ?_, ?_⟩
    · rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
      exact ⟨⟨hcn, hPne⟩, ⟨hcd, hPne⟩⟩
    · show -(((c.num.natAbs : ℕ) : ℚ) / ((c.den : ℕ) : ℚ)) = c
      conv_rhs => rw [hcdiv]
      rw [hq, neg_div]

end MPP.Solutions.Bsd391
