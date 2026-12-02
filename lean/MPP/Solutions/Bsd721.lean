import Mathlib

namespace MPP.Solutions.Bsd721

open WeierstrassCurve Polynomial

theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic],
    (2 : K) ≠ 0 → 4 ≤ Nat.card {P : W.toAffine.Point // (2 : ℤ) • P = 0} := by
  intro K _ _ _ W _ h2
  -- two-torsion of an affine point forces 2y + a₁x + a₃ = 0 (as in bsd-627)
  have key : ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
      (2 : ℤ) • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = 0 →
      2 * y + W.a₁ * x + W.a₃ = 0 := by
    intro x y h hP
    rw [two_zsmul] at hP
    have hneg := eq_neg_of_add_eq_zero_left hP
    rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq] at hneg
    have hy := hneg.2
    unfold WeierstrassCurve.Affine.negY at hy
    linear_combination hy
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  -- the cubic whose roots are the x-coordinates of the affine two-torsion points
  set c : K[X] := C 4 * X ^ 3 + C (W.a₁ ^ 2 + 4 * W.a₂) * X ^ 2 + C (4 * W.a₄ + 2 * W.a₁ * W.a₃) * X +
    C (W.a₃ ^ 2 + 4 * W.a₆) with hcdef
  have hcd : c.natDegree = 3 := by
    rw [hcdef]
    compute_degree!
  have hc : c ≠ 0 := by
    intro h0
    rw [h0] at hcd
    simp at hcd
  have hcx_eval : ∀ x : K, c.eval x = 4 * x ^ 3 + (W.a₁ ^ 2 + 4 * W.a₂) * x ^ 2 +
      (4 * W.a₄ + 2 * W.a₁ * W.a₃) * x + (W.a₃ ^ 2 + 4 * W.a₆) := by
    intro x
    rw [hcdef]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
  have hcd' : ∀ x : K, (derivative c).eval x =
      12 * x ^ 2 + 2 * (W.a₁ ^ 2 + 4 * W.a₂) * x + (4 * W.a₄ + 2 * W.a₁ * W.a₃) := by
    intro x
    rw [hcdef]
    simp only [derivative_add, derivative_mul, derivative_pow, derivative_X, derivative_C, eval_add,
      eval_mul, eval_pow, eval_X, eval_C, eval_ofNat, eval_natCast, eval_zero, eval_one]
    ring
  -- the y-coordinate of the two-torsion point over x
  set Y : K → K := fun x => -(W.a₁ * x + W.a₃) * (2 : K)⁻¹ with hYdef
  have hY : ∀ x : K, 2 * Y x + W.a₁ * x + W.a₃ = 0 := by
    intro x
    simp only [hYdef]
    linear_combination (-(W.a₁ * x + W.a₃)) * mul_inv_cancel₀ h2
  clear_value Y
  have hcurve : ∀ x : K, c.eval x = 0 → W.toAffine.Equation x (Y x) := by
    intro x hx
    rw [hcx_eval] at hx
    have hE4 : (4 : K) * (Y x ^ 2 + W.a₁ * x * Y x + W.a₃ * Y x - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = 0 := by
      linear_combination (2 * Y x + W.a₁ * x + W.a₃) * hY x - hx
    have hE := (mul_eq_zero.mp hE4).resolve_left h4
    exact (WeierstrassCurve.Affine.equation_iff _ _).mpr (by linear_combination hE)
  have hns : ∀ x : K, c.eval x = 0 → W.toAffine.Nonsingular x (Y x) := fun x hx =>
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (hcurve x hx)
  -- the roots of c are simple: a double root would make the affine point singular
  have hsimple : ∀ x : K, c.eval x = 0 → (derivative c).eval x ≠ 0 := by
    intro x hx hd
    have hd' : 12 * x ^ 2 + 2 * (W.a₁ ^ 2 + 4 * W.a₂) * x + (4 * W.a₄ + 2 * W.a₁ * W.a₃) = 0 := by
      rw [← hcd' x]
      exact hd
    have hn := (WeierstrassCurve.Affine.nonsingular_iff' _ _).mp (hns x hx)
    rcases hn.2 with hn2 | hn2
    · have hn2' : W.a₁ * Y x - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ≠ 0 := hn2
      have h4G : (4 : K) * (W.a₁ * Y x - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) = 0 := by
        linear_combination (2 * W.a₁) * hY x - hd'
      exact hn2' ((mul_eq_zero.mp h4G).resolve_left h4)
    · exact hn2 (hY x)
  have hnodup : c.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    rw [count_roots]
    by_contra hgt
    push_neg at hgt
    have hroot := (one_lt_rootMultiplicity_iff_isRoot hc).mp hgt
    exact hsimple a hroot.1 hroot.2
  set R : Finset K := c.roots.toFinset with hRdef
  have hRcard : R.card = 3 := by
    rw [hRdef, Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_roots_eq_natDegree, hcd]
  have hRmem : ∀ x ∈ R, c.eval x = 0 := by
    intro x hx
    rw [hRdef, Multiset.mem_toFinset, mem_roots hc] at hx
    exact hx
  have hmemR : ∀ x : K, c.eval x = 0 → x ∈ R := by
    intro x hx
    rw [hRdef, Multiset.mem_toFinset, mem_roots hc]
    exact hx
  have hxroot : ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
      (2 : ℤ) • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = 0 → c.eval x = 0 := by
    intro x y h hP
    have h2y := key x y h hP
    rw [hcx_eval]
    have hE : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      (WeierstrassCurve.Affine.equation_iff x y).mp h.1
    linear_combination (2 * y + W.a₁ * x + W.a₃) * h2y - 4 * hE
  -- injection of the two-torsion points into Option R (the x-coordinate)
  let φ : {P : W.toAffine.Point // (2 : ℤ) • P = 0} → Option R := fun P =>
    match P with
    | ⟨WeierstrassCurve.Affine.Point.zero, _⟩ => none
    | ⟨@WeierstrassCurve.Affine.Point.some _ _ _ x y h, hP⟩ => some ⟨x, hmemR x (hxroot x y h hP)⟩
  have hφ : Function.Injective φ := by
    rintro ⟨P, hP⟩ ⟨Q, hQ⟩ hPQ
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | @some x y h => exact absurd hPQ (by simp [φ])
    | @some x y h =>
      cases Q with
      | zero => exact absurd hPQ (by simp [φ])
      | @some x' y' h' =>
        have hx : x = x' := by
          simp only [φ, Option.some.injEq, Subtype.mk.injEq] at hPQ
          exact hPQ
        subst hx
        have hyy : y = y' := mul_left_cancel₀ h2 (by linear_combination key x y h hP - key x y' h' hQ)
        subst hyy
        rfl
  haveI : Finite {P : W.toAffine.Point // (2 : ℤ) • P = 0} := Finite.of_injective φ hφ
  -- the other direction: Option R into the two-torsion points
  let g : Option R → {P : W.toAffine.Point // (2 : ℤ) • P = 0} := fun o =>
    match o with
    | none => ⟨0, zsmul_zero _⟩
    | some r => ⟨WeierstrassCurve.Affine.Point.some r.1 (Y r.1) (hns r.1 (hRmem r.1 r.2)), by
        rw [two_zsmul]
        exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by unfold WeierstrassCurve.Affine.negY; linear_combination hY r.1)⟩
  have hginj : Function.Injective g := by
    rintro (_ | ⟨r, hr⟩) (_ | ⟨s, hs⟩) hgs
    · rfl
    · exact (WeierstrassCurve.Affine.Point.some_ne_zero _ (congrArg Subtype.val hgs).symm).elim
    · exact (WeierstrassCurve.Affine.Point.some_ne_zero _ (congrArg Subtype.val hgs)).elim
    · have := congrArg Subtype.val hgs
      simp only [g, WeierstrassCurve.Affine.Point.some.injEq] at this
      obtain ⟨rfl, _⟩ := this
      rfl
  have hcardOpt : Nat.card (Option R) = 4 := by
    rw [Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_coe, hRcard]
  have hle := Nat.card_le_card_of_injective g hginj
  omega

end MPP.Solutions.Bsd721
