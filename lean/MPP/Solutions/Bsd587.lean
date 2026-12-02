import Mathlib

namespace MPP.Solutions.Bsd587

open WeierstrassCurve

theorem main : ∀ (K : Type) [Field K] (W : WeierstrassCurve K) [W.IsElliptic] (r : K),
    r ^ 4 - W.b₄ * r ^ 2 - 2 * W.b₆ * r - W.b₈ = 0 →
    4 * r ^ 3 + W.b₂ * r ^ 2 + 2 * W.b₄ * r + W.b₆ = 0 → False := by
  intro K _ W _ r hN hP
  have hD : W.Δ ^ 2 = 0 := by
    unfold WeierstrassCurve.Δ
    linear_combination
      (2*W.b₂^4*W.b₆*r - W.b₂^4*W.b₈ - 2*W.b₂^3*W.b₄^2*r + 5*W.b₂^3*W.b₄*W.b₆ + 8*W.b₂^3*W.b₆*r^2 - 4*W.b₂^2*W.b₄^3 - 8*W.b₂^2*W.b₄^2*r^2 - 80*W.b₂^2*W.b₄*W.b₆*r + 48*W.b₂^2*W.b₄*W.b₈ + W.b₂^2*W.b₆^2 + 16*W.b₂^2*W.b₈*r^2 + 72*W.b₂*W.b₄^3*r - 204*W.b₂*W.b₄^2*W.b₆ - 336*W.b₂*W.b₄*W.b₆*r^2 + 32*W.b₂*W.b₄*W.b₈*r + 360*W.b₂*W.b₆^2*r - 176*W.b₂*W.b₆*W.b₈ + 144*W.b₄^4 + 288*W.b₄^3*r^2 - 144*W.b₄^2*W.b₆*r - 384*W.b₄^2*W.b₈ + 864*W.b₄*W.b₆^2 - 384*W.b₄*W.b₈*r^2 + 1296*W.b₆^2*r^2 - 576*W.b₆*W.b₈*r + 256*W.b₈^2) * hN
      + (2*W.b₂^3*W.b₄*W.b₆*r - W.b₂^3*W.b₄*W.b₈ + 4*W.b₂^3*W.b₆^2 - 2*W.b₂^3*W.b₆*r^3 + W.b₂^3*W.b₈*r^2 - 2*W.b₂^2*W.b₄^3*r - 3*W.b₂^2*W.b₄^2*W.b₆ + 2*W.b₂^2*W.b₄^2*r^3 - W.b₂^2*W.b₄*W.b₆*r^2 + 2*W.b₂^2*W.b₄*W.b₈*r + 2*W.b₂^2*W.b₆^2*r + 7*W.b₂^2*W.b₆*W.b₈ - 4*W.b₂^2*W.b₈*r^3 - 84*W.b₂*W.b₄^2*W.b₆*r + 36*W.b₂*W.b₄^2*W.b₈ - 162*W.b₂*W.b₄*W.b₆^2 + 84*W.b₂*W.b₄*W.b₆*r^3 - 32*W.b₂*W.b₄*W.b₈*r^2 - 9*W.b₂*W.b₆^2*r^2 + 8*W.b₂*W.b₆*W.b₈*r + 16*W.b₂*W.b₈^2 + 72*W.b₄^4*r + 108*W.b₄^3*W.b₆ - 72*W.b₄^3*r^3 + 36*W.b₄^2*W.b₆*r^2 - 48*W.b₄^2*W.b₈*r + 270*W.b₄*W.b₆^2*r - 432*W.b₄*W.b₆*W.b₈ + 96*W.b₄*W.b₈*r^3 + 729*W.b₆^3 - 324*W.b₆^2*r^3 + 144*W.b₆*W.b₈*r^2 - 64*W.b₈^2*r) * hP
      - (-12*W.b₂^2*W.b₄*W.b₈ - 4*W.b₂^2*W.b₆^2 + 80*W.b₂*W.b₄^2*W.b₆ + 32*W.b₂*W.b₆*W.b₈ - 64*W.b₄^4 + 112*W.b₄^2*W.b₈ - 324*W.b₄*W.b₆^2 - 64*W.b₈^2) * W.b_relation
  have hu := W.isUnit_Δ
  have hz : W.Δ = 0 := pow_eq_zero_iff two_ne_zero |>.mp hD
  exact (isUnit_iff_ne_zero.mp hu) hz

end MPP.Solutions.Bsd587
