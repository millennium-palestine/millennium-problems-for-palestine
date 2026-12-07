import Mathlib
import MPP.Solutions.Bsd024a

namespace MPP.Solutions.Bsd024b

theorem main : ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic], p ≤ 3 →
    |((Nat.card W.toAffine.Point : ℕ) : ℝ) - ((p : ℝ) + 1)| ≤ 2 * Real.sqrt (p : ℝ) := by
  intro p _ W _ hp3
  -- the point type is finite: it injects into the affine points with zero adjoined
  have hfin : Finite W.toAffine.Point := by
    let f : W.toAffine.Point → Option (ZMod p × ZMod p) := fun P =>
      match P with
      | WeierstrassCurve.Affine.Point.zero => none
      | WeierstrassCurve.Affine.Point.some x y _ => some (x, y)
    refine Finite.of_injective f ?_
    intro P Q hPQ
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x y h => simp [f] at hPQ
    | some x y h =>
      cases Q with
      | zero => simp [f] at hPQ
      | some x' y' h' =>
        simp only [f, Option.some.injEq, Prod.mk.injEq] at hPQ
        obtain ⟨rfl, rfl⟩ := hPQ
        rfl
  haveI : Nonempty W.toAffine.Point := ⟨WeierstrassCurve.Affine.Point.zero⟩
  have hpos : 1 ≤ Nat.card W.toAffine.Point := Nat.card_pos
  have hup : Nat.card W.toAffine.Point ≤ 2 * p + 1 := MPP.Solutions.Bsd024a.main p W
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcases : p = 2 ∨ p = 3 := by omega
  rcases hcases with rfl | rfl
  · have hle : Nat.card W.toAffine.Point ≤ 5 := by omega
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hs0 := Real.sqrt_nonneg (2 : ℝ)
    have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith
    have hn1 : (1 : ℝ) ≤ (Nat.card W.toAffine.Point : ℝ) := by exact_mod_cast hpos
    have hn2 : (Nat.card W.toAffine.Point : ℝ) ≤ 5 := by exact_mod_cast hle
    push_cast
    rw [abs_le]
    constructor <;> nlinarith
  · have hle : Nat.card W.toAffine.Point ≤ 7 := by omega
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hs0 := Real.sqrt_nonneg (3 : ℝ)
    have hs1 : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by nlinarith
    have hn1 : (1 : ℝ) ≤ (Nat.card W.toAffine.Point : ℝ) := by exact_mod_cast hpos
    have hn2 : (Nat.card W.toAffine.Point : ℝ) ≤ 7 := by exact_mod_cast hle
    push_cast
    rw [abs_le]
    constructor <;> nlinarith

end MPP.Solutions.Bsd024b
