import Mathlib

namespace MPP.Solutions.Bsd024a

theorem main : ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic],
    Nat.card W.toAffine.Point ≤ 2 * p + 1 := by
  intro p _ W _
  classical
  -- for a fixed x, at most two y satisfy the equation
  have hfiber : ∀ a : ZMod p,
      (Finset.univ.filter (fun y : ZMod p => W.toAffine.Equation a y)).card ≤ 2 := by
    intro a
    by_contra hcon
    push_neg at hcon
    obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp hcon
    have key : ∀ y : ZMod p, W.toAffine.Equation a y →
        y ^ 2 + (W.a₁ * a + W.a₃) * y = a ^ 3 + W.a₂ * a ^ 2 + W.a₄ * a + W.a₆ := by
      intro y hy
      simp only [WeierstrassCurve.Affine.equation_iff'] at hy
      linear_combination hy
    have hsum : ∀ s t : ZMod p, W.toAffine.Equation a s → W.toAffine.Equation a t → s ≠ t →
        s + t + (W.a₁ * a + W.a₃) = 0 := by
      intro s t hs ht hst
      have h : (t - s) * (s + t + (W.a₁ * a + W.a₃)) = 0 := by
        linear_combination key t ht - key s hs
      rcases mul_eq_zero.mp h with h | h
      · exact absurd (sub_eq_zero.mp h).symm hst
      · exact h
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hw' := (Finset.mem_filter.mp hw).2
    have h1 := hsum u v hu' hv' huv
    have h2 := hsum u w hu' hw' huw
    have h3 : v = w := by linear_combination h1 - h2
    exact hvw h3
  -- the affine solutions in the plane
  let S : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun q => W.toAffine.Equation q.1 q.2)
  have hS : S.card ≤ 2 * p := by
    have hmul := Finset.card_le_mul_card_image (f := Prod.fst) S 2 (fun a _ => by
      have hsub : (S.filter (fun q => q.1 = a)).card ≤
          (Finset.univ.filter (fun y : ZMod p => W.toAffine.Equation a y)).card := by
        apply Finset.card_le_card_of_injOn Prod.snd
        · intro q hq
          obtain ⟨hqS, hqa⟩ := Finset.mem_filter.mp hq
          have hEq := (Finset.mem_filter.mp hqS).2
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← hqa]
          exact hEq
        · intro q1 hq1 q2 hq2 h12
          have e1 := (Finset.mem_filter.mp hq1).2
          have e2 := (Finset.mem_filter.mp hq2).2
          exact Prod.ext (e1.trans e2.symm) h12
      exact hsub.trans (hfiber a))
    have himg : (S.image Prod.fst).card ≤ p := by
      have := Finset.card_le_univ (S.image Prod.fst)
      simpa [ZMod.card] using this
    calc S.card ≤ 2 * (S.image Prod.fst).card := hmul
      _ ≤ 2 * p := Nat.mul_le_mul_left 2 himg
  -- the point type injects into the solutions plus the zero point
  let f : W.toAffine.Point → Option {q : ZMod p × ZMod p // q ∈ S} := fun P =>
    match P with
    | WeierstrassCurve.Affine.Point.zero => none
    | WeierstrassCurve.Affine.Point.some x y h =>
        some ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩⟩
  have hinj : Function.Injective f := by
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
        simp only [f, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hPQ
        obtain ⟨rfl, rfl⟩ := hPQ
        rfl
  have hle : Nat.card W.toAffine.Point ≤ Nat.card (Option {q : ZMod p × ZMod p // q ∈ S}) :=
    Nat.card_le_card_of_injective f hinj
  have hcard : Nat.card {q : ZMod p × ZMod p // q ∈ S} = S.card := by
    simp
  rw [Finite.card_option, hcard] at hle
  omega

end MPP.Solutions.Bsd024a
