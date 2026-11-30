import Mathlib
import MPP.Defs.PvsNP
import MPP.Solutions.Pnp004
import MPP.Solutions.Pnp006
import MPP.Solutions.Pnp060
import MPP.Solutions.Pnp087
import MPP.Solutions.Pnp242
import MPP.Solutions.Pnp345
import MPP.Solutions.Pnp352

namespace MPP.Solutions.Pnp353

open MPP.PvsNP Turing

theorem main : ∃ q : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) q) ∧
    ∀ x : List Bool, q x = List.replicate ((List.range (x.length + 1)).countP
      (fun k => decide (k * (k + 1) ≤ 2 * x.length))) true := by
  obtain ⟨C, hC, hCeq⟩ := MPP.Solutions.Pnp345.main
  obtain ⟨D, hD, hDeq⟩ := MPP.Solutions.Pnp352.main C hC
  -- the negation of D is in P, so the decider z ↦ z ++ [!!D z] is a polynomial-time map
  have hnD : InP (fun x => !D x) := MPP.Solutions.Pnp004.main D hD
  obtain ⟨s, ⟨hs⟩, hs_eq⟩ := MPP.Solutions.Pnp060.main (fun x => !D x) hnD
  -- reversing the output puts the bit D z first, so its head is the bit
  obtain ⟨hr⟩ := MPP.Solutions.Pnp087.main
  have hc : Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) (fun z => (s z).reverse)) :=
    MPP.Solutions.Pnp006.main hs hr
  obtain ⟨q, hq, hq_eq⟩ := MPP.Solutions.Pnp242.main (fun z => (s z).reverse) hc
  refine ⟨q, hq, ?_⟩
  intro x
  have hD_eq : ∀ k : ℕ, D (pair x (List.replicate k false)) =
      decide (k * (k + 1) ≤ 2 * x.length) := by
    intro k
    rw [hDeq (List.replicate k false) x, Bool.eq_iff_iff, hCeq (List.replicate k false) x,
      decide_eq_true_iff]
    simp
  have hcount : ∀ k : ℕ, ((s (pair x (List.replicate k false))).reverse).headD false =
      decide (k * (k + 1) ≤ 2 * x.length) := by
    intro k
    rw [hs_eq, ← hD_eq k]
    simp
  rw [hq_eq x]
  simp only [hcount]

end MPP.Solutions.Pnp353
