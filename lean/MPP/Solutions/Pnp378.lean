import Mathlib
import MPP.Defs.PvsNP
import MPP.Solutions.Pnp006
import MPP.Solutions.Pnp026
import MPP.Solutions.Pnp030
import MPP.Solutions.Pnp031
import MPP.Solutions.Pnp032
import MPP.Solutions.Pnp037
import MPP.Solutions.Pnp237
import MPP.Solutions.Pnp243
import MPP.Solutions.Pnp245
import MPP.Solutions.Pnp353

namespace MPP.Solutions.Pnp378

open MPP.PvsNP Turing

theorem main : ∀ J : List Bool → ℕ,
    (∀ x : List Bool, J x + 1 = (List.range (x.length + 1)).countP
      (fun k => decide (k * (k + 1) ≤ 2 * x.length))) →
    ∃ D : List Bool → List Bool,
      Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) D) ∧
      ∀ x : List Bool, D x = pair (List.replicate (J x - (x.length - J x * (J x + 1) / 2)) true)
        (List.replicate (J x) true) := by
  intro J hJ
  have hid := MPP.Solutions.Pnp037.main
  obtain ⟨q, hq, hqeq⟩ := MPP.Solutions.Pnp353.main
  obtain ⟨S, hS, hSeq⟩ := MPP.Solutions.Pnp245.main
  obtain ⟨M, hM, hMeq⟩ := MPP.Solutions.Pnp032.main
  obtain ⟨Qd, hQd, hQdeq⟩ := MPP.Solutions.Pnp243.main
  obtain ⟨E, hE, hEeq⟩ := MPP.Solutions.Pnp031.main
  obtain ⟨one, hone, honeq⟩ := MPP.Solutions.Pnp030.main 1
  obtain ⟨two, htwo, htweq⟩ := MPP.Solutions.Pnp030.main 2
  obtain ⟨zero, hzero, hzeroeq⟩ := MPP.Solutions.Pnp030.main 0
  -- the row count of pnp-353 is J x + 1
  have hq' : ∀ x : List Bool, q x = List.replicate (J x + 1) true := by
    intro x
    rw [hqeq x, ← hJ x]
  -- the row J x, as S (pair (q x) (one x))
  obtain ⟨A, hA, hAeq⟩ := MPP.Solutions.Pnp237.pairP hq hone
  have hR := MPP.Solutions.Pnp237.comp hA hS
  have hRspec : ∀ x : List Bool, (S ∘ A) x = List.replicate (J x) true := by
    intro x
    show S (A x) = _
    rw [hAeq x, hSeq, hq', honeq]
    simp
  -- the product J x * (J x + 1), as M (pair (row) (q x))
  obtain ⟨B, hB, hBeq⟩ := MPP.Solutions.Pnp237.pairP hR hq
  have hMB := MPP.Solutions.Pnp237.comp hB hM
  have hMBspec : ∀ x : List Bool, (M ∘ B) x = List.replicate (J x * (J x + 1)) false := by
    intro x
    show M (B x) = _
    rw [hBeq x, hMeq, hRspec x, hq' x]
    simp
  -- the triangular number J x * (J x + 1) / 2, as Qd (pair (product) (replicate 2 false))
  obtain ⟨C2, hC2, hC2eq⟩ := MPP.Solutions.Pnp237.pairP hMB htwo
  have hT := MPP.Solutions.Pnp237.comp hC2 hQd
  have hTspec : ∀ x : List Bool, (Qd ∘ C2) x = List.replicate (J x * (J x + 1) / 2) true := by
    intro x
    have hne : two x ≠ [] := by
      rw [htweq x]
      simp
    show Qd (C2 x) = _
    rw [hC2eq x, hQdeq _ _ hne, hMBspec x, htweq x]
    simp
  -- the length of x, as E (pair x (zero x))
  obtain ⟨C3, hC3, hC3eq⟩ := MPP.Solutions.Pnp237.pairP hid hzero
  have hE3 := MPP.Solutions.Pnp237.comp hC3 hE
  have hE3spec : ∀ x : List Bool, (E ∘ C3) x = List.replicate x.length false := by
    intro x
    show E (C3 x) = _
    rw [hC3eq x, hEeq, hzeroeq x]
    simp
  -- the offset |x| - J x * (J x + 1) / 2
  obtain ⟨Oa, hOa, hOaeq⟩ := MPP.Solutions.Pnp237.pairP hE3 hT
  have hO := MPP.Solutions.Pnp237.comp hOa hS
  have hOspec : ∀ x : List Bool, (S ∘ Oa) x =
      List.replicate (x.length - J x * (J x + 1) / 2) true := by
    intro x
    show S (Oa x) = _
    rw [hOaeq x, hSeq, hE3spec x, hTspec x]
    simp
  -- the row J x - (|x| - J x * (J x + 1) / 2)
  obtain ⟨Ia, hIa, hIaeq⟩ := MPP.Solutions.Pnp237.pairP hR hO
  have hI := MPP.Solutions.Pnp237.comp hIa hS
  have hIspec : ∀ x : List Bool, (S ∘ Ia) x =
      List.replicate (J x - (x.length - J x * (J x + 1) / 2)) true := by
    intro x
    show S (Ia x) = _
    rw [hIaeq x, hSeq, hRspec x, hOspec x]
    simp
  -- the output pair
  obtain ⟨D, hD, hDeq⟩ := MPP.Solutions.Pnp237.pairP hI hR
  refine ⟨D, hD, fun x => ?_⟩
  rw [hDeq x, hIspec x, hRspec x]

end MPP.Solutions.Pnp378
