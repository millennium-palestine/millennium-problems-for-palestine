import Mathlib
import MPP.Defs.PvsNP
import MPP.Solutions.Pnp006
import MPP.Solutions.Pnp026
import MPP.Solutions.Pnp031
import MPP.Solutions.Pnp032
import MPP.Solutions.Pnp126
import MPP.Solutions.Pnp243
import MPP.Solutions.Pnp261

namespace MPP.Solutions.Pnp346

open MPP.PvsNP Turing

theorem main : ∀ j c : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) j) →
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) c) →
    ∃ L : Lang, InP L ∧ ∀ x w : List Bool,
      L (pair x w) = w.getD ((j x).length * ((j x).length + 1) / 2 + (c x).length) false := by
  intro j c hj hc
  -- constant maps: K1 = [false], K2 = [false, false], K3 = [true]
  obtain ⟨K1, hK1, hK1eq⟩ := MPP.Solutions.Pnp126.main [false]
  obtain ⟨K2, hK2, hK2eq⟩ := MPP.Solutions.Pnp126.main [false, false]
  obtain ⟨K3, hK3, hK3eq⟩ := MPP.Solutions.Pnp126.main [true]
  -- pJK x = pair (j x) (K1 x), and E (pair u v) = replicate (|u| + |v|) false
  obtain ⟨pJK, hpJK, hpJKeq⟩ := MPP.Solutions.Pnp026.main j K1 hj hK1
  obtain ⟨E, hE, hEeq⟩ := MPP.Solutions.Pnp031.main
  obtain ⟨hpJK'⟩ := hpJK
  obtain ⟨hE'⟩ := hE
  have hEpJK := MPP.Solutions.Pnp006.main hpJK' hE'
  -- pJS x = pair (j x) ((E ∘ pJK) x), and M (pair u v) = replicate (|u| * |v|) false
  obtain ⟨pJS, hpJS, hpJSeq⟩ := MPP.Solutions.Pnp026.main j (E ∘ pJK) hj hEpJK
  obtain ⟨M, hM, hMeq⟩ := MPP.Solutions.Pnp032.main
  obtain ⟨hpJS'⟩ := hpJS
  obtain ⟨hM'⟩ := hM
  have hMpJS := MPP.Solutions.Pnp006.main hpJS' hM'
  -- pQ x = pair ((M ∘ pJS) x) (K2 x), and Q (pair u v) = replicate (|u| / |v|) true for v ≠ []
  obtain ⟨pQ, hpQ, hpQeq⟩ := MPP.Solutions.Pnp026.main (M ∘ pJS) K2 hMpJS hK2
  obtain ⟨Q, hQ, hQeq⟩ := MPP.Solutions.Pnp243.main
  obtain ⟨hpQ'⟩ := hpQ
  obtain ⟨hQ'⟩ := hQ
  have hQpQ := MPP.Solutions.Pnp006.main hpQ' hQ'
  obtain ⟨L, hL, hLeq⟩ := MPP.Solutions.Pnp261.main (Q ∘ pQ) K3 c hQpQ hK3 hc
  have hEJ : ∀ x, ((E ∘ pJK) x).length = (j x).length + 1 := by
    intro x
    rw [Function.comp_apply, hpJKeq x, hEeq, List.length_replicate, hK1eq x]
    simp
  have hMJ : ∀ x, ((M ∘ pJS) x).length = (j x).length * ((j x).length + 1) := by
    intro x
    rw [Function.comp_apply, hpJSeq x, hMeq, List.length_replicate, hEJ x]
  have hQK : ∀ x, ((Q ∘ pQ) x).length = (j x).length * ((j x).length + 1) / 2 := by
    intro x
    have hne : K2 x ≠ [] := by
      rw [hK2eq x]
      simp
    rw [Function.comp_apply, hpQeq x, hQeq _ _ hne, List.length_replicate, hMJ x, hK2eq x]
    simp
  refine ⟨L, hL, fun x w => ?_⟩
  rw [hLeq x w, hK3eq x, hQK x]
  simp

end MPP.Solutions.Pnp346
