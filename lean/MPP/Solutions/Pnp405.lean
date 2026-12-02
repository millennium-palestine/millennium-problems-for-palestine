import Mathlib
import MPP.Defs.PvsNP
import MPP.Solutions.Pnp008
import MPP.Solutions.Pnp011
import MPP.Solutions.Pnp021
import MPP.Solutions.Pnp025
import MPP.Solutions.Pnp026
import MPP.Solutions.Pnp037
import MPP.Solutions.Pnp085

namespace MPP.Solutions.Pnp405

open MPP.PvsNP

theorem main : ∀ S : Lang, InP S →
    ∃ L : Lang, InP L ∧
      ∀ z : List Bool, L z = true ↔ ∃ (x w : List Bool), z = pair x w ∧ S w = true := by
  intro S hS
  obtain ⟨d, ⟨hd⟩, hdeq⟩ := MPP.Solutions.Pnp021.main
  obtain ⟨e, ⟨he⟩, heeq⟩ := MPP.Solutions.Pnp025.main
  obtain ⟨p, ⟨hp⟩, hpeq⟩ := MPP.Solutions.Pnp026.main d e ⟨hd⟩ ⟨he⟩
  obtain ⟨q, ⟨hq⟩, hqeq⟩ := MPP.Solutions.Pnp026.main id p MPP.Solutions.Pnp037.main ⟨hp⟩
  obtain ⟨L0, hL0, hL0eq⟩ := MPP.Solutions.Pnp085.main
  have hV : InP (fun z => L0 (q z)) := MPP.Solutions.Pnp008.main L0 q hL0 hq
  have hSe : InP (fun z => S (e z)) := MPP.Solutions.Pnp008.main S e hS he
  have hAnd := MPP.Solutions.Pnp011.main (fun z => L0 (q z)) (fun z => S (e z)) hV hSe
  refine ⟨fun z => L0 (q z) && S (e z), hAnd, fun z => ?_⟩
  constructor
  · intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : pair (d z) (e z) = z := by
      simpa [hqeq, hpeq, hL0eq] using h1
    exact ⟨d z, e z, h3.symm, h2⟩
  · rintro ⟨x, w, rfl, hw⟩
    simp only [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · simp [hqeq, hpeq, hL0eq, hdeq, heeq]
    · simp [heeq, hw]

end MPP.Solutions.Pnp405
