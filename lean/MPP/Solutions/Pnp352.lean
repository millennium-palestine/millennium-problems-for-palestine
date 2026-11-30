import Mathlib
import MPP.Defs.PvsNP
import MPP.Solutions.Pnp006
import MPP.Solutions.Pnp021
import MPP.Solutions.Pnp025
import MPP.Solutions.Pnp026

namespace MPP.Solutions.Pnp352

open MPP.PvsNP Turing

theorem main : ∀ C : Lang, InP C →
    ∃ D : Lang, InP D ∧ ∀ u w : List Bool, D (pair w u) = C (pair u w) := by
  intro C hC
  obtain ⟨d, hd, hdd⟩ := MPP.Solutions.Pnp021.main
  obtain ⟨e, he, hee⟩ := MPP.Solutions.Pnp025.main
  obtain ⟨h, hh, hh'⟩ := MPP.Solutions.Pnp026.main e d he hd
  obtain ⟨mC⟩ := hC
  obtain ⟨mh⟩ := hh
  refine ⟨fun z => C (h z), ?_, ?_⟩
  · exact MPP.Solutions.Pnp006.main mh mC
  · intro u w
    simp only [hh', hee, hdd]

end MPP.Solutions.Pnp352
