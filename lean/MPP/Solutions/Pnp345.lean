import Mathlib
import MPP.Defs.PvsNP
import MPP.Solutions.Pnp006
import MPP.Solutions.Pnp021
import MPP.Solutions.Pnp025
import MPP.Solutions.Pnp026
import MPP.Solutions.Pnp031
import MPP.Solutions.Pnp036
import MPP.Solutions.Pnp051
import MPP.Solutions.Pnp260

namespace MPP.Solutions.Pnp345

open MPP.PvsNP Turing

theorem main : ∃ C : List Bool → Bool, InP C ∧
    ∀ u w : List Bool, C (pair u w) = true ↔ u.length * (u.length + 1) ≤ 2 * w.length := by
  -- first and second components of the pair encoding
  obtain ⟨d, hd, hdeq⟩ := MPP.Solutions.Pnp021.main
  obtain ⟨e, he, heeq⟩ := MPP.Solutions.Pnp025.main
  -- F z = replicate (|u| * |u| + |u|) false, where u = d z
  obtain ⟨F, hF, hFeq⟩ := MPP.Solutions.Pnp260.main d d d hd hd hd
  -- h z = pair (e z) (e z), and E (pair v v') = replicate (|v| + |v'|) false
  obtain ⟨h, hh, hheq⟩ := MPP.Solutions.Pnp026.main e e he he
  obtain ⟨E, hE, hEeq⟩ := MPP.Solutions.Pnp031.main
  obtain ⟨hh'⟩ := hh
  obtain ⟨hE'⟩ := hE
  have hV : Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) (E ∘ h)) :=
    MPP.Solutions.Pnp006.main hh' hE'
  -- P z = pair (F z) ((E ∘ h) z)
  obtain ⟨P, hP, hPeq⟩ := MPP.Solutions.Pnp026.main F (E ∘ h) hF hV
  obtain ⟨S, hS, hSeq⟩ := MPP.Solutions.Pnp051.main
  obtain ⟨hP'⟩ := hP
  refine ⟨fun z => S (P z), MPP.Solutions.Pnp036.main S (fun z => S (P z)) P hS hP' (fun x => rfl), ?_⟩
  intro u w
  have hX : F (pair u w) = List.replicate (u.length * (u.length + 1)) false := by
    rw [hFeq, hdeq]
    congr 1
  have hY : (E ∘ h) (pair u w) = List.replicate (w.length + w.length) false := by
    rw [Function.comp_apply, hheq, hEeq, heeq]
  show S (P (pair u w)) = true ↔ _
  rw [hPeq, hX, hY, hSeq, List.length_replicate, List.length_replicate]
  rw [show w.length + w.length = 2 * w.length by omega]

end MPP.Solutions.Pnp345
