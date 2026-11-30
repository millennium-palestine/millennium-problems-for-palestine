import Mathlib
import MPP.Defs.PvsNP
import MPP.Solutions.Pnp133

namespace MPP.Solutions.Pnp379

open MPP.PvsNP Computability Turing

theorem main : (∀ L : Lang, InNP L → ∃ f : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f) ∧
    ∀ x : List Bool, L x = true ↔ ∃ w : List Bool, w.length ≤ (f x).length ∧
    ((f x).foldl (fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
      match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) ([], w, none)).1.headD false = true) →
  ∃ S : Lang, InNP S ∧ ∀ L : Lang, InNP L → ∃ f : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f) ∧
    ∀ x : List Bool, L x = S (f x) := by
  intro h
  obtain ⟨L0, hL0, hiff⟩ := MPP.Solutions.Pnp133.main
  refine ⟨L0, hL0, fun L hL => ?_⟩
  obtain ⟨f, hf, hfL⟩ := h L hL
  refine ⟨f, hf, fun x => ?_⟩
  exact Bool.eq_iff_iff.mpr ((hfL x).trans (hiff (f x)).symm)

end MPP.Solutions.Pnp379
