import Mathlib
import MPP.Defs.PvsNP
import MPP.Solutions.Pnp008

namespace MPP.Solutions.Pnp398

open MPP.PvsNP Turing

theorem main :
    (∀ L : Lang, InNP L → ∃ f : List Bool → List Bool,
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
    (∃ S : Lang, InP S ∧ ∀ x : List Bool, S x = true ↔ ∃ w : List Bool, w.length ≤ x.length ∧
      (x.foldl (fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
        match st.2.2 with
        | none => (st.1, st.2.1, some b)
        | some a =>
          if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
            else (st.1, st.2.1, none))
          else (if b then (st.1.headD false :: st.1, st.2.1, none)
            else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) ([], w, none)).1.headD false = true) →
    PEqualsNP := by
  intro h1 h2
  obtain ⟨S, hS, hSspec⟩ := h2
  show ∀ L : Lang, InNP L → InP L
  intro L hL
  obtain ⟨f, hf, hfspec⟩ := h1 L hL
  have hLS : L = fun x => S (f x) := by
    funext x
    show L x = S (f x)
    exact Bool.eq_iff_iff.mpr ((hfspec x).trans (hSspec (f x)).symm)
  obtain ⟨Tf⟩ := hf
  rw [hLS]
  exact MPP.Solutions.Pnp008.main S f hS Tf

end MPP.Solutions.Pnp398
