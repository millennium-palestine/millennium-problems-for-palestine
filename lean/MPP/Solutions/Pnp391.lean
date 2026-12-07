import Mathlib
import MPP.Defs.PvsNP
import MPP.Solutions.Pnp008

namespace MPP.Solutions.Pnp391

open MPP.PvsNP Turing

theorem main : ∀ (T : List Bool → List Bool) (D : List Bool → Bool),
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) T) →
    InP D →
    (∀ x : List Bool, D (T x) = true ↔ ∃ w : List Bool, w.length ≤ x.length ∧
      (x.foldl (fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
        match st.2.2 with
        | none => (st.1, st.2.1, some b)
        | some a =>
          if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
            else (st.1, st.2.1, none))
          else (if b then (st.1.headD false :: st.1, st.2.1, none)
            else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) ([], w, none)).1.headD false = true) →
    ∃ L : Lang, InP L ∧ ∀ x : List Bool, L x = true ↔ ∃ w : List Bool, w.length ≤ x.length ∧
      (x.foldl (fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
        match st.2.2 with
        | none => (st.1, st.2.1, some b)
        | some a =>
          if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
            else (st.1, st.2.1, none))
          else (if b then (st.1.headD false :: st.1, st.2.1, none)
            else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) ([], w, none)).1.headD false = true := by
  intro T D hT hD h
  obtain ⟨Tt⟩ := hT
  exact ⟨fun x => D (T x), MPP.Solutions.Pnp008.main D T hD Tt, h⟩

end MPP.Solutions.Pnp391
