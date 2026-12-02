import Mathlib
import MPP.Defs.PvsNP

namespace MPP.Solutions.Pnp402

open MPP.PvsNP
open Turing

theorem main : ∀ (s w : List Bool) (b : Bool),
    (fun (st : List Bool × List Bool × Option Bool) (c : Bool) =>
      match st.2.2 with
      | none => (st.1, st.2.1, some c)
      | some a =>
        if a then (if c then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if c then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none)))
      (s, w, none) b = (s, w, some b) := by
  intro s w b
  rfl

end MPP.Solutions.Pnp402
