import Mathlib

namespace MPP.Solutions.Pnp284

theorem main : ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool), F = (fun (st : List Bool × List Bool × Option Bool) (b : Bool) => match st.2.2 with | none => (st.1, st.2.1, some b) | some a => if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none) else (st.1, st.2.1, none)) else (if b then (st.1.headD false :: st.1, st.2.1, none) else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
    ∀ (v : Bool) (t w : List Bool), [true, true].foldl F (v :: t, w, none) = ((!(v && t.headD false)) :: t.drop 1, w, none) := by
  intro F hF
  subst hF
  intro v t w
  rfl

end MPP.Solutions.Pnp284
