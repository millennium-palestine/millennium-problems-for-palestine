import Mathlib

namespace MPP.Solutions.Pnp283

theorem main : ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool), F = (fun (st : List Bool × List Bool × Option Bool) (b : Bool) => match st.2.2 with | none => (st.1, st.2.1, some b) | some a => if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none) else (st.1, st.2.1, none)) else (if b then (st.1.headD false :: st.1, st.2.1, none) else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
  ∀ (v : Bool) (t w : List Bool), ([false, true].foldl F (v :: t, w, none) = (v :: v :: t, w, none)) ∧
    ([false, false].foldl F (v :: t, w, none) = (w.headD false :: v :: t, w.drop 1, none))
  := by
  intro F hF v t w
  subst hF
  exact ⟨rfl, rfl⟩

end MPP.Solutions.Pnp283
