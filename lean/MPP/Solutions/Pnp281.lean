import Mathlib

namespace MPP.Solutions.Pnp281

theorem main : ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool), F = (fun (st : List Bool × List Bool × Option Bool) (b : Bool) => match st.2.2 with | none => (st.1, st.2.1, some b) | some a => if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none) else (st.1, st.2.1, none)) else (if b then (st.1.headD false :: st.1, st.2.1, none) else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
  ∀ v : Bool, ([true, true].foldl F ([v], [], none)).1 = [true]
  := by
  intro F hF v
  subst hF
  cases v <;> rfl

end MPP.Solutions.Pnp281
