import Mathlib
import MPP.Solutions.Pnp212

namespace MPP.Solutions.Pnp400

open MPP.Solutions.Pnp212

/-- A nonempty top stack stays nonempty after one step: it is either unchanged
or it is a new cell in front of the old stack. -/
theorem step_ne (st : List Bool × List Bool × Option Bool) (b : Bool) (h : st.1 ≠ []) :
    (step212 st b).1 ≠ [] := by
  obtain ⟨s1, s2, p⟩ := st
  cases p with
  | none => simpa [step212] using h
  | some a => cases a <;> cases b <;> simp [step212, h]

theorem main : ∀ (bs : List Bool) (st : List Bool × List Bool × Option Bool),
    st.1 ≠ [] → (bs.foldl MPP.Solutions.Pnp212.step212 st).1 ≠ [] := by
  intro bs
  induction bs with
  | nil => intro st h; exact h
  | cons b rest ih =>
    intro st h
    rw [List.foldl_cons]
    exact ih _ (step_ne st b h)

end MPP.Solutions.Pnp400
