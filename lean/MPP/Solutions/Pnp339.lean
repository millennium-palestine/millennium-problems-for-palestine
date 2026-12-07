import Mathlib

namespace MPP.Solutions.Pnp339

theorem main : ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool) (H : Bool × Bool → ℤ)
  (q : List (Bool × Bool)) (S : ℕ → ℕ → List (Bool × Bool)) (X : ℕ → ℕ → Bool × Bool → Prop),
  (∀ i j, S i j = (q.drop i).take (j - i)) →
  (∀ i j r, X i j r ↔ j ≤ q.length ∧
    (∀ k, k ≤ (S i j).length → 0 ≤ (((S i j).map H).take k).sum) ∧ ((S i j).map H).sum = 0 ∧
    ∃ w : List Bool, w.length = (S i j).countP (fun x => !x.1 && !x.2) ∧
      ∃ w' : List Bool, ((S i j).flatMap fun r => [r.1, r.2]).foldl F ([r.1], w, none) = ([r.2], w', none)) →
  ∀ (i : ℕ) (r : Bool × Bool), i ≤ q.length → (X i i r ↔ r.1 = r.2)
  := by
  intro F H q S X hS hX i r hi
  have hSii : S i i = [] := by
    rw [hS i i]
    simp
  rw [hX i i r, hSii]
  constructor
  · rintro ⟨-, -, -, w, -, w', hw'⟩
    have h := congrArg (fun x => x.1.headD false) hw'
    simpa using h
  · intro h
    refine ⟨hi, ?_, ?_, [], ?_, [], ?_⟩
    · intro k _
      simp
    · simp
    · simp
    · simp [h]

end MPP.Solutions.Pnp339
