import Mathlib

namespace MPP.Solutions.Bsd530

open Polynomial

theorem main : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] (x : K),
    x ^ p = x ↔ ∃ a : ZMod p, algebraMap (ZMod p) K a = x := by
  intro p _ K _ _ x
  classical
  constructor
  · intro hx
    by_contra hno
    push_neg at hno
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    have h' : (X : K[X]).natDegree < (X ^ p : K[X]).natDegree := by
      rw [natDegree_X_pow, natDegree_X]
      omega
    have hdeg : (X ^ p - X : K[X]).natDegree = p := by
      rw [natDegree_sub_eq_left_of_natDegree_lt h', natDegree_X_pow]
    have hf0 : (X ^ p - X : K[X]) ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hdeg
      omega
    have hnot : x ∉ Finset.univ.image (algebraMap (ZMod p) K) := by
      intro hmem
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
      exact hno a ha
    have hcardZ : (insert x (Finset.univ.image (algebraMap (ZMod p) K))).card = p + 1 := by
      rw [Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ (algebraMap (ZMod p) K).injective]
      simp [ZMod.card]
    have hroot : ∀ z ∈ insert x (Finset.univ.image (algebraMap (ZMod p) K)),
        z ∈ (X ^ p - X : K[X]).roots := by
      intro z hz
      rw [mem_roots hf0, IsRoot.def, eval_sub, eval_pow, eval_X]
      rcases Finset.mem_insert.mp hz with h | hz'
      · rw [h]
        exact sub_eq_zero.mpr hx
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz'
        rw [sub_eq_zero, ← map_pow, ZMod.pow_card]
    have hsub : (insert x (Finset.univ.image (algebraMap (ZMod p) K))).val ⊆
        (X ^ p - X : K[X]).roots := by
      intro z hz
      exact hroot z (Finset.mem_val.mp hz)
    have hle := card_le_degree_of_subset_roots hsub
    rw [hdeg, hcardZ] at hle
    omega
  · rintro ⟨a, rfl⟩
    rw [← map_pow, ZMod.pow_card]

end MPP.Solutions.Bsd530
