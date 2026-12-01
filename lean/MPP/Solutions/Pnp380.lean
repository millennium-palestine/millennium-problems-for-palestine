import Mathlib
import MPP.Defs.PvsNP
import MPP.Solutions.Pnp006
import MPP.Solutions.Pnp021
import MPP.Solutions.Pnp025
import MPP.Solutions.Pnp026
import MPP.Solutions.Pnp030
import MPP.Solutions.Pnp031
import MPP.Solutions.Pnp032
import MPP.Solutions.Pnp237
import MPP.Solutions.Pnp243
import MPP.Solutions.Pnp245
import MPP.Solutions.Pnp353

namespace MPP.Solutions.Pnp380

open MPP.PvsNP Turing

/-- The row count of the triangular table at length `l`, minus one, plus one. -/
def cnt (l : ℕ) : ℕ := (List.range (l + 1)).countP (fun t => decide (t * (t + 1) ≤ 2 * l))

/-- The input shape `pair (pair x (replicate l false)) (replicate m true)`. -/
def zc (x : List Bool) (l m : ℕ) : List Bool :=
  pair (pair x (List.replicate l false)) (List.replicate m true)

theorem cnt_pos (l : ℕ) : 0 < cnt l := by
  unfold cnt
  simp [List.range_succ_eq_map, List.countP_cons]

theorem main : ∃ a b : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) a) ∧
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) b) ∧
    ∀ x : List Bool, ∀ l m J r i k : ℕ,
      J = (List.range (l + 1)).countP (fun t => decide (t * (t + 1) ≤ 2 * l)) - 1 →
      r = l - J * (J + 1) / 2 → i = J - r → k = i + m →
      a (pair (pair x (List.replicate l false)) (List.replicate m true)) =
          List.replicate (k * (k + 1) / 2 + m) false ∧
      b (pair (pair x (List.replicate l false)) (List.replicate m true)) =
          List.replicate (J * (J + 1) / 2 + (J - (k + 1))) false := by
  obtain ⟨d, hd, hdeq⟩ := MPP.Solutions.Pnp021.main
  obtain ⟨e, he, heeq⟩ := MPP.Solutions.Pnp025.main
  obtain ⟨one, hone, honeq⟩ := MPP.Solutions.Pnp030.main 1
  obtain ⟨two, htwo, htweq⟩ := MPP.Solutions.Pnp030.main 2
  obtain ⟨zero, hzero, hzeroeq⟩ := MPP.Solutions.Pnp030.main 0
  obtain ⟨q, hq, hqeq⟩ := MPP.Solutions.Pnp353.main
  obtain ⟨S, hS, hSeq⟩ := MPP.Solutions.Pnp245.main
  obtain ⟨M, hM, hMeq⟩ := MPP.Solutions.Pnp032.main
  obtain ⟨Qd, hQd, hQdeq⟩ := MPP.Solutions.Pnp243.main
  obtain ⟨E, hE, hEeq⟩ := MPP.Solutions.Pnp031.main
  have hne : ∀ x l m, two (zc x l m) ≠ [] := by
    intro x l m
    rw [htweq]
    simp
  -- the unary length l and the unary m of the input
  have hL : ∀ x l m, e (d (zc x l m)) = List.replicate l false := by
    intro x l m
    simp [zc, hdeq, heeq]
  have hW : ∀ x l m, e (zc x l m) = List.replicate m true := by
    intro x l m
    simp [zc, heeq]
  -- the row count J + 1 = cnt l, as a unary string
  have hJ1 : ∀ x l m, q (e (d (zc x l m))) = List.replicate (cnt l) true := by
    intro x l m
    rw [hL, hqeq]
    simp [cnt]
  -- J = cnt l - 1
  have hP1 := MPP.Solutions.Pnp237.comp hd he
  have hP2 := MPP.Solutions.Pnp237.comp hP1 hq
  obtain ⟨A1, hA1, hA1eq⟩ := MPP.Solutions.Pnp237.pairP hP2 hone
  have hJun := MPP.Solutions.Pnp237.comp hA1 hS
  have hJunS : ∀ x l m, S (A1 (zc x l m)) = List.replicate (cnt l - 1) true := by
    intro x l m
    simp [Function.comp_apply, hA1eq, hSeq, honeq, hJ1]
  -- J * (J + 1)
  obtain ⟨A2, hA2, hA2eq⟩ := MPP.Solutions.Pnp237.pairP hJun hP2
  have hMA2 := MPP.Solutions.Pnp237.comp hA2 hM
  have hMA2s : ∀ x l m, M (A2 (zc x l m)) = List.replicate ((cnt l - 1) * cnt l) false := by
    intro x l m
    simp [Function.comp_apply, hA2eq, hMeq, hJunS, hJ1]
  -- J * (J + 1) / 2
  obtain ⟨C2, hC2, hC2eq⟩ := MPP.Solutions.Pnp237.pairP hMA2 htwo
  have hT2 := MPP.Solutions.Pnp237.comp hC2 hQd
  have hT2s : ∀ x l m, Qd (C2 (zc x l m)) = List.replicate ((cnt l - 1) * cnt l / 2) true := by
    intro x l m
    rw [hC2eq, hQdeq _ _ (hne x l m)]
    simp [Function.comp_apply, hMA2s, htweq]
  -- r = l - J * (J + 1) / 2
  obtain ⟨A3, hA3, hA3eq⟩ := MPP.Solutions.Pnp237.pairP hP1 hT2
  have hSR := MPP.Solutions.Pnp237.comp hA3 hS
  have hSRs : ∀ x l m, S (A3 (zc x l m)) =
      List.replicate (l - (cnt l - 1) * cnt l / 2) true := by
    intro x l m
    simp [Function.comp_apply, hA3eq, hL, hT2s, hSeq]
  -- i = J - r
  obtain ⟨A4, hA4, hA4eq⟩ := MPP.Solutions.Pnp237.pairP hJun hSR
  have hI := MPP.Solutions.Pnp237.comp hA4 hS
  have hIs : ∀ x l m, S (A4 (zc x l m)) =
      List.replicate (cnt l - 1 - (l - (cnt l - 1) * cnt l / 2)) true := by
    intro x l m
    simp [Function.comp_apply, hA4eq, hJunS, hSRs, hSeq]
  -- m as a unary string of length m
  obtain ⟨A5, hA5, hA5eq⟩ := MPP.Solutions.Pnp237.pairP he hzero
  have hMz := MPP.Solutions.Pnp237.comp hA5 hE
  have hMzs : ∀ x l m, E (A5 (zc x l m)) = List.replicate m false := by
    intro x l m
    simp [Function.comp_apply, hA5eq, hW, hzeroeq, hEeq]
  -- k = i + m
  obtain ⟨A6, hA6, hA6eq⟩ := MPP.Solutions.Pnp237.pairP hI hMz
  have hK := MPP.Solutions.Pnp237.comp hA6 hE
  have hKs : ∀ x l m, E (A6 (zc x l m)) =
      List.replicate (cnt l - 1 - (l - (cnt l - 1) * cnt l / 2) + m) false := by
    intro x l m
    simp [Function.comp_apply, hA6eq, hIs, hMzs, hEeq]
  -- k + 1
  obtain ⟨A7, hA7, hA7eq⟩ := MPP.Solutions.Pnp237.pairP hK hone
  have hK1 := MPP.Solutions.Pnp237.comp hA7 hE
  have hKp1s : ∀ x l m, E (A7 (zc x l m)) =
      List.replicate (cnt l - 1 - (l - (cnt l - 1) * cnt l / 2) + m + 1) false := by
    intro x l m
    simp [Function.comp_apply, hA7eq, hKs, honeq, hEeq]
  -- k * (k + 1)
  obtain ⟨A8, hA8, hA8eq⟩ := MPP.Solutions.Pnp237.pairP hK hK1
  have hPt := MPP.Solutions.Pnp237.comp hA8 hM
  have hPts : ∀ x l m, M (A8 (zc x l m)) =
      List.replicate ((cnt l - 1 - (l - (cnt l - 1) * cnt l / 2) + m) *
        (cnt l - 1 - (l - (cnt l - 1) * cnt l / 2) + m + 1)) false := by
    intro x l m
    simp [Function.comp_apply, hA8eq, hKs, hKp1s, hMeq]
  -- k * (k + 1) / 2
  obtain ⟨A9, hA9, hA9eq⟩ := MPP.Solutions.Pnp237.pairP hPt htwo
  have hQt := MPP.Solutions.Pnp237.comp hA9 hQd
  have hQts : ∀ x l m, Qd (A9 (zc x l m)) =
      List.replicate ((cnt l - 1 - (l - (cnt l - 1) * cnt l / 2) + m) *
        (cnt l - 1 - (l - (cnt l - 1) * cnt l / 2) + m + 1) / 2) true := by
    intro x l m
    rw [hA9eq, hQdeq _ _ (hne x l m)]
    simp [Function.comp_apply, hPts, htweq]
  -- a: (k * (k + 1) / 2) ones, then m zeros
  obtain ⟨A10, hA10, hA10eq⟩ := MPP.Solutions.Pnp237.pairP hQt hMz
  have ha := MPP.Solutions.Pnp237.comp hA10 hE
  have has : ∀ x l m, E (A10 (zc x l m)) =
      List.replicate ((cnt l - 1 - (l - (cnt l - 1) * cnt l / 2) + m) *
        (cnt l - 1 - (l - (cnt l - 1) * cnt l / 2) + m + 1) / 2 + m) false := by
    intro x l m
    simp [Function.comp_apply, hA10eq, hQts, hMzs, hEeq]
  -- b: J * (J + 1) / 2 ones, then J - (k + 1) ones, both read as zeros
  obtain ⟨A11, hA11, hA11eq⟩ := MPP.Solutions.Pnp237.pairP hJun hK1
  have hDJ := MPP.Solutions.Pnp237.comp hA11 hS
  have hDJs : ∀ x l m, S (A11 (zc x l m)) =
      List.replicate (cnt l - 1 - (cnt l - 1 - (l - (cnt l - 1) * cnt l / 2) + m + 1)) true := by
    intro x l m
    simp [Function.comp_apply, hA11eq, hJunS, hKp1s, hSeq]
  obtain ⟨A12, hA12, hA12eq⟩ := MPP.Solutions.Pnp237.pairP hT2 hDJ
  have hb := MPP.Solutions.Pnp237.comp hA12 hE
  have hbs : ∀ x l m, E (A12 (zc x l m)) =
      List.replicate ((cnt l - 1) * cnt l / 2 +
        (cnt l - 1 - (cnt l - 1 - (l - (cnt l - 1) * cnt l / 2) + m + 1))) false := by
    intro x l m
    simp [Function.comp_apply, hA12eq, hT2s, hDJs, hEeq]
  refine ⟨E ∘ A10, E ∘ A12, ha, hb, ?_⟩
  intro x l m J r i k hJ hr hi hk
  have hJ' : J = cnt l - 1 := hJ
  have hc := cnt_pos l
  have hJc : cnt l = J + 1 := by omega
  subst hr
  subst hi
  subst hk
  have ha' := has x l m
  have hb' := hbs x l m
  rw [hJc] at ha' hb'
  simp only [Nat.add_sub_cancel] at ha' hb'
  exact ⟨ha', hb'⟩

end MPP.Solutions.Pnp380
