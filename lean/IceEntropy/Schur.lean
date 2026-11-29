import Mathlib

namespace IceEntropy

open Finset

/-- A finite weighted Schur estimate stated as a sum-of-squares inequality.
The two hypotheses `hrow` and `hcol` are entrywise comparison certificates. -/
theorem weighted_schur_sq {ι : Type*} [Fintype ι] (K : ι → ι → ℝ)
    (u x : ι → ℝ) (a b : ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hu : ∀ i, 0 < u i) (ha : 0 ≤ a)
    (hrow : ∀ i, (∑ j, K i j * u j) ≤ a * u i)
    (hcol : ∀ j, (∑ i, K i j * u i) ≤ b * u j) :
    (∑ i, (∑ j, K i j * x j) ^ 2) ≤ (a * b) * ∑ j, x j ^ 2 := by
  classical
  have hterm : ∀ i j, 0 ≤ K i j * (x j ^ 2 / u j) :=
    fun i j => mul_nonneg (hK i j) (div_nonneg (sq_nonneg _) (hu j).le)
  have hcs (i : ι) : (∑ j, K i j * x j) ^ 2 ≤
      (∑ j, K i j * u j) * ∑ j, K i j * (x j ^ 2 / u j) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    · exact fun j _ => mul_nonneg (hK i j) (hu j).le
    · exact fun j _ => hterm i j
    · intro j _
      apply le_of_eq
      field_simp [ne_of_gt (hu j)]
  calc
    (∑ i, (∑ j, K i j * x j) ^ 2) ≤
        ∑ i, (a * u i) * ∑ j, K i j * (x j ^ 2 / u j) := by
      exact sum_le_sum fun i _ => (hcs i).trans
        (mul_le_mul_of_nonneg_right (hrow i) (sum_nonneg fun j _ => hterm i j))
    _ = a * ∑ j, (∑ i, K i j * u i) * (x j ^ 2 / u j) := by
      simp_rw [mul_assoc, ← mul_sum]
      congr 1
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ a * ∑ j, (b * u j) * (x j ^ 2 / u j) := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j)
          (div_nonneg (sq_nonneg _) (hu j).le)) ha
    _ = a * ∑ j, b * x j ^ 2 := by
      congr 1
      apply sum_congr rfl
      intro j _
      field_simp [ne_of_gt (hu j)]
    _ = (a * b) * ∑ j, x j ^ 2 := by rw [← mul_sum, mul_assoc]

end IceEntropy
