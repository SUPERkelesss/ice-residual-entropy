module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic.Linarith

/-! L² operator norm estimates for products of skew perturbations of the identity. -/

public section
open Matrix
open scoped Matrix.Norms.L2Operator

namespace IceWord

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem real_matrix_one_le : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
  have h : ‖(1 : Matrix n n ℝ)‖ = ‖(1 : Matrix n n ℝ)‖ * ‖(1 : Matrix n n ℝ)‖ := by
    simpa using CStarRing.norm_star_mul_self (x := (1 : Matrix n n ℝ))
  nlinarith

/-- The first-order terms cancel in the Gram matrix. -/
theorem norm_sq_one_add_skew_le (C : Matrix n n ℝ) (hC : Cᴴ = -C)
    (hc : ‖C‖ ≤ 1) (t : ℝ) : ‖1 + t • C‖ ^ 2 ≤ 1 + t ^ 2 := by
  let X := t • C
  have hx : star X = -X := by
    have ht : Cᵀ = -C := by simpa using hC
    simp [X, Matrix.star_eq_conjTranspose, ht]
  have hgram : star (1 + X) * (1 + X) = 1 + star X * X := by
    rw [star_add, star_one, add_mul, one_mul, mul_add, mul_one, ← add_assoc,
      add_assoc (1 : Matrix n n ℝ) X, hx, add_neg_cancel, add_zero]
  have hbound : ‖X‖ ≤ |t| := by
    rw [show X = t • C from rfl, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hc
  change ‖1 + X‖ ^ 2 ≤ _
  rw [sq, ← CStarRing.norm_star_mul_self, hgram]
  refine (norm_add_le _ _).trans (add_le_add real_matrix_one_le ?_)
  rw [CStarRing.norm_star_mul_self, ← sq, ← sq_abs t]
  exact pow_le_pow_left₀ (norm_nonneg _) hbound 2

/-- Different factors may have unrelated skew contractions and step sizes. -/
theorem norm_sq_prod_one_add_skew_le {ι : Type*} (C : ι → Matrix n n ℝ)
    (hC : ∀ i, (C i)ᴴ = -C i) (hc : ∀ i, ‖C i‖ ≤ 1) (t : ι → ℝ) (w : List ι) :
    ‖(w.map fun i => 1 + t i • C i).prod‖ ^ 2 ≤ (w.map fun i => 1 + t i ^ 2).prod := by
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (real_matrix_one_le (n := n)) 2
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul (norm_sq_one_add_skew_le _ (hC i) (hc i) _) ih
      (sq_nonneg _) (add_nonneg zero_le_one (sq_nonneg _))

end IceWord
