import IceEntropy.WordLower
import IceEntropy.WordUpper

/-!
# Sandwich theorem for words in a nonnegative matrix and its transpose

`spectralRadius A ^ L ≤ spectralRadius W ` and `spectralRadius W ^ 2 ≤ spectralRadius (A Aᵀ) ^ L`
for every word `W` of length `L` in `A`, `Aᵀ`, when the nonnegative matrix `A` has positive
right and left Perron vectors.

With `A = K` the layer transfer matrix of the ice rule on a fixed periodic cross-section,
`W = K ^ L` is cubic ice Ic, `W = (K Kᵀ) ^ (L / 2)` is hexagonal ice Ih, and a general word is an
ice-I polytype. The theorem says that, on every cross-section, Ic has the smallest and Ih the
largest exponential growth rate of the number of ice-rule configurations.
-/

open Matrix

namespace IceWord

open scoped ENNReal

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem toC_mul (M N : Matrix n n ℝ) : toC (M * N) = toC M * toC N := by
  simp [toC, map_mul]

theorem toC_transpose (A : Matrix n n ℝ) : toC Aᵀ = (toC A)ᴴ := by
  ext i j
  simp [toC, Matrix.conjTranspose_apply]

theorem toC_wordMat (A : Matrix n n ℝ) (w : List Bool) :
    toC (wordMat A w) = wordMatC (toC A) w := by
  induction w with
  | nil => simp [wordMat, wordMatC, toC]
  | cons b w ih =>
    rw [wordMat_cons, wordMatC_cons, toC_mul, ih]
    cases b
    · simp [toC_transpose]
    · simp

/-- Perron data of a power. -/
def PerronData.pow {A : Matrix n n ℝ} (P : PerronData A) (L : ℕ) : PerronData (A ^ L) where
  ρ := P.ρ ^ L
  r := P.r
  l := P.l
  ρ_pos := pow_pos P.ρ_pos L
  r_pos := P.r_pos
  l_pos := P.l_pos
  right := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, P.right, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  left := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [pow_succ', ← Matrix.vecMul_vecMul, P.left, Matrix.smul_vecMul, ih, smul_smul, pow_succ, mul_comm]
  norm := P.norm

/-- The cubic word `A ^ L` has spectral radius exactly `spectralRadius A ^ L`. -/
theorem spectralRadius_cubic (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) (P : PerronData A)
    (L : ℕ) : spectralRadius ℂ (toC (A ^ L)) = spectralRadius ℂ (toC A) ^ L := by
  have hAL : ∀ i j, 0 ≤ (A ^ L) i j := by
    induction L with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ L ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)
  rw [spectralRadius_toC_eq (A ^ L) hAL (P.pow L), spectralRadius_toC_eq A hA P]
  exact ENNReal.ofReal_pow P.ρ_pos.le L

/-- **Sandwich theorem.** Let `A` be a nonnegative real square matrix with positive right and
left Perron vectors, and let `W` be any product of `L` factors, each equal to `A` or `Aᵀ`. Then
`spectralRadius A ^ L ≤ spectralRadius W` and `spectralRadius W ^ 2 ≤ spectralRadius (A Aᵀ) ^ L`. -/
theorem sandwich (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) (P : PerronData A) (w : List Bool) :
    spectralRadius ℂ (toC A) ^ w.length ≤ spectralRadius ℂ (toC (wordMat A w)) ∧
      spectralRadius ℂ (toC (wordMat A w)) ^ 2 ≤ spectralRadius ℂ (toC (A * Aᵀ)) ^ w.length := by
  constructor
  · rw [spectralRadius_toC_eq A hA P, ← ENNReal.ofReal_pow P.ρ_pos.le]
    exact rho_pow_le_spectralRadius A hA P w
  · rw [toC_wordMat, toC_mul, toC_transpose]
    exact spectralRadius_wordMatC_sq_le (toC A) w

/-- Cubic minimality in one line: every word of length `L` has spectral radius at least that of
the cubic word `A ^ L`. -/
theorem cubic_le_word (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) (P : PerronData A)
    (w : List Bool) :
    spectralRadius ℂ (toC (A ^ w.length)) ≤ spectralRadius ℂ (toC (wordMat A w)) := by
  rw [spectralRadius_cubic A hA P]
  exact (sandwich A hA P w).1

end IceWord
