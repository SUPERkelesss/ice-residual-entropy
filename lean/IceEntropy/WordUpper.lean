import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import IceEntropy.WordCore

/-!
# Upper bound: the alternating word maximizes the spectral radius

For a complex square matrix `B` and a word `W` of length `L` in `B`, `Bᴴ`,
`spectralRadius W ^ 2 ≤ spectralRadius (B * Bᴴ) ^ L`.
This is the matrix form of the statement that hexagonal stacking maximizes the growth rate
(Onsager–Dupuis, Chen–Ran); it needs no positivity.
-/

open Matrix

namespace IceWord

section Upper

open scoped Matrix.Norms.L2Operator NNReal ENNReal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix of a word in a complex matrix: `true ↦ B`, `false ↦ Bᴴ`. -/
def wordMatC (B : Matrix n n ℂ) (w : List Bool) : Matrix n n ℂ :=
  (w.map fun b => if b then B else Bᴴ).prod

theorem wordMatC_cons (B : Matrix n n ℂ) (b : Bool) (w : List Bool) :
    wordMatC B (b :: w) = (if b then B else Bᴴ) * wordMatC B w := by
  simp [wordMatC]

theorem nnnorm_one_le_one : ‖(1 : Matrix n n ℂ)‖₊ ≤ 1 := by
  have h : ‖(1 : Matrix n n ℂ)‖ = ‖(1 : Matrix n n ℂ)‖ * ‖(1 : Matrix n n ℂ)‖ := by
    have := CStarRing.norm_star_mul_self (x := (1 : Matrix n n ℂ))
    simpa using this
  have h0 : 0 ≤ ‖(1 : Matrix n n ℂ)‖ := norm_nonneg _
  have : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  exact_mod_cast this

theorem nnnorm_wordMatC_le (B : Matrix n n ℂ) (w : List Bool) :
    ‖wordMatC B w‖₊ ≤ ‖B‖₊ ^ w.length := by
  induction w with
  | nil => simpa [wordMatC] using nnnorm_one_le_one (n := n)
  | cons b w ih =>
    rw [wordMatC_cons, List.length_cons, pow_succ']
    refine (nnNorm_mul_le _ _).trans ?_
    refine mul_le_mul' ?_ ih
    cases b
    · have : ‖Bᴴ‖₊ = ‖B‖₊ := by
        rw [← Matrix.star_eq_conjTranspose]; exact nnNorm_star B
      simp [this]
    · simp

theorem spectralRadius_mul_conjTranspose (B : Matrix n n ℂ) :
    spectralRadius ℂ (B * Bᴴ) = ((‖B‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
  have hsa : IsSelfAdjoint (B * Bᴴ) := by
    rw [← Matrix.star_eq_conjTranspose]; exact IsSelfAdjoint.mul_star_self B
  rw [hsa.spectralRadius_eq_nnNorm]
  have : ‖B * Bᴴ‖₊ = ‖B‖₊ ^ 2 := by
    rw [← Matrix.star_eq_conjTranspose, CStarRing.nnNorm_self_mul_star, sq]
  rw [this]

/-- **Upper bound.** Any word of length `L` in `B`, `Bᴴ` has
`spectralRadius ^ 2 ≤ spectralRadius (B Bᴴ) ^ L`. -/
theorem spectralRadius_wordMatC_sq_le (B : Matrix n n ℂ) (w : List Bool) :
    spectralRadius ℂ (wordMatC B w) ^ 2 ≤ spectralRadius ℂ (B * Bᴴ) ^ w.length := by
  have h1 : spectralRadius ℂ (wordMatC B w) ≤ ((‖B‖₊ ^ w.length : ℝ≥0) : ℝ≥0∞) :=
    (spectralRadius_le_nnNorm (𝕜 := ℂ) (wordMatC B w)).trans
      (by exact_mod_cast nnnorm_wordMatC_le B w)
  rw [spectralRadius_mul_conjTranspose]
  calc spectralRadius ℂ (wordMatC B w) ^ 2
      ≤ (((‖B‖₊ ^ w.length : ℝ≥0) : ℝ≥0∞)) ^ 2 := by gcongr
    _ = ((‖B‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) ^ w.length := by
        push_cast
        rw [← pow_mul, ← pow_mul, mul_comm]

end Upper

end IceWord
