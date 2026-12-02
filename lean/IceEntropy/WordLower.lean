import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic
import IceEntropy.WordCore

/-!
# Lower bound in terms of the spectral radius

The entrywise inequality of `IceWord.Core` is turned into
`ρ ^ L ≤ spectralRadius (W)` through Gelfand's formula for the row-sum operator norm.
-/

open Matrix Filter Topology

namespace IceWord

section Lower

open scoped Matrix.Norms.Operator NNReal ENNReal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Complexification of a real matrix. -/
noncomputable def toC (M : Matrix n n ℝ) : Matrix n n ℂ := Complex.ofRealHom.mapMatrix M

theorem toC_pow (M : Matrix n n ℝ) (m : ℕ) : toC M ^ m = toC (M ^ m) := by
  simp [toC, map_pow]

theorem rowSum_le_norm_toC (M : Matrix n n ℝ) (i : n) : ∑ j, M i j ≤ ‖toC M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ∑ j, M i j ≤ ((∑ j, ‖toC M i j‖₊ : ℝ≥0) : ℝ) := by
    push_cast
    refine Finset.sum_le_sum fun j _ => ?_
    have : ‖toC M i j‖ = |M i j| := by
      simp [toC]
    rw [this]
    exact le_abs_self _
  refine h1.trans ?_
  exact_mod_cast Finset.le_sup (f := fun i => ∑ j, ‖toC M i j‖₊) (Finset.mem_univ i)

/-- **Lower bound.** `ρ ^ L ≤ spectralRadius (W)` for every word `W` of length `L` in a
nonnegative matrix `A` with positive Perron vectors and its transpose. -/
theorem rho_pow_le_spectralRadius (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (P : PerronData A) (w : List Bool) :
    ENNReal.ofReal (P.ρ ^ w.length) ≤ spectralRadius ℂ (toC (wordMat A w)) := by
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ _
  have hG := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius (toC (wordMat A w))
  refine ge_of_tendsto hG ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  obtain ⟨i0, hi0⟩ := exists_rowSum_ge A hA P w m
  have hnorm : (P.ρ ^ w.length) ^ m ≤ ‖toC (wordMat A w) ^ m‖ := by
    rw [toC_pow, ← pow_mul]
    exact hi0.trans (rowSum_le_norm_toC _ i0)
  have hρL : 0 ≤ P.ρ ^ w.length := (pow_pos P.ρ_pos _).le
  -- take m-th roots
  have hroot : P.ρ ^ w.length ≤ ‖toC (wordMat A w) ^ m‖ ^ (1 / (m : ℝ)) := by
    have h1 : ((P.ρ ^ w.length) ^ m) ^ (1 / (m : ℝ)) = P.ρ ^ w.length := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρL]
      rw [mul_one_div_cancel hm0, Real.rpow_one]
    rw [← h1]
    exact Real.rpow_le_rpow (pow_nonneg hρL _) hnorm (by positivity)
  have hcoe : ((‖toC (wordMat A w) ^ m‖₊ : ℝ≥0∞)) ^ (1 / (m : ℝ))
      = ENNReal.ofReal (‖toC (wordMat A w) ^ m‖ ^ (1 / (m : ℝ))) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
    congr 1
    exact (ENNReal.ofReal_coe_nnreal (p := ‖toC (wordMat A w) ^ m‖₊)).symm
  rw [hcoe]
  exact ENNReal.ofReal_le_ofReal hroot

/-- A positive right eigenvector bounds the spectral radius from above (Collatz–Wielandt):
conjugating by `diag r` makes every row sum equal to `ρ`. -/
theorem spectralRadius_toC_le (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) (P : PerronData A) :
    spectralRadius ℂ (toC A) ≤ ENNReal.ofReal P.ρ := by
  classical
  set M' : Matrix n n ℝ := Matrix.of fun i j => A i j * P.r j / P.r i with hM'
  let d : n → ℂ := fun i => (P.r i : ℂ)
  have hd : ∀ i, d i ≠ 0 := fun i => by
    simp only [d]
    exact_mod_cast (P.r_pos i).ne'
  let u : (Matrix n n ℂ)ˣ :=
    { val := Matrix.diagonal d
      inv := Matrix.diagonal fun i => (d i)⁻¹
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; funext i; exact mul_inv_cancel₀ (hd i)
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; funext i; exact inv_mul_cancel₀ (hd i) }
  have hconj : toC A = (u : Matrix n n ℂ) * toC M' * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    ext i j
    have hu : ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = Matrix.diagonal fun i => (d i)⁻¹ := rfl
    have hu' : (u : Matrix n n ℂ) = Matrix.diagonal d := rfl
    rw [hu, hu', Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [toC, RingHom.mapMatrix_apply, Matrix.map_apply, hM', Matrix.of_apply,
      Complex.ofRealHom_eq_coe, d]
    have h1 : (P.r i : ℂ) ≠ 0 := hd i
    have h2 : (P.r j : ℂ) ≠ 0 := hd j
    push_cast
    field_simp
  have hspec : spectralRadius ℂ (toC A) = spectralRadius ℂ (toC M') := by
    unfold spectralRadius
    rw [hconj, quasispectrum_eq_spectrum_union_zero, quasispectrum_eq_spectrum_union_zero,
      spectrum.units_conjugate]
  rw [hspec]
  refine (spectralRadius_le_nnNorm (𝕜 := ℂ) (toC M')).trans ?_
  have hrow : ∀ i, ∑ j, A i j * P.r j = P.ρ * P.r i := by
    intro i
    have := congrFun P.right i
    simpa [Matrix.mulVec, dotProduct] using this
  have hnorm : ‖toC M'‖ ≤ P.ρ := by
    rw [Matrix.linfty_opNorm_def]
    have hsup : (Finset.univ.sup fun i => ∑ j, ‖toC M' i j‖₊) ≤ Real.toNNReal P.ρ := by
      refine Finset.sup_le fun i _ => ?_
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [Real.coe_toNNReal _ P.ρ_pos.le]
      have hentry : ∀ j, ‖toC M' i j‖ = A i j * P.r j / P.r i := by
        intro j
        have hnn : 0 ≤ A i j * P.r j / P.r i :=
          div_nonneg (mul_nonneg (hA i j) (P.r_pos j).le) (P.r_pos i).le
        simp only [toC, RingHom.mapMatrix_apply, Matrix.map_apply, hM', Matrix.of_apply,
          Complex.ofRealHom_eq_coe]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      simp only [hentry]
      rw [← Finset.sum_div, hrow i]
      have := (P.r_pos i).ne'
      field_simp
      exact le_refl _
    have := NNReal.coe_le_coe.mpr hsup
    rwa [Real.coe_toNNReal _ P.ρ_pos.le] at this
  have h2 : (‖toC M'‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖toC M'‖ :=
    (ENNReal.ofReal_coe_nnreal (p := ‖toC M'‖₊)).symm
  rw [h2]
  exact ENNReal.ofReal_le_ofReal hnorm

/-- With positive Perron vectors, `ρ` is the spectral radius of `A`. -/
theorem spectralRadius_toC_eq (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) (P : PerronData A) :
    spectralRadius ℂ (toC A) = ENNReal.ofReal P.ρ := by
  refine le_antisymm (spectralRadius_toC_le A hA P) ?_
  have h := rho_pow_le_spectralRadius A hA P [true]
  have hw : wordMat A [true] = A := by simp [wordMat]
  rw [hw] at h
  simpa using h

end Lower

end IceWord
